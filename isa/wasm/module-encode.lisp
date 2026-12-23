(in-package "BOYMOO-ISA")

(include-book "module-validate")
(include-book "../bits/bits")

; These writers use the WebAssembly Core Specification 2.0, Binary Format.
; A writer gives a status and its octets. A refusal has nil octets.

; This continues a writer or propagates its refusal.
(defmacro wasm-encode-bind (octets writer body)
  `(mv-let (wasm-encoder-status ,octets) ,writer
     (if (eq wasm-encoder-status :ok)
         ,body
       (mv wasm-encoder-status nil))))

; This recognizes the range of a signed or unsigned integer of WIDTH bits.
(defun wasm-encoding-integer-p (value width signedp)
  (and (posp width) (integerp value)
       (if signedp
           (let ((half (ash 1 (1- width))))
             (and (<= (- half) value) (< value half)))
         (and (<= 0 value) (< value (ash 1 width))))))

; This emits a shortest little-endian base 128 encoding for an integer
; in the given width's range. The remaining width bounds the recursion.
(defun wasm-write-leb (value width signedp)
  (declare (xargs :measure (nfix width)))
  (if (zp width)
      nil
    (let ((octet (bits-u 7 value)))
      (if (or (<= width 7)
              (if signedp
                  (and (<= -64 value) (< value 64))
                (and (<= 0 value) (< value 128))))
          (list octet)
        (cons (+ 128 octet)
              (wasm-write-leb (ash value -7) (- width 7) signedp))))))

; This writes a checked integer with its signedness and width.
(defun wasm-encode-integer (value width signedp)
  (if (wasm-encoding-integer-p value width signedp)
      (mv :ok (wasm-write-leb value width signedp))
    (mv :invalid nil)))

; This writes an index or vector size.
(defun wasm-encode-u32 (value)
  (wasm-encode-integer value 32 nil))

; This prefixes a payload with its size in octets.
(defun wasm-encode-sized (octets)
  (wasm-encode-bind prefix (wasm-encode-u32 (length octets))
    (mv :ok (append prefix octets))))

; This writes a vector whose elements are octets.
(defun wasm-encode-octets (octets)
  (if (wasm-octets-p octets)
      (wasm-encode-sized octets)
    (mv :invalid nil)))

; This writes a name with its UTF-8 octets in their original order.
(defun wasm-encode-name (octets)
  (if (wasm-utf8-name-p octets)
      (wasm-encode-sized octets)
    (mv :invalid nil)))

; This defines a writer for a proper list with its element count.
(defmacro wasm-define-vector-writer (writer loop-writer item-writer)
  `(progn
     (defun ,loop-writer (items count reversed)
       (declare (xargs :measure (acl2-count items)
                       :hints (("Goal" :in-theory (disable ,item-writer)))))
       (if (consp items)
           (wasm-encode-bind octets (,item-writer (car items))
             (,loop-writer (cdr items) (1+ count) (revappend octets reversed)))
         (if (null items)
             (wasm-encode-bind prefix (wasm-encode-u32 count)
               (mv :ok (append prefix (revappend reversed nil))))
           (mv :invalid nil))))
     (defun ,writer (items)
       (,loop-writer items 0 nil))))

; This writes a vector of indices.
(wasm-define-vector-writer wasm-encode-u32-vector wasm-encode-u32-vector-loop
                           wasm-encode-u32)

; This writes an integer value type.
(defun wasm-encode-valtype (type)
  (case type
    (:i32 (mv :ok '(#x7f)))
    (:i64 (mv :ok '(#x7e)))
    (otherwise (mv :unsupported nil))))

; This writes a vector of parameter, result, or select types.
(wasm-define-vector-writer wasm-encode-valtype-vector wasm-encode-valtype-vector-loop
                           wasm-encode-valtype)

; This writes a function type with its parameter and result vectors.
(defun wasm-encode-function-type (type)
  (wasm-encode-bind parameters (wasm-encode-valtype-vector (car type))
    (wasm-encode-bind results (wasm-encode-valtype-vector (cadr type))
      (mv :ok (cons #x60 (append parameters results))))))

; This writes the type section's vector.
(wasm-define-vector-writer wasm-encode-function-types wasm-encode-function-types-loop
                           wasm-encode-function-type)

; This writes the inline result of a structured instruction or a signed
; 33-bit encoding of its natural function type index.
(defun wasm-encode-block-type (type)
  (case type
    (:empty (mv :ok '(#x40)))
    ((:i32 :i64) (wasm-encode-valtype type))
    (otherwise
     (if (natp type)
         (wasm-encode-integer type 33 t)
       (mv :invalid nil)))))

; This writes limits with the tag for presence or absence of a maximum.
(defun wasm-encode-limits (limits)
  (wasm-encode-bind minimum (wasm-encode-u32 (car limits))
    (if (null (cadr limits))
        (mv :ok (cons 0 minimum))
      (wasm-encode-bind maximum (wasm-encode-u32 (cadr limits))
        (mv :ok (cons 1 (append minimum maximum)))))))

; This writes a function reference table type.
(defun wasm-encode-table-type (type)
  (if (eq (car type) :funcref)
      (wasm-encode-bind limits (wasm-encode-limits (cdr type))
        (mv :ok (cons #x70 limits)))
    (mv :unsupported nil)))

; This writes the table section's vector.
(wasm-define-vector-writer wasm-encode-table-types wasm-encode-table-types-loop
                           wasm-encode-table-type)

; This writes the memory32 section's vector of limits.
(wasm-define-vector-writer wasm-encode-memory-types wasm-encode-memory-types-loop
                           wasm-encode-limits)

; This writes an integer global type and its mutability bit.
(defun wasm-encode-global-type (type)
  (wasm-encode-bind value-type (wasm-encode-valtype (car type))
    (case (cadr type)
      ((nil) (mv :ok (list (car value-type) 0)))
      ((t) (mv :ok (list (car value-type) 1)))
      (otherwise (mv :invalid nil)))))

; This writes the descriptor of an import including its kind byte.
(defun wasm-encode-import-descriptor (kind descriptor)
  (case kind
    (:func (wasm-encode-bind bytes (wasm-encode-u32 descriptor)
             (mv :ok (cons 0 bytes))))
    (:table (wasm-encode-bind bytes (wasm-encode-table-type descriptor)
              (mv :ok (cons 1 bytes))))
    (:memory (wasm-encode-bind bytes (wasm-encode-limits descriptor)
               (mv :ok (cons 2 bytes))))
    (:global (wasm-encode-bind bytes (wasm-encode-global-type descriptor)
               (mv :ok (cons 3 bytes))))
    (otherwise (mv :unsupported nil))))

; This writes an import in name, field name and descriptor order.
(defun wasm-encode-import (import)
  (wasm-encode-bind module-name (wasm-encode-name (car import))
    (wasm-encode-bind item-name (wasm-encode-name (cadr import))
      (wasm-encode-bind descriptor (wasm-encode-import-descriptor (caddr import) (cadddr import))
        (mv :ok (append module-name item-name descriptor))))))

; This writes the import section's vector.
(wasm-define-vector-writer wasm-encode-imports wasm-encode-imports-loop
                           wasm-encode-import)

; This finds a mnemonic's opcode within a consecutive group.
(defun wasm-encode-mnemonic-in-group (mnemonic mnemonics opcode)
  (if (endp mnemonics)
      nil
    (if (eq mnemonic (car mnemonics))
        opcode
      (wasm-encode-mnemonic-in-group mnemonic (cdr mnemonics) (1+ opcode)))))

; This finds an immediate-free integer opcode by its mnemonic.
(defun wasm-encode-numeric-opcode (mnemonic groups)
  (if (endp groups)
      nil
    (let* ((group (car groups))
           (opcode (wasm-encode-mnemonic-in-group mnemonic (cadddr group) (car group))))
      (or opcode (wasm-encode-numeric-opcode mnemonic (cdr groups))))))

; This writes an opcode or opcode prefix followed by an index.
(defun wasm-encode-one-index (opcode index)
  (wasm-encode-bind immediate (wasm-encode-u32 index)
    (mv :ok (append opcode immediate))))

; This writes an opcode or opcode prefix followed by two indices.
(defun wasm-encode-two-indices (opcode first second)
  (wasm-encode-bind first-bytes (wasm-encode-u32 first)
    (wasm-encode-bind second-bytes (wasm-encode-u32 second)
      (mv :ok (append opcode first-bytes second-bytes)))))

; This writes a branch table's explicit labels followed by its default.
(defun wasm-encode-branch-table (labels default)
  (wasm-encode-bind table (wasm-encode-u32-vector labels)
    (wasm-encode-bind tail (wasm-encode-u32 default)
      (mv :ok (cons #x0e (append table tail))))))

; This writes the signed encoding of an unsigned constant bit pattern.
(defun wasm-encode-integer-constant (opcode width bits)
  (if (wasm-encoding-integer-p bits width nil)
      (let ((value (if (< bits (ash 1 (1- width)))
                       bits
                     (- bits (ash 1 width)))))
        (wasm-encode-bind immediate (wasm-encode-integer value width t)
          (mv :ok (cons opcode immediate))))
    (mv :invalid nil)))

; This writes a memory argument with an explicit index only for memories
; other than zero. The alignment occupies all bits other than bit 6.
(defun wasm-encode-memory-instruction (opcode alignment offset index)
  (if (and (natp alignment) (= (ash alignment -6) (ash (ash alignment -7) 1)))
      (wasm-encode-bind offset-bytes (wasm-encode-u32 offset)
        (if (equal index 0)
            (wasm-encode-bind alignment-bytes (wasm-encode-u32 alignment)
              (mv :ok (cons opcode (append alignment-bytes offset-bytes))))
          (wasm-encode-bind alignment-bytes (wasm-encode-u32 (+ alignment 64))
            (wasm-encode-bind index-bytes (wasm-encode-u32 index)
              (mv :ok (cons opcode (append alignment-bytes index-bytes offset-bytes)))))))
    (mv :invalid nil)))

; This writes an instruction without a nested expression.
(defun wasm-encode-leaf-instruction (instruction)
  (let ((op (car instruction))
        (first (cadr instruction))
        (second (caddr instruction)))
    (case op
      (:unreachable (mv :ok '(#x00)))
      (:nop (mv :ok '(#x01)))
      (:br (wasm-encode-one-index '(#x0c) first))
      (:br_if (wasm-encode-one-index '(#x0d) first))
      (:br_table (wasm-encode-branch-table first second))
      (:return (mv :ok '(#x0f)))
      (:call (wasm-encode-one-index '(#x10) first))
      (:call_indirect (wasm-encode-two-indices '(#x11) first second))
      (:drop (mv :ok '(#x1a)))
      (:select (mv :ok '(#x1b)))
      (:select_t
       (wasm-encode-bind types (wasm-encode-valtype-vector first)
         (mv :ok (cons #x1c types))))
      (:local.get (wasm-encode-one-index '(#x20) first))
      (:local.set (wasm-encode-one-index '(#x21) first))
      (:local.tee (wasm-encode-one-index '(#x22) first))
      (:global.get (wasm-encode-one-index '(#x23) first))
      (:global.set (wasm-encode-one-index '(#x24) first))
      (:memory.size (wasm-encode-one-index '(#x3f) first))
      (:memory.grow (wasm-encode-one-index '(#x40) first))
      (:i32.const (wasm-encode-integer-constant #x41 32 first))
      (:i64.const (wasm-encode-integer-constant #x42 64 first))
      (:memory.init (wasm-encode-two-indices '(#xfc 8) first second))
      (:data.drop (wasm-encode-one-index '(#xfc 9) first))
      (:memory.copy (wasm-encode-two-indices '(#xfc 10) first second))
      (:memory.fill (wasm-encode-one-index '(#xfc 11) first))
      (otherwise
       (let ((memory (wasm-find-memory-mnemonic op *wasm-memory-opcodes*))
             (numeric (wasm-encode-numeric-opcode op *wasm-integer-opcode-groups*)))
         (cond
          (memory (wasm-encode-memory-instruction (car memory) first second
                                                  (cadddr instruction)))
          (numeric (mv :ok (list numeric)))
          (t (mv :unsupported nil))))))))

; This gives the opening opcode of a block, loop, or if.
(defun wasm-encode-structured-opcode (mnemonic)
  (case mnemonic
    (:block #x02)
    (:loop #x03)
    (:if #x04)
    (otherwise nil)))

; This measures the pending continuations and control delimiters.
(defun wasm-encoding-frame-work (frames)
  (if (endp frames)
      0
    (let ((frame (car frames)))
      (+ 1 (acl2-count (car frame))
         (if (cdr frame) (1+ (acl2-count (cdr frame))) 0)
         (wasm-encoding-frame-work (cdr frames))))))

; This writes an expression and its closing delimiter. Each explicit
; frame holds the continuation and the as yet unwritten else body.
(defun wasm-encode-expression-loop (instructions frames reversed)
  (declare (xargs :measure (+ (acl2-count instructions)
                             (wasm-encoding-frame-work frames))
                  :hints (("Goal"
                           :in-theory (disable wasm-encode-block-type
                                               wasm-encode-leaf-instruction)))))
  (if (consp instructions)
      (let* ((instruction (car instructions))
             (op (car instruction))
             (opcode (wasm-encode-structured-opcode op)))
        (if opcode
            (if (and (consp (cddr instruction))
                     (or (not (eq op :if)) (consp (cdddr instruction))))
                (wasm-encode-bind block-type (wasm-encode-block-type (cadr instruction))
                  (wasm-encode-expression-loop
                   (caddr instruction)
                   (cons (cons (cdr instructions)
                               (and (eq op :if) (cadddr instruction)))
                         frames)
                   (revappend block-type (cons opcode reversed))))
              (mv :invalid nil))
          (wasm-encode-bind octets (wasm-encode-leaf-instruction instruction)
            (wasm-encode-expression-loop (cdr instructions) frames
                                         (revappend octets reversed)))))
    (cond
     ((not (null instructions)) (mv :invalid nil))
     ((endp frames) (mv :ok (revappend (cons #x0b reversed) nil)))
     ((cdar frames)
      (wasm-encode-expression-loop
       (cdar frames) (cons (cons (caar frames) nil) (cdr frames))
       (cons #x05 reversed)))
     (t (wasm-encode-expression-loop (caar frames) (cdr frames)
                                     (cons #x0b reversed))))))

; This writes a complete expression.
(defun wasm-encode-expression (instructions)
  (wasm-encode-expression-loop instructions nil nil))

; This writes a global's declared type followed by its initializer.
(defun wasm-encode-global (global)
  (wasm-encode-bind type (wasm-encode-global-type global)
    (wasm-encode-bind initializer (wasm-encode-expression (caddr global))
      (mv :ok (append type initializer)))))

; This writes the global section's vector.
(wasm-define-vector-writer wasm-encode-globals wasm-encode-globals-loop
                           wasm-encode-global)

; This writes an export's name, kind, and index.
(defun wasm-encode-export (export)
  (let ((kind (case (cadr export)
                (:func 0)
                (:table 1)
                (:memory 2)
                (:global 3)
                (otherwise nil))))
    (if (null kind)
        (mv :unsupported nil)
      (wasm-encode-bind name (wasm-encode-name (car export))
        (wasm-encode-bind index (wasm-encode-u32 (caddr export))
          (mv :ok (append name (cons kind index))))))))

; This writes the export section's vector.
(wasm-define-vector-writer wasm-encode-exports wasm-encode-exports-loop
                           wasm-encode-export)

; This writes an element initializer expression for a function or null.
(defun wasm-encode-element-initializer (initializer)
  (if (null initializer)
      (mv :ok '(#xd0 #x70 #x0b))
    (wasm-encode-bind index (wasm-encode-u32 initializer)
      (mv :ok (cons #xd2 (append index '(#x0b)))))))

; This writes the vector of initializer expressions from an element segment.
(wasm-define-vector-writer wasm-encode-element-initializers
                           wasm-encode-element-initializers-loop
                           wasm-encode-element-initializer)

; This writes an active element segment in an expression form of the grammar.
(defun wasm-encode-active-element (index offset initializers)
  (wasm-encode-bind expression (wasm-encode-expression offset)
    (wasm-encode-bind contents (wasm-encode-element-initializers initializers)
      (if (equal index 0)
          (mv :ok (cons 4 (append expression contents)))
        (wasm-encode-bind table (wasm-encode-u32 index)
          (mv :ok (cons 6 (append table expression (cons #x70 contents)))))))))

; This writes a funcref element segment of the indicated mode.
(defun wasm-encode-element (element)
  (case (car element)
    (:active
     (wasm-encode-active-element (cadr element) (caddr element) (cadddr element)))
    ((:passive :declarative)
     (wasm-encode-bind contents (wasm-encode-element-initializers (cadr element))
       (mv :ok (list* (if (eq (car element) :passive) 5 7) #x70 contents))))
    (otherwise (mv :invalid nil))))

; This writes the element section's vector.
(wasm-define-vector-writer wasm-encode-elements wasm-encode-elements-loop
                           wasm-encode-element)

; This writes the declaration of one run of identical local types.
(defun wasm-encode-local-group (group)
  (wasm-encode-bind count (wasm-encode-u32 (car group))
    (wasm-encode-bind type (wasm-encode-valtype (cadr group))
      (mv :ok (append count type)))))

; This writes the local groups at the head of a function body.
(wasm-define-vector-writer wasm-encode-local-groups wasm-encode-local-groups-loop
                           wasm-encode-local-group)

; This writes the type index of a defined function.
(defun wasm-encode-function-type-index (function)
  (wasm-encode-u32 (wasm-function-type-index function)))

; This writes a function section with one type index for each definition.
(wasm-define-vector-writer wasm-encode-function-indices wasm-encode-function-indices-loop
                           wasm-encode-function-type-index)

; This writes a sized code entry with the declared locals and body.
(defun wasm-encode-code (function)
  (wasm-encode-bind locals (wasm-encode-local-groups (wasm-function-locals function))
    (wasm-encode-bind body (wasm-encode-expression (wasm-function-body function))
      (wasm-encode-sized (append locals body)))))

; This writes the code section's vector.
(wasm-define-vector-writer wasm-encode-codes wasm-encode-codes-loop
                           wasm-encode-code)

; This writes an active data segment and retains its memory index.
(defun wasm-encode-active-data (index offset contents)
  (wasm-encode-bind offset-bytes (wasm-encode-expression offset)
    (wasm-encode-bind payload (wasm-encode-octets contents)
      (if (equal index 0)
          (mv :ok (cons 0 (append offset-bytes payload)))
        (wasm-encode-bind memory (wasm-encode-u32 index)
          (mv :ok (cons 2 (append memory offset-bytes payload))))))))

; This writes an active or passive data segment.
(defun wasm-encode-data-segment (segment)
  (case (car segment)
    (:active (wasm-encode-active-data (cadr segment) (caddr segment) (cadddr segment)))
    (:passive (wasm-encode-bind payload (wasm-encode-octets (cadr segment))
                (mv :ok (cons 1 payload))))
    (otherwise (mv :invalid nil))))

; This writes the data section's vector.
(wasm-define-vector-writer wasm-encode-data-segments wasm-encode-data-segments-loop
                           wasm-encode-data-segment)

; This frames a section with its identifier and size.
(defun wasm-encode-section (id payload)
  (wasm-encode-bind sized (wasm-encode-sized payload)
    (mv :ok (cons id sized))))

; This writes a named custom section with its opaque remaining payload.
(defun wasm-encode-custom (custom)
  (wasm-encode-bind name (wasm-encode-name (car custom))
    (if (wasm-octets-p (cadr custom))
        (wasm-encode-section 0 (append name (cadr custom)))
      (mv :invalid nil))))

; This writes the custom sections in order.
(defun wasm-encode-customs (customs reversed)
  (declare (xargs :measure (acl2-count customs)
                  :hints (("Goal" :in-theory (disable wasm-encode-custom)))))
  (if (consp customs)
      (wasm-encode-bind section (wasm-encode-custom (car customs))
        (wasm-encode-customs (cdr customs) (revappend section reversed)))
    (if (null customs)
        (mv :ok (revappend reversed nil))
      (mv :invalid nil))))

; This writes a present standard section using its field writer.
(defmacro wasm-encode-present-section (id value writer)
  `(let ((wasm-section-value ,value))
     (if (null wasm-section-value)
         (mv :ok nil)
       (wasm-encode-bind payload (,writer wasm-section-value)
         (wasm-encode-section ,id payload)))))

; This encodes one section of the module. Identifier zero writes all the
; custom sections. The other identifiers select one standard section each.
(defun wasm-encode-module-section (id module)
  (case id
    (0 (wasm-encode-customs (wasm-module-customs module) nil))
    (1 (wasm-encode-present-section 1 (wasm-module-types module) wasm-encode-function-types))
    (2 (wasm-encode-present-section 2 (wasm-module-imports module) wasm-encode-imports))
    (3 (wasm-encode-present-section 3 (wasm-module-functions module) wasm-encode-function-indices))
    (4 (wasm-encode-present-section 4 (wasm-module-tables module) wasm-encode-table-types))
    (5 (wasm-encode-present-section 5 (wasm-module-memories module) wasm-encode-memory-types))
    (6 (wasm-encode-present-section 6 (wasm-module-globals module) wasm-encode-globals))
    (7 (wasm-encode-present-section 7 (wasm-module-exports module) wasm-encode-exports))
    (8 (wasm-encode-present-section 8 (wasm-module-start module) wasm-encode-u32))
    (9 (wasm-encode-present-section 9 (wasm-module-elements module) wasm-encode-elements))
    (12 (wasm-encode-present-section 12 (wasm-module-data-count module) wasm-encode-u32))
    (10 (wasm-encode-present-section 10 (wasm-module-functions module) wasm-encode-codes))
    (11 (wasm-encode-present-section 11 (wasm-module-data module) wasm-encode-data-segments))
    (otherwise (mv :invalid nil))))

; This writes the chosen sections in order onto the supplied header.
(defun wasm-encode-module-sections (ids module reversed)
  (declare (xargs :measure (acl2-count ids)
                  :hints (("Goal" :in-theory (disable wasm-encode-module-section)))))
  (if (endp ids)
      (mv :ok (revappend reversed nil))
    (wasm-encode-bind section (wasm-encode-module-section (car ids) module)
      (wasm-encode-module-sections (cdr ids) module (revappend section reversed)))))

; This lays out a version 1 module with its standard sections in order.
(defun wasm-write-module (module)
  (if (and (eq (car module) :module) (true-listp module) (equal (len module) 13))
      (wasm-encode-module-sections '(1 2 3 4 5 6 7 8 9 12 10 11 0) module
                                   '(0 0 0 1 109 115 97 0))
    (mv :invalid nil)))

; This encodes a normalized abstract module. Success certifies that
; the binary decoder reads back exactly the supplied syntax.
(defun wasm-encode-module (module)
  (wasm-encode-bind bytes (wasm-write-module module)
    (mv-let (status decoded) (wasm-decode-module bytes)
      (if (and (eq status :ok) (equal decoded module))
          (mv :ok bytes)
        (mv :invalid nil)))))

; Decoding a successful encoding recovers all the original abstract syntax.
(defthm wasm-decode-encoded-module
  (implies (eq (mv-nth 0 (wasm-encode-module module)) :ok)
           (let ((decoded (wasm-decode-module (mv-nth 1 (wasm-encode-module module)))))
             (and (eq (mv-nth 0 decoded) :ok)
                  (equal (mv-nth 1 decoded) module))))
  :hints (("Goal" :in-theory (disable wasm-decode-module wasm-write-module)))
  :rule-classes nil)

(local (include-book "arithmetic-5/top" :dir :system))

; The binary place produced by a left shift is a power of two.
(local
 (defthmd wasm-encoder-one-shift-is-power
   (implies (natp width)
            (equal (ash 1 width) (expt 2 width)))
   :hints (("Goal" :in-theory (enable ash)))))

; Seven places multiply the width bound by 128.
(local
 (defthm wasm-encoder-seven-bit-factor
   (implies (and (integerp width) (<= 7 width))
            (equal (* 128 (expt 2 (- width 7))) (expt 2 width)))
   :hints (("Goal"
            :use ((:instance acl2::|arith (expt x (+ m n)) non-zero x|
                             (acl2::x 2) (acl2::m 7) (acl2::n (- width 7))))
            :in-theory (disable expt)))
   :rule-classes nil))

; An arithmetic right shift obtains the next signed digit quotient.
(local
 (defthmd wasm-encoder-ash-right-seven
   (implies (integerp value)
            (equal (ash value -7) (floor value 128)))
   :hints (("Goal" :in-theory (enable ash)))))

; A quotient of a value between two multiples is in the reduced interval.
(local
 (defthm wasm-encoder-floor-in-range
   (implies (and (integerp lower) (integerp upper) (integerp value)
                 (<= (* 128 lower) value) (< value (* 128 upper)))
            (and (<= lower (floor value 128)) (< (floor value 128) upper)))
   :hints (("Goal" :nonlinearp t))
   :rule-classes nil))

; Removing one digit keeps the quotient in its remaining integer width.
(local
 (defthm wasm-encoding-integer-p-after-seven-bits
   (implies (and (wasm-encoding-integer-p value width signedp) (< 7 width))
            (wasm-encoding-integer-p (ash value -7) (- width 7) signedp))
   :hints (("Goal"
            :use ((:instance wasm-encoder-seven-bit-factor)
                  (:instance wasm-encoder-seven-bit-factor (width (1- width)))
                  (:instance wasm-encoder-floor-in-range
                             (lower 0) (upper (expt 2 (- width 7))))
                  (:instance wasm-encoder-floor-in-range
                             (lower (- (expt 2 (- width 8)))) (upper (expt 2 (- width 8)))))
            :in-theory (e/d (wasm-encoder-one-shift-is-power wasm-encoder-ash-right-seven)
                             (ash expt))))))

; An integer whose width leaves at most seven bits fits one digit.
(local
 (defthm wasm-encoding-small-width-terminal
   (implies (and (wasm-encoding-integer-p value width signedp) (<= width 7))
            (if signedp (and (<= -64 value) (< value 64))
              (and (<= 0 value) (< value 128))))
   :hints (("Goal" :cases ((equal width 1) (equal width 2) (equal width 3)
                            (equal width 4) (equal width 5) (equal width 6)
                            (equal width 7))))
   :rule-classes nil))

; A signed terminal digit is represented by its unsigned low seven bits.
(local
 (defthm wasm-terminal-low-seven-bits
   (implies (and (integerp value) (<= -64 value) (< value 128))
            (equal (bits-u 7 value)
                   (if (< value 0) (+ value 128) value)))
   :hints (("Goal" :in-theory (enable bits-u-is-mod)))))

; The final digit supplies the value without consuming the suffix.
(local
 (defthm wasm-read-leb-of-terminal-writer-digit
   (implies (and (wasm-encoding-integer-p value width signedp)
                 (if signedp (and (<= -64 value) (< value 64))
                   (and (<= 0 value) (< value 128))))
            (equal (wasm-read-leb (cons (bits-u 7 value) tail) width signedp)
                   (mv :ok value tail)))
   :hints (("Goal" :in-theory (disable bits-u ash)))))

; A low digit and its shifted quotient reconstruct the integer.
(local
 (defthm wasm-unsigned-leb-join
   (implies (integerp value)
            (equal (+ (bits-u 7 value) (ash (ash value -7) 7))
                   value))
   :hints (("Goal" :in-theory (e/d (bits-u) (ash acl2::ash-to-floor))))
   :rule-classes nil))

; A representable integer has a positive width and an integral value.
(local
 (defthm wasm-encoding-integer-has-positive-width
   (implies (wasm-encoding-integer-p value width signedp)
            (and (posp width) (integerp value)))
   :rule-classes :forward-chaining))

; The bounded writer is a left inverse of reading at the same width and
; signedness. An arbitrary suffix is left untouched.
(defthm wasm-read-leb-of-bounded-writer
  (implies (wasm-encoding-integer-p value width signedp)
           (equal (wasm-read-leb (append (wasm-write-leb value width signedp) tail) width signedp)
                  (mv :ok value tail)))
  :hints (("Goal" :induct (wasm-write-leb value width signedp)
           :in-theory (disable ash acl2::ash-to-floor bits-u wasm-encoding-integer-p
                               wasm-terminal-low-seven-bits))
          ("Subgoal *1/3"
           :use ((:instance wasm-unsigned-leb-join)))
          ("Subgoal *1/2"
           :use ((:instance wasm-encoding-small-width-terminal)
                 (:instance wasm-read-leb-of-terminal-writer-digit))
           :in-theory (disable ash acl2::ash-to-floor bits-u wasm-encoding-integer-p
                               wasm-read-leb-of-terminal-writer-digit))
          ("Subgoal *1/1"
           :use ((:instance wasm-encoding-small-width-terminal)))))

; Reading the encoded index yields its original value and the suffix.
(defthm wasm-read-u32-of-encoding
  (implies (wasm-encoding-integer-p value 32 nil)
           (equal (wasm-read-u32 (append (mv-nth 1 (wasm-encode-u32 value)) tail))
                  (mv :ok value tail)))
  :hints (("Goal" :in-theory (disable wasm-write-leb wasm-read-leb
                                      wasm-encoding-integer-p))))

; Taking the length of a proper prefix recovers it from a concatenation.
(local
 (defthm wasm-encoder-prefix-take
   (implies (true-listp prefix)
            (equal (take (len prefix) (append prefix tail)) prefix))
   :hints (("Goal" :induct (append prefix tail)))))

; Skipping the length of a prefix leaves the original suffix.
(local
 (defthm wasm-encoder-prefix-nthcdr
   (equal (nthcdr (len prefix) (append prefix tail)) tail)
   :hints (("Goal" :induct (append prefix tail)))))

; Grouping successive fragments does not change their concatenation.
(local
 (defthm wasm-encoder-append-association
   (equal (append (append prefix middle) tail)
          (append prefix (append middle tail)))
   :hints (("Goal" :induct (append prefix middle)))))

; The lengths of consecutive fragments add.
(local
 (defthm wasm-encoder-length-of-appended-pieces
   (equal (len (append prefix tail)) (+ (len prefix) (len tail)))
   :hints (("Goal" :induct (append prefix tail)))))

; A sized encoding gives the exact payload and leaves the following bytes.
(defthm wasm-read-octet-vector-of-sized-encoding
  (implies (and (true-listp payload) (wasm-encoding-integer-p (len payload) 32 nil))
           (equal (wasm-read-octet-vector
                   (append (mv-nth 1 (wasm-encode-sized payload)) tail))
                  (mv :ok payload tail)))
  :hints (("Goal"
           :use ((:instance wasm-read-leb-of-bounded-writer
                            (value (len payload)) (width 32) (signedp nil)
                            (tail (append payload tail)))
                 (:instance wasm-split-octets-result
                            (bytes (append payload tail)) (count (len payload))
                            (reversed-prefix nil)))
           :in-theory (disable wasm-write-leb wasm-read-leb wasm-split-octets
                               wasm-encoding-integer-p)))
  :rule-classes nil)

; A valid UTF-8 name is recovered before any subsequent descriptor bytes.
(defthm wasm-read-encoded-name
  (implies (and (wasm-utf8-name-p name) (true-listp name)
                (wasm-encoding-integer-p (len name) 32 nil))
           (equal (wasm-read-name (append (mv-nth 1 (wasm-encode-name name)) tail))
                  (mv :ok name tail)))
  :hints (("Goal"
           :use ((:instance wasm-read-octet-vector-of-sized-encoding (payload name)))
           :in-theory (disable wasm-utf8-name-p wasm-encode-sized
                               wasm-read-octet-vector wasm-encoding-integer-p)))
  :rule-classes nil)

; A framed standard section can be read before an arbitrary section
; suffix, updating the section dictionary at its identifier.
(defthm wasm-read-encoded-standard-section
  (let* ((framed (wasm-encode-section id payload))
         (decoded (wasm-read-section-payload id payload))
         (rank (wasm-section-order id)))
    (implies (and (posp id) (<= id 12) (< order rank) (posp fuel)
                  (true-listp payload) (wasm-encoding-integer-p (len payload) 32 nil)
                  (eq (mv-nth 0 decoded) :ok) (null (mv-nth 2 decoded)))
             (equal (wasm-read-sections (append (mv-nth 1 framed) tail)
                                        order sections customs fuel)
                    (wasm-read-sections tail rank (acons id (mv-nth 1 decoded) sections)
                                        customs (1- fuel)))))
  :hints (("Goal"
           :use ((:instance wasm-read-octet-vector-of-sized-encoding))
           :in-theory (disable wasm-read-section-payload wasm-read-octet-vector
                               wasm-write-leb wasm-encoding-integer-p
                               wasm-assemble-module)))
  :rule-classes nil)

; The empty module encodes as its header alone.
(defthm wasm-encode-module-empty
  (equal (wasm-encode-module (wasm-make-module nil nil nil nil nil nil nil nil nil nil nil nil))
         (mv :ok '(0 97 115 109 1 0 0 0)))
  :rule-classes nil)

; A framed custom section extends the custom section list and leaves
; the standard section order in place.
(defthm wasm-read-encoded-custom-section
  (let* ((framed (wasm-encode-section 0 payload))
         (decoded (wasm-read-section-payload 0 payload)))
    (implies (and (posp fuel) (true-listp payload)
                  (wasm-encoding-integer-p (len payload) 32 nil)
                  (eq (mv-nth 0 decoded) :ok) (null (mv-nth 2 decoded)))
             (equal (wasm-read-sections (append (mv-nth 1 framed) tail)
                                        order sections customs fuel)
                    (wasm-read-sections tail order sections
                                        (cons (mv-nth 1 decoded) customs) (1- fuel)))))
  :hints (("Goal"
           :use ((:instance wasm-read-octet-vector-of-sized-encoding))
           :in-theory (disable wasm-read-section-payload wasm-read-octet-vector
                               wasm-write-leb wasm-encoding-integer-p
                               wasm-assemble-module)))
  :rule-classes nil)

; The validating parser returns the same judgment as the syntax validator
; after a successful encoding, including the original syntax on acceptance.
(defthm wasm-parse-encoded-module
  (let ((status (wasm-validate-module module)))
    (implies (eq (mv-nth 0 (wasm-encode-module module)) :ok)
             (equal (wasm-parse-module (mv-nth 1 (wasm-encode-module module)))
                    (mv status (and (eq status :ok) module)))))
  :hints (("Goal"
           :use ((:instance wasm-decode-encoded-module))
           :in-theory (disable wasm-encode-module wasm-decode-module wasm-validate-module)))
  :rule-classes nil)

; An index within the encoded range is accepted by the index writer.
(local
 (defthm wasm-encoder-u32-status
   (implies (wasm-encoding-integer-p index 32 nil)
            (equal (mv-nth 0 (wasm-encode-u32 index)) :ok))
   :hints (("Goal" :in-theory (disable wasm-encoding-integer-p wasm-write-leb)))))

; After the opcode prefix, the single-index format reads exactly its index.
(defthm wasm-read-one-encoded-index
  (implies (wasm-encoding-integer-p index 32 nil)
           (equal (wasm-read-one-index
                   mnemonic (nthcdr (len prefix)
                                     (append (mv-nth 1 (wasm-encode-one-index prefix index)) tail)))
                  (mv :ok (list mnemonic index) tail)))
  :hints (("Goal" :in-theory (disable wasm-read-u32 wasm-encode-u32 wasm-encoding-integer-p)))
  :rule-classes nil)

; After the opcode prefix, the two-index format preserves immediate order.
(defthm wasm-read-two-encoded-indices
  (implies (and (wasm-encoding-integer-p first 32 nil)
                (wasm-encoding-integer-p second 32 nil))
           (equal (wasm-read-two-indices
                   mnemonic (nthcdr (len prefix)
                                     (append (mv-nth 1 (wasm-encode-two-indices prefix first second)) tail)))
                  (mv :ok (list mnemonic first second) tail)))
  :hints (("Goal" :in-theory (disable wasm-read-u32 wasm-encode-u32 wasm-encoding-integer-p)))
  :rule-classes nil)

; The signed immediate of an integer constant preserves its bit pattern.
(defthm wasm-read-encoded-integer-constant
  (implies (and (or (equal width 32) (equal width 64))
                (wasm-encoding-integer-p bits width nil))
           (equal (wasm-read-integer-constant
                   mnemonic width
                   (append (cdr (mv-nth 1 (wasm-encode-integer-constant opcode width bits))) tail))
                  (mv :ok (list mnemonic bits) tail)))
  :hints (("Goal" :in-theory (disable wasm-read-leb wasm-write-leb)))
  :rule-classes nil)

; With a six-bit alignment field, bit 6 records the presence of an index.
(local
 (defthm wasm-encoded-memory-index-bit
   (implies (and (natp alignment) (< alignment 64))
            (and (equal (ash alignment -6) 0)
                 (equal (ash alignment -7) 0)
                 (equal (ash (+ 64 alignment) -6) 1)
                 (equal (ash (+ 64 alignment) -7) 0)))
   :hints (("Goal" :in-theory (enable acl2::ash-to-floor)))))

; Reading a memory32 immediate consumes the alignment, optional index and
; offset in the encoder's order, restoring the default index when omitted.
(defthm wasm-read-encoded-memory-instruction
  (implies (and (natp alignment) (< alignment 64)
                (wasm-encoding-integer-p offset 32 nil)
                (wasm-encoding-integer-p index 32 nil))
           (equal (wasm-read-memory-instruction
                   mnemonic
                   (append (cdr (mv-nth 1 (wasm-encode-memory-instruction opcode alignment offset index)))
                           tail))
                  (mv :ok (list mnemonic alignment offset index) tail)))
  :hints (("Goal"
           :in-theory (disable wasm-read-u32 wasm-encode-u32 acl2::ash-to-floor)
           :use ((:instance wasm-encoder-u32-status (index alignment))
                 (:instance wasm-encoder-u32-status (index (+ alignment 64)))
                 (:instance wasm-read-u32-of-encoding (value alignment)
                            (tail (append (mv-nth 1 (wasm-encode-u32 offset)) tail)))
                 (:instance wasm-read-u32-of-encoding (value (+ alignment 64))
                            (tail (append (mv-nth 1 (wasm-encode-u32 index))
                                          (append (mv-nth 1 (wasm-encode-u32 offset)) tail)))))))
  :rule-classes nil)

; A nonnegative signed block index begins below 64 or above 127. The
; immediate first bytes for inline result types are all between them.
(local
 (defthm wasm-written-block-index-first-octet
   (implies (and (natp index) (< index #x100000000))
            (let* ((bytes (wasm-write-leb index 33 t))
                   (first (car bytes)))
              (and (consp bytes) (natp first) (or (< first 64) (<= 128 first)))))
   :hints (("Goal" :in-theory (disable bits-u wasm-write-leb)
            :expand ((wasm-write-leb index 33 t))
            :use ((:instance bits-u-when-unsigned-byte-p (n 7) (x index)))))
   :rule-classes nil))

; A nonempty prefix supplies the first octet independently of the suffix.
(local
 (defthm wasm-encoder-appended-first-octet
   (implies (consp prefix)
            (equal (car (append prefix tail)) (car prefix)))))

; Inline block types and signed 33-bit indices round-trip before any body.
(defthm wasm-read-encoded-block-type
  (implies (or (member-eq type '(:empty :i32 :i64))
               (and (natp type) (< type #x100000000)))
           (equal (wasm-read-block-type (append (mv-nth 1 (wasm-encode-block-type type)) tail))
                  (mv :ok type tail)))
  :hints (("Goal" :in-theory (disable wasm-encoding-integer-p wasm-write-leb wasm-read-leb)
           :use ((:instance wasm-written-block-index-first-octet (index type))
                 (:instance wasm-read-leb-of-bounded-writer (value type) (width 33) (signedp t))))
          ("Goal'" :in-theory (enable wasm-encoding-integer-p)))
  :rule-classes nil)

; Each opcode in the integer registry decodes to the mnemonic it encodes.
(defthm wasm-read-encoded-integer-opcode
  (let ((opcode (wasm-encode-numeric-opcode mnemonic *wasm-integer-opcode-groups*)))
    (implies opcode
             (equal (wasm-read-unstructured-instruction opcode tail elementp)
                    (mv :ok (list mnemonic) tail))))
  :rule-classes nil)

; This recognizes proper lists of encodable indices.
(local
 (defun wasm-encoder-indices-p (items)
   (if (consp items)
       (and (wasm-encoding-integer-p (car items) 32 nil)
            (wasm-encoder-indices-p (cdr items)))
     (null items))))

; This concatenates the index items before adding the vector's count.
(local
 (defun wasm-encoded-index-payload (items)
   (if (endp items)
       nil
     (mv-let (status octets) (wasm-encode-u32 (car items))
       (declare (ignore status))
       (append octets (wasm-encoded-index-payload (cdr items)))))))

; The unframed writer produces a proper list of octets.
(local
 (defthm wasm-encoder-leb-true-list
   (true-listp (wasm-write-leb value width signedp))))

; Appending a reversed list preserves the reverse operation's suffix.
(local
 (defthm wasm-encoder-reverse-prefix
   (equal (append (revappend reversed nil) tail) (revappend reversed tail))))

; Reversing the accumulated pieces restores their original order.
(local
 (defthm wasm-encoder-reverse-accumulated-piece
   (equal (revappend (revappend piece reversed) tail)
          (revappend reversed (append piece tail)))
   :hints (("Goal" :induct (revappend piece reversed)
            :in-theory (disable acl2::revappend-removal)))))

; A successful index-vector writer emits the count followed by the
; accumulated bytes and the encodings of the remaining indices.
(local
 (defthm wasm-written-index-vector-pieces
   (let* ((encoding (wasm-encode-u32-vector-loop items count reversed))
          (total (+ count (len items))))
     (implies (and (natp count) (eq (mv-nth 0 encoding) :ok))
              (and (wasm-encoding-integer-p total 32 nil)
                   (wasm-encoder-indices-p items)
                   (equal (mv-nth 1 encoding)
                          (append (mv-nth 1 (wasm-encode-u32 total))
                                  (append (revappend reversed nil)
                                          (wasm-encoded-index-payload items)))))))
   :hints (("Goal" :induct (wasm-encode-u32-vector-loop items count reversed)
            :in-theory (disable wasm-write-leb wasm-encoding-integer-p
                                acl2::revappend-removal)))))

; This advances the list of pending indices and the reader accumulator.
(local
 (defun wasm-encoder-vector-reader-induction (items reversed)
   (if (endp items)
       reversed
     (wasm-encoder-vector-reader-induction (cdr items) (cons (car items) reversed)))))

; A reader given exactly the item count consumes their encodings only.
(local
 (defthm wasm-read-index-payload
   (implies (wasm-encoder-indices-p items)
            (equal (wasm-read-u32-vector-loop (append (wasm-encoded-index-payload items) tail)
                                             (len items) reversed)
                   (mv :ok (revappend reversed items) tail)))
   :hints (("Goal" :induct (wasm-encoder-vector-reader-induction items reversed)
            :in-theory (disable wasm-read-u32 wasm-encode-u32 wasm-encoding-integer-p
                                acl2::revappend-removal)))))

; Reading a successful index vector encoding preserves all indices and
; leaves the byte stream positioned after the vector.
(defthm wasm-read-encoded-index-vector
  (let ((encoding (wasm-encode-u32-vector items)))
    (implies (eq (mv-nth 0 encoding) :ok)
             (equal (wasm-read-u32-vector (append (mv-nth 1 encoding) tail))
                    (mv :ok items tail))))
  :hints (("Goal" :use ((:instance wasm-written-index-vector-pieces (count 0) (reversed nil)))
           :in-theory (disable wasm-read-u32 wasm-encode-u32 wasm-read-u32-vector-loop
                               wasm-encode-u32-vector-loop wasm-encoding-integer-p)))
  :rule-classes nil)

; Reading a successful branch table immediate restores the explicit
; labels in order and the separate default label.
(defthm wasm-read-encoded-branch-table
  (let ((encoding (wasm-encode-branch-table labels default)))
    (implies (eq (mv-nth 0 encoding) :ok)
             (equal (wasm-read-branch-table (append (cdr (mv-nth 1 encoding)) tail))
                    (mv :ok (list :br_table labels default) tail))))
  :hints (("Goal"
           :use ((:instance wasm-read-encoded-index-vector
                            (items labels)
                            (tail (append (mv-nth 1 (wasm-encode-u32 default)) tail)))
                 (:instance wasm-read-u32-of-encoding (value default)))
           :in-theory (disable wasm-encode-u32-vector wasm-read-u32-vector
                               wasm-read-u32 wasm-write-leb wasm-encoding-integer-p)))
  :rule-classes nil)
