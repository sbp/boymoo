(in-package "BOYMOO-ISA")

(include-book "module-syntax")

; WebAssembly Core Specification 2.0, Binary Format, defines the readers
; below. A reader returns a status, the parsed value, and the remaining
; octets. An unsupported form returns :unsupported. A malformed encoding
; returns :malformed. An ill-typed element initializer returns :invalid.
; Every failure status carries nil in the other two positions.

; This continues a reader on success and propagates its status on failure.
(defmacro wasm-decode-bind (value rest reader body)
  `(mv-let (wasm-decoder-status ,value ,rest)
       ,reader
     (if (eq wasm-decoder-status :ok)
         ,body
       (mv wasm-decoder-status nil nil))))

; This recognizes an octet.
(defun wasm-octet-p (value)
  (and (natp value) (< value 256)))

; This recognizes a proper list of octets.
(defun wasm-octets-p (bytes)
  (if (consp bytes)
      (and (wasm-octet-p (car bytes))
           (wasm-octets-p (cdr bytes)))
    (null bytes)))

; This separates an exact number of octets from the beginning of a list.
(defun wasm-split-octets (bytes count reversed-prefix)
  (declare (xargs :measure (nfix count)))
  (cond
   ((zp count) (mv :ok (revappend reversed-prefix nil) bytes))
   ((consp bytes)
    (wasm-split-octets (cdr bytes) (1- count)
                       (cons (car bytes) reversed-prefix)))
   (t (mv :malformed nil nil))))

; This reads one unsigned octet at the start of the input.
(defun wasm-read-octet (bytes)
  (if (and (consp bytes) (wasm-octet-p (car bytes)))
      (mv :ok (car bytes) (cdr bytes))
    (mv :malformed nil nil)))

; This reads a bounded integer in little-endian base 128 as specified in
; Binary Format, Values, Integers. The final digit must fit the remaining
; width including its sign extension in the signed form.
(defun wasm-read-leb (bytes width signedp)
  (declare (xargs :measure (nfix width)))
  (if (or (zp width) (not (consp bytes)) (not (wasm-octet-p (car bytes))))
      (mv :malformed nil nil)
    (let ((octet (car bytes))
          (rest (cdr bytes)))
      (cond
       ((<= 128 octet)
        (if (<= width 7)
            (mv :malformed nil nil)
          (wasm-decode-bind high tail (wasm-read-leb rest (- width 7) signedp)
            (mv :ok (+ (- octet 128) (ash high 7)) tail))))
       (signedp
        (let ((digit (if (< octet 64) octet (- octet 128)))
              (half (ash 1 (1- width))))
          (if (and (<= (- half) digit) (< digit half))
              (mv :ok digit rest)
            (mv :malformed nil nil))))
       ((< octet (ash 1 width)) (mv :ok octet rest))
       (t (mv :malformed nil nil))))))

; This reads an unsigned 32-bit integer.
(defun wasm-read-u32 (bytes)
  (wasm-read-leb bytes 32 nil))

; This reads a vector of octets, prefixed by its size.
(defun wasm-read-octet-vector (bytes)
  (wasm-decode-bind count rest (wasm-read-u32 bytes)
    (wasm-split-octets rest count nil)))

; This checks a UTF-8 continuation octet against the lead octet's range.
(defun wasm-utf8-continuation-p (octet minimum maximum)
  (and (natp octet)
       (<= minimum octet)
       (<= octet maximum)))

; This checks UTF-8 as required by Binary Format, Values, Names. The end
; ranges exclude overlong encodings, surrogate codes and codes above U+10FFFF.
(defun wasm-utf8-name-p (bytes)
  (if (consp bytes)
      (let ((lead (car bytes)))
        (cond
         ((not (wasm-octet-p lead)) nil)
         ((< lead #x80) (wasm-utf8-name-p (cdr bytes)))
         ((and (<= #xc2 lead) (<= lead #xdf))
          (and (wasm-utf8-continuation-p (cadr bytes) #x80 #xbf)
               (wasm-utf8-name-p (cddr bytes))))
         ((and (<= #xe0 lead) (<= lead #xef))
          (and (wasm-utf8-continuation-p (cadr bytes)
                                          (if (= lead #xe0) #xa0 #x80)
                                          (if (= lead #xed) #x9f #xbf))
               (wasm-utf8-continuation-p (caddr bytes) #x80 #xbf)
               (wasm-utf8-name-p (cdddr bytes))))
         ((and (<= #xf0 lead) (<= lead #xf4))
          (and (wasm-utf8-continuation-p (cadr bytes)
                                          (if (= lead #xf0) #x90 #x80)
                                          (if (= lead #xf4) #x8f #xbf))
               (wasm-utf8-continuation-p (caddr bytes) #x80 #xbf)
               (wasm-utf8-continuation-p (cadddr bytes) #x80 #xbf)
               (wasm-utf8-name-p (cddddr bytes))))))
    (null bytes)))

; This reads a name, preserving the validated UTF-8 octets as its spelling.
(defun wasm-read-name (bytes)
  (wasm-decode-bind value rest (wasm-read-octet-vector bytes)
    (if (wasm-utf8-name-p value)
        (mv :ok value rest)
      (mv :malformed nil nil))))

; This defines a vector reader and its loop. The encoded count gives the
; number of calls to the item reader, and a failing item stops the loop.
(defmacro wasm-define-vector-reader (reader loop-reader item-reader)
  `(progn
     (defun ,loop-reader (bytes count reversed-items)
       (declare (xargs :measure (nfix count)
                       :hints (("Goal" :in-theory (disable ,item-reader)))))
       (if (zp count)
           (mv :ok (revappend reversed-items nil) bytes)
         (wasm-decode-bind item rest (,item-reader bytes)
           (,loop-reader rest (1- count) (cons item reversed-items)))))
     (defun ,reader (bytes)
       (wasm-decode-bind count rest (wasm-read-u32 bytes)
         (,loop-reader rest count nil)))))

; This reads a vector of unsigned 32-bit indices.
(wasm-define-vector-reader wasm-read-u32-vector wasm-read-u32-vector-loop
                           wasm-read-u32)

; This reads an integer value type, as in Binary Format, Types, Value Types.
(defun wasm-read-valtype (bytes)
  (wasm-decode-bind octet rest (wasm-read-octet bytes)
    (case octet
      (#x7f (mv :ok :i32 rest))
      (#x7e (mv :ok :i64 rest))
      ((#x7d #x7c #x7b #x70 #x6f) (mv :unsupported nil nil))
      (otherwise (mv :malformed nil nil)))))

; This reads the sequence of parameters or results in a function type.
(wasm-define-vector-reader wasm-read-valtype-vector wasm-read-valtype-vector-loop
                           wasm-read-valtype)

; This reads the empty block type, an inline result type, or a type index
; encoded as a nonnegative signed 33-bit integer.
(defun wasm-read-block-type (bytes)
  (case (car bytes)
    (#x40 (mv :ok :empty (cdr bytes)))
    ((#x7f #x7e #x7d #x7c #x7b #x70 #x6f) (wasm-read-valtype bytes))
    (otherwise
     (wasm-decode-bind index rest (wasm-read-leb bytes 33 t)
       (if (natp index)
           (mv :ok index rest)
         (mv :malformed nil nil))))))

; This reads a function type as in Binary Format, Types, Function Types.
(defun wasm-read-function-type (bytes)
  (wasm-decode-bind tag rest (wasm-read-octet bytes)
    (case tag
      (#x60
       (wasm-decode-bind parameters after-parameters (wasm-read-valtype-vector rest)
         (wasm-decode-bind results tail (wasm-read-valtype-vector after-parameters)
           (mv :ok (list parameters results) tail))))
      ((#x4e #x4f #x50 #x5e #x5f) (mv :unsupported nil nil))
      (otherwise (mv :malformed nil nil)))))

; This reads the function type section's vector.
(wasm-define-vector-reader wasm-read-function-types wasm-read-function-types-loop
                           wasm-read-function-type)

; This reads 32-bit limits as in Binary Format, Types, Limits. Memory
; declaration flags for shared memory and memory64 are outside the model.
(defun wasm-read-limits (bytes memoryp)
  (wasm-decode-bind flags rest (wasm-read-octet bytes)
    (case flags
      (0 (wasm-decode-bind minimum tail (wasm-read-u32 rest)
           (mv :ok (list minimum nil) tail)))
      (1 (wasm-decode-bind minimum after-minimum (wasm-read-u32 rest)
           (wasm-decode-bind maximum tail (wasm-read-u32 after-minimum)
             (mv :ok (list minimum maximum) tail))))
      ((2 3 4 5 6 7) (if memoryp
                          (mv :unsupported nil nil)
                        (mv :malformed nil nil)))
      (otherwise (mv :malformed nil nil)))))

; This reads a function reference type for a table or element segment.
(defun wasm-read-funcref (bytes)
  (wasm-decode-bind octet rest (wasm-read-octet bytes)
    (case octet
      (#x70 (mv :ok :funcref rest))
      ((#x6f #x63 #x64) (mv :unsupported nil nil))
      (otherwise (mv :malformed nil nil)))))

; This reads a table type as in Binary Format, Types, Table Types.
(defun wasm-read-table-type (bytes)
  (wasm-decode-bind type rest (wasm-read-funcref bytes)
    (wasm-decode-bind limits tail (wasm-read-limits rest nil)
      (mv :ok (cons type limits) tail))))

; This reads the table section's vector.
(wasm-define-vector-reader wasm-read-table-types wasm-read-table-types-loop
                           wasm-read-table-type)

; This reads a memory type as in Binary Format, Types, Memory Types.
(defun wasm-read-memory-type (bytes)
  (wasm-read-limits bytes t))

; This reads the memory section's vector.
(wasm-define-vector-reader wasm-read-memory-types wasm-read-memory-types-loop
                           wasm-read-memory-type)

; This reads a global's value type and mutability as in Binary Format,
; Types, Global Types.
(defun wasm-read-global-type (bytes)
  (wasm-decode-bind type rest (wasm-read-valtype bytes)
    (wasm-decode-bind mutability tail (wasm-read-octet rest)
      (case mutability
        (0 (mv :ok (list type nil) tail))
        (1 (mv :ok (list type t) tail))
        (otherwise (mv :malformed nil nil))))))

; These groups give the first opcode, operand types and result types in
; signature order, and consecutive mnemonics of the integer operations with no
; immediate. See Binary Format, Instructions, Numeric Instructions, and
; Validation, Instructions, Numeric Instructions.
(defconst *wasm-integer-opcode-groups*
  '((#x45 (:i32) (:i32) (:i32.eqz))
    (#x46 (:i32 :i32) (:i32)
     (:i32.eq :i32.ne :i32.lt_s :i32.lt_u :i32.gt_s :i32.gt_u
      :i32.le_s :i32.le_u :i32.ge_s :i32.ge_u))
    (#x50 (:i64) (:i32) (:i64.eqz))
    (#x51 (:i64 :i64) (:i32)
     (:i64.eq :i64.ne :i64.lt_s :i64.lt_u :i64.gt_s :i64.gt_u
      :i64.le_s :i64.le_u :i64.ge_s :i64.ge_u))
    (#x67 (:i32) (:i32) (:i32.clz :i32.ctz :i32.popcnt))
    (#x6a (:i32 :i32) (:i32)
     (:i32.add :i32.sub :i32.mul :i32.div_s :i32.div_u :i32.rem_s :i32.rem_u
      :i32.and :i32.or :i32.xor :i32.shl :i32.shr_s :i32.shr_u :i32.rotl :i32.rotr))
    (#x79 (:i64) (:i64) (:i64.clz :i64.ctz :i64.popcnt))
    (#x7c (:i64 :i64) (:i64)
     (:i64.add :i64.sub :i64.mul :i64.div_s :i64.div_u :i64.rem_s :i64.rem_u
      :i64.and :i64.or :i64.xor :i64.shl :i64.shr_s :i64.shr_u :i64.rotl :i64.rotr))
    (#xa7 (:i64) (:i32) (:i32.wrap_i64))
    (#xac (:i32) (:i64) (:i64.extend_i32_s :i64.extend_i32_u))
    (#xc0 (:i32) (:i32) (:i32.extend8_s :i32.extend16_s))
    (#xc2 (:i64) (:i64) (:i64.extend8_s :i64.extend16_s :i64.extend32_s))))

; This finds an immediate-free integer mnemonic by its opcode.
(defun wasm-find-integer-opcode (opcode groups)
  (if (endp groups)
      nil
    (let* ((group (car groups))
           (index (- opcode (car group)))
           (mnemonics (cadddr group)))
      (cond
       ((< index 0) nil)
       ((< index (length mnemonics)) (nth index mnemonics))
       (t (wasm-find-integer-opcode opcode (cdr groups)))))))

; This finds the function type of an immediate-free integer mnemonic.
(defun wasm-find-integer-signature (mnemonic groups)
  (if (endp groups)
      nil
    (let ((group (car groups)))
      (if (member-eq mnemonic (cadddr group))
          (list (cadr group) (caddr group))
        (wasm-find-integer-signature mnemonic (cdr groups))))))

; Each row gives an integer memory opcode, its mnemonic, the type loaded or
; stored, the greatest allowed alignment exponent, and the access direction.
; See Binary Format, Instructions, Memory Instructions, and Validation,
; Instructions, Memory Instructions.
(defconst *wasm-memory-opcodes*
  '((#x28 :i32.load     :i32 2 :load)
    (#x29 :i64.load     :i64 3 :load)
    (#x2c :i32.load8_s  :i32 0 :load)
    (#x2d :i32.load8_u  :i32 0 :load)
    (#x2e :i32.load16_s :i32 1 :load)
    (#x2f :i32.load16_u :i32 1 :load)
    (#x30 :i64.load8_s  :i64 0 :load)
    (#x31 :i64.load8_u  :i64 0 :load)
    (#x32 :i64.load16_s :i64 1 :load)
    (#x33 :i64.load16_u :i64 1 :load)
    (#x34 :i64.load32_s :i64 2 :load)
    (#x35 :i64.load32_u :i64 2 :load)
    (#x36 :i32.store    :i32 2 :store)
    (#x37 :i64.store    :i64 3 :store)
    (#x3a :i32.store8   :i32 0 :store)
    (#x3b :i32.store16  :i32 1 :store)
    (#x3c :i64.store8   :i64 0 :store)
    (#x3d :i64.store16  :i64 1 :store)
    (#x3e :i64.store32  :i64 2 :store)))

; This finds the row for an integer memory mnemonic.
(defun wasm-find-memory-mnemonic (mnemonic rows)
  (if (endp rows)
      nil
    (if (eq mnemonic (cadar rows))
        (car rows)
      (wasm-find-memory-mnemonic mnemonic (cdr rows)))))

; This reads a single index after an instruction opcode.
(defun wasm-read-one-index (mnemonic bytes)
  (wasm-decode-bind index rest (wasm-read-u32 bytes)
    (mv :ok (list mnemonic index) rest)))

; This reads two indices after an instruction opcode.
(defun wasm-read-two-indices (mnemonic bytes)
  (wasm-decode-bind first after-first (wasm-read-u32 bytes)
    (wasm-decode-bind second rest (wasm-read-u32 after-first)
      (mv :ok (list mnemonic first second) rest))))

; This reads the target label indices of a branch table, with its default
; label stored separately.
(defun wasm-read-branch-table (bytes)
  (wasm-decode-bind labels after-labels (wasm-read-u32-vector bytes)
    (wasm-decode-bind default rest (wasm-read-u32 after-labels)
      (mv :ok (list :br_table labels default) rest))))

; This reads the signed encoding of an integer constant and converts it
; to the unsigned bit pattern of that width.
(defun wasm-read-integer-constant (mnemonic width bytes)
  (wasm-decode-bind value rest (wasm-read-leb bytes width t)
    (mv :ok (list mnemonic (if (< value 0) (+ value (ash 1 width)) value))
        rest)))

; This reads a memory32 offset, retaining the alignment and memory index.
(defun wasm-read-memory-offset (mnemonic alignment index bytes)
  (wasm-decode-bind offset rest (wasm-read-u32 bytes)
    (mv :ok (list mnemonic alignment offset index) rest)))

; This reads a load or store immediate. The Multiple Memories proposal
; reserves bit 6 of the alignment field to indicate an explicit memory index.
(defun wasm-read-memory-instruction (mnemonic bytes)
  (wasm-decode-bind flags rest (wasm-read-u32 bytes)
    (if (= (ash flags -6) (ash (ash flags -7) 1))
        (wasm-read-memory-offset mnemonic flags 0 rest)
      (wasm-decode-bind index after-index (wasm-read-u32 rest)
        (wasm-read-memory-offset mnemonic (- flags 64) index after-index)))))

; This reads opcode extensions beginning with FC. Bulk memory instructions
; keep the memory indices in the order specified by Multiple Memories.
(defun wasm-read-misc-instruction (bytes)
  (wasm-decode-bind opcode rest (wasm-read-u32 bytes)
    (case opcode
      (8 (wasm-read-two-indices :memory.init rest))
      (9 (wasm-read-one-index :data.drop rest))
      (10 (wasm-read-two-indices :memory.copy rest))
      (11 (wasm-read-one-index :memory.fill rest))
      ((0 1 2 3 4 5 6 7 12 13 14 15 16 17 18)
       (mv :unsupported nil nil))
      (otherwise (mv :malformed nil nil)))))

; This reads an unstructured instruction. Function reference constructors
; are allowed here only for element initializer expressions.
(defun wasm-read-unstructured-instruction (opcode bytes elementp)
  (case opcode
    (#x00 (mv :ok '(:unreachable) bytes))
    (#x01 (mv :ok '(:nop) bytes))
    (#x0c (wasm-read-one-index :br bytes))
    (#x0d (wasm-read-one-index :br_if bytes))
    (#x0e (wasm-read-branch-table bytes))
    (#x0f (mv :ok '(:return) bytes))
    (#x10 (wasm-read-one-index :call bytes))
    (#x11 (wasm-read-two-indices :call_indirect bytes))
    (#x1a (mv :ok '(:drop) bytes))
    (#x1b (mv :ok '(:select) bytes))
    (#x1c (wasm-decode-bind types rest (wasm-read-valtype-vector bytes)
             (mv :ok (list :select_t types) rest)))
    (#x20 (wasm-read-one-index :local.get bytes))
    (#x21 (wasm-read-one-index :local.set bytes))
    (#x22 (wasm-read-one-index :local.tee bytes))
    (#x23 (wasm-read-one-index :global.get bytes))
    (#x24 (wasm-read-one-index :global.set bytes))
    (#x3f (wasm-read-one-index :memory.size bytes))
    (#x40 (wasm-read-one-index :memory.grow bytes))
    (#x41 (wasm-read-integer-constant :i32.const 32 bytes))
    (#x42 (wasm-read-integer-constant :i64.const 64 bytes))
    (#xd0 (if elementp
              (wasm-decode-bind type rest (wasm-read-funcref bytes)
                (mv :ok (list :ref.null type) rest))
            (mv :unsupported nil nil)))
    (#xd2 (if elementp
              (wasm-read-one-index :ref.func bytes)
            (mv :unsupported nil nil)))
    (#xfc (wasm-read-misc-instruction bytes))
    ((#x06 #x07 #x08 #x09 #x0a #x12 #x13 #x14 #x15 #x18 #x19 #x1f
      #x25 #x26 #x2a #x2b #x38 #x39 #x43 #x44 #xd1 #xd3 #xd4 #xd5 #xd6
      #xfb #xfd #xfe)
     (mv :unsupported nil nil))
    (otherwise
     (let ((memory-op (assoc-equal opcode *wasm-memory-opcodes*))
           (numeric-op (wasm-find-integer-opcode opcode *wasm-integer-opcode-groups*)))
       (cond
        (memory-op (wasm-read-memory-instruction (cadr memory-op) bytes))
        (numeric-op (mv :ok (list numeric-op) bytes))
        ((or (and (<= #x5b opcode) (<= opcode #x66))
             (and (<= #x8b opcode) (<= opcode #xa6))
             (and (<= #xa8 opcode) (<= opcode #xab))
             (and (<= #xae opcode) (<= opcode #xbf)))
         (mv :unsupported nil nil))
        (t (mv :malformed nil nil)))))))

; This gives the mnemonic of a structured instruction from its opening byte.
(defun wasm-structured-mnemonic (opcode)
  (case opcode
    (#x02 :block)
    (#x03 :loop)
    (otherwise :if)))

; This closes an open structured instruction around its completed body.
; The frame holds the mnemonic, block type, and outer reversed instructions.
; An else frame also holds the completed then branch.
(defun wasm-close-instruction (frame body)
  (case (car frame)
    (:if (list :if (cadr frame) body nil))
    (:else (list :if (cadr frame) (cadddr frame) body))
    (otherwise (list (car frame) (cadr frame) body))))

; This reads an expression as in Binary Format, Instructions, Expressions.
; An explicit frame stack keeps nested control structures in the same loop.
(defun wasm-read-expression-loop (bytes frames reversed-body elementp fuel)
  (declare (xargs :measure (nfix fuel)
                  :hints (("Goal"
                           :in-theory (disable wasm-read-block-type
                                               wasm-read-unstructured-instruction)))))
  (if (or (zp fuel) (endp bytes))
      (mv :malformed nil nil)
    (let* ((opcode (car bytes))
           (rest (cdr bytes))
           (next-fuel (1- fuel))
           (frame (car frames)))
      (case opcode
        (#x0b
         (let ((body (revappend reversed-body nil)))
           (if (endp frames)
               (mv :ok body rest)
             (wasm-read-expression-loop
              rest (cdr frames)
              (cons (wasm-close-instruction frame body) (caddr frame))
              elementp next-fuel))))
        (#x05
         (if (eq (car frame) :if)
             (wasm-read-expression-loop
              rest
              (cons (list :else (cadr frame) (caddr frame)
                          (revappend reversed-body nil))
                    (cdr frames))
              nil elementp next-fuel)
           (mv :malformed nil nil)))
        ((#x02 #x03 #x04)
         (wasm-decode-bind type tail (wasm-read-block-type rest)
           (wasm-read-expression-loop
            tail (cons (list (wasm-structured-mnemonic opcode) type reversed-body)
                       frames)
            nil elementp next-fuel)))
        (otherwise
         (wasm-decode-bind instruction tail
             (wasm-read-unstructured-instruction opcode rest elementp)
           (wasm-read-expression-loop
            tail frames (cons instruction reversed-body) elementp next-fuel)))))))

; Every expression in the binary format lies within a section, whose size
; is an unsigned 32-bit integer. Each iteration consumes at least an opcode.
(defun wasm-read-expression (bytes elementp)
  (wasm-read-expression-loop bytes nil nil elementp #xffffffff))

; This reads the kind common to import and export descriptors.
(defun wasm-read-external-kind (bytes)
  (wasm-decode-bind octet rest (wasm-read-octet bytes)
    (case octet
      (0 (mv :ok :func rest))
      (1 (mv :ok :table rest))
      (2 (mv :ok :memory rest))
      (3 (mv :ok :global rest))
      (4 (mv :unsupported nil nil))
      (otherwise (mv :malformed nil nil)))))

; This reads the payload associated with an import kind.
(defun wasm-read-import-descriptor (kind bytes)
  (case kind
    (:func (wasm-read-u32 bytes))
    (:table (wasm-read-table-type bytes))
    (:memory (wasm-read-memory-type bytes))
    (:global (wasm-read-global-type bytes))
    (otherwise (mv :malformed nil nil))))

; This reads an import as specified in Binary Format, Modules, Import Section.
(defun wasm-read-import (bytes)
  (wasm-decode-bind module-name after-module (wasm-read-name bytes)
    (wasm-decode-bind item-name after-item (wasm-read-name after-module)
      (wasm-decode-bind kind after-kind (wasm-read-external-kind after-item)
        (wasm-decode-bind descriptor rest
            (wasm-read-import-descriptor kind after-kind)
          (mv :ok (list module-name item-name kind descriptor) rest))))))

; This reads the import section's vector.
(wasm-define-vector-reader wasm-read-imports wasm-read-imports-loop
                           wasm-read-import)

; This reads a global definition as in Binary Format, Modules, Global Section.
(defun wasm-read-global (bytes)
  (wasm-decode-bind type rest (wasm-read-global-type bytes)
    (wasm-decode-bind initializer tail (wasm-read-expression rest nil)
      (mv :ok (list (car type) (cadr type) initializer) tail))))

; This reads the global section's vector.
(wasm-define-vector-reader wasm-read-globals wasm-read-globals-loop
                           wasm-read-global)

; This reads an export as specified in Binary Format, Modules, Export Section.
(defun wasm-read-export (bytes)
  (wasm-decode-bind name after-name (wasm-read-name bytes)
    (wasm-decode-bind kind after-kind (wasm-read-external-kind after-name)
      (wasm-decode-bind index rest (wasm-read-u32 after-kind)
        (mv :ok (list name kind index) rest)))))

; This reads the export section's vector.
(wasm-define-vector-reader wasm-read-exports wasm-read-exports-loop
                           wasm-read-export)

; This reads the zero element kind of a function index vector.
(defun wasm-read-element-kind (bytes)
  (wasm-decode-bind tag rest (wasm-read-octet bytes)
    (if (= tag 0)
        (mv :ok :funcref rest)
      (mv :malformed nil nil))))

; This reads a function reference initializer and normalizes it to a function
; index or nil for a null reference. An expression that cannot produce a
; single function reference constant in this syntax is invalid.
(defun wasm-read-element-initializer (bytes)
  (wasm-decode-bind expression rest (wasm-read-expression bytes t)
    (if (and (consp expression) (null (cdr expression)))
        (case (caar expression)
          (:ref.func (mv :ok (cadar expression) rest))
          (:ref.null (mv :ok nil rest))
          (otherwise (mv :invalid nil nil)))
      (mv :invalid nil nil))))

; This reads a vector of function reference initializer expressions.
(wasm-define-vector-reader wasm-read-element-initializers
                           wasm-read-element-initializers-loop
                           wasm-read-element-initializer)

; This reads the initializer vector following an element segment's offset or
; passive mode. The format distinguishes implied and explicit element types.
(defun wasm-read-element-contents (mode bytes)
  (case mode
    (0 (wasm-read-u32-vector bytes))
    ((1 2 3)
     (mv-let (status type rest) (wasm-read-element-kind bytes)
       (declare (ignore type))
       (if (eq status :ok)
           (wasm-read-u32-vector rest)
         (mv status nil nil))))
    (4 (wasm-read-element-initializers bytes))
    (otherwise
     (mv-let (status type rest) (wasm-read-funcref bytes)
       (declare (ignore type))
       (if (eq status :ok)
           (wasm-read-element-initializers rest)
         (mv status nil nil))))))

; This reads an active element segment for the given table.
(defun wasm-read-active-element (mode index bytes)
  (wasm-decode-bind offset after-offset (wasm-read-expression bytes nil)
    (wasm-decode-bind initializers rest
        (wasm-read-element-contents mode after-offset)
      (mv :ok (list :active index offset initializers) rest))))

; This reads an element segment as in Binary Format, Modules, Element Section.
(defun wasm-read-element (bytes)
  (wasm-decode-bind mode rest (wasm-read-u32 bytes)
    (case mode
      ((0 4) (wasm-read-active-element mode 0 rest))
      ((1 5)
       (wasm-decode-bind initializers tail (wasm-read-element-contents mode rest)
         (mv :ok (list :passive initializers) tail)))
      ((2 6)
       (wasm-decode-bind index after-index (wasm-read-u32 rest)
         (wasm-read-active-element mode index after-index)))
      ((3 7)
       (wasm-decode-bind initializers tail (wasm-read-element-contents mode rest)
         (mv :ok (list :declarative initializers) tail)))
      (otherwise (mv :malformed nil nil)))))

; This reads the element section's vector.
(wasm-define-vector-reader wasm-read-elements wasm-read-elements-loop
                           wasm-read-element)

; This reads one group of consecutive locals of the same type.
(defun wasm-read-local-group (bytes)
  (wasm-decode-bind count after-count (wasm-read-u32 bytes)
    (wasm-decode-bind type rest (wasm-read-valtype after-count)
      (mv :ok (list count type) rest))))

; This reads the groups of locals encoded at the start of a function body.
(wasm-define-vector-reader wasm-read-local-groups wasm-read-local-groups-loop
                           wasm-read-local-group)

; This counts the locals in groups without expanding the groups.
(defun wasm-count-local-groups (groups count)
  (if (endp groups)
      count
    (wasm-count-local-groups (cdr groups) (+ (caar groups) count))))

; This reads one sized code body as in Binary Format, Modules, Code Section.
(defun wasm-read-code (bytes)
  (wasm-decode-bind code rest (wasm-read-octet-vector bytes)
    (wasm-decode-bind locals expression-bytes (wasm-read-local-groups code)
      (if (<= #x100000000 (wasm-count-local-groups locals 0))
          (mv :malformed nil nil)
        (wasm-decode-bind expression tail
            (wasm-read-expression expression-bytes nil)
          (if (null tail)
              (mv :ok (list locals expression) rest)
            (mv :malformed nil nil)))))))

; This reads the code section's vector.
(wasm-define-vector-reader wasm-read-codes wasm-read-codes-loop wasm-read-code)

; This reads an active data segment for the given memory.
(defun wasm-read-active-data (memory-index bytes)
  (wasm-decode-bind offset after-offset (wasm-read-expression bytes nil)
    (wasm-decode-bind contents rest (wasm-read-octet-vector after-offset)
      (mv :ok (list :active memory-index offset contents) rest))))

; This reads a data segment as in Binary Format, Modules, Data Section.
(defun wasm-read-data-segment (bytes)
  (wasm-decode-bind mode rest (wasm-read-u32 bytes)
    (case mode
      (0 (wasm-read-active-data 0 rest))
      (1 (wasm-decode-bind contents tail (wasm-read-octet-vector rest)
           (mv :ok (list :passive contents) tail)))
      (2 (wasm-decode-bind index after-index (wasm-read-u32 rest)
           (wasm-read-active-data index after-index)))
      (otherwise (mv :malformed nil nil)))))

; This reads the data section's vector.
(wasm-define-vector-reader wasm-read-data-segments wasm-read-data-segments-loop
                           wasm-read-data-segment)

; This dispatches on the section identifier as in Binary Format, Modules.
(defun wasm-read-section-payload (id bytes)
  (case id
    (0 (wasm-decode-bind name contents (wasm-read-name bytes)
         (mv :ok (list name contents) nil)))
    (1 (wasm-read-function-types bytes))
    (2 (wasm-read-imports bytes))
    (3 (wasm-read-u32-vector bytes))
    (4 (wasm-read-table-types bytes))
    (5 (wasm-read-memory-types bytes))
    (6 (wasm-read-globals bytes))
    (7 (wasm-read-exports bytes))
    (8 (wasm-read-u32 bytes))
    (9 (wasm-read-elements bytes))
    (10 (wasm-read-codes bytes))
    (11 (wasm-read-data-segments bytes))
    (12 (wasm-read-u32 bytes))
    (otherwise (mv :malformed nil nil))))

; This gives a standard section's position in the binary module grammar.
; Custom sections have no position restriction.
(defun wasm-section-order (id)
  (case id
    (12 10)
    (10 11)
    (11 12)
    (otherwise id)))

; This gives a section's payload if the section was present.
(defun wasm-section-payload (id sections)
  (cdr (assoc-equal id sections)))

; This combines the function and code sections in definition order.
(defun wasm-join-functions (types codes reversed-functions)
  (if (endp types)
      (revappend reversed-functions nil)
    (wasm-join-functions
     (cdr types) (cdr codes)
     (cons (cons (car types) (car codes)) reversed-functions))))

; This constructs module syntax and checks the binary cross-section counts.
(defun wasm-assemble-module (sections reversed-customs)
  (let ((functions (wasm-section-payload 3 sections))
        (codes (wasm-section-payload 10 sections))
        (data (wasm-section-payload 11 sections))
        (data-count (wasm-section-payload 12 sections)))
    (if (and (= (length functions) (length codes))
             (or (null data-count) (= data-count (length data))))
        (mv :ok
            (wasm-make-module
             (wasm-section-payload 1 sections)
             (wasm-section-payload 2 sections)
             (wasm-join-functions functions codes nil)
             (wasm-section-payload 4 sections)
             (wasm-section-payload 5 sections)
             (wasm-section-payload 6 sections)
             (wasm-section-payload 7 sections)
             (wasm-section-payload 8 sections)
             (wasm-section-payload 9 sections)
             data data-count (revappend reversed-customs nil)))
      (mv :malformed nil))))

; This reads the sequence of sections in Binary Format, Modules, Modules.
; Each standard section occurs at most once and consumes its entire payload.
(defun wasm-read-sections (bytes order sections reversed-customs fuel)
  (declare (xargs :measure (nfix fuel)
                  :hints (("Goal"
                           :in-theory (disable wasm-read-octet-vector
                                               wasm-read-section-payload)))))
  (if (endp bytes)
      (wasm-assemble-module sections reversed-customs)
    (let* ((id (car bytes))
           (next-order (wasm-section-order id)))
      (cond
       ((zp fuel) (mv :malformed nil))
       ((= id 13) (mv :unsupported nil))
       ((or (< 12 id) (and (not (= id 0)) (<= next-order order)))
        (mv :malformed nil))
       (t
        (mv-let (size-status payload rest)
            (wasm-read-octet-vector (cdr bytes))
          (if (not (eq size-status :ok))
              (mv size-status nil)
            (mv-let (payload-status value tail)
                (wasm-read-section-payload id payload)
              (cond
               ((not (eq payload-status :ok)) (mv payload-status nil))
               ((not (null tail)) (mv :malformed nil))
               ((= id 0)
                (wasm-read-sections rest order sections
                                    (cons value reversed-customs) (1- fuel)))
               (t
                (wasm-read-sections rest next-order (acons id value sections)
                                    reversed-customs (1- fuel))))))))))))

; This decodes a version 1 module from a proper list of octets.
(defun wasm-decode-module (bytes)
  (if (and (wasm-octets-p bytes)
           (equal (take 8 bytes) '(0 97 115 109 1 0 0 0)))
      (let ((sections (nthcdr 8 bytes)))
        (wasm-read-sections sections 0 nil nil (length sections)))
    (mv :malformed nil)))

(local (include-book "arithmetic-5/top" :dir :system))

; A sized read gives the requested prefix and the exact unused suffix.
(defthmd wasm-split-octets-result
  (equal (wasm-split-octets bytes count reversed-prefix)
         (if (<= (nfix count) (len bytes))
             (mv :ok (revappend reversed-prefix (take (nfix count) bytes))
                 (nthcdr (nfix count) bytes))
           (mv :malformed nil nil)))
  :hints (("Goal" :induct (wasm-split-octets bytes count reversed-prefix))))

; A successful integer reader leaves a strictly smaller term.
(defthm wasm-read-leb-remainder-decreases
  (implies (equal (mv-nth 0 (wasm-read-leb bytes width signedp)) :ok)
           (< (acl2-count (mv-nth 2 (wasm-read-leb bytes width signedp)))
              (acl2-count bytes)))
  :hints (("Goal" :induct (wasm-read-leb bytes width signedp)
           :in-theory (disable ash)))
  :rule-classes :linear)

; A successful integer reader consumes at least one octet.
(defthm wasm-read-leb-length-decreases
  (implies (equal (mv-nth 0 (wasm-read-leb bytes width signedp)) :ok)
           (< (len (mv-nth 2 (wasm-read-leb bytes width signedp)))
              (len bytes)))
  :hints (("Goal" :induct (wasm-read-leb bytes width signedp)
           :in-theory (disable ash)))
  :rule-classes :linear)

; Seven bits from each preceding digit fit strictly within the given width.
(defthm wasm-read-leb-digit-count
  (implies (equal (mv-nth 0 (wasm-read-leb bytes width signedp)) :ok)
           (< (* 7 (1- (- (len bytes)
                          (len (mv-nth 2 (wasm-read-leb bytes width signedp))))))
              width))
  :hints (("Goal" :induct (wasm-read-leb bytes width signedp)
           :in-theory (disable ash)))
  :rule-classes nil)

; The read leaves the original suffix at the offset given by its byte count.
(defthm wasm-read-leb-remainder-offset
  (implies (equal (mv-nth 0 (wasm-read-leb bytes width signedp)) :ok)
           (let ((rest (mv-nth 2 (wasm-read-leb bytes width signedp))))
             (equal (nthcdr (- (len bytes) (len rest)) bytes) rest)))
  :hints (("Goal" :induct (wasm-read-leb bytes width signedp)
           :in-theory (disable ash)))
  :rule-classes nil)

; The integer reader gives a malformed result with no value or suffix on failure.
(defthm wasm-read-leb-status-p
  (or (equal (mv-nth 0 (wasm-read-leb bytes width signedp)) :ok)
      (equal (wasm-read-leb bytes width signedp)
             (mv :malformed nil nil)))
  :hints (("Goal" :induct (wasm-read-leb bytes width signedp)
           :in-theory (disable ash)))
  :rule-classes nil)

; A successful read has a positive integer width.
(defthm wasm-read-leb-positive-width
  (implies (equal (mv-nth 0 (wasm-read-leb bytes width signedp)) :ok)
           (posp width))
  :hints (("Goal" :expand ((wasm-read-leb bytes width signedp))))
  :rule-classes :forward-chaining)

; A nonnegative shift of one gives an integer power of two.
(local
 (defthm wasm-leb-power-of-two
   (implies (natp width)
            (equal (ash 1 width) (expt 2 width)))
   :hints (("Goal" :in-theory (enable ash)))))

; Moving a digit left by seven places gives its positional value.
(local
 (defthm wasm-leb-digit-weight
   (equal (ash value 7) (* 128 (ifix value)))
   :hints (("Goal" :in-theory (enable ash)))))

; Seven more bits multiply the size of the range by 128.
(local
 (defthm wasm-leb-width-after-seven
   (implies (and (integerp width) (<= 7 width))
            (equal (* 128 (expt 2 (- width 7))) (expt 2 width)))
   :hints (("Goal"
            :use ((:instance acl2::|arith (expt x (+ m n)) non-zero x|
                             (acl2::x 2) (acl2::m 7) (acl2::n (- width 7))))
            :in-theory (disable expt)))
   :rule-classes nil))

; Adding one digit extends both ends of the corresponding integer interval.
(local
 (defthm wasm-leb-join-bounds
   (implies (and (integerp low) (<= 0 low) (< low 128)
                 (integerp high) (integerp lower) (integerp upper)
                 (<= lower high) (< high upper))
            (and (<= (* 128 lower) (+ low (* 128 high)))
                 (< (+ low (* 128 high)) (* 128 upper))))
   :rule-classes nil))

; A successful unsigned integer read fits in the given width.
(defthmd wasm-read-leb-unsigned-range
  (implies (equal (mv-nth 0 (wasm-read-leb bytes width nil)) :ok)
           (and (natp (mv-nth 1 (wasm-read-leb bytes width nil)))
                (< (mv-nth 1 (wasm-read-leb bytes width nil)) (expt 2 width))))
  :hints (("Goal" :induct (wasm-read-leb bytes width nil)
           :in-theory (disable ash expt)
           :nonlinearp t)
          ("Subgoal *1/3"
           :use ((:instance wasm-leb-width-after-seven)
                 (:instance wasm-leb-join-bounds
                            (low (- (car bytes) 128))
                            (high (mv-nth 1 (wasm-read-leb (cdr bytes) (- width 7) nil)))
                            (lower 0)
                            (upper (expt 2 (- width 7))))))))

; A successful signed integer read fits after accounting for the sign bit.
(defthmd wasm-read-leb-signed-range
  (implies (equal (mv-nth 0 (wasm-read-leb bytes width t)) :ok)
           (and (integerp (mv-nth 1 (wasm-read-leb bytes width t)))
                (<= (- (expt 2 (1- width))) (mv-nth 1 (wasm-read-leb bytes width t)))
                (< (mv-nth 1 (wasm-read-leb bytes width t)) (expt 2 (1- width)))))
  :hints (("Goal" :induct (wasm-read-leb bytes width t)
           :in-theory (disable ash expt)
           :nonlinearp t)
          ("Subgoal *1/3"
           :use ((:instance wasm-leb-width-after-seven (width (1- width)))
                 (:instance wasm-leb-join-bounds
                            (low (- (car bytes) 128))
                            (high (mv-nth 1 (wasm-read-leb (cdr bytes) (- width 7) t)))
                            (lower (- (expt 2 (- width 8))))
                            (upper (expt 2 (- width 8))))))))

; The sign bit accounts for half the full width's range of bit patterns.
(local
 (defthm wasm-constant-half-width
   (implies (posp width)
            (equal (* 2 (expt 2 (1- width))) (expt 2 width)))
   :hints (("Goal"
            :use ((:instance acl2::|arith (expt x (+ m n)) non-zero x|
                             (acl2::x 2) (acl2::m 1) (acl2::n (1- width))))
            :in-theory (disable expt)))
   :rule-classes nil))

; The constant's bit pattern is the decoded integer reduced modulo two to
; the power of its width.
(defthm wasm-read-integer-constant-reduces-signed-value
  (implies (equal (mv-nth 0 (wasm-read-leb bytes width t)) :ok)
           (equal (wasm-read-integer-constant mnemonic width bytes)
                  (mv :ok
                      (list mnemonic
                            (mod (mv-nth 1 (wasm-read-leb bytes width t))
                                 (expt 2 width)))
                      (mv-nth 2 (wasm-read-leb bytes width t)))))
  :hints (("Goal"
           :use ((:instance wasm-read-leb-signed-range)
                 (:instance wasm-constant-half-width))
           :in-theory (e/d (ash) (wasm-read-leb expt))
           :nonlinearp t))
  :rule-classes nil)

; Module assembly supplies the fixed record shape and a consistent data count.
(local
 (defthm wasm-assemble-module-shape
   (implies (equal (mv-nth 0 (wasm-assemble-module sections customs)) :ok)
            (let ((module (mv-nth 1 (wasm-assemble-module sections customs))))
              (and (true-listp module) (equal (len module) 13)
                   (eq (car module) :module)
                   (or (null (wasm-module-data-count module))
                       (equal (wasm-module-data-count module)
                              (length (wasm-module-data module)))))))
   :rule-classes nil))

; Reading sections preserves the invariant established by module assembly.
(local
 (defthm wasm-read-sections-module-shape
   (implies (equal (mv-nth 0
                           (wasm-read-sections bytes order sections customs fuel))
                   :ok)
            (let ((module (mv-nth 1
                                  (wasm-read-sections bytes order sections customs fuel))))
              (and (true-listp module) (equal (len module) 13)
                   (eq (car module) :module)
                   (or (null (wasm-module-data-count module))
                       (equal (wasm-module-data-count module)
                              (length (wasm-module-data module)))))))
   :hints (("Goal" :induct (wasm-read-sections bytes order sections customs fuel)
            :in-theory (disable wasm-read-octet-vector wasm-read-section-payload
                                wasm-assemble-module))
           ("Subgoal *1/1" :use ((:instance wasm-assemble-module-shape))))
   :rule-classes nil))

; A successful module decode gives the module shape and a consistent data count.
(defthm wasm-decode-module-binary-invariants
  (implies (equal (mv-nth 0 (wasm-decode-module bytes)) :ok)
           (let ((module (mv-nth 1 (wasm-decode-module bytes))))
             (and (true-listp module) (equal (len module) 13)
                  (eq (car module) :module)
                  (or (null (wasm-module-data-count module))
                      (equal (wasm-module-data-count module)
                             (length (wasm-module-data module)))))))
  :hints (("Goal" :in-theory (e/d (wasm-decode-module)
                                  (wasm-read-sections wasm-octets-p take nthcdr))
           :use ((:instance wasm-read-sections-module-shape
                            (bytes (nthcdr 8 bytes))
                            (order 0) (sections nil) (customs nil)
                            (fuel (length (nthcdr 8 bytes)))))))
  :rule-classes nil)

; A two-octet function index retains both digits, including a zero high digit.
(defthm wasm-read-call-two-octet-index
  (implies (and (natp low) (< low 128) (natp high) (< high 128))
           (equal (wasm-read-unstructured-instruction
                   #x10 (list* (+ 128 low) high rest) nil)
                  (mv :ok (list :call (+ low (* 128 high))) rest)))
  :rule-classes nil)

; The indexed form of an i32 load preserves its memory index and offset.
(defthm wasm-read-indexed-i32-load
  (implies (and (natp index) (< index 128) (natp offset) (< offset 128))
           (equal (wasm-read-unstructured-instruction #x28
                                                       (list* 66 index offset rest)
                                                       nil)
                  (mv :ok (list :i32.load 2 offset index) rest)))
  :rule-classes nil)
