(in-package "BOYMOO-ISA")

; WebAssembly Core Specification 2.0, Structure, defines the components of a
; module and the index spaces for them. Each vector is a proper list in index
; order. A name is a list containing the octets of its UTF-8 encoding. The
; syntax represents an expression as a list of instructions. Each instruction
; is a list whose first element is its mnemonic as a keyword. A structured
; instruction contains its own expression lists.

; This constructs a module from its components in section order.
(defun wasm-make-module (types imports functions tables memories globals exports
                         start elements data data-count customs)
  (list :module types imports functions tables memories globals exports
        start elements data data-count customs))

; This gives the function types of a module, each with its parameters first.
(defun wasm-module-types (module)
  (nth 1 module))

; This gives the imports of a module in their original order.
(defun wasm-module-imports (module)
  (nth 2 module))

; This gives the functions defined in a module.
(defun wasm-module-functions (module)
  (nth 3 module))

; This gives the table types of the tables defined in a module.
(defun wasm-module-tables (module)
  (nth 4 module))

; This gives the memory types of the memories defined in a module.
(defun wasm-module-memories (module)
  (nth 5 module))

; This gives the globals defined in a module.
(defun wasm-module-globals (module)
  (nth 6 module))

; This gives the exports of a module.
(defun wasm-module-exports (module)
  (nth 7 module))

; This gives the start function index of a module, or nil if absent.
(defun wasm-module-start (module)
  (nth 8 module))

; This gives the element segments of a module.
(defun wasm-module-elements (module)
  (nth 9 module))

; This gives the data segments of a module.
(defun wasm-module-data (module)
  (nth 10 module))

; This gives the declared data count of a module, or nil if absent.
(defun wasm-module-data-count (module)
  (nth 11 module))

; This gives the custom sections in file order, with each name before its data.
(defun wasm-module-customs (module)
  (nth 12 module))

; This gives the type index of a defined function.
(defun wasm-function-type-index (function)
  (car function))

; This gives the local groups of a defined function, in declaration order.
(defun wasm-function-locals (function)
  (cadr function))

; This gives the instructions of a defined function, in execution order.
(defun wasm-function-body (function)
  (caddr function))

; This maps an ASCII character list to its octets in reverse order.
(defun wasm-ascii-name-reverse (characters octets)
  (if (endp characters)
      octets
    (wasm-ascii-name-reverse (cdr characters)
                            (cons (char-code (car characters)) octets))))

; This gives the octets of an ASCII string.
(defun wasm-ascii-name (string)
  (revappend (wasm-ascii-name-reverse (coerce string 'list) nil) nil))

; This gives the inline or indexed function type of a block, or nil if absent.
(defun wasm-block-signature (block-type types)
  (case block-type
    (:empty '(nil nil))
    (:i32 '(nil (:i32)))
    (:i64 '(nil (:i64)))
    (otherwise (and (natp block-type)
                    (nth block-type types)))))

; This recognizes the integer value types in the module syntax.
(defun wasm-integer-valtype-p (type)
  (or (eq type :i32) (eq type :i64)))

; Each module accessor reads the corresponding constructor argument.
(defthm wasm-module-accessors-of-make-module
  (let ((module (wasm-make-module types imports functions tables memories globals
                                  exports start elements data data-count customs)))
    (and (equal (wasm-module-types module) types)
         (equal (wasm-module-imports module) imports)
         (equal (wasm-module-functions module) functions)
         (equal (wasm-module-tables module) tables)
         (equal (wasm-module-memories module) memories)
         (equal (wasm-module-globals module) globals)
         (equal (wasm-module-exports module) exports)
         (equal (wasm-module-start module) start)
         (equal (wasm-module-elements module) elements)
         (equal (wasm-module-data module) data)
         (equal (wasm-module-data-count module) data-count)
         (equal (wasm-module-customs module) customs))))
