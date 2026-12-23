(in-package "ACL2")

; The theories of the four machines share one package. The names of each
; machine's theory begin with the machine's name, x64-, a64-, rv64- or
; wasm-, and the names of the shared books with bits-, mem-, elf- or
; linux-. Besides ACL2's exports and the symbols of Common Lisp, the
; package imports five of ACL2's functions on bits that ACL2 does not
; export, so that theorems can name them without a package prefix.
(defpkg "BOYMOO-ISA"
  (union-eq '(binary-logand binary-logior loghead logext logtail)
            (union-eq *acl2-exports*
                      *common-lisp-symbols-from-main-lisp-package*)))
