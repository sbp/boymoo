; The package of the structured proof compiler. It imports ACL2's
; exports and the COMMON-LISP symbols of ACL2, so that EQUAL, IF, NOT,
; QUOTE, CAR and the other primitives read as the same symbols that the
; checker's package uses. Symbols whose home package is ACL2 and that
; this package does not import, such as ACL2::O-P, are written with
; their package in the sources. Nothing is imported from BOYMOO-CHECKER:
; the compiler calls the checker's functions with their package.
(defpkg "BOYMOO-STRUCTURED"
  (union-eq *acl2-exports*
            *common-lisp-symbols-from-main-lisp-package*))
