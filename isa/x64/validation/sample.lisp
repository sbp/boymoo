(in-package "ACL2")

; Copy the input after a fixed prefix, preserving all byte characters.
(defun x64-validation-entry (input)
  (declare (xargs :guard (stringp input)))
  (concatenate 'string "Boymoo " input))
