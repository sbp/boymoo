# Proof requests

The input normalization preserves the order of the statements. The scope
admits each distinct normalized statement once and applies proof recipes
triggered by declarations. A theorem index then serves proof requests
for the admitted scope.

Auxiliary name substitution uses the token bounds of the dependency
scan in `logic.lisp`. Each auxiliary entry receives a name after the
names it cites have been substituted. The final proof uses those
substituted names and retains the line feed that ends each form.
