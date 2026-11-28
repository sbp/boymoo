# A shell function for export/book.sh, export/proofs/guards.sh,
# export/proofs/well-formed.sh and export/proofs/faithful.sh, which read
# this file with the command ".".

# Writes build/export/ground-fns.lsp when it is missing or older than
# spec/ground.txt. The file holds the one form
#
#     (assign bx-ground-fns '(F ...))
#
# with every function that a define form of spec/ground.txt defines, in
# the order of the file, as ACL2's own reader reads the text
# (export/ground.lsp, through checks/acl2-read.lsp), so that no script
# picks the forms out of the text by its lines. Loading the file into ACL2
# sets the state global BX-GROUND-FNS. It needs the printer certified in
# build/export/acl2/ (export/certify.sh) and acl2 on the PATH. The file is
# written under another name and then moved into place, so that a run
# beside this one never reads half of it. It fails if ACL2 writes nothing;
# ACL2's output is in build/export/ground-fns.lsp.log.
ground_fns() {
  ground_fns_file=build/export/ground-fns.lsp
  if [ -f "$ground_fns_file" ] && [ ! spec/ground.txt -nt "$ground_fns_file" ]
  then
    return 0
  fi

  mkdir -p build/export || return 1
  {
    echo '(include-book "build/export/acl2/canon")'
    echo '(ld "export/ground.lsp")'
    echo "(bx-write-ground-fns \"$ground_fns_file.$$\" state)"
    echo '(good-bye)'
  } | timeout 600 acl2 > "$ground_fns_file.log" 2>&1

  [ -s "$ground_fns_file.$$" ] || return 1
  mv "$ground_fns_file.$$" "$ground_fns_file"
}
