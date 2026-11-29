# A shell function for export/book.sh, export/proofs/guards.sh,
# export/proofs/well-formed.sh and export/proofs/faithful.sh, which read
# this file with the command ".".

# ground_fns, with no argument, writes build/export/ground-fns.lsp when it
# is missing or older than spec/ground.txt, from the printer certified in
# build/export/acl2/ (export/certify.sh); ground_fns OUT CANON always
# writes the file OUT, from the printer certified as the book CANON (its
# name without .lisp). Either sets ground_fns_file to the file. The file
# holds the one form
#
#     (assign bx-ground-fns '(F ...))
#
# with every function that a define form of spec/ground.txt defines, in
# the order of the file, as ACL2's own reader reads the text
# (export/ground.lsp, through checks/acl2-read.lsp), so that no script
# picks the forms out of the text by its lines. Loading the file into ACL2
# sets the state global BX-GROUND-FNS. It needs acl2 on the PATH. The file
# is written under another name and then moved into place, so that a run
# beside this one never reads half of it. It fails if ACL2 writes nothing;
# ACL2's output is in the file of the same name with .log added.
#
# Under BOYMOO_SUITE, which the commit suite (suite/README.md) sets, only
# its job export.library, which also sets BOYMOO_EXPORT_LIBRARY, writes
# build/export/ground-fns.lsp, and writes it whenever it runs; called with
# no argument from any other job, ground_fns writes nothing, and fails if
# the file is missing.
ground_fns() {
  if [ $# -eq 2 ]
  then
    ground_fns_file=$1
    ground_fns_canon=$2
  else
    ground_fns_file=build/export/ground-fns.lsp
    ground_fns_canon=build/export/acl2/canon
    if [ -n "$BOYMOO_SUITE" ] && [ -z "$BOYMOO_EXPORT_LIBRARY" ]
    then
      if [ -f "$ground_fns_file" ]
      then
        return 0
      fi
      echo "ground_fns: $ground_fns_file is missing; under BOYMOO_SUITE the job export.library writes it" >&2
      return 1
    fi
    if [ -z "$BOYMOO_SUITE" ] && [ -f "$ground_fns_file" ] && [ ! spec/ground.txt -nt "$ground_fns_file" ]
    then
      return 0
    fi
  fi

  mkdir -p "$(dirname "$ground_fns_file")" || return 1
  {
    echo "(include-book \"$ground_fns_canon\")"
    echo '(ld "export/ground.lsp")'
    echo "(bx-write-ground-fns \"$ground_fns_file.$$\" state)"
    echo '(good-bye)'
  } | timeout 600 acl2 > "$ground_fns_file.log" 2>&1

  [ -s "$ground_fns_file.$$" ] || return 1
  mv "$ground_fns_file.$$" "$ground_fns_file"
}
