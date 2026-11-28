# Checks the hash of prover/siphash.lisp on strings whose values are known.
# From the root of the repository, after sh prover/build.sh:
#
#     sh prover/test/siphash/run.sh
#
# The terms are evaluated in ACL2, with the certified book siphash, by
# sh prover/acl2-run.sh. The first two values are the published ones of
# SipHash-2-4 with the key of the bytes 0 to 15, for the empty string and for
# the fifteen bytes 0 to 14.

set -eu
export LC_ALL=C

# The sixteen digits expected for each string, in order.
expected() {
  cat <<'DIGESTS'
726fdb47dd0e0e31
a129ca6149be45e5
2ba3e8e9a71148ca
5dbcfa53aa2007a5
1ff1772171d6215f
02130609caea37eb
6f1f3578a937b7fc
46f982a243023666
3c0a62b0cdbcef96
DIGESTS
}

# A term for each string, in the same order, with the string written as
# spec/formats.md writes it: every character as its own byte, but `"` and `\`,
# which are written `\"` and `\\`. The first string is empty, the second is the
# bytes 0 to 14, the eighth holds a quote, a backslash, a line feed and the
# byte 255, and the last is 256 times "x".
term() {
  printf '(BOYMOO-PROVER::SIPHASH-HEXDIGEST (COMMON-LISP::QUOTE "'
  printf "$1"
  printf '"))\n'
}

terms() {
  term ''
  term '\000\001\002\003\004\005\006\007\010\011\012\013\014\015\016'
  term 'a'
  term 'abc'
  term 'ACL2::X'
  term '12345678'
  term '(theorem ACL2::CAR-CONS (COMMON-LISP::EQUAL (COMMON-LISP::CAR (COMMON-LISP::CONS ACL2::X ACL2::Y)) ACL2::X))'
  term 'say \\"hi\\"\\\\\012\377'
  term "$(awk 'BEGIN { while (n++ < 256) s = s "x"; print s }')"
}

count=$(expected | awk 'END { print NR }')
if ! actual=$(terms | sh prover/acl2-run.sh siphash)
then
  echo 'prover/test/siphash/run.sh: ACL2 did not give every value' >&2
  exit 1
fi

{ expected; printf '%s\n' "$actual"; } | awk -v n="$count" '
    NR <= n { want[NR] = "\"" $0 "\""; next }
    { i = NR - n
      if ($0 == want[i]) same++
      else printf "string %d: expected %s, got %s\n", i, want[i], $0 }
    END { printf "siphash: %d of %d strings give the expected value\n", same, n
          exit (same != n || NR != 2 * n) }'
