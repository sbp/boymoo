#!/bin/sh
# Writes the native executable declarations and occupied names as Gamma
# startup strings. GROUND gives each native event on a line. LIBRARY
# contains only native definition events and comments.

set -eu

if [ "$#" -ne 2 ] || [ ! -r "$1" ] || [ ! -r "$2" ]
then
  echo 'usage: sh bootstrap/startup-gamma.sh GROUND LIBRARY' >&2
  exit 2
fi

gamma_string() {
  LC_ALL=C od -An -tu1 -v | LC_ALL=C awk -v name="$1" '
  BEGIN { printf "const %s = \"", name }
  {
    for (i = 1; i <= NF; i++) {
      byte = $i
      if (byte == 10) printf "\\n"
      else if (byte == 34 || byte == 92) printf "\\%c", byte
      else if (byte >= 32 && byte <= 126) printf "%c", byte
      else printf "\\x%02x", byte
    }
  }
  END { printf "\"\n" }
'
}

{
  LC_ALL=C sed -n -E '/^\((defpkg|defun|defund|mutual-recursion) /p' "$1"
  cat "$2"
} | gamma_string startup

LC_ALL=C sed -n '/^(defconst ACL2::\*BOYMOO-INITIAL-UPGRADES\* /,$p' "$1" |
  gamma_string startup_upgrades

# Keep the startup spelling order. Each name gives the length of its
# shared prefix with the preceding name and the length of its suffix,
# as two little-endian words, followed by the suffix bytes.
LC_ALL=C awk '
  BEGIN { head = "(defconst ACL2::*BOYMOO-INITIAL-NAMES* (COMMON-LISP::QUOTE (" }
  function emit(   shared, size) {
    if (token == "") return
    shared = 0
    while (shared < length(previous) && shared < length(token) &&
           substr(previous, shared + 1, 1) == substr(token, shared + 1, 1)) {
      shared++
    }
    size = length(token) - shared
    printf "%c%c%c%c%s", shared % 256, int(shared / 256), size % 256, int(size / 256), substr(token, shared + 1)
    previous = token
    token = ""
  }
  index($0, head) == 1 {
    active = 1
    $0 = substr($0, length(head) + 1)
  }
  active {
    width = length($0)
    for (i = 1; i <= width; i++) {
      ch = substr($0, i, 1)
      if (escaped) {
        token = token ch
        escaped = 0
      } else if (ch == "|") {
        token = token ch
        quoted = !quoted
      } else if (quoted) {
        token = token ch
        escaped = (ch == "\\")
      } else if (ch == ")") {
        emit()
        exit
      } else if (ch == " ") {
        emit()
      } else {
        token = token ch
      }
    }
    if (quoted) token = token "\n"
    else emit()
  }
' "$1" | gamma_string startup_names
