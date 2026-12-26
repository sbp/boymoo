# sh bootstrap/join-books.sh FILE... > TEXT
#
# Join books of ACL2 Light into one text, as bootstrap/light-to-core.core
# reads it: the FILEs in the order given, each followed by a line feed,
# without their include-book events. The order must be one in which ACL2
# could take them. An include-book is left out if it names one of the FILEs
# before it, or a book of ACL2's own library, with :DIR :SYSTEM. Otherwise
# the script says what is missing and stops with status 1. A local
# include-book stays, since the translator passes over it, but the book must
# exist. Run from the root of the repository.
#
# An include-book event must stand on one line, at its start, and outside
# every other form. The translator refuses any other. A line that begins
# inside a form, a string, a symbol between bars or a block comment stays as
# it is.
set -eu
[ $# -gt 0 ] || {
  echo 'usage: sh bootstrap/join-books.sh FILE... > TEXT' >&2
  exit 2
}
for file
do
  [ -f "$file" ] || {
    echo "bootstrap/join-books.sh: no file $file" >&2
    exit 2
  }
done
LC_ALL=C awk '
  # The path without ".", "NAME/.." and doubled slashes.
  function plain(path,   parts, kept, n, i, k, result) {
    n = split(path, parts, "/")
    k = 0
    for (i = 1; i <= n; i++) {
      if (parts[i] == ".." && k > 0 && kept[k] != "..") k--
      else if (parts[i] != "." && parts[i] != "") kept[++k] = parts[i]
    }
    result = path ~ /^\// ? "/" : ""
    for (i = 1; i <= k; i++) result = result kept[i] (i < k ? "/" : "")
    return result
  }
  function fail(message) {
    printf "bootstrap/join-books.sh: %s:%d: %s\n", FILENAME, FNR, message > "/dev/stderr"
    failed = 1
    exit 1
  }
  # The file of the book that the line includes, or nothing for one of
  # ACL2 itself.
  function book(line,   name, options, folder) {
    if (!match(line, /^[^"]*"[^"]*"/)) fail("an include-book must stand on one line")
    name = substr(line, 1, RLENGTH - 1)
    options = tolower(substr(line, RLENGTH + 1))
    sub(/^[^"]*"/, "", name)
    if (options ~ /:dir +:system[ )]/) return ""
    if (options ~ /:dir/) fail("the directory of this include-book is not known here")
    folder = FILENAME
    if (!sub(/[^\/]*$/, "", folder)) folder = ""
    return plain((name ~ /^\// ? "" : folder) name ".lisp")
  }
  # Read the line as the translator does, from the state that the line before
  # it left. Within a string or bars, open is the character that closes it.
  # Otherwise it is empty, and depth counts the block comments that are open.
  # A backslash at the end of a line, which escaped notes, continues a token.
  # The parentheses that are open outside all of these are counted by level.
  function scan(line,   before, c, token, found) {
    token = escaped
    escaped = 0
    while (line != "") {
      if (depth > 0) {
        if (!match(line, /#[|]|[|]#/)) return
        depth += substr(line, RSTART, 1) == "#" ? 1 : -1
        line = substr(line, RSTART + 2)
        continue
      }
      found = match(line, open == "" ? "[\"|;\\\\]" : "[" open "\\\\]")
      before = found ? substr(line, 1, RSTART - 1) : line
      if (open == "") level += gsub(/[(]/, "(", before) - gsub(/[)]/, ")", before)
      if (!found) return
      c = substr(line, RSTART, 1)
      line = substr(line, RSTART + 1)
      if (c == "\\") {
        escaped = line == ""
        line = substr(line, 2)
        token = 1
      }
      else if (open != "") {
        token = c == "|"
        open = ""
      }
      else if (c == ";") return
      # A number sign and a bar open a comment, except within a token.
      else if (c == "|" && (before == "#" ? !token : before ~ /[ \t\f\r()"\047`,]#$/)) {
        depth = 1
        token = 0
      }
      else open = c
    }
  }
  FNR == 1 {
    if (NR > 1) print ""
    if (current != "") seen[current] = 1
    current = plain(FILENAME)
    open = ""
    depth = 0
    level = 0
    escaped = 0
  }
  {
    inside = open != "" || depth > 0 || level > 0
    scan($0)
  }
  inside {
    print
    next
  }
  tolower($0) ~ /^\(include-book([ "]|$)/ {
    path = book($0)
    if (path != "" && !(path in seen)) fail("includes " path ", which is not among the files before it")
    next
  }
  tolower($0) ~ /^\(local +\(include-book([ "]|$)/ {
    path = book($0)
    if (path != "" && (getline line < path) < 0) fail("includes " path ", which does not exist")
    if (path != "") close(path)
  }
  { print }
  END { if (!failed) print "" }
' "$@"
