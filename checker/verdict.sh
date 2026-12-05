# Compare the first output line with a newline-terminated verdict.
# The rest of the output can contain diagnostics (spec/formats.md, section 9).
verdict_matches() {
    head -n 1 "$2" | cmp -s "$1" -
}
