# Shell functions for writing executable input fields.

# Writes a field length as four bytes, the most significant first. A
# length of 2^32 bytes or more returns status 1 and writes no length.
# awk runs in the C locale: in a locale of more than one byte a character,
# such as UTF-8, gawk and the One True Awk write a value from 128 to 255
# under %c as the character of that code, two bytes, not as one byte.
frame_size() {
    LC_ALL=C awk -v bytes="$1" 'BEGIN {
        if (bytes > 4294967295) exit 1
        for (place = 16777216; place >= 1; place /= 256)
            printf "%c", int(bytes / place) % 256
    }'
}

# Starts a checker frame for an initial library audit.
frame_startup_audit() {
    set -- initial-library-audit
    frame_size "${#1}" && printf '%s' "$1"
}

# Writes the file as a length and the bytes of one checker input field.
frame_field() {
    if [ ! -s "$1" ]; then
        printf '\000\000\000\000'
        return
    fi
    frame_size "$(wc -c < "$1")" || return
    cat "$1"
}
