# A shell function for compiler/build.sh, compiler/build-checker.sh,
# compiler/build-prover.sh, compiler/model/a64-test.sh and
# checker/build.sh, which read this file with the command ".".

# Succeeds when the readback file $1, which export/readback.lsp writes,
# has at least one form, and each of its forms ends with two counts that
# agree, as (readback "statements" 1046 1046) does. The forms tool reads
# the forms, whatever their layout, and writes each in its canonical text,
# in which the data of a form are separated by single spaces.
readback_agrees() {
  readback_count=$(sh forms/forms.sh count "$1") || return 1
  case $readback_count in
    ''|*[!0-9]*|0)
      return 1
      ;;
  esac
  readback_form_number=1
  while [ "$readback_form_number" -le "$readback_count" ]
  do
    readback_form=$(sh forms/forms.sh range "$readback_form_number" "$readback_form_number" "$1") \
      || return 1
    readback_form=${readback_form%)}
    readback_last=${readback_form##* }
    readback_form=${readback_form% *}
    readback_previous=${readback_form##* }
    case $readback_last in
      ''|*[!0-9]*)
        return 1
        ;;
    esac
    [ "$readback_last" = "$readback_previous" ] || return 1
    readback_form_number=$((readback_form_number + 1))
  done
}
