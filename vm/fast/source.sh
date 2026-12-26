# The fixed machine and its diagnostics share the module reader and
# runtime of the executables. The caller supplies the translator and
# the entry point after this text.
set -eu
r=vm/runtime
cat "$r/globals.gamma" "$r/gate.gamma" "$r/base.gamma" "$r/numbers.gamma" \
    "$r/layout.gamma" "$r/loader.gamma" "$r/primitives.gamma"
echo 'const banner = "fast instructions "'
