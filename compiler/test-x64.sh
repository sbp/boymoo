#!/bin/sh
set -eu
export LC_ALL=C

# The assembler of compiler/x64.lisp, certified by compiler/build.sh into
# build/compiler/x64 and run in ACL2, against the system assembler,
# clang -arch x86_64 -c, read with otool. Its test items hold an instance
# of each item and each form of operand of the header of x64.lisp, among
# them jumps whose targets lie just within and just beyond the reach of the
# short form, and a short jump made near by the widening of another. Under
# BOYMOO_SUITE, which the suite of suite/README.md sets, its job
# compiler.x64 runs compiler/build.sh instead. The other files go into
# build/compiler/x64, or into BOYMOO_SCRATCH if that is set. ACL2 is found
# as acl2 on the PATH.
build=build/compiler/x64
if [ -z "${BOYMOO_SUITE-}" ]
then
  sh compiler/build.sh -d "$build" a64 x64
fi
dir=${BOYMOO_SCRATCH:-$build}
dir=${dir%/}
mkdir -p "$dir"
TMPDIR=$PWD/$dir
if [ "${dir#/}" != "$dir" ]
then
  TMPDIR=$dir
fi
export TMPDIR

# 124 bytes, a multiple of 4, so that (:bytes S) adds no padding.
s=$(printf '%124s' '' | tr ' ' 'x')

cat > "$dir/examples" <<EXAMPLES
Lstart:|(:label "start")
mov rax, rcx|(:mov 0 1)
mov r9, rsp|(:mov 9 4)
mov qword ptr [r15 - 136], rax|(:mov (:m 15 -136) 0)
mov r12, qword ptr [rsp]|(:mov 12 (:m 4 0))
mov rdx, qword ptr [rbp]|(:mov 2 (:m 5 0))
mov rdx, qword ptr [r13]|(:mov 2 (:m 13 0))
mov rsi, qword ptr [r12 + 8]|(:mov 6 (:m 12 8))
mov rdi, qword ptr [rax + 127]|(:mov 7 (:m 0 127))
mov rdi, qword ptr [rax - 128]|(:mov 7 (:m 0 -128))
mov rdi, qword ptr [rax + 128]|(:mov 7 (:m 0 128))
mov rdi, qword ptr [rax - 2147483648]|(:mov 7 (:m 0 -2147483648))
mov rdi, qword ptr [rax + 2147483647]|(:mov 7 (:m 0 2147483647))
mov r8, qword ptr [rax + rcx]|(:mov 8 (:m 0 1 1 0))
mov r8, qword ptr [rbx + 2*rdx + 4]|(:mov 8 (:m 3 2 2 4))
mov r8, qword ptr [rsp + 4*rsi - 4]|(:mov 8 (:m 4 6 4 -4))
mov r8, qword ptr [rbp + 8*r12]|(:mov 8 (:m 5 12 8 0))
mov r8, qword ptr [r13 + 8*r15 + 1000]|(:mov 8 (:m 13 15 8 1000))
mov qword ptr [r12 + r9], r10|(:mov (:m 12 9 1 0) 10)
mov eax, 0|(:mov 0 (:i 0))
mov r12d, 4294967295|(:mov 12 (:i 4294967295))
mov rax, -1|(:mov 0 (:i -1))
mov r11, -2147483648|(:mov 11 (:i -2147483648))
mov rcx, -1|(:mov 1 (:i 18446744073709551615))
movabs rdx, 4294967296|(:mov 2 (:i 4294967296))
movabs r15, -9223372036854775808|(:mov 15 (:i -9223372036854775808))
movabs rax, -2147483649|(:mov 0 (:i -2147483649))
mov qword ptr [rdi + 8], -7|(:mov (:m 7 8) (:i -7))
mov qword ptr [r14], 2147483647|(:mov (:m 14 0) (:i 2147483647))
movzx eax, byte ptr [rdi]|(:movzx8 0 (:m 7 0))
movzx r10d, byte ptr [r11 + rax + 3]|(:movzx8 10 (:m 11 0 1 3))
movzx eax, cl|(:movzx8 0 1)
movzx edx, sil|(:movzx8 2 6)
movzx ebx, spl|(:movzx8 3 4)
movzx r9d, r9b|(:movzx8 9 9)
mov eax, ecx|(:movzx32 0 1)
mov r8d, esi|(:movzx32 8 6)
mov ecx, dword ptr [rsp + 4]|(:movzx32 1 (:m 4 4))
mov byte ptr [rdi], al|(:st8 (:m 7 0) 0)
mov byte ptr [rax + 1], sil|(:st8 (:m 0 1) 6)
mov byte ptr [r12], r8b|(:st8 (:m 12 0) 8)
mov byte ptr [rdi + rcx], bl|(:st8 (:m 7 1 1 0) 3)
mov byte ptr [rdi], -128|(:st8 (:m 7 0) (:i -128))
mov byte ptr [r13 + 5], 255|(:st8 (:m 13 5) (:i 255))
lea rax, [rsp + 8]|(:lea 0 (:m 4 8))
lea r14, [r14 + 8*rax - 16]|(:lea 14 (:m 14 0 8 -16))
lea rcx, [rip + Lend]|(:lea-label 1 "end")
lea r10, [rip + Lstart]|(:lea-label 10 "start")
EXAMPLES

for op in add or adc sbb and sub xor cmp
do
  cat >> "$dir/examples" <<EXAMPLES
$op rax, rcx|(:$op 0 1)
$op qword ptr [rsp + 16], r9|(:$op (:m 4 16) 9)
$op r10, qword ptr [rbp - 8]|(:$op 10 (:m 5 -8))
$op rdx, 127|(:$op 2 (:i 127))
$op rax, -128|(:$op 0 (:i -128))
$op rax, 128|(:$op 0 (:i 128))
$op r13, -129|(:$op 13 (:i -129))
$op qword ptr [r15 - 136], 8|(:$op (:m 15 -136) (:i 8))
$op qword ptr [rbx + 8*rcx], 100000|(:$op (:m 3 1 8 0) (:i 100000))
EXAMPLES
done

cat >> "$dir/examples" <<EXAMPLES
test rcx, rdx|(:test 1 2)
test qword ptr [rax + 8], r11|(:test (:m 0 8) 11)
test rax, 7|(:test 0 (:i 7))
test r9, -5|(:test 9 (:i -5))
test qword ptr [rsp], 1|(:test (:m 4 0) (:i 1))
neg rax|(:neg 0)
neg qword ptr [r8]|(:neg (:m 8 0))
not r15|(:not 15)
not qword ptr [rbp + 16]|(:not (:m 5 16))
imul rax, rcx|(:imul 0 1)
imul r9, qword ptr [rdi + 8]|(:imul 9 (:m 7 8))
imul rax, rcx, 10|(:imul3 0 1 (:i 10))
imul r8, qword ptr [r9], 100000|(:imul3 8 (:m 9 0) (:i 100000))
imul rdx, rdx, -128|(:imul3 2 2 (:i -128))
mul rcx|(:mul 1)
mul qword ptr [rsp + 8]|(:mul (:m 4 8))
imul r10|(:imul1 10)
imul qword ptr [rdi]|(:imul1 (:m 7 0))
div r11|(:div 11)
div qword ptr [rax]|(:div (:m 0 0))
idiv rbx|(:idiv 3)
idiv qword ptr [r12 + 8]|(:idiv (:m 12 8))
cqo|(:cqo)
shl rax, 0|(:shl 0 (:i 0))
shl rcx, 1|(:shl 1 (:i 1))
shl r9, 63|(:shl 9 (:i 63))
shr rax, 3|(:shr 0 (:i 3))
shr qword ptr [rdi], 1|(:shr (:m 7 0) (:i 1))
sar r11, 7|(:sar 11 (:i 7))
sar qword ptr [rsp + 8], 63|(:sar (:m 4 8) (:i 63))
shl rdx, cl|(:shl 2 :cl)
shr r8, cl|(:shr 8 :cl)
sar qword ptr [rax], cl|(:sar (:m 0 0) :cl)
bsr rax, rcx|(:bsr 0 1)
bsr r9, qword ptr [rdi]|(:bsr 9 (:m 7 0))
bsf rdx, r10|(:bsf 2 10)
bsf rax, qword ptr [rsp + 8]|(:bsf 0 (:m 4 8))
bt rax, 0|(:bt 0 (:i 0))
bt r13, 63|(:bt 13 (:i 63))
bt qword ptr [rdi + 8], 5|(:bt (:m 7 8) (:i 5))
seto al; movzx eax, al|(:set :o 0)
setno cl; movzx ecx, cl|(:set :no 1)
setb dl; movzx edx, dl|(:set :b 2)
setae bl; movzx ebx, bl|(:set :ae 3)
sete spl; movzx esp, spl|(:set :e 4)
setne bpl; movzx ebp, bpl|(:set :ne 5)
setbe sil; movzx esi, sil|(:set :be 6)
seta dil; movzx edi, dil|(:set :a 7)
sets r8b; movzx r8d, r8b|(:set :s 8)
setns r9b; movzx r9d, r9b|(:set :ns 9)
setl r10b; movzx r10d, r10b|(:set :l 10)
setge r11b; movzx r11d, r11b|(:set :ge 11)
setle r12b; movzx r12d, r12b|(:set :le 12)
setg r15b; movzx r15d, r15b|(:set :g 15)
cmovo rax, rcx|(:cmov :o 0 1)
cmovae r9, qword ptr [rdi]|(:cmov :ae 9 (:m 7 0))
cmovg rdx, r15|(:cmov :g 2 15)
cmovne rax, qword ptr [rsp + 8]|(:cmov :ne 0 (:m 4 8))
Lnear:|(:label "near")
jmp Lnear|(:jmp "near")
jo Lnear|(:j :o "near")
jno Lnear|(:j :no "near")
jb Lnear|(:j :b "near")
jae Lnear|(:j :ae "near")
je Lnear|(:j :e "near")
jne Lnear|(:j :ne "near")
jbe Lnear|(:j :be "near")
ja Lnear|(:j :a "near")
js Lnear|(:j :s "near")
jns Lnear|(:j :ns "near")
jl Lnear|(:j :l "near")
jge Lnear|(:j :ge "near")
jle Lnear|(:j :le "near")
jg Lnear|(:j :g "near")
jmp Lend|(:jmp "end")
jne Lend|(:j :ne "end")
jl Lstart|(:j :l "start")
jmp Lstart|(:jmp "start")
call Lstart|(:call "start")
call Lend|(:call "end")
jmp Ledge1|(:jmp "edge1")
.ascii "$s"|(:bytes "$s")
cqo|(:cqo)
ret|(:ret)
Ledge1:|(:label "edge1")
jmp Ledge2|(:jmp "edge2")
.ascii "$s"|(:bytes "$s")
cqo; cqo|(:cqo) (:cqo)
Ledge2:|(:label "edge2")
Ledge3:|(:label "edge3")
.ascii "$s"|(:bytes "$s")
cqo|(:cqo)
jmp Ledge3|(:jmp "edge3")
Ledge4:|(:label "edge4")
.ascii "$s"|(:bytes "$s")
cqo; ret|(:cqo) (:ret)
jmp Ledge4|(:jmp "edge4")
jmp Lcascade|(:jmp "cascade")
jmp Lend|(:jmp "end")
.ascii "$s"|(:bytes "$s")
Lcascade:|(:label "cascade")
jmp rax|(:jmp-r 0)
jmp r11|(:jmp-r 11)
call rcx|(:call-r 1)
call r12|(:call-r 12)
syscall|(:syscall)
push rbx|(:push 3)
push r15|(:push 15)
pop rbp|(:pop 5)
pop r12|(:pop 12)
.balign 16, 0|(:align 16)
.quad -16909060|(:quad -16909060)
.quad -1|(:quad 18446744073709551615)
.ascii "abcde"|(:image 5 ("ab" "cde"))
.balign 4, 0|(:align 4)
.ascii "aBc"; .balign 4, 0|(:bytes "aBc")
Lend:|(:label "end")
ret|(:ret)
EXAMPLES

{
  printf '.intel_syntax noprefix\n.text\n'
  awk -F '|' '{ gsub(/; */, "\n", $1); print $1 }' "$dir/examples"
} > "$dir/example.s"
clang -arch x86_64 -c "$dir/example.s" -o "$dir/example.o"
otool -t "$dir/example.o" > "$dir/example.text"

# The bytes of the items, as decimal numbers between the lines BYTES and
# END of ACL2's output.
{
  printf '(ld "version.lsp")\n(ld "package.lsp")\n(include-book "x64")\n'
  printf '(in-package "BOYMOO-COMPILER")\n'
  printf '(defun test-codes (chars)\n'
  printf '  (declare (xargs :mode :program))\n'
  printf '  (if (consp chars) (cons (char-code (car chars)) (test-codes (cdr chars))) nil))\n'
  printf '(cw "~%%BYTES~%%~x0~%%END~%%"\n'
  printf '    (test-codes (coerce (x64-bytes (quote ('
  awk -F '|' '{ printf "%s\n", $2 }' "$dir/examples"
  printf '))) (quote list))))\n'
} > "$dir/example.lsp"
acl=$PWD/$build/acl2
(cd "$acl" && acl2 < "$TMPDIR/example.lsp" > "$TMPDIR/example.out" 2>&1) || true

awk '
  NR > 2 {
    for (i = 2; i <= NF; i++) {
      if (length($i) != 2) exit 1
      printf "%c", index("0123456789abcdef", substr($i, 1, 1)) * 16 \
        + index("0123456789abcdef", substr($i, 2, 1)) - 17
    }
  }
' "$dir/example.text" > "$dir/assembler.bytes"

awk '
  /^END$/ { inside = 0 }
  inside {
    gsub(/[()]/, " ")
    for (i = 1; i <= NF; i++) printf "%c", $i + 0
  }
  /^BYTES$/ { inside = 1; found = 1 }
  END { if (!found) exit 1 }
' "$dir/example.out" > "$dir/compiler.bytes"

cmp "$dir/assembler.bytes" "$dir/compiler.bytes"
printf 'x64 assembler agrees with the system assembler on %d bytes.\n' \
  "$(wc -c < "$dir/compiler.bytes")"
