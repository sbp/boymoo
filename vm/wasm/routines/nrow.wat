;; The runtime procedure nrow of vm/runtime/numbers.gamma, the loop over
;; the limbs of integers, with the same results and order of writes. An
;; engine can keep the variables of either form in registers. This one has
;; unsigned comparisons for the carries, which Gamma lacks, and does not
;; multiply by halves if D is 0 or 1, as in a sum. An address in the arena
;; is 65,536 less than one in the memory. The body ends in a return, and
;; behind that the emitter keeps the last byte of the one it replaces.
(module (memory 1) (func
  (param $p i64) (param $x i64) (param $y i64) (param $d i64) (param $m i64)
  (param $c i64) (param $n i64) (result i64)
  (local $to i32) (local $end i32) (local $from i32) (local $times i32)
  (local $d0 i64) (local $d1 i64) (local $v i64) (local $low i64)
  (local $t i64) (local $u i64)
  (if (i64.eqz (local.get $n)) (then (return (local.get $c))))
  (local.set $end (i32.add
    (local.tee $to (i32.wrap_i64 (local.get $p)))
    (i32.shl (i32.wrap_i64 (local.get $n)) (i32.const 3))))
  (local.set $from (i32.wrap_i64 (local.get $x)))
  (local.set $times (i32.wrap_i64 (local.get $y)))
  (local.set $d1 (i64.shr_u (local.get $d) (i64.const 32)))
  (local.set $d0 (i64.and (local.get $d) (i64.const 0xffffffff)))
  (loop $limb
    (local.set $v (i64.load offset=65536 (local.get $times)))
    (local.set $times (i32.add (local.get $times) (i32.const 8)))
    ;; v * d: the lower limb in low, the upper one on the stack
    (if (result i64) (i64.le_u (local.get $d) (i64.const 1))
      (then
        (local.set $low (i64.mul (local.get $v) (local.get $d)))
        (i64.const 0))
      (else
        (local.set $low (i64.and (local.get $v) (i64.const 0xffffffff)))
        (local.set $v (i64.shr_u (local.get $v) (i64.const 32)))
        (local.set $t (i64.mul (local.get $low) (local.get $d0)))
        (local.set $u (i64.add (i64.mul (local.get $v) (local.get $d0))
                               (i64.shr_u (local.get $t) (i64.const 32))))
        (local.set $low (i64.add (i64.mul (local.get $low) (local.get $d1))
                                 (i64.and (local.get $u) (i64.const 0xffffffff))))
        (i64.add (i64.add (i64.mul (local.get $v) (local.get $d1))
                          (i64.shr_u (local.get $u) (i64.const 32)))
                 (i64.shr_u (local.get $low) (i64.const 32)))
        (local.set $low (i64.or (i64.shl (local.get $low) (i64.const 32))
                                (i64.and (local.get $t) (i64.const 0xffffffff))))))
    ;; add x ^ m and c to low, and the two carries to the upper limb
    (local.set $u (i64.xor (i64.load offset=65536 (local.get $from)) (local.get $m)))
    (local.set $from (i32.add (local.get $from) (i32.const 8)))
    (local.set $low (i64.add (local.get $low) (local.get $u)))
    (i64.add (i64.extend_i32_u (i64.lt_u (local.get $low) (local.get $u))))
    (local.set $low (i64.add (local.get $low) (local.get $c)))
    (local.set $c (i64.add (i64.extend_i32_u (i64.lt_u (local.get $low) (local.get $c)))))
    (i64.store offset=65536 (local.get $to) (i64.xor (local.get $low) (local.get $m)))
    (br_if $limb (i32.ne
      (local.tee $to (i32.add (local.get $to) (i32.const 8)))
      (local.get $end))))
  (return (local.get $c))))
