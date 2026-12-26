;; This implements compact in vm/runtime/base.gamma. Linear memory has
;; one page before the arena. For an arena address p let q be p >> 9.
;; The word of marks is at 0x2f010000 + 8*q, the goal at 0x17d10000 + 2*q
;; and the base at 0x1800c000 + 8*(q >> 10). These include the first page
;; and discount the blocks before the heap.
;;
;; All references fit in a half. A wide pair has at least one immediate
;; integer outside that range. It keeps its width when it moves. Thus both
;; passes use the same widths and the same loop over slots. The first
;; descends and marks, the second ascends and relocates.
(module (memory 1) (func (param $endframe i64) (result i64)
  (local $free i32) (local $p i32) (local $to i32) (local $up i32)
  (local $slot i32) (local $limit i32) (local $step i32)
  (local $q i32) (local $last i32) (local $base i32) (local $goal i32)
  (local $tag i32) (local $n i32) (local $pair i32)
  (local $span i64) (local $x i64) (local $bits i64) (local $bit i64)
  (local $used i64)

  (local.set $free (i32.load (i32.const 65568)))
  (local.set $span (i64.extend_i32_u
    (i32.sub (local.get $free) (i32.const 0x40000000))))
  (memory.fill (i32.const 0x30010000) (i32.const 0)
    (i32.shl (i32.shr_u (i32.add (i32.wrap_i64 (local.get $span))
                                 (i32.const 511)) (i32.const 9)) (i32.const 3)))
  (local.set $to (local.get $free))
  (local.set $p (local.get $free))
  (local.set $slot (i32.const 0xd0000000))
  (local.set $limit (i32.wrap_i64 (local.get $endframe)))
  (local.set $step (i32.const 8))

  (loop $walk
    ;; Visit the stack before descending and after ascending. A packed
    ;; pair has two half slots, a box with fields two whole ones.
    (if (i32.lt_u (local.get $slot) (local.get $limit))
      (then
        (loop $slots
          (local.set $x
            (if (result i64) (i32.eq (local.get $step) (i32.const 4))
              (then (i64.load32_u offset=65536 (local.get $slot)))
              (else (i64.load offset=65536 (local.get $slot)))))
          ;; The whole value must be in range, even for a stack word
          ;; whose low half alone looks like a reference.
          (if (i32.and
                (i32.eqz (i32.and (i32.wrap_i64 (local.get $x)) (i32.const 5)))
                (i64.lt_u (i64.sub (local.get $x) (i64.const 0x40000000))
                           (local.get $span)))
            (then
              (local.set $q (i32.shr_u (i32.wrap_i64 (local.get $x)) (i32.const 9)))
              (local.set $bit (i64.shl (i64.const 1) (i64.shr_u (local.get $x) (i64.const 3))))
              (if (local.get $up)
                (then
                  ;; Add to the goal the number of marks below this bit.
                  ;; The high half of a whole slot already holds zero.
                  (local.set $goal (i32.add
                    (i32.load16_u offset=0x17d10000 (i32.shl (local.get $q) (i32.const 1)))
                    (i32.wrap_i64 (i64.popcnt
                      (i64.and (i64.load offset=0x2f010000 (i32.shl (local.get $q) (i32.const 3)))
                               (i64.sub (local.get $bit) (i64.const 1)))))))
                  (i32.store offset=65536 (local.get $slot)
                    (i32.add
                      (i32.load offset=0x1800c000
                        (i32.shl (i32.shr_u (local.get $q) (i32.const 10)) (i32.const 3)))
                      (i32.or (i32.shl (local.get $goal) (i32.const 3))
                              (i32.and (i32.wrap_i64 (local.get $x)) (i32.const 7))))))
                (else
                  (i64.store offset=0x2f010000
                    (local.tee $q (i32.shl (local.get $q) (i32.const 3)))
                    (i64.or (i64.load offset=0x2f010000 (local.get $q)) (local.get $bit)))))))
          (br_if $slots (i32.lt_u
            (local.tee $slot (i32.add (local.get $slot) (local.get $step))) (local.get $limit))))))

    (if (local.get $up)
      (then
        ;; Find the least marked word at or above p. An object's slots
        ;; end no higher than the start of the stack.
        (loop $rise
          (if (i32.ge_u (local.get $p) (local.get $free))
            (then
              (if (i32.eq (local.get $limit) (i32.wrap_i64 (local.get $endframe)))
                (then
                  (i32.store (i32.const 65568) (local.get $to))
                  (return (local.get $used))))
              (local.set $slot (i32.const 0xd0000000))
              (local.set $limit (i32.wrap_i64 (local.get $endframe)))
              (local.set $step (i32.const 8))
              (br $walk)))
          (local.set $q (i32.shr_u (local.get $p) (i32.const 9)))
          (local.set $bits (i64.shr_u
            (i64.load offset=0x2f010000 (i32.shl (local.get $q) (i32.const 3)))
            (i64.extend_i32_u (i32.shr_u (local.get $p) (i32.const 3)))))
          (if (i64.eqz (local.get $bits))
            (then
              (local.set $p (i32.add (i32.or (local.get $p) (i32.const 511)) (i32.const 1)))
              (br $rise))))
        (local.set $p (i32.add (local.get $p)
          (i32.shl (i32.wrap_i64 (i64.ctz (local.get $bits))) (i32.const 3))))
        ;; The first live object starting in a group sets the base.
        ;; The first in a block records its distance in words from it.
        (if (i32.ne (local.get $q) (local.get $last))
          (then
            (if (i32.ne (i32.shr_u (local.get $q) (i32.const 10))
                        (i32.shr_u (local.get $last) (i32.const 10)))
              (then
                (local.set $base (local.get $to))
                (i64.store offset=0x1800c000
                  (i32.shl (i32.shr_u (local.get $q) (i32.const 10)) (i32.const 3))
                  (i64.extend_i32_u (local.get $base)))))
            (i32.store16 offset=0x17d10000 (i32.shl (local.get $q) (i32.const 1))
              (i32.shr_u (i32.sub (local.get $to) (local.get $base)) (i32.const 3)))
            (local.set $last (local.get $q)))))
      (else
        ;; Find the greatest marked word strictly below p.
        (loop $down
          (if (i32.eq (local.get $p) (i32.const 0x40000000))
            (then
              (if (i32.eq (local.get $to) (local.get $p)) (then (return (local.get $used))))
              (local.set $up (i32.const 1))
              (local.set $to (local.get $p))
              (local.set $last (i32.const -1))
              (local.set $limit (i32.const 0))
              (br $walk)))
          (local.set $p (i32.sub (local.get $p) (i32.const 8)))
          (local.set $q (i32.shr_u (local.get $p) (i32.const 9)))
          (local.set $bits (i64.shl
            (i64.load offset=0x2f010000 (i32.shl (local.get $q) (i32.const 3)))
            (i64.extend_i32_u (i32.xor (i32.shr_u (local.get $p) (i32.const 3))
                                        (i32.const 63)))))
          (if (i64.eqz (local.get $bits))
            (then
              (local.set $p (i32.and (local.get $p) (i32.const -512)))
              (br $down))))
        (local.set $p (i32.sub (local.get $p)
          (i32.shl (i32.wrap_i64 (i64.clz (local.get $bits))) (i32.const 3))))))

    ;; Each object supplies its width and the slots for the next turn.
    (local.set $tag (i32.load8_u offset=65536 (local.get $p)))
    (local.set $slot (select (local.get $to) (local.get $p) (local.get $up)))
    (if (local.tee $pair (i32.ne (i32.and (local.get $tag) (i32.const 7)) (i32.const 6)))
      (then
        (local.set $n (i32.const 8))
        (local.set $step (i32.const 4))
        (local.set $limit (i32.add (local.get $slot) (i32.const 8))))
      (else
        (if (i32.ge_u (local.get $tag) (i32.const 30))
          (then
            (local.set $pair (i32.eq (local.get $tag) (i32.const 54)))
            (local.set $n (i32.const 24))
            (local.set $step (i32.const 8))
            (local.set $limit (i32.add (local.get $slot) (i32.const 24)))
            (local.set $slot (i32.add (local.get $slot) (i32.const 8))))
          (else
            (local.set $limit (local.get $slot))
            (local.set $n (i32.wrap_i64 (i64.shr_u
              (i64.load offset=65536 (local.get $p)) (i64.const 8))))
            (local.set $n (select
              (i32.and (i32.add (local.get $n) (i32.const 15)) (i32.const -8))
              (i32.shl (i32.add (local.get $n) (i32.const 1)) (i32.const 3))
              (i32.eq (local.get $tag) (i32.const 6))))))))

    (if (local.get $up)
      (then
        ;; Copy down before adjusting the slots at their final addresses.
        (memory.copy (i32.add (local.get $to) (i32.const 65536))
                     (i32.add (local.get $p) (i32.const 65536)) (local.get $n))
        (local.set $to (i32.add (local.get $to) (local.get $n)))
        (local.set $p (i32.add (local.get $p) (local.get $n))))
      (else
        ;; The charge can exceed 2^32 bytes even on this heap.
        (local.set $used (i64.add (local.get $used) (i64.extend_i32_u
          (select (i32.const 16) (local.get $n) (local.get $pair)))))
        (local.set $to (i32.sub (local.get $to) (local.get $n)))
        ;; Mark the words of the object in the block where it starts.
        ;; Shifting the mask to the left drops the words past the block.
        (if (i32.gt_u (local.get $n) (i32.const 8))
          (then
            (local.set $bits (i64.const -1))
            (if (i32.lt_u (local.get $n) (i32.const 512))
              (then
                (local.set $bits (i64.shr_u (local.get $bits)
                  (i64.extend_i32_u (i32.shr_u
                    (i32.sub (i32.const 512) (local.get $n)) (i32.const 3)))))))
            (i64.store offset=0x2f010000
              (local.tee $q (i32.shl (local.get $q) (i32.const 3)))
              (i64.or (i64.load offset=0x2f010000 (local.get $q))
                      (i64.shl (local.get $bits)
                        (i64.extend_i32_u (i32.shr_u (local.get $p) (i32.const 3))))))))))
    (br $walk))
  unreachable))
