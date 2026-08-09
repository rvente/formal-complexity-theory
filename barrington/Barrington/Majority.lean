/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.TreeFold

/-!
# Majority is in `NC¹` (via verified carry-save counting)

Majority (`more than half the inputs are true`) is decided by counting: build
the binary counter of the number of `true` inputs and compare it with
`⌊n/2⌋ + 1`.  The counting is where the depth is won or lost:

* A balanced tree of **ripple-carry adders** (Parts 1–3) has `O(log n)` levels
  each of depth `O(log n)` — that is only `NC²`.
* The **carry-save compressor** (Parts 4–7) instead reduces *three* numbers to
  *two* with the same total by applying a full adder at every bit position at
  once; no carry propagates, so a level costs constant depth.  `O(log n)`
  levels compress the `n` input bits to two numbers; a *single* ripple-carry
  adder (reused from Part 3 as the height-1 adder tree) and a threshold
  comparator (Part 8) finish within depth `O(log n)`.

The headline results (Part 9):

* `majority_mem_NC1 : InNC1 (fun n => majorityFun n)` — majority circuits of
  depth `≤ 34 (⌊log₂ n⌋ + 1)`;
* `majority_mem_PBP5 : InPBP5 (fun n => majorityFun n)` — by
  `barrington_theorem`, majority is computed by polynomial-length width-5
  permutation branching programs.

Everything is verified down to the arithmetic: the Boolean full adder, the
ripple-carry adder (`badd_val`), the carry-save compressor (`bcsa_val`), the
compression pipeline (`bitsValList_csaIter`), the counter (`bitsVal_majSum`),
and the comparator (`eval_cge`).

## Part 1 — the Boolean ripple-carry adder (arithmetic core)
-/

namespace Barrington

/-- Value of a little-endian (LSB-first) bit list. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

@[simp] theorem bitsVal_nil : bitsVal [] = 0 := rfl

@[simp] theorem bitsVal_cons (b : Bool) (bs : List Bool) :
    bitsVal (b :: bs) = b.toNat + 2 * bitsVal bs := rfl

/-- Full-adder carry-out bit (the majority of the three inputs). -/
def carryBit (a b c : Bool) : Bool := (a && b) || (b && c) || (a && c)

/-- Full-adder sum bit. -/
def sumBit (a b c : Bool) : Bool := xor (xor a b) c

/-- The defining identity of a full adder: `sum + 2·carry = a + b + c`. -/
theorem fullAdder_bit (a b c : Bool) :
    (sumBit a b c).toNat + 2 * (carryBit a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Ripple-carry sum bits of two equal-length little-endian lists with carry-in
`c` (carry-out dropped; length is preserved). -/
def badd : List Bool → List Bool → Bool → List Bool
  | [], _, _ => []
  | _ :: _, [], _ => []
  | a :: as, b :: bs, c => sumBit a b c :: badd as bs (carryBit a b c)

/-- Ripple-carry carry-out of two equal-length little-endian lists. -/
def bcarry : List Bool → List Bool → Bool → Bool
  | [], _, c => c
  | _ :: _, [], c => c
  | a :: as, b :: bs, c => bcarry as bs (carryBit a b c)

@[simp] theorem badd_nil (b : List Bool) (c : Bool) : badd [] b c = [] := rfl
@[simp] theorem bcarry_nil (b : List Bool) (c : Bool) : bcarry [] b c = c := rfl

@[simp] theorem length_badd (a b : List Bool) (c : Bool) :
    (badd a b c).length = min a.length b.length := by
  induction a generalizing b c with
  | nil => simp
  | cons a as ih =>
      cases b with
      | nil => simp [badd]
      | cons b bs => simp only [badd, List.length_cons, ih]; omega

/-- **Adder correctness.**  For equal-length lists, the ripple-carry sum bits
together with the carry-out recover the true sum `a + b + c`. -/
theorem badd_val (a b : List Bool) (c : Bool) (h : a.length = b.length) :
    bitsVal (badd a b c) + 2 ^ a.length * (bcarry a b c).toNat
      = bitsVal a + bitsVal b + c.toNat := by
  induction a generalizing b c with
  | nil =>
      cases b with
      | nil => simp
      | cons b bs => simp at h
  | cons a as ih =>
      cases b with
      | nil => simp at h
      | cons b bs =>
          have hlen : as.length = bs.length := by
            simpa using h
          have hih := ih bs (carryBit a b c) hlen
          have hbit := fullAdder_bit a b c
          have hpow : 2 ^ (as.length + 1) * (bcarry as bs (carryBit a b c)).toNat
              = 2 * (2 ^ as.length * (bcarry as bs (carryBit a b c)).toNat) := by
            rw [pow_succ]; ring
          simp only [badd, bcarry, bitsVal_cons, List.length_cons]
          omega

/-! ### Part 2 — the circuit-level ripple-carry adder

A little-endian number is a `List (Circuit n)` of bit circuits; `cadd` mirrors
`badd` gate-for-gate, so its evaluation is the Boolean adder on the evaluated
bits. -/

/-- Circuit computing a full-adder sum bit. -/
def Circuit.sumBit (C D E : Circuit n) : Circuit n := Circuit.xor (Circuit.xor C D) E

/-- Circuit computing a full-adder carry bit (majority of the three). -/
def Circuit.carryBit (C D E : Circuit n) : Circuit n :=
  ((C.and D).or (D.and E)).or (C.and E)

@[simp] theorem Circuit.eval_sumBit (C D E : Circuit n) (x : Fin n → Bool) :
    (Circuit.sumBit C D E).eval x = Barrington.sumBit (C.eval x) (D.eval x) (E.eval x) := by
  simp [Circuit.sumBit, Barrington.sumBit]

@[simp] theorem Circuit.eval_carryBit (C D E : Circuit n) (x : Fin n → Bool) :
    (Circuit.carryBit C D E).eval x = Barrington.carryBit (C.eval x) (D.eval x) (E.eval x) := by
  simp [Circuit.carryBit, Barrington.carryBit]

theorem Circuit.depth_carryBit_le (C D E : Circuit n) :
    (Circuit.carryBit C D E).depth ≤ max (max C.depth D.depth) E.depth + 3 := by
  simp only [Circuit.carryBit, Circuit.depth_or, Circuit.depth_and]
  omega

theorem Circuit.depth_sumBit_le (C D E : Circuit n) :
    (Circuit.sumBit C D E).depth ≤ max (max C.depth D.depth) E.depth + 6 := by
  simp only [Circuit.sumBit, Circuit.depth_xor]
  omega

/-- Ripple-carry adder on little-endian circuit-bit lists (length = `min`,
carry-out dropped). -/
def cadd : List (Circuit n) → List (Circuit n) → Circuit n → List (Circuit n)
  | [], _, _ => []
  | _ :: _, [], _ => []
  | C :: Cs, D :: Ds, carry =>
      Circuit.sumBit C D carry :: cadd Cs Ds (Circuit.carryBit C D carry)

/-- `cadd` evaluates to the Boolean adder `badd` on the evaluated bits. -/
theorem eval_cadd (A B : List (Circuit n)) (carry : Circuit n) (x : Fin n → Bool) :
    (cadd A B carry).map (fun c => c.eval x)
      = badd (A.map fun c => c.eval x) (B.map fun c => c.eval x) (carry.eval x) := by
  induction A generalizing B carry with
  | nil => simp [cadd]
  | cons C Cs ih =>
      cases B with
      | nil => simp [cadd, badd]
      | cons D Ds => simp [cadd, badd, ih]

/-- Depth of the adder: every output bit is within `3 · length + 3` of the
deepest input (the ripple carry chain). -/
theorem cadd_depth :
    ∀ (A B : List (Circuit n)) (carry : Circuit n) (M : ℕ),
      (∀ C ∈ A, C.depth ≤ M) → (∀ D ∈ B, D.depth ≤ M) → carry.depth ≤ M →
      ∀ s ∈ cadd A B carry, s.depth ≤ M + 3 * A.length + 3
  | [], _, _, _, _, _, _ => by simp [cadd]
  | _ :: _, [], _, _, _, _, _ => by simp [cadd]
  | C :: Cs, D :: Ds, carry, M, hA, hB, hcarry => by
      intro s hs
      have hC : C.depth ≤ M := hA C (by simp)
      have hD : D.depth ≤ M := hB D (by simp)
      simp only [cadd, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have hsb := Circuit.depth_sumBit_le C D carry
        simp only [List.length_cons]
        omega
      · have hnew : (Circuit.carryBit C D carry).depth ≤ M + 3 :=
          (Circuit.depth_carryBit_le C D carry).trans (by omega)
        have hCs : ∀ C' ∈ Cs, C'.depth ≤ M + 3 :=
          fun C' h => (hA C' (List.mem_cons_of_mem _ h)).trans (by omega)
        have hDs : ∀ D' ∈ Ds, D'.depth ≤ M + 3 :=
          fun D' h => (hB D' (List.mem_cons_of_mem _ h)).trans (by omega)
        have := cadd_depth Cs Ds (Circuit.carryBit C D carry) (M + 3) hCs hDs hnew s hs
        simp only [List.length_cons]
        omega

@[simp] theorem length_cadd (A B : List (Circuit n)) (carry : Circuit n) :
    (cadd A B carry).length = min A.length B.length := by
  induction A generalizing B carry with
  | nil => simp [cadd]
  | cons C Cs ih =>
      cases B with
      | nil => simp [cadd]
      | cons D Ds => simp only [cadd, List.length_cons, ih]; omega

/-! ### Part 3 — the counting tree

Fold `cadd` over the inputs with a balanced tree.  Each input becomes a `W`-bit
number; the tree adds them, and because the total (the true-bit count) is below
`2 ^ W` no partial sum overflows, so the dropped carry-outs are all `0` and the
tree value is exactly the count. -/

/-- Total value of a list of little-endian numbers under assignment `x`. -/
def bitsValList (x : Fin n → Bool) (l : List (List (Circuit n))) : ℕ :=
  (l.map fun v => bitsVal (v.map fun c => c.eval x)).sum

@[simp] theorem bitsValList_nil (x : Fin n → Bool) : bitsValList x [] = 0 := rfl

theorem bitsValList_append (x : Fin n → Bool) (A B : List (List (Circuit n))) :
    bitsValList x (A ++ B) = bitsValList x A + bitsValList x B := by
  simp [bitsValList, List.sum_append]

/-- Balanced adder tree over a length-`2 ^ k` list of `W`-bit numbers. -/
def addTree [NeZero n] (W : ℕ) : ℕ → List (List (Circuit n)) → List (Circuit n)
  | 0, [v] => v
  | 0, _ => List.replicate W Circuit.constFalse
  | k + 1, l =>
      cadd (addTree W k (l.take (2 ^ k))) (addTree W k (l.drop (2 ^ k)))
        Circuit.constFalse

theorem length_addTree [NeZero n] (W : ℕ) :
    ∀ (k : ℕ) (l : List (List (Circuit n))), (∀ v ∈ l, v.length = W) →
      (addTree W k l).length = W
  | 0, l, hv => by
      match l with
      | [v] => simpa [addTree] using hv v (by simp)
      | [] => simp [addTree]
      | _ :: _ :: _ => simp [addTree]
  | k + 1, l, hv => by
      rw [addTree, length_cadd,
        length_addTree W k _ (fun v hvm => hv v (List.take_subset _ _ hvm)),
        length_addTree W k _ (fun v hvm => hv v (List.drop_subset _ _ hvm))]
      simp

/-- **Counting-tree correctness.**  When no overflow occurs, the tree value is
exactly the total of the inputs. -/
theorem bitsVal_addTree [NeZero n] (W : ℕ) (x : Fin n → Bool) :
    ∀ (k : ℕ) (l : List (List (Circuit n))), l.length = 2 ^ k →
      (∀ v ∈ l, v.length = W) → bitsValList x l < 2 ^ W →
      bitsVal ((addTree W k l).map fun c => c.eval x) = bitsValList x l
  | 0, l, hl, _, _ => by
      match l, hl with
      | [v], _ => simp [addTree, bitsValList]
  | k + 1, l, hl, hv, hlt => by
      have hpow : (2 : ℕ) ^ k ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
      have hlenL : (l.take (2 ^ k)).length = 2 ^ k := by
        rw [List.length_take, hl]; exact min_eq_left hpow
      have hlenR : (l.drop (2 ^ k)).length = 2 ^ k := by
        rw [List.length_drop, hl, pow_succ]; omega
      have hvL : ∀ v ∈ l.take (2 ^ k), v.length = W :=
        fun v hvm => hv v (List.take_subset _ _ hvm)
      have hvR : ∀ v ∈ l.drop (2 ^ k), v.length = W :=
        fun v hvm => hv v (List.drop_subset _ _ hvm)
      have hsplit : bitsValList x l
          = bitsValList x (l.take (2 ^ k)) + bitsValList x (l.drop (2 ^ k)) := by
        conv_lhs => rw [← List.take_append_drop (2 ^ k) l]
        rw [bitsValList_append]
      have hltL : bitsValList x (l.take (2 ^ k)) < 2 ^ W := by omega
      have hltR : bitsValList x (l.drop (2 ^ k)) < 2 ^ W := by omega
      have ihL := bitsVal_addTree W x k (l.take (2 ^ k)) hlenL hvL hltL
      have ihR := bitsVal_addTree W x k (l.drop (2 ^ k)) hlenR hvR hltR
      have hmapL : ((addTree W k (l.take (2 ^ k))).map fun c => c.eval x).length = W := by
        rw [List.length_map, length_addTree W k _ hvL]
      have hmapR : ((addTree W k (l.drop (2 ^ k))).map fun c => c.eval x).length = W := by
        rw [List.length_map, length_addTree W k _ hvR]
      have hbv := badd_val ((addTree W k (l.take (2 ^ k))).map fun c => c.eval x)
        ((addTree W k (l.drop (2 ^ k))).map fun c => c.eval x) false (by rw [hmapL, hmapR])
      rw [hmapL, ihL, ihR] at hbv
      simp only [Bool.toNat_false, add_zero] at hbv
      rw [addTree, eval_cadd, Circuit.eval_constFalse]
      cases hc : bcarry ((addTree W k (l.take (2 ^ k))).map fun c => c.eval x)
          ((addTree W k (l.drop (2 ^ k))).map fun c => c.eval x) false with
      | false =>
          rw [hc] at hbv
          simp only [Bool.toNat_false, mul_zero, add_zero] at hbv
          omega
      | true =>
          rw [hc] at hbv
          simp only [Bool.toNat_true, mul_one] at hbv
          omega

/-- Depth of the counting tree: `k` levels each adding `3·W + 3` (one adder's
carry chain) above the leaf depth. -/
theorem depth_addTree [NeZero n] (W : ℕ) :
    ∀ (k : ℕ) (l : List (List (Circuit n))) (M : ℕ),
      (∀ v ∈ l, ∀ c ∈ v, c.depth ≤ M) → (∀ v ∈ l, v.length = W) → 2 ≤ M →
      ∀ c ∈ addTree W k l, c.depth ≤ M + k * (3 * W + 3)
  | 0, l, M, hM, _, h2 => by
      match l with
      | [v] =>
          intro c hc
          simp only [addTree] at hc
          simpa using hM v (by simp) c hc
      | [] =>
          intro c hc
          simp only [addTree] at hc
          rw [List.eq_of_mem_replicate hc, Circuit.depth_constFalse]
          omega
      | _ :: _ :: _ =>
          intro c hc
          simp only [addTree] at hc
          rw [List.eq_of_mem_replicate hc, Circuit.depth_constFalse]
          omega
  | k + 1, l, M, hM, hlen, h2 => by
      intro c hc
      rw [addTree] at hc
      have hMA := depth_addTree W k (l.take (2 ^ k)) M
        (fun v hvm => hM v (List.take_subset _ _ hvm))
        (fun v hvm => hlen v (List.take_subset _ _ hvm)) h2
      have hMB := depth_addTree W k (l.drop (2 ^ k)) M
        (fun v hvm => hM v (List.drop_subset _ _ hvm))
        (fun v hvm => hlen v (List.drop_subset _ _ hvm)) h2
      have hcarry : (Circuit.constFalse : Circuit n).depth ≤ M + k * (3 * W + 3) := by
        simp only [Circuit.depth_constFalse]; omega
      have hlenA : (addTree W k (l.take (2 ^ k))).length = W :=
        length_addTree W k _ (fun v hvm => hlen v (List.take_subset _ _ hvm))
      have hcd := cadd_depth (addTree W k (l.take (2 ^ k))) (addTree W k (l.drop (2 ^ k)))
        Circuit.constFalse (M + k * (3 * W + 3)) hMA hMB hcarry c hc
      rw [hlenA] at hcd
      have hexp : M + (k + 1) * (3 * W + 3) = M + k * (3 * W + 3) + 3 * W + 3 := by ring
      omega

/-! ### Part 4 — the Boolean carry-save compressor (3 → 2)

The ripple-carry adder above has depth linear in the width `W`, so a balanced
tree of them only reaches depth `O(log² n)`.  The carry-save trick instead
compresses **three** `W`-bit numbers into **two** in *constant* depth: apply a
full adder at every bit position simultaneously.  Position `i` produces a sum
bit (weight `2 ^ i`) and a carry bit (weight `2 ^ (i + 1)`); collecting the sum
bits gives one number and the carries, shifted up one position, give the other.
No carry ever propagates, so the depth per level is a constant.  The carry out
of the top position is dropped (tracked by `bcsTop`); it is `0` whenever the
total fits in `W` bits. -/

/-- Carry-save sum vector: the pointwise full-adder sum bits of three
equal-length little-endian numbers. -/
def bcsSum : List Bool → List Bool → List Bool → List Bool
  | a :: as, b :: bs, c :: cs => sumBit a b c :: bcsSum as bs cs
  | _, _, _ => []

/-- Carry-save carry vector, pre-shifted one position up: the head is the
shifted-in bit `p` (`false` at top level) and position `i + 1` holds the carry
out of position `i`.  The carry out of the last position is dropped. -/
def bcsCarry : Bool → List Bool → List Bool → List Bool → List Bool
  | p, a :: as, b :: bs, c :: cs => p :: bcsCarry (carryBit a b c) as bs cs
  | _, _, _, _ => []

/-- The carry dropped from the top of the carry-save compressor. -/
def bcsTop : Bool → List Bool → List Bool → List Bool → Bool
  | _, a :: as, b :: bs, c :: cs => bcsTop (carryBit a b c) as bs cs
  | p, _, _, _ => p

@[simp] theorem length_bcsSum : ∀ a b c : List Bool,
    (bcsSum a b c).length = min (min a.length b.length) c.length
  | [], _, _ => by simp [bcsSum]
  | _ :: _, [], _ => by simp [bcsSum]
  | _ :: _, _ :: _, [] => by simp [bcsSum]
  | a :: as, b :: bs, c :: cs => by
      simp only [bcsSum, List.length_cons, length_bcsSum as bs cs]
      omega

@[simp] theorem length_bcsCarry : ∀ (p : Bool) (a b c : List Bool),
    (bcsCarry p a b c).length = min (min a.length b.length) c.length
  | _, [], _, _ => by simp [bcsCarry]
  | _, _ :: _, [], _ => by simp [bcsCarry]
  | _, _ :: _, _ :: _, [] => by simp [bcsCarry]
  | p, a :: as, b :: bs, c :: cs => by
      simp only [bcsCarry, List.length_cons, length_bcsCarry (carryBit a b c) as bs cs]
      omega

/-- **Compressor correctness**, exactly: sum vector + carry vector + dropped
top carry (at weight `2 ^ W`) = the three inputs plus the shifted-in bit. -/
theorem bcsa_val : ∀ (p : Bool) (a b c : List Bool),
    a.length = b.length → b.length = c.length →
    bitsVal (bcsSum a b c) + bitsVal (bcsCarry p a b c)
        + 2 ^ a.length * (bcsTop p a b c).toNat
      = bitsVal a + bitsVal b + bitsVal c + p.toNat
  | p, [], b, c, hab, hbc => by
      cases b with
      | nil =>
          cases c with
          | nil => simp [bcsSum, bcsCarry, bcsTop]
          | cons _ _ => simp at hbc
      | cons _ _ => simp at hab
  | p, a :: as, b, c, hab, hbc => by
      cases b with
      | nil => simp at hab
      | cons b bs =>
          cases c with
          | nil => simp at hbc
          | cons c cs =>
              have hab' : as.length = bs.length := by simpa using hab
              have hbc' : bs.length = cs.length := by simpa using hbc
              have hih := bcsa_val (carryBit a b c) as bs cs hab' hbc'
              have hbit := fullAdder_bit a b c
              have hpow : 2 ^ (as.length + 1) * (bcsTop (carryBit a b c) as bs cs).toNat
                  = 2 * (2 ^ as.length * (bcsTop (carryBit a b c) as bs cs).toNat) := by
                rw [pow_succ]; ring
              simp only [bcsSum, bcsCarry, bcsTop, bitsVal_cons, List.length_cons]
              omega

/-- **No-overflow compressor correctness**: when the total fits in `W` bits the
dropped carry is `0`, so the two output numbers carry the exact total. -/
theorem bcsa_val_of_lt (a b c : List Bool) (hab : a.length = b.length)
    (hbc : b.length = c.length)
    (hlt : bitsVal a + bitsVal b + bitsVal c < 2 ^ a.length) :
    bitsVal (bcsSum a b c) + bitsVal (bcsCarry false a b c)
      = bitsVal a + bitsVal b + bitsVal c := by
  have h := bcsa_val false a b c hab hbc
  cases htop : bcsTop false a b c with
  | false =>
      rw [htop] at h
      simp only [Bool.toNat_false, mul_zero, add_zero] at h
      omega
  | true =>
      rw [htop] at h
      simp only [Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at h
      omega

/-! ### Part 5 — the circuit-level carry-save compressor

Mirror `bcsSum`/`bcsCarry` gate-for-gate.  Every output bit is a single full
adder on input bits, so one compression level adds only a **constant** (`≤ 6`)
to the depth — this is the whole reason majority lands in `NC¹`. -/

/-- Circuit-level carry-save sum vector. -/
def ccsSum : List (Circuit n) → List (Circuit n) → List (Circuit n) → List (Circuit n)
  | A :: As, B :: Bs, C :: Cs => Circuit.sumBit A B C :: ccsSum As Bs Cs
  | _, _, _ => []

/-- Circuit-level carry-save carry vector (`P` is the shifted-in bit circuit). -/
def ccsCarry : Circuit n → List (Circuit n) → List (Circuit n) → List (Circuit n) →
    List (Circuit n)
  | P, A :: As, B :: Bs, C :: Cs => P :: ccsCarry (Circuit.carryBit A B C) As Bs Cs
  | _, _, _, _ => []

theorem map_eval_ccsSum (x : Fin n → Bool) : ∀ A B C : List (Circuit n),
    (ccsSum A B C).map (fun s => s.eval x)
      = bcsSum (A.map fun s => s.eval x) (B.map fun s => s.eval x)
          (C.map fun s => s.eval x)
  | [], _, _ => by simp [ccsSum, bcsSum]
  | _ :: _, [], _ => by simp [ccsSum, bcsSum]
  | _ :: _, _ :: _, [] => by simp [ccsSum, bcsSum]
  | A :: As, B :: Bs, C :: Cs => by
      simp only [ccsSum, bcsSum, List.map_cons, Circuit.eval_sumBit,
        map_eval_ccsSum x As Bs Cs]

theorem map_eval_ccsCarry (x : Fin n → Bool) : ∀ (P : Circuit n) (A B C : List (Circuit n)),
    (ccsCarry P A B C).map (fun s => s.eval x)
      = bcsCarry (P.eval x) (A.map fun s => s.eval x) (B.map fun s => s.eval x)
          (C.map fun s => s.eval x)
  | _, [], _, _ => by simp [ccsCarry, bcsCarry]
  | _, _ :: _, [], _ => by simp [ccsCarry, bcsCarry]
  | _, _ :: _, _ :: _, [] => by simp [ccsCarry, bcsCarry]
  | P, A :: As, B :: Bs, C :: Cs => by
      simp only [ccsCarry, bcsCarry, List.map_cons,
        map_eval_ccsCarry x (Circuit.carryBit A B C) As Bs Cs, Circuit.eval_carryBit]

@[simp] theorem length_ccsSum : ∀ A B C : List (Circuit n),
    (ccsSum A B C).length = min (min A.length B.length) C.length
  | [], _, _ => by simp [ccsSum]
  | _ :: _, [], _ => by simp [ccsSum]
  | _ :: _, _ :: _, [] => by simp [ccsSum]
  | A :: As, B :: Bs, C :: Cs => by
      simp only [ccsSum, List.length_cons, length_ccsSum As Bs Cs]
      omega

@[simp] theorem length_ccsCarry : ∀ (P : Circuit n) (A B C : List (Circuit n)),
    (ccsCarry P A B C).length = min (min A.length B.length) C.length
  | _, [], _, _ => by simp [ccsCarry]
  | _, _ :: _, [], _ => by simp [ccsCarry]
  | _, _ :: _, _ :: _, [] => by simp [ccsCarry]
  | P, A :: As, B :: Bs, C :: Cs => by
      simp only [ccsCarry, List.length_cons,
        length_ccsCarry (Circuit.carryBit A B C) As Bs Cs]
      omega

/-- One compression level adds at most `6` to the depth of the sum bits. -/
theorem depth_ccsSum : ∀ (A B C : List (Circuit n)) (M : ℕ),
    (∀ s ∈ A, s.depth ≤ M) → (∀ s ∈ B, s.depth ≤ M) → (∀ s ∈ C, s.depth ≤ M) →
    ∀ s ∈ ccsSum A B C, s.depth ≤ M + 6
  | [], _, _, _, _, _, _ => by simp [ccsSum]
  | _ :: _, [], _, _, _, _, _ => by simp [ccsSum]
  | _ :: _, _ :: _, [], _, _, _, _ => by simp [ccsSum]
  | A :: As, B :: Bs, C :: Cs, M, hA, hB, hC => by
      intro s hs
      simp only [ccsSum, List.mem_cons] at hs
      rcases hs with rfl | hs
      · refine (Circuit.depth_sumBit_le A B C).trans ?_
        have h1 := hA A (by simp)
        have h2 := hB B (by simp)
        have h3 := hC C (by simp)
        omega
      · exact depth_ccsSum As Bs Cs M (fun u hu => hA u (by simp [hu]))
          (fun u hu => hB u (by simp [hu])) (fun u hu => hC u (by simp [hu])) s hs

/-- One compression level adds at most `3` to the depth of the carry bits. -/
theorem depth_ccsCarry : ∀ (P : Circuit n) (A B C : List (Circuit n)) (M : ℕ),
    (∀ s ∈ A, s.depth ≤ M) → (∀ s ∈ B, s.depth ≤ M) → (∀ s ∈ C, s.depth ≤ M) →
    P.depth ≤ M + 3 →
    ∀ s ∈ ccsCarry P A B C, s.depth ≤ M + 3
  | _, [], _, _, _, _, _, _, _ => by simp [ccsCarry]
  | _, _ :: _, [], _, _, _, _, _, _ => by simp [ccsCarry]
  | _, _ :: _, _ :: _, [], _, _, _, _, _ => by simp [ccsCarry]
  | P, A :: As, B :: Bs, C :: Cs, M, hA, hB, hC, hP => by
      intro s hs
      simp only [ccsCarry, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact hP
      · have hnew : (Circuit.carryBit A B C).depth ≤ M + 3 := by
          refine (Circuit.depth_carryBit_le A B C).trans ?_
          have h1 := hA A (by simp)
          have h2 := hB B (by simp)
          have h3 := hC C (by simp)
          omega
        exact depth_ccsCarry (Circuit.carryBit A B C) As Bs Cs M
          (fun u hu => hA u (by simp [hu])) (fun u hu => hB u (by simp [hu]))
          (fun u hu => hC u (by simp [hu])) hnew s hs

/-! ### Part 6 — one carry-save compression level over a list of numbers

Group the list of `W`-bit numbers into triples and compress each triple `3 → 2`
(leftover numbers pass through).  One level preserves the total value (when it
fits in `W` bits), keeps all widths at `W`, adds `≤ 6` to the depth, and shrinks
the list length `m` to `m - m / 3`. -/

@[simp] theorem bitsValList_cons (x : Fin n → Bool) (v : List (Circuit n))
    (l : List (List (Circuit n))) :
    bitsValList x (v :: l) = bitsVal (v.map fun c => c.eval x) + bitsValList x l := by
  simp [bitsValList]

/-- One carry-save compression level: each triple of numbers becomes two. -/
def csaStep [NeZero n] : List (List (Circuit n)) → List (List (Circuit n))
  | a :: b :: c :: rest =>
      ccsSum a b c :: ccsCarry Circuit.constFalse a b c :: csaStep rest
  | l => l

/-- The list length shrinks by a third (rounded down) at each level. -/
def shrink (m : ℕ) : ℕ := m - m / 3

@[simp] theorem length_csaStep [NeZero n] :
    ∀ l : List (List (Circuit n)), (csaStep l).length = shrink l.length
  | [] => by simp [csaStep, shrink]
  | [_] => by simp [csaStep, shrink]
  | [_, _] => by simp [csaStep, shrink]
  | a :: b :: c :: rest => by
      simp only [csaStep, List.length_cons, length_csaStep rest, shrink]
      omega

theorem csaStep_widths [NeZero n] (W : ℕ) :
    ∀ l : List (List (Circuit n)), (∀ v ∈ l, v.length = W) →
      ∀ v ∈ csaStep l, v.length = W
  | [], hv => by simp [csaStep]
  | [_], hv => by simpa [csaStep] using hv
  | [_, _], hv => by simpa [csaStep] using hv
  | a :: b :: c :: rest, hv => by
      intro v hvm
      simp only [csaStep, List.mem_cons] at hvm
      rcases hvm with rfl | rfl | hvm
      · rw [length_ccsSum, hv a (by simp), hv b (by simp), hv c (by simp)]
        simp
      · rw [length_ccsCarry, hv a (by simp), hv b (by simp), hv c (by simp)]
        simp
      · exact csaStep_widths W rest (fun u hu => hv u (by simp [hu])) v hvm

theorem csaStep_depth [NeZero n] :
    ∀ (l : List (List (Circuit n))) (M : ℕ), 2 ≤ M →
      (∀ v ∈ l, ∀ s ∈ v, s.depth ≤ M) →
      ∀ v ∈ csaStep l, ∀ s ∈ v, s.depth ≤ M + 6
  | [], _, _, hd => by
      intro v hv s hs
      exact (hd v (by simp [csaStep] at hv) s hs).trans (by omega)
  | [_], _, _, hd => by
      intro v hv s hs
      exact (hd v (by simpa [csaStep] using hv) s hs).trans (by omega)
  | [_, _], _, _, hd => by
      intro v hv s hs
      exact (hd v (by simpa [csaStep] using hv) s hs).trans (by omega)
  | a :: b :: c :: rest, M, h2, hd => by
      intro v hvm
      simp only [csaStep, List.mem_cons] at hvm
      have ha := hd a (by simp)
      have hb := hd b (by simp)
      have hc := hd c (by simp)
      rcases hvm with rfl | rfl | hvm
      · exact depth_ccsSum a b c M ha hb hc
      · intro s hs
        exact (depth_ccsCarry Circuit.constFalse a b c M ha hb hc
          (by rw [Circuit.depth_constFalse]; omega) s hs).trans (by omega)
      · exact csaStep_depth rest M h2 (fun u hu => hd u (by simp [hu])) v hvm

/-- **One level preserves the count** (whenever the total fits in `W` bits). -/
theorem bitsValList_csaStep [NeZero n] (W : ℕ) (x : Fin n → Bool) :
    ∀ l : List (List (Circuit n)), (∀ v ∈ l, v.length = W) →
      bitsValList x l < 2 ^ W → bitsValList x (csaStep l) = bitsValList x l
  | [], _, _ => by simp [csaStep]
  | [_], _, _ => by simp [csaStep]
  | [_, _], _, _ => by simp [csaStep]
  | a :: b :: c :: rest, hv, hlt => by
      have hla : (a.map fun s => s.eval x).length = W := by
        rw [List.length_map]; exact hv a (by simp)
      have hlb : (b.map fun s => s.eval x).length = W := by
        rw [List.length_map]; exact hv b (by simp)
      have hlc : (c.map fun s => s.eval x).length = W := by
        rw [List.length_map]; exact hv c (by simp)
      simp only [bitsValList_cons] at hlt
      have hkey := bcsa_val_of_lt (a.map fun s => s.eval x) (b.map fun s => s.eval x)
        (c.map fun s => s.eval x) (by rw [hla, hlb]) (by rw [hlb, hlc])
        (by rw [hla]; omega)
      have hrest : bitsValList x rest < 2 ^ W := by omega
      have ih := bitsValList_csaStep W x rest (fun u hu => hv u (by simp [hu])) hrest
      simp only [csaStep, bitsValList_cons, map_eval_ccsSum, map_eval_ccsCarry,
        Circuit.eval_constFalse, ih]
      omega

/-! ### Part 7 — iterating the compression down to two numbers

Each level maps a list of length `m` to length `shrink m = m - m / 3`, so
`2 * j + 2` levels take any list of length `≤ 2 ^ j + 2` down to length `≤ 2`
(two levels at least halve the length, up to the additive constant `2` that
`shrink` cannot go below).  All the per-level invariants iterate. -/

theorem shrink_shrink_le (m : ℕ) : shrink (shrink m) ≤ (m + 2) / 2 := by
  unfold shrink
  omega

theorem shrink_iter_le_three : ∀ (j m : ℕ), m ≤ 2 ^ j + 2 → shrink^[2 * j] m ≤ 3
  | 0, m, hm => by simpa using hm
  | j + 1, m, hm => by
      have hstep : shrink (shrink m) ≤ 2 ^ j + 2 := by
        have h1 := shrink_shrink_le m
        have h2 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
        omega
      have heq : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
      rw [heq, Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact shrink_iter_le_three j (shrink (shrink m)) hstep

theorem shrink_iter_le_two (j m : ℕ) (hm : m ≤ 2 ^ j + 2) :
    shrink^[2 * j + 2] m ≤ 2 := by
  have h3 := shrink_iter_le_three j m hm
  have heq : 2 * j + 2 = 2 + 2 * j := by ring
  rw [heq, Function.iterate_add_apply, Function.iterate_succ_apply,
    Function.iterate_succ_apply, Function.iterate_zero_apply]
  generalize shrink^[2 * j] m = v at h3 ⊢
  unfold shrink
  omega

@[simp] theorem length_csaIter [NeZero n] :
    ∀ (k : ℕ) (l : List (List (Circuit n))),
      (csaStep^[k] l).length = shrink^[k] l.length
  | 0, l => by simp
  | k + 1, l => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        length_csaIter k (csaStep l), length_csaStep]

theorem csaIter_widths [NeZero n] (W : ℕ) :
    ∀ (k : ℕ) (l : List (List (Circuit n))), (∀ v ∈ l, v.length = W) →
      ∀ v ∈ csaStep^[k] l, v.length = W
  | 0, l, hv => by simpa using hv
  | k + 1, l, hv => by
      rw [Function.iterate_succ_apply]
      exact csaIter_widths W k (csaStep l) (csaStep_widths W l hv)

theorem csaIter_depth [NeZero n] :
    ∀ (k : ℕ) (l : List (List (Circuit n))) (M : ℕ), 2 ≤ M →
      (∀ v ∈ l, ∀ s ∈ v, s.depth ≤ M) →
      ∀ v ∈ csaStep^[k] l, ∀ s ∈ v, s.depth ≤ M + 6 * k
  | 0, l, M, _, hd => by simpa using hd
  | k + 1, l, M, h2, hd => by
      rw [Function.iterate_succ_apply]
      intro v hv s hs
      have := csaIter_depth k (csaStep l) (M + 6) (by omega)
        (csaStep_depth l M h2 hd) v hv s hs
      omega

/-- **The iterated compression preserves the count.** -/
theorem bitsValList_csaIter [NeZero n] (W : ℕ) (x : Fin n → Bool) :
    ∀ (k : ℕ) (l : List (List (Circuit n))), (∀ v ∈ l, v.length = W) →
      bitsValList x l < 2 ^ W → bitsValList x (csaStep^[k] l) = bitsValList x l
  | 0, _, _, _ => by simp
  | k + 1, l, hv, hlt => by
      have hstep := bitsValList_csaStep W x l hv hlt
      rw [Function.iterate_succ_apply,
        bitsValList_csaIter W x k (csaStep l) (csaStep_widths W l hv)
          (by rw [hstep]; exact hlt), hstep]

/-! ### Part 8 — comparing a binary counter with a fixed threshold

`cge v t` decides `t ≤ value(v)` for a *fixed* number `t`, recursing on the
bits LSB-first: for even `t = 2u`, `2u ≤ b + 2V ↔ u ≤ V`; for odd `t = 2u + 1`,
`2u + 1 ≤ b + 2V ↔ (u + 1 ≤ V) ∨ (b ∧ u ≤ V)`.  Each bit adds `≤ 2` to the
depth.  (The two recursive calls double the *size* per bit, but tree circuits
of depth `O(log n)` are polynomial-size by construction, so only depth
matters — see `Circuit.size_lt_two_pow_depth`.) -/

/-- Circuit deciding `t ≤ bitsVal v` for a fixed threshold `t`. -/
def cge [NeZero n] : List (Circuit n) → ℕ → Circuit n
  | [], t => if t = 0 then Circuit.constTrue else Circuit.constFalse
  | C :: Cs, t =>
      if t % 2 = 0 then cge Cs (t / 2)
      else (cge Cs (t / 2 + 1)).or (C.and (cge Cs (t / 2)))

theorem eval_cge [NeZero n] : ∀ (v : List (Circuit n)) (t : ℕ) (x : Fin n → Bool),
    (cge v t).eval x = decide (t ≤ bitsVal (v.map fun c => c.eval x))
  | [], t, x => by
      by_cases ht : t = 0 <;> simp [cge, ht]
  | C :: Cs, t, x => by
      have hb : (C.eval x).toNat ≤ 1 := by cases C.eval x <;> simp
      by_cases ht : t % 2 = 0
      · simp only [cge, ht, if_true, eval_cge Cs (t / 2) x, List.map_cons, bitsVal_cons]
        rw [decide_eq_decide]
        omega
      · simp only [cge, ht, if_false, Circuit.eval_or, Circuit.eval_and,
          eval_cge Cs (t / 2 + 1) x, eval_cge Cs (t / 2) x, List.map_cons, bitsVal_cons]
        have hb1 : (C.eval x = true) ↔ ((C.eval x).toNat = 1) := by
          cases C.eval x <;> simp
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hb1]
        omega

theorem depth_cge_le [NeZero n] : ∀ (v : List (Circuit n)) (t M : ℕ), 2 ≤ M →
    (∀ C ∈ v, C.depth ≤ M) → (cge v t).depth ≤ M + 2 * v.length
  | [], t, M, h2, _ => by
      by_cases ht : t = 0 <;> simp [cge, ht] <;> omega
  | C :: Cs, t, M, h2, hv => by
      have hC : C.depth ≤ M := hv C (by simp)
      have h1 := depth_cge_le Cs (t / 2) M h2 fun D hD => hv D (List.mem_cons_of_mem _ hD)
      have h2' := depth_cge_le Cs (t / 2 + 1) M h2 fun D hD => hv D (List.mem_cons_of_mem _ hD)
      by_cases ht : t % 2 = 0
      · simp only [cge, ht, if_true, List.length_cons]
        omega
      · simp only [cge, ht, if_false, Circuit.depth_or, Circuit.depth_and,
          List.length_cons]
        omega

/-! ### Part 9 — the majority circuit

Assemble the pipeline for arity `n ≥ 1`, with `W := ⌊log₂ n⌋ + 1` (so that any
count `≤ n` fits in `W` bits):

1. each input bit becomes a `W`-bit number (`majLeaves`);
2. `2 W + 2` carry-save levels compress the `n` numbers to `≤ 2` (`majNums`),
   preserving the total, at constant depth per level;
3. the balanced adder tree at height `1` (from Part 3) ripple-carry adds the
   two survivors into one `W`-bit counter (`majSum`), depth `+ O(W)`;
4. `cge` compares the counter with `⌊n/2⌋ + 1` (`majCircuit`), depth `+ 2 W`.

Total depth `≤ 17 W + 17 = O(log n)`: majority is in `NC¹`, and Barrington's
theorem turns the circuit into a polynomial-length width-5 program. -/

/-- The number of `true` inputs. -/
def countOnes (n : ℕ) (x : Fin n → Bool) : ℕ := ((List.ofFn x).map Bool.toNat).sum

/-- The majority family: `true` iff *strictly more than half* the inputs are
`true` (so exact ties on even `n` are rejected). -/
def majorityFun (n : ℕ) (x : Fin n → Bool) : Bool := decide (n < 2 * countOnes n x)

theorem sum_map_toNat_le : ∀ l : List Bool, (l.map Bool.toNat).sum ≤ l.length
  | [] => by simp
  | b :: bs => by
      have hbs := sum_map_toNat_le bs
      have hb : b.toNat ≤ 1 := by cases b <;> simp
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem countOnes_le (n : ℕ) (x : Fin n → Bool) : countOnes n x ≤ n := by
  simpa [countOnes] using sum_map_toNat_le (List.ofFn x)

/-- `countOnes` is what it says it is. -/
theorem countOnes_eq_count (n : ℕ) (x : Fin n → Bool) :
    countOnes n x = (List.ofFn x).count true := by
  unfold countOnes
  generalize List.ofFn x = l
  induction l with
  | nil => simp
  | cons b bs ih =>
      cases b <;> simp [ih]
      omega

/-- The all-zeros `W`-bit number. -/
def zeroNum [NeZero n] (W : ℕ) : List (Circuit n) := List.replicate W Circuit.constFalse

@[simp] theorem length_zeroNum [NeZero n] (W : ℕ) : (zeroNum (n := n) W).length = W := by
  simp [zeroNum]

theorem bitsVal_replicate_false : ∀ m : ℕ, bitsVal (List.replicate m false) = 0
  | 0 => rfl
  | m + 1 => by
      rw [List.replicate_succ, bitsVal_cons, bitsVal_replicate_false m]
      rfl

@[simp] theorem bitsVal_zeroNum [NeZero n] (W : ℕ) (x : Fin n → Bool) :
    bitsVal ((zeroNum (n := n) W).map fun c => c.eval x) = 0 := by
  simp [zeroNum, List.map_replicate, bitsVal_replicate_false]

theorem bitsValList_replicate_zeroNum [NeZero n] (m W : ℕ) (x : Fin n → Bool) :
    bitsValList x (List.replicate m (zeroNum (n := n) W)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, bitsValList_cons, ih, bitsVal_zeroNum]

/-- One input bit as a `w + 1`-bit number: the input in the LSB, zeros above. -/
def inputNum [NeZero n] (w : ℕ) (i : Fin n) : List (Circuit n) :=
  Circuit.input i :: zeroNum w

/-- The `n` input bits, each as a `w + 1`-bit number. -/
def majLeaves [NeZero n] (w : ℕ) : List (List (Circuit n)) :=
  List.ofFn fun i : Fin n => inputNum w i

@[simp] theorem length_majLeaves [NeZero n] (w : ℕ) :
    (majLeaves (n := n) w).length = n := by
  simp [majLeaves]

theorem majLeaves_widths [NeZero n] (w : ℕ) :
    ∀ v ∈ majLeaves (n := n) w, v.length = w + 1 := by
  intro v hv
  rw [majLeaves, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  simp [inputNum]

theorem majLeaves_depths [NeZero n] (w : ℕ) :
    ∀ v ∈ majLeaves (n := n) w, ∀ s ∈ v, s.depth ≤ 2 := by
  intro v hv s hs
  rw [majLeaves, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  simp only [inputNum, zeroNum, List.mem_cons] at hs
  rcases hs with rfl | hs
  · simp
  · rw [List.eq_of_mem_replicate hs, Circuit.depth_constFalse]

/-- The total of the leaf numbers is the count of `true` inputs. -/
theorem bitsValList_majLeaves [NeZero n] (w : ℕ) (x : Fin n → Bool) :
    bitsValList x (majLeaves (n := n) w) = countOnes n x := by
  unfold bitsValList majLeaves countOnes
  rw [List.map_ofFn, List.map_ofFn]
  exact congrArg List.sum <| congrArg List.ofFn <| funext fun i => by
    simp [Function.comp, inputNum]

/-- Counter width: `⌊log₂ n⌋ + 1` bits hold any count `≤ n`. -/
def majW (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Number of carry-save levels: enough to compress `n` numbers down to `2`. -/
def majK (n : ℕ) : ℕ := 2 * majW n + 2

/-- The `≤ 2` numbers left after carry-save compression of the input bits. -/
def majNums (n : ℕ) [NeZero n] : List (List (Circuit n)) :=
  csaStep^[majK n] (majLeaves (Nat.log 2 n))

/-- The final `W`-bit counter: pad the survivors to exactly two numbers and
ripple-carry add them with the balanced adder tree at height `1`. -/
def majSum (n : ℕ) [NeZero n] : List (Circuit n) :=
  addTree (majW n) 1
    (majNums n ++ List.replicate (2 - (majNums n).length) (zeroNum (majW n)))

/-- The majority circuit: compare the counter with the threshold `⌊n/2⌋ + 1`. -/
def majCircuit (n : ℕ) [NeZero n] : Circuit n := cge (majSum n) (n / 2 + 1)

theorem length_majNums_le (n : ℕ) [NeZero n] : (majNums n).length ≤ 2 := by
  rw [majNums, length_csaIter, length_majLeaves]
  have h2 : n ≤ 2 ^ majW n + 2 := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    unfold majW
    omega
  simpa [majK] using shrink_iter_le_two (majW n) n h2

theorem majNums_widths (n : ℕ) [NeZero n] : ∀ v ∈ majNums n, v.length = majW n := by
  rw [majNums]
  apply csaIter_widths
  simpa [majW] using majLeaves_widths (n := n) (Nat.log 2 n)

theorem countOnes_lt_two_pow_majW (n : ℕ) (x : Fin n → Bool) :
    countOnes n x < 2 ^ majW n := by
  have h1 := countOnes_le n x
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  unfold majW
  omega

theorem length_majSum (n : ℕ) [NeZero n] : (majSum n).length = majW n := by
  rw [majSum]
  apply length_addTree
  intro v hv
  rw [List.mem_append] at hv
  rcases hv with hv | hv
  · exact majNums_widths n v hv
  · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hv
    simp

/-- **The counter counts.**  The `W`-bit number `majSum` evaluates to the
number of `true` inputs. -/
theorem bitsVal_majSum (n : ℕ) [NeZero n] (x : Fin n → Bool) :
    bitsVal ((majSum n).map fun c => c.eval x) = countOnes n x := by
  have hcount := countOnes_lt_two_pow_majW n x
  have hleafw : ∀ v ∈ majLeaves (n := n) (Nat.log 2 n), v.length = majW n := by
    simpa [majW] using majLeaves_widths (n := n) (Nat.log 2 n)
  have hleafval := bitsValList_majLeaves (n := n) (Nat.log 2 n) x
  have hval : bitsValList x (majNums n) = countOnes n x := by
    rw [majNums, bitsValList_csaIter (majW n) x (majK n) _ hleafw
      (by rw [hleafval]; exact hcount), hleafval]
  have hpad : bitsValList x (majNums n ++
      List.replicate (2 - (majNums n).length) (zeroNum (majW n))) = countOnes n x := by
    rw [bitsValList_append, bitsValList_replicate_zeroNum, hval, add_zero]
  have hlen2 : (majNums n ++
      List.replicate (2 - (majNums n).length) (zeroNum (n := n) (majW n))).length
        = 2 ^ 1 := by
    rw [List.length_append, List.length_replicate, pow_one]
    have := length_majNums_le n
    omega
  have hFw : ∀ v ∈ majNums n ++
      List.replicate (2 - (majNums n).length) (zeroNum (n := n) (majW n)),
      v.length = majW n := by
    intro v hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · exact majNums_widths n v hv
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hv
      simp
  rw [majSum, bitsVal_addTree (majW n) x 1 _ hlen2 hFw (by rw [hpad]; exact hcount), hpad]

theorem depth_majSum (n : ℕ) [NeZero n] :
    ∀ s ∈ majSum n, s.depth ≤ 15 * majW n + 17 := by
  intro s hs
  have hnums : ∀ v ∈ majNums n, ∀ s ∈ v, s.depth ≤ 2 + 6 * majK n := by
    rw [majNums]
    exact csaIter_depth (majK n) _ 2 (le_refl 2) (majLeaves_depths _)
  have hall : ∀ v ∈ majNums n ++
      List.replicate (2 - (majNums n).length) (zeroNum (n := n) (majW n)),
      ∀ s ∈ v, s.depth ≤ 2 + 6 * majK n := by
    intro v hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · exact hnums v hv
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hv
      intro s hs
      simp only [zeroNum] at hs
      rw [List.eq_of_mem_replicate hs, Circuit.depth_constFalse]
      omega
  have hFw : ∀ v ∈ majNums n ++
      List.replicate (2 - (majNums n).length) (zeroNum (n := n) (majW n)),
      v.length = majW n := by
    intro v hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · exact majNums_widths n v hv
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hv
      simp
  have h := depth_addTree (majW n) 1 _ (2 + 6 * majK n) hall hFw (by omega) s
    (by rw [majSum] at hs; exact hs)
  have hK : majK n = 2 * majW n + 2 := rfl
  omega

theorem eval_majCircuit (n : ℕ) [NeZero n] (x : Fin n → Bool) :
    (majCircuit n).eval x = majorityFun n x := by
  rw [majCircuit, eval_cge, bitsVal_majSum, majorityFun, decide_eq_decide]
  omega

theorem depth_majCircuit (n : ℕ) [NeZero n] :
    (majCircuit n).depth ≤ 17 * majW n + 17 := by
  rw [majCircuit]
  have h := depth_cge_le (majSum n) (n / 2 + 1) (15 * majW n + 17) (by omega)
    (depth_majSum n)
  rw [length_majSum] at h
  omega

/-- **Majority is in `NC¹`**: circuits of depth `≤ 34 (⌊log₂ n⌋ + 1)`. -/
theorem majority_mem_NC1 : InNC1 (fun n => majorityFun n) := by
  refine ⟨34, fun n hn => ?_⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  refine ⟨majCircuit n, fun x => eval_majCircuit n x, ?_⟩
  have h := depth_majCircuit n
  have hW : majW n = Nat.log 2 n + 1 := rfl
  omega

/-- **Majority is computed by polynomial-length width-5 permutation branching
programs** — the payoff of Barrington's theorem for a function that is *not*
obviously group-theoretic. -/
theorem majority_mem_PBP5 : InPBP5 (fun n => majorityFun n) :=
  majority_mem_NC1.inPBP5

end Barrington
