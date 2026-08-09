/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.Hard
import Barrington.Easy

/-!
# Barrington's theorem

**Barrington's theorem** (non-uniform version): a family of Boolean functions
is computable by fan-in-2 Boolean circuits of depth `O(log n)` (`NC¹`) iff it
is computable by width-5 permutation branching programs of polynomial length.

* `InNC1 F` — for each arity `n ≥ 1` there is a circuit for `F n` of depth at
  most `c * (log₂ n + 1)`.  Circuits here are trees, so logarithmic depth
  already implies polynomial size (`Circuit.size_lt_two_pow_depth`); this is
  the standard non-uniform `NC¹` (any DAG circuit unfolds to a tree of the
  same depth).
* `InPBP5 F` — for each arity `n ≥ 1` there is a width-5 permutation branching
  program computing `F n` (product is a designated 5-cycle on accept, the
  identity on reject) of length at most `c * n ^ k`.
* `barrington_theorem : InNC1 F ↔ InPBP5 F`.

Arity `0` is excluded on both sides: a width-5 permutation branching program on
`0` variables always evaluates to a fixed permutation, so it cannot accept
(a 5-cycle) on one input and reject (the identity) on none — the constant-true
function on `0` variables is computable by no such program.  This is the usual
convention in the literature, where `n ≥ 1` throughout.

Uniformity is deliberately out of scope: as is standard for this theorem, we
prove the non-uniform statement (a family of circuits against a family of
programs, with no machine generating them).
-/

namespace Barrington

/-- A family of Boolean functions, one for each input arity. -/
def FunFamily : Type := ∀ n : ℕ, (Fin n → Bool) → Bool

/-- Non-uniform `NC¹`: circuits of depth `O(log n)` (fan-in 2; tree circuits,
so polynomial size is automatic). -/
def InNC1 (F : FunFamily) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, 0 < n → ∃ C : Circuit n,
    (∀ x, C.eval x = F n x) ∧ C.depth ≤ c * (Nat.log 2 n + 1)

/-- Computability by polynomial-length width-5 permutation branching
programs. -/
def InPBP5 (F : FunFamily) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, 0 < n → ∃ P : Program n,
    P.computes (F n) ∧ P.length ≤ c * n ^ k

/-- The hard direction, at the family level: `NC¹` functions have polynomial-
length width-5 permutation branching programs (length `≤ 4 ^ depth ≤ 2^{2c}·n^{2c}`). -/
theorem InNC1.inPBP5 {F : FunFamily} (h : InNC1 F) : InPBP5 F := by
  obtain ⟨c, hc⟩ := h
  refine ⟨2 ^ (2 * c), 2 * c, fun n hn => ?_⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, hCF, hCd⟩ := hc n hn
  obtain ⟨P, hPc, hPlen⟩ := C.exists_computes
  refine ⟨P, hPc.congr hCF, ?_⟩
  calc P.length ≤ 4 ^ C.depth := hPlen
    _ ≤ 4 ^ (c * (Nat.log 2 n + 1)) :=
        Nat.pow_le_pow_right (by norm_num) hCd
    _ = 2 ^ (2 * c + Nat.log 2 n * (2 * c)) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
        congr 1
        ring
    _ = 2 ^ (2 * c) * (2 ^ Nat.log 2 n) ^ (2 * c) := by
        rw [pow_add]
        ring
    _ ≤ 2 ^ (2 * c) * n ^ (2 * c) :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn.ne') _)

/-- The easy direction, at the family level: functions with polynomial-length
width-5 permutation branching programs are in `NC¹`. -/
theorem InPBP5.inNC1 {F : FunFamily} (h : InPBP5 F) : InNC1 F := by
  obtain ⟨c, k, hc⟩ := h
  refine ⟨122 * (c + 1 + k) + 2, fun n hn => ?_⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨P, ⟨σ, hσ, hg⟩, hPlen⟩ := hc n hn
  obtain ⟨C, hCF, hCd⟩ := Program.exists_circuit hσ hg
  refine ⟨C, hCF, ?_⟩
  set L := Nat.log 2 n with hL
  have hn2 : n ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hmax : max P.length 1 ≤ 2 ^ (c + 1 + k * (L + 1)) := by
    have h1 : P.length ≤ (c + 1) * n ^ k :=
      hPlen.trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have h2 : (c + 1) * n ^ k ≤ 2 ^ (c + 1) * (2 ^ (L + 1)) ^ k :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hn2 k)
    have h3 : 2 ^ (c + 1) * (2 ^ (L + 1)) ^ k = 2 ^ (c + 1 + k * (L + 1)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    exact max_le (h1.trans (h2.trans_eq h3)) Nat.one_le_two_pow
  have hclog : Nat.clog 2 (max P.length 1) ≤ c + 1 + k * (L + 1) :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr hmax
  refine hCd.trans ?_
  calc 122 * Nat.clog 2 (max P.length 1) + 2
      ≤ 122 * (c + 1 + k * (L + 1)) + 2 := by omega
    _ = 122 * (c + 1) + 122 * k * (L + 1) + 2 := by ring
    _ ≤ 122 * (c + 1) * (L + 1) + 122 * k * (L + 1) + 2 * (L + 1) := by
        have e1 : 122 * (c + 1) * (L + 1) = 122 * (c + 1) + 122 * (c + 1) * L := by
          ring
        have e2 : 2 * (L + 1) = 2 + 2 * L := by ring
        omega
    _ = (122 * (c + 1 + k) + 2) * (L + 1) := by ring

/-- **Barrington's theorem** (non-uniform): a family of Boolean functions is in
`NC¹` iff it is computed by a family of width-5 permutation branching programs
of polynomial length. -/
theorem barrington_theorem (F : FunFamily) : InNC1 F ↔ InPBP5 F :=
  ⟨InNC1.inPBP5, InPBP5.inNC1⟩

end Barrington
