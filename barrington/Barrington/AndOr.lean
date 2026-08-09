/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.TreeFold

/-!
# The `n`-ary AND and OR families are in `NC¹` (and hence in width-5 PBPs)

Two more instances of the generic balanced tree fold
(`Barrington/TreeFold.lean`), alongside parity:

* `andFold` — the Boolean monoid `(&&, true)` with combinator `Circuit.and`
  (depth `+1`) and constant-true padding; folds to
  `andFun n x = x₀ ∧ x₁ ∧ ⋯ ∧ x_{n-1}`.
* `orFold` — the Boolean monoid `(||, false)` with combinator `Circuit.or`
  (depth `+1`) and constant-false padding; folds to
  `orFun n x = x₀ ∨ x₁ ∨ ⋯ ∨ x_{n-1}`.

Each has depth `⌈log₂ n⌉ + 2 ≤ 3 * (log₂ n + 1)`, giving `and_mem_NC1` /
`or_mem_NC1` and, via Barrington's theorem, `and_mem_PBP5` / `or_mem_PBP5`.
-/

namespace Barrington

/-! ### The `n`-ary AND family -/

/-- The conjunction of the `n` inputs: `x₀ ∧ x₁ ∧ ⋯ ∧ x_{n-1}`. -/
def andFun (n : ℕ) : (Fin n → Bool) → Bool :=
  fun x => (List.ofFn x).foldr (· && ·) true

/-- AND as a `GateFold`: the Boolean monoid `(&&, true)`, realized by
`Circuit.and` (depth `+1`), padded with `constTrue`. -/
def andFold (n : ℕ) [NeZero n] : GateFold n where
  op := (· && ·)
  e := true
  comb := Circuit.and
  pad := Circuit.constTrue
  d := 1
  assoc := by decide
  left_id := by decide
  right_id := by decide
  eval_comb := Circuit.eval_and
  depth_comb := fun C D => (Circuit.depth_and C D).le
  eval_pad := Circuit.eval_constTrue
  depth_pad := Circuit.depth_constTrue.le

/-- **The `n`-ary AND family is in `NC¹`**, with depth
`⌈log₂ n⌉ + 2 ≤ 3 * (log₂ n + 1)`. -/
theorem and_mem_NC1 : InNC1 (fun n => andFun n) := by
  refine ⟨3, fun n hn => ?_⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, hCe, hCd⟩ := (andFold n).exists_circuit
  refine ⟨C, fun x => ?_, ?_⟩
  · rw [hCe]; rfl
  · have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr
        (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have hd : (andFold n).d = 1 := rfl
    rw [hd] at hCd
    omega

/-- **The `n`-ary AND family has polynomial-length width-5 PBPs.** -/
theorem and_mem_PBP5 : InPBP5 (fun n => andFun n) :=
  and_mem_NC1.inPBP5

/-! ### The `n`-ary OR family -/

/-- The disjunction of the `n` inputs: `x₀ ∨ x₁ ∨ ⋯ ∨ x_{n-1}`. -/
def orFun (n : ℕ) : (Fin n → Bool) → Bool :=
  fun x => (List.ofFn x).foldr (· || ·) false

/-- OR as a `GateFold`: the Boolean monoid `(||, false)`, realized by
`Circuit.or` (depth `+1`), padded with `constFalse`. -/
def orFold (n : ℕ) [NeZero n] : GateFold n where
  op := (· || ·)
  e := false
  comb := Circuit.or
  pad := Circuit.constFalse
  d := 1
  assoc := by decide
  left_id := by decide
  right_id := by decide
  eval_comb := Circuit.eval_or
  depth_comb := fun C D => (Circuit.depth_or C D).le
  eval_pad := Circuit.eval_constFalse
  depth_pad := Circuit.depth_constFalse.le

/-- **The `n`-ary OR family is in `NC¹`**, with depth
`⌈log₂ n⌉ + 2 ≤ 3 * (log₂ n + 1)`. -/
theorem or_mem_NC1 : InNC1 (fun n => orFun n) := by
  refine ⟨3, fun n hn => ?_⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, hCe, hCd⟩ := (orFold n).exists_circuit
  refine ⟨C, fun x => ?_, ?_⟩
  · rw [hCe]; rfl
  · have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr
        (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have hd : (orFold n).d = 1 := rfl
    rw [hd] at hCd
    omega

/-- **The `n`-ary OR family has polynomial-length width-5 PBPs.** -/
theorem or_mem_PBP5 : InPBP5 (fun n => orFun n) :=
  or_mem_NC1.inPBP5

end Barrington
