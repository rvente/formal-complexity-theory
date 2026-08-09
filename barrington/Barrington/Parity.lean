/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.TreeFold

/-!
# Parity is in `NC¹` (and hence in width-5 PBPs)

The **parity family** `parityFun n x = x₀ ⊕ x₁ ⊕ ⋯ ⊕ x_{n-1}` is the canonical
`NC¹` function.  It is the `n`-ary fold of XOR, so it is a direct instance of the
generic balanced tree fold (`Barrington/TreeFold.lean`): the `GateFold` `xorFold`
packages XOR as the Boolean group `(xor, false)` with the fan-in-2 circuit
`Circuit.xor` (depth increment `3`) and constant-false padding.

`GateFold.exists_circuit` then hands back a depth-`3 * ⌈log₂ n⌉ + 2` circuit,
giving `parity_mem_NC1 : InNC1 (fun n => parityFun n)` (depth `≤ 5 * (log₂ n + 1)`)
and, via Barrington's theorem (`InNC1.inPBP5`), the payoff corollary
`parity_mem_PBP5`: parity is computed by polynomial-length width-5 permutation
branching programs.
-/

namespace Barrington

/-- The parity of the `n` inputs: `x₀ ⊕ x₁ ⊕ ⋯ ⊕ x_{n-1}`. -/
def parityFun (n : ℕ) : (Fin n → Bool) → Bool :=
  fun x => (List.ofFn x).foldr xor false

/-- XOR as a `GateFold`: the Boolean group `(xor, false)`, realized by the
fan-in-2 circuit `Circuit.xor` (depth `+3`), padded with `constFalse`. -/
def xorFold (n : ℕ) [NeZero n] : GateFold n where
  op := xor
  e := false
  comb := Circuit.xor
  pad := Circuit.constFalse
  d := 3
  assoc := by decide
  left_id := by decide
  right_id := by decide
  eval_comb := Circuit.eval_xor
  depth_comb := fun C D => (Circuit.depth_xor C D).le
  eval_pad := Circuit.eval_constFalse
  depth_pad := Circuit.depth_constFalse.le

/-- **Parity is in `NC¹`.**  The balanced XOR tree has depth
`3 * ⌈log₂ n⌉ + 2 ≤ 5 * (log₂ n + 1)`. -/
theorem parity_mem_NC1 : InNC1 (fun n => parityFun n) := by
  refine ⟨5, fun n hn => ?_⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, hCe, hCd⟩ := (xorFold n).exists_circuit
  refine ⟨C, fun x => ?_, ?_⟩
  · rw [hCe]; rfl
  · have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr
        (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have hd : (xorFold n).d = 3 := rfl
    rw [hd] at hCd
    omega

/-- **Parity is computed by polynomial-length width-5 permutation branching
programs**, via Barrington's theorem applied to `parity_mem_NC1`. -/
theorem parity_mem_PBP5 : InPBP5 (fun n => parityFun n) :=
  parity_mem_NC1.inPBP5

end Barrington
