/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.Parity

/-!
# `NC¹` is closed under the Boolean connectives

`InNC1` is a condition on circuit depth, so combining two `NC¹` families with a
single top gate keeps the depth logarithmic: negation adds `1`, `and`/`or` add
`1`, and `xor` adds `3` (`Circuit.xor` expands to three gate levels).  The class
constant only grows by a bounded amount, so the result is again `NC¹`.

* `InNC1.not`, `InNC1.and`, `InNC1.or`, `InNC1.xor` — the connective calculus.

Each lifts to `InPBP5` for free through Barrington's theorem
(`InNC1.inPBP5`), e.g. `(hF.and hG).inPBP5`.  Together with `parity_mem_NC1`
this shows the class is a genuine Boolean algebra of families, not a single
example.
-/

namespace Barrington

/-- `NC¹` is closed under pointwise negation: negating adds one gate. -/
theorem InNC1.not {F : FunFamily} (hF : InNC1 F) :
    InNC1 (fun n x => !(F n x)) := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨c + 1, fun n hn => ?_⟩
  obtain ⟨C, hCe, hCd⟩ := hc n hn
  refine ⟨C.not, fun x => by simp [hCe], ?_⟩
  rw [Circuit.depth_not]
  have hexp : (c + 1) * (Nat.log 2 n + 1)
      = c * (Nat.log 2 n + 1) + (Nat.log 2 n + 1) := by ring
  have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  omega

/-- `NC¹` is closed under pointwise conjunction: the two circuits sit under one
`and` gate, so the depth is `max + 1`. -/
theorem InNC1.and {F G : FunFamily} (hF : InNC1 F) (hG : InNC1 G) :
    InNC1 (fun n x => F n x && G n x) := by
  obtain ⟨cF, hcF⟩ := hF
  obtain ⟨cG, hcG⟩ := hG
  refine ⟨max cF cG + 1, fun n hn => ?_⟩
  obtain ⟨CF, hCFe, hCFd⟩ := hcF n hn
  obtain ⟨CG, hCGe, hCGd⟩ := hcG n hn
  refine ⟨CF.and CG, fun x => by simp [hCFe, hCGe], ?_⟩
  rw [Circuit.depth_and]
  have hF' : CF.depth ≤ max cF cG * (Nat.log 2 n + 1) :=
    hCFd.trans (Nat.mul_le_mul_right _ (le_max_left cF cG))
  have hG' : CG.depth ≤ max cF cG * (Nat.log 2 n + 1) :=
    hCGd.trans (Nat.mul_le_mul_right _ (le_max_right cF cG))
  have hexp : (max cF cG + 1) * (Nat.log 2 n + 1)
      = max cF cG * (Nat.log 2 n + 1) + (Nat.log 2 n + 1) := by ring
  have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  omega

/-- `NC¹` is closed under pointwise disjunction. -/
theorem InNC1.or {F G : FunFamily} (hF : InNC1 F) (hG : InNC1 G) :
    InNC1 (fun n x => F n x || G n x) := by
  obtain ⟨cF, hcF⟩ := hF
  obtain ⟨cG, hcG⟩ := hG
  refine ⟨max cF cG + 1, fun n hn => ?_⟩
  obtain ⟨CF, hCFe, hCFd⟩ := hcF n hn
  obtain ⟨CG, hCGe, hCGd⟩ := hcG n hn
  refine ⟨CF.or CG, fun x => by simp [hCFe, hCGe], ?_⟩
  rw [Circuit.depth_or]
  have hF' : CF.depth ≤ max cF cG * (Nat.log 2 n + 1) :=
    hCFd.trans (Nat.mul_le_mul_right _ (le_max_left cF cG))
  have hG' : CG.depth ≤ max cF cG * (Nat.log 2 n + 1) :=
    hCGd.trans (Nat.mul_le_mul_right _ (le_max_right cF cG))
  have hexp : (max cF cG + 1) * (Nat.log 2 n + 1)
      = max cF cG * (Nat.log 2 n + 1) + (Nat.log 2 n + 1) := by ring
  have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  omega

/-- `NC¹` is closed under pointwise XOR: `Circuit.xor` costs three gate levels,
so the class constant grows by `3`. -/
theorem InNC1.xor {F G : FunFamily} (hF : InNC1 F) (hG : InNC1 G) :
    InNC1 (fun n x => xor (F n x) (G n x)) := by
  obtain ⟨cF, hcF⟩ := hF
  obtain ⟨cG, hcG⟩ := hG
  refine ⟨max cF cG + 3, fun n hn => ?_⟩
  obtain ⟨CF, hCFe, hCFd⟩ := hcF n hn
  obtain ⟨CG, hCGe, hCGd⟩ := hcG n hn
  refine ⟨Circuit.xor CF CG, fun x => by simp [Circuit.eval_xor, hCFe, hCGe], ?_⟩
  rw [Circuit.depth_xor]
  have hF' : CF.depth ≤ max cF cG * (Nat.log 2 n + 1) :=
    hCFd.trans (Nat.mul_le_mul_right _ (le_max_left cF cG))
  have hG' : CG.depth ≤ max cF cG * (Nat.log 2 n + 1) :=
    hCGd.trans (Nat.mul_le_mul_right _ (le_max_right cF cG))
  have hexp : (max cF cG + 3) * (Nat.log 2 n + 1)
      = max cF cG * (Nat.log 2 n + 1) + 3 * (Nat.log 2 n + 1) := by ring
  have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  omega

end Barrington
