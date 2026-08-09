/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.BP
import Barrington.Circuit

/-!
# The hard direction: `NC¹ ⊆` width-5 poly-length branching programs

By induction on a circuit `C` we build, for every 5-cycle `σ`, a program that
`σ`-computes `C.eval` with length at most `4 ^ C.depth`:

* **input `i`** — the single instruction `⟨i, 1, σ⟩`.
* **not** — take the subprogram for the child at cycle `σ⁻¹` and absorb a
  constant `σ` into its head instruction (`Program.mulLeft`, length-free on
  nonempty programs — and the invariant `1 ≤ length` is carried through the
  induction precisely to keep NOT free).
* **and** — take subprograms `P` at `alpha` and `Q` at `beta`, form the
  commutator gadget `P ++ Q ++ P.inv ++ Q.inv`, which `⁅alpha,beta⁆`-computes
  the conjunction, then conjugate the whole program to renormalize the 5-cycle
  `⁅alpha,beta⁆` to `σ`.  Length quadruples.
* **or** — De Morgan: children at `alpha⁻¹`/`beta⁻¹`, two free NOTs, the AND
  gadget, a conjugation to `σ⁻¹`, and a final free NOT.  Length quadruples.

The length recurrence is therefore `1, L, 4L`, giving `length ≤ 4 ^ depth` on
the nose, and a depth-`O(log n)` circuit yields a polynomial-length program.
-/

namespace Barrington

open scoped commutatorElement

variable {n : ℕ}

private theorem four_pow_le_max (dC dD : ℕ) :
    2 * 4 ^ dC + 2 * 4 ^ dD ≤ 4 ^ (max dC dD + 1) := by
  have hC : (4 : ℕ) ^ dC ≤ 4 ^ max dC dD :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have hD : (4 : ℕ) ^ dD ≤ 4 ^ max dC dD :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have : (4 : ℕ) ^ (max dC dD + 1) = 4 ^ max dC dD * 4 := pow_succ 4 _
  omega

/-- **Barrington, hard direction (per gate).**  Every circuit is `σ`-computed,
for every 5-cycle `σ`, by a width-5 permutation branching program of length at
most `4 ^ depth`. -/
theorem Circuit.exists_gComputes [NeZero n] (C : Circuit n) :
    ∀ σ : S5, IsFiveCycle σ →
      ∃ P : Program n, P.gComputes C.eval σ ∧
        1 ≤ P.length ∧ P.length ≤ 4 ^ C.depth := by
  induction C with
  | input i =>
      intro σ _
      refine ⟨[⟨i, 1, σ⟩], fun x => ?_, by simp, by simp⟩
      simp [Program.eval, Instr.eval]
  | not C ih =>
      intro σ hσ
      obtain ⟨P, hP, hP1, hPlen⟩ := ih σ⁻¹ hσ.inv
      have hnot := hP.not
      rw [inv_inv] at hnot
      refine ⟨Program.mulLeft σ P, fun x => by simpa using hnot x, ?_, ?_⟩
      · simp
      · rw [Program.length_mulLeft, Nat.max_eq_right hP1, depth_not]
        exact hPlen.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  | and C D ihC ihD =>
      intro σ hσ
      obtain ⟨P, hP, hP1, hPlen⟩ := ihC alpha isFiveCycle_alpha
      obtain ⟨Q, hQ, hQ1, hQlen⟩ := ihD beta isFiveCycle_beta
      obtain ⟨γ, hγ⟩ := isFiveCycle_commutator.exists_conj hσ
      have hand := (hP.and hQ).conj γ
      rw [hγ] at hand
      refine ⟨Program.conj γ (P ++ Q ++ P.inv ++ Q.inv),
        fun x => by simpa using hand x, ?_, ?_⟩
      · simp only [Program.length_conj, List.length_append, Program.length_inv]
        omega
      · simp only [Program.length_conj, List.length_append, Program.length_inv,
          depth_and]
        have := four_pow_le_max C.depth D.depth
        omega
  | or C D ihC ihD =>
      intro σ hσ
      obtain ⟨P, hP, hP1, hPlen⟩ := ihC alpha⁻¹ isFiveCycle_alpha.inv
      obtain ⟨Q, hQ, hQ1, hQlen⟩ := ihD beta⁻¹ isFiveCycle_beta.inv
      have hP' := hP.not
      have hQ' := hQ.not
      rw [inv_inv] at hP' hQ'
      obtain ⟨γ, hγ⟩ := isFiveCycle_commutator.exists_conj hσ.inv
      have hand := (hP'.and hQ').conj γ
      rw [hγ] at hand
      have hfin := hand.not
      rw [inv_inv] at hfin
      refine ⟨Program.mulLeft σ (Program.conj γ
        (Program.mulLeft alpha P ++ Program.mulLeft beta Q ++
          (Program.mulLeft alpha P).inv ++ (Program.mulLeft beta Q).inv)),
        fun x => ?_, ?_, ?_⟩
      · have := hfin x
        simpa [Bool.not_and, Bool.not_not] using this
      · simp
      · rw [Program.length_mulLeft]
        simp only [Program.length_conj, List.length_append, Program.length_inv,
          Program.length_mulLeft, depth_or]
        have h4 := four_pow_le_max C.depth D.depth
        have hp1 : (4:ℕ) ^ (max C.depth D.depth + 1) ≥ 1 := Nat.one_le_two_pow.trans
          (Nat.pow_le_pow_left (by norm_num) _)
        omega

/-- **Barrington, hard direction.**  Every circuit of depth `d` is computed (in
the accept-iff-product-is-a-designated-5-cycle sense) by a width-5 permutation
branching program of length at most `4 ^ d`. -/
theorem Circuit.exists_computes [NeZero n] (C : Circuit n) :
    ∃ P : Program n, P.computes C.eval ∧ P.length ≤ 4 ^ C.depth := by
  obtain ⟨P, hP, -, hlen⟩ := C.exists_gComputes alpha isFiveCycle_alpha
  exact ⟨P, ⟨alpha, isFiveCycle_alpha, hP⟩, hlen⟩

end Barrington
