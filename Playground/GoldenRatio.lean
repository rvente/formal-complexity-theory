import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Playground.OperatorAlgebra

/-!
# Self-referential NAND and the golden ratio

Feeding a truth degree to both inputs of NAND gives the iteration
`p ↦ 1 - p²` on the truth continuum (`self_nand_graded`). Its behavior:

* On crisp values it is the liar's oscillation: `0 ↔ 1` is a 2-cycle
  (`nandStep_zero`, `nandStep_one`) — matching `Nand_ss`/`Nand_nn` at the
  vector level.
* The unique fixed point in `[0,1]` is the golden ratio conjugate
  `1/φ = (√5 - 1)/2` (`nandStep_goldFix`, `nandStep_fixed_unique`): the one
  self-consistent truth value of `p ↑ p = p`.
* But that equilibrium is *repelling*: two iteration steps never move you
  closer to `1/φ` (`two_step_repels`), and move you strictly away from it
  everywhere except at the fixed point and the crisp endpoints
  (`two_step_repels_strict`). The exact expansion identity is
  `two_step_identity`.

So in the dynamics of self-referential NAND, the paradoxical oscillation is
stable and the consistent golden truth value is unstable.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix

/-- One step of self-referential NAND on truth degrees: `p ↑ p = 1 - p²`. -/
def nandStep (p : ℝ) : ℝ := 1 - p * p

/-- The golden ratio conjugate `1/φ = (√5 - 1)/2`. -/
noncomputable def goldFix : ℝ := (Real.sqrt 5 - 1) / 2

theorem goldFix_sq : goldFix ^ 2 + goldFix - 1 = 0 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  unfold goldFix
  linear_combination h5 / 4

theorem goldFix_pos : 0 < goldFix := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  unfold goldFix
  nlinarith [Real.sqrt_nonneg 5]

theorem goldFix_lt_one : goldFix < 1 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  unfold goldFix
  nlinarith [Real.sqrt_nonneg 5]

theorem goldFix_mem : goldFix ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨goldFix_pos.le, goldFix_lt_one.le⟩

/-! ## The liar's 2-cycle and the golden fixed point -/

@[simp] theorem nandStep_zero : nandStep 0 = 1 := by norm_num [nandStep]

@[simp] theorem nandStep_one : nandStep 1 = 0 := by norm_num [nandStep]

theorem nandStep_goldFix : nandStep goldFix = goldFix := by
  unfold nandStep
  linear_combination -goldFix_sq

/-- `1/φ` is the only fixed point in `[0,1]`. -/
theorem nandStep_fixed_unique {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : nandStep p = p) : p = goldFix := by
  unfold nandStep at h
  have key : (p - goldFix) * (p + goldFix + 1) = 0 := by
    linear_combination -h - goldFix_sq
  rcases mul_eq_zero.mp key with h0 | h0
  · linarith
  · exact absurd h0
      (by linarith [goldFix_pos, hp.1] : (0 : ℝ) < p + goldFix + 1).ne'

/-! ## The golden equilibrium is repelling -/

/-- Exact two-step expansion around the fixed point. -/
theorem two_step_identity (p : ℝ) :
    nandStep (nandStep p) - goldFix
      = (1 - p ^ 2 + goldFix) * ((p + goldFix) * (p - goldFix)) := by
  unfold nandStep
  linear_combination (goldFix - p ^ 2) * goldFix_sq

/-- Two NAND steps never move a truth degree closer to the golden fixed
point. -/
theorem two_step_repels {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |p - goldFix| ≤ |nandStep (nandStep p) - goldFix| := by
  rw [two_step_identity, abs_mul, abs_mul]
  have ha : (0 : ℝ) ≤ 1 - p ^ 2 + goldFix := by nlinarith [hp.1, hp.2, goldFix_pos]
  have hb : (0 : ℝ) ≤ p + goldFix := by linarith [hp.1, goldFix_pos]
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hprod : (0 : ℝ) ≤ p * (1 - p) * (1 + p + goldFix) :=
    mul_nonneg (mul_nonneg hp.1 (by linarith [hp.2]))
      (by linarith [hp.1, goldFix_pos])
  have key : 1 ≤ (1 - p ^ 2 + goldFix) * (p + goldFix) := by
    nlinarith [hprod, goldFix_sq]
  nlinarith [mul_le_mul_of_nonneg_right key (abs_nonneg (p - goldFix)),
    abs_nonneg (p - goldFix)]

/-- Strictly away, everywhere except the fixed point and the crisp
endpoints of the liar's cycle. -/
theorem two_step_repels_strict {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hne : p ≠ goldFix) :
    |p - goldFix| < |nandStep (nandStep p) - goldFix| := by
  rw [two_step_identity, abs_mul, abs_mul]
  have ha : (0 : ℝ) ≤ 1 - p ^ 2 + goldFix := by nlinarith [hp0, hp1, goldFix_pos]
  have hb : (0 : ℝ) ≤ p + goldFix := by linarith [hp0, goldFix_pos]
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hprod : (0 : ℝ) < p * (1 - p) * (1 + p + goldFix) :=
    mul_pos (mul_pos hp0 (by linarith)) (by linarith [goldFix_pos])
  have key : 1 < (1 - p ^ 2 + goldFix) * (p + goldFix) := by
    nlinarith [hprod, goldFix_sq]
  have habs : (0 : ℝ) < |p - goldFix| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith [mul_lt_mul_of_pos_right key habs]

/-! ## The dynamics lives on the truth segment -/

/-- Self-NAND at the vector level is exactly `nandStep` on degrees. -/
theorem self_nand_graded {ι : Type*} [Fintype ι] (T : TruthPair ι) (p : ℝ) :
    T.Nand *ᵥ kron (T.graded p) (T.graded p) = T.graded (nandStep p) := by
  unfold nandStep
  exact T.Nand_graded p p

/-- The golden truth vector is fixed by self-NAND. -/
theorem self_nand_goldFix {ι : Type*} [Fintype ι] (T : TruthPair ι) :
    T.Nand *ᵥ kron (T.graded goldFix) (T.graded goldFix)
      = T.graded goldFix := by
  rw [self_nand_graded, nandStep_goldFix]

end VectorLogic
