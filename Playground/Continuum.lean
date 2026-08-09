import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Playground.FuzzyLogic

/-!
# The truth continuum as a geometric object

Sharpens the fuzzy layer: `graded` is injective (degrees are faithfully
represented, recoverable by projection), the unit interval is closed under
all four fuzzy operations (so restricting degrees to `[0,1]` is consistent),
and the image of `[0,1]` under `graded` is exactly the segment from `n` to
`s` — the truth continuum is literally the line segment joining falsehood
to truth inside the logic plane.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix

/-! ## The unit interval is closed under the fuzzy operations -/

theorem neg_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 - p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [hp.2], by linarith [hp.1]⟩

theorem tnorm_mem_Icc {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : p * q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hp.1 hq.1, by nlinarith [hp.1, hp.2, hq.1, hq.2]⟩

theorem probSum_mem_Icc {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : p + q - p * q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hp.1, hp.2, hq.1, hq.2], by nlinarith [hp.1, hp.2, hq.1, hq.2]⟩

theorem reichenbach_mem_Icc {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : 1 - p + p * q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hp.1, hp.2, hq.1, hq.2], by nlinarith [hp.1, hp.2, hq.1, hq.2]⟩

namespace TruthPair

variable {ι : Type*} [Fintype ι] (T : TruthPair ι)

/-! ## Degrees are faithfully represented -/

/-- Distinct degrees give distinct truth vectors; with `s_dot_graded`,
degree and vector determine each other. -/
theorem graded_injective : Function.Injective T.graded := by
  intro p q h
  simpa using congrArg (fun v => T.s ⬝ᵥ v) h

/-! ## The continuum is the segment from `n` to `s` -/

/-- The graded truth values of degrees in `[0,1]` are exactly the segment
joining falsehood to truth. -/
theorem graded_image_Icc :
    T.graded '' Set.Icc (0 : ℝ) 1 = segment ℝ T.n T.s := by
  rw [segment_eq_image]
  exact Set.image_congr fun p _ => by simp [graded, add_comm]

end TruthPair

end VectorLogic
