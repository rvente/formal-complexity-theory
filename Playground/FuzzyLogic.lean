import Mathlib.Tactic.Module
import Playground.TruthPair

/-!
# Many-valued (fuzzy) vector logic

Mizraji's scalar extension: graded truth values are convex combinations
`graded p = p • s + (1 - p) • n`. Because the connective matrices act
linearly, the *same* matrices that compute the crisp truth tables compute
product t-norm fuzzy logic on the continuum:

* `N (graded p) = graded (1 - p)` — standard negation
* `C (graded p ⊗ graded q) = graded (p * q)` — product t-norm
* `D (graded p ⊗ graded q) = graded (p + q - p*q)` — probabilistic sum
* `L (graded p ⊗ graded q) = graded (1 - p + p*q)` — Reichenbach implication

Nothing new is postulated: these are theorems about the crisp matrices,
driven entirely by bilinearity and the truth tables. Reading the degree back
out is the projection `⟨s, graded p⟩ = p`.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix Kronecker

/-! ## Bilinearity of the vector Kronecker product -/

variable {α β : Type*}

lemma kron_add_left (u₁ u₂ : α → ℝ) (v : β → ℝ) :
    kron (u₁ + u₂) v = kron u₁ v + kron u₂ v := by
  ext p; simp [kron, add_mul]

lemma kron_add_right (u : α → ℝ) (v₁ v₂ : β → ℝ) :
    kron u (v₁ + v₂) = kron u v₁ + kron u v₂ := by
  ext p; simp [kron, mul_add]

lemma kron_smul_left (r : ℝ) (u : α → ℝ) (v : β → ℝ) :
    kron (r • u) v = r • kron u v := by
  ext p; simp [kron, mul_assoc]

lemma kron_smul_right (r : ℝ) (u : α → ℝ) (v : β → ℝ) :
    kron u (r • v) = r • kron u v := by
  ext p; simp [kron, mul_left_comm]

namespace TruthPair

variable {ι : Type*} [Fintype ι] (T : TruthPair ι)

/-- The graded truth vector of degree `p`: `p • s + (1 - p) • n`.
`graded 1 = s` is crisp truth, `graded 0 = n` crisp falsehood. -/
def graded (p : ℝ) : ι → ℝ := p • T.s + (1 - p) • T.n

@[simp] lemma graded_one : T.graded 1 = T.s := by
  simp [graded]

@[simp] lemma graded_zero : T.graded 0 = T.n := by
  simp [graded]

/-- Projection onto `s` reads the degree back out. -/
@[simp] lemma s_dot_graded (p : ℝ) : T.s ⬝ᵥ T.graded p = p := by
  simp [graded, dotProduct_add, dotProduct_smul]

/-! ## The connectives compute product t-norm fuzzy logic -/

/-- Fuzzy negation: `1 - p`. -/
@[simp] theorem N_graded (p : ℝ) : T.N *ᵥ T.graded p = T.graded (1 - p) := by
  simp only [graded, mulVec_add, mulVec_smul, N_s, N_n]
  module

/-- Fuzzy conjunction is the product t-norm: `p * q`. -/
@[simp] theorem C_graded (p q : ℝ) :
    T.C *ᵥ kron (T.graded p) (T.graded q) = T.graded (p * q) := by
  simp only [graded, kron_add_left, kron_add_right, kron_smul_left,
    kron_smul_right, mulVec_add, mulVec_smul, C_ss, C_sn, C_ns, C_nn]
  module

/-- Fuzzy disjunction is the probabilistic sum: `p + q - p*q`. -/
@[simp] theorem D_graded (p q : ℝ) :
    T.D *ᵥ kron (T.graded p) (T.graded q) = T.graded (p + q - p * q) := by
  simp only [graded, kron_add_left, kron_add_right, kron_smul_left,
    kron_smul_right, mulVec_add, mulVec_smul, D_ss, D_sn, D_ns, D_nn]
  module

/-- Fuzzy implication is Reichenbach's: `1 - p + p*q`. -/
@[simp] theorem L_graded (p q : ℝ) :
    T.L *ᵥ kron (T.graded p) (T.graded q) = T.graded (1 - p + p * q) := by
  simp only [graded, kron_add_left, kron_add_right, kron_smul_left,
    kron_smul_right, mulVec_add, mulVec_smul, L_ss, L_sn, L_ns, L_nn]
  module

/-! ## Laws on the continuum -/

/-- Double negation holds on the whole continuum, not just at the crisp
endpoints: `N²` is the projector onto `span {s, n}` and every graded vector
lives there. -/
theorem N_N_graded (p : ℝ) : T.N *ᵥ (T.N *ᵥ T.graded p) = T.graded p := by
  rw [N_graded, N_graded]
  congr 1
  ring

/-- De Morgan on the continuum: `1 - p*q = (1-p) + (1-q) - (1-p)*(1-q)`. -/
theorem deMorgan_graded (p q : ℝ) :
    T.N *ᵥ (T.C *ᵥ kron (T.graded p) (T.graded q)) =
      T.D *ᵥ kron (T.graded (1 - p)) (T.graded (1 - q)) := by
  rw [C_graded, N_graded, D_graded]
  congr 1
  ring

/-- Implication agrees with "not-p or q" on the continuum. -/
theorem impl_graded (p q : ℝ) :
    T.L *ᵥ kron (T.graded p) (T.graded q) =
      T.D *ᵥ kron (T.graded (1 - p)) (T.graded q) := by
  rw [L_graded, D_graded]
  congr 1
  ring

/-- Scalar readout of fuzzy conjunction: the degree of `p ∧ q` is `p * q`. -/
example (p q : ℝ) :
    T.s ⬝ᵥ (T.C *ᵥ kron (T.graded p) (T.graded q)) = p * q := by
  simp

end TruthPair

end VectorLogic
