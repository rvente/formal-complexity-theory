import Mathlib.Tactic.Abel
import Playground.FuzzyLogic

/-!
# The operator algebra of vector logic

Three groups of results, all dimension-free over a `TruthPair`:

**The logic plane.** `P = s sᵀ + n nᵀ` is the orthogonal projector onto
`span {s, n}`. Every connective absorbs `P` on both sides (`P C = C`,
`C (P ⊗ P) = C`, …): the entire logic factors through a 2-plane, which is
the formal reason vector logic embeds unchanged into a space of any
dimension — e.g. a word-embedding space, with `P` selecting the logic plane.

**Sheffer stroke.** `Nand = N C` and the other connectives are recovered
from it: `C = N Nand`, `D = Nand (N ⊗ N)`, `L = Nand (1 ⊗ N)`. Note what is
*missing*: `¬p = p ↑ p` needs the copy map `u ↦ u ⊗ u`, which is quadratic,
not linear — no matrix performs duplication (the linear-logic / no-cloning
boundary shows up concretely). Universality here means: every dyadic
connective is a product of `Nand` and *linear* wiring.

**Rigidity.** A dyadic matrix supported on the logic plane is completely
determined by its four truth-table values (`dyadic_repr`, `dyadic_ext`):
the connective matrices are the *unique* plane-supported solutions of their
truth tables (`eq_C_of_truth_table`).
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix Kronecker

/-- Kronecker product of outer products is the outer product of the
Kronecker products. -/
lemma kronecker_vecMulVec {α β γ δ : Type*} (a : α → ℝ) (c : γ → ℝ)
    (b : β → ℝ) (d : δ → ℝ) :
    vecMulVec a c ⊗ₖ vecMulVec b d = vecMulVec (kron a b) (kron c d) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kroneckerMap_apply, vecMulVec_apply, kron]
  ring

namespace TruthPair

variable {ι : Type*} [Fintype ι] (T : TruthPair ι)

/-! ## The projector onto the logic plane -/

/-- The orthogonal projector onto `span {s, n}`. -/
def P : Matrix ι ι ℝ := vecMulVec T.s T.s + vecMulVec T.n T.n

@[simp] theorem P_s : T.P *ᵥ T.s = T.s := by
  simp [P, add_mulVec, outer_mulVec]

@[simp] theorem P_n : T.P *ᵥ T.n = T.n := by
  simp [P, add_mulVec, outer_mulVec]

@[simp] theorem s_vecMul_P : T.s ᵥ* T.P = T.s := by
  simp [P, vecMul_add, vecMul_vecMulVec]

@[simp] theorem n_vecMul_P : T.n ᵥ* T.P = T.n := by
  simp [P, vecMul_add, vecMul_vecMulVec]

theorem P_mul_P : T.P * T.P = T.P := by
  simp [P, Matrix.mul_add, mul_vecMulVec, add_mulVec, outer_mulVec]

/-- `N²` is exactly the plane projector. -/
theorem N_sq : T.N * T.N = T.P := T.N_mul_N

theorem P_mul_N : T.P * T.N = T.N := by
  simp [N, Matrix.mul_add, mul_vecMulVec]

theorem P_mul_C : T.P * T.C = T.C := by
  simp [C, Matrix.mul_add, mul_vecMulVec]

theorem P_mul_D : T.P * T.D = T.D := by
  simp [D, Matrix.mul_add, mul_vecMulVec]

theorem P_mul_L : T.P * T.L = T.L := by
  simp [L, Matrix.mul_add, mul_vecMulVec]

theorem C_mul_PP : T.C * (T.P ⊗ₖ T.P) = T.C := by
  simp [C, Matrix.add_mul, vecMulVec_mul, kron_vecMul_kronecker]

theorem D_mul_PP : T.D * (T.P ⊗ₖ T.P) = T.D := by
  simp [D, Matrix.add_mul, vecMulVec_mul, kron_vecMul_kronecker]

theorem L_mul_PP : T.L * (T.P ⊗ₖ T.P) = T.L := by
  simp [L, Matrix.add_mul, vecMulVec_mul, kron_vecMul_kronecker]

/-! ## Sheffer stroke, exclusive or, equivalence -/

/-- NAND (Sheffer stroke). -/
def Nand : Matrix ι (ι × ι) ℝ :=
  vecMulVec T.n (kron T.s T.s) + vecMulVec T.s (kron T.s T.n) +
    vecMulVec T.s (kron T.n T.s) + vecMulVec T.s (kron T.n T.n)

/-- Exclusive or. -/
def X : Matrix ι (ι × ι) ℝ :=
  vecMulVec T.n (kron T.s T.s) + vecMulVec T.s (kron T.s T.n) +
    vecMulVec T.s (kron T.n T.s) + vecMulVec T.n (kron T.n T.n)

/-- Equivalence (biconditional). -/
def E : Matrix ι (ι × ι) ℝ :=
  vecMulVec T.s (kron T.s T.s) + vecMulVec T.n (kron T.s T.n) +
    vecMulVec T.n (kron T.n T.s) + vecMulVec T.s (kron T.n T.n)

@[simp] theorem Nand_ss : T.Nand *ᵥ kron T.s T.s = T.n := by
  simp [Nand, add_mulVec, outer_mulVec]

@[simp] theorem Nand_sn : T.Nand *ᵥ kron T.s T.n = T.s := by
  simp [Nand, add_mulVec, outer_mulVec]

@[simp] theorem Nand_ns : T.Nand *ᵥ kron T.n T.s = T.s := by
  simp [Nand, add_mulVec, outer_mulVec]

@[simp] theorem Nand_nn : T.Nand *ᵥ kron T.n T.n = T.s := by
  simp [Nand, add_mulVec, outer_mulVec]

@[simp] theorem X_ss : T.X *ᵥ kron T.s T.s = T.n := by
  simp [X, add_mulVec, outer_mulVec]

@[simp] theorem X_sn : T.X *ᵥ kron T.s T.n = T.s := by
  simp [X, add_mulVec, outer_mulVec]

@[simp] theorem X_ns : T.X *ᵥ kron T.n T.s = T.s := by
  simp [X, add_mulVec, outer_mulVec]

@[simp] theorem X_nn : T.X *ᵥ kron T.n T.n = T.n := by
  simp [X, add_mulVec, outer_mulVec]

@[simp] theorem E_ss : T.E *ᵥ kron T.s T.s = T.s := by
  simp [E, add_mulVec, outer_mulVec]

@[simp] theorem E_sn : T.E *ᵥ kron T.s T.n = T.n := by
  simp [E, add_mulVec, outer_mulVec]

@[simp] theorem E_ns : T.E *ᵥ kron T.n T.s = T.n := by
  simp [E, add_mulVec, outer_mulVec]

@[simp] theorem E_nn : T.E *ᵥ kron T.n T.n = T.s := by
  simp [E, add_mulVec, outer_mulVec]

/-! ## Universality of the Sheffer stroke -/

/-- NAND is negated conjunction, as matrices. -/
theorem Nand_eq : T.Nand = T.N * T.C := by
  simp only [Nand, C, Matrix.mul_add, mul_vecMulVec, N_s, N_n]

/-- Equivalence is negated exclusive-or, as matrices. -/
theorem E_eq : T.E = T.N * T.X := by
  simp only [E, X, Matrix.mul_add, mul_vecMulVec, N_s, N_n]

/-- Conjunction from NAND: `p ∧ q = ¬(p ↑ q)`. -/
theorem C_eq_N_Nand : T.C = T.N * T.Nand := by
  rw [Nand_eq, ← Matrix.mul_assoc, N_sq, P_mul_C]

/-- Disjunction from NAND: `p ∨ q = ¬p ↑ ¬q`. -/
theorem D_eq_Nand : T.D = T.Nand * (T.N ⊗ₖ T.N) := by
  rw [Nand_eq]; exact T.deMorgan_matrix

/-- Implication from NAND: `p → q = p ↑ ¬q`. -/
theorem L_eq_Nand [DecidableEq ι] :
    T.L = T.Nand * ((1 : Matrix ι ι ℝ) ⊗ₖ T.N) := by
  simp only [L, Nand, Matrix.add_mul, vecMulVec_mul, kron_vecMul_kronecker,
    Matrix.vecMul_one, s_vecMul_N, n_vecMul_N]
  abel

/-! ## Fuzzy semantics of the new connectives -/

@[simp] theorem Nand_graded (p q : ℝ) :
    T.Nand *ᵥ kron (T.graded p) (T.graded q) = T.graded (1 - p * q) := by
  simp only [graded, kron_add_left, kron_add_right, kron_smul_left,
    kron_smul_right, mulVec_add, mulVec_smul, Nand_ss, Nand_sn, Nand_ns,
    Nand_nn]
  module

@[simp] theorem X_graded (p q : ℝ) :
    T.X *ᵥ kron (T.graded p) (T.graded q) = T.graded (p + q - 2 * (p * q)) := by
  simp only [graded, kron_add_left, kron_add_right, kron_smul_left,
    kron_smul_right, mulVec_add, mulVec_smul, X_ss, X_sn, X_ns, X_nn]
  module

@[simp] theorem E_graded (p q : ℝ) :
    T.E *ᵥ kron (T.graded p) (T.graded q) =
      T.graded (1 - p - q + 2 * (p * q)) := by
  simp only [graded, kron_add_left, kron_add_right, kron_smul_left,
    kron_smul_right, mulVec_add, mulVec_smul, E_ss, E_sn, E_ns, E_nn]
  module

/-! ## Rigidity: truth tables determine plane-supported matrices -/

theorem PP_expand : T.P ⊗ₖ T.P =
    vecMulVec (kron T.s T.s) (kron T.s T.s) +
      vecMulVec (kron T.s T.n) (kron T.s T.n) +
      vecMulVec (kron T.n T.s) (kron T.n T.s) +
      vecMulVec (kron T.n T.n) (kron T.n T.n) := by
  simp only [P, add_kronecker, kronecker_add, kronecker_vecMulVec]
  abel

/-- A dyadic matrix supported on the logic plane is the sum of outer
products of its truth-table values. -/
theorem dyadic_repr (M : Matrix ι (ι × ι) ℝ) (h : M * (T.P ⊗ₖ T.P) = M) :
    M = vecMulVec (M *ᵥ kron T.s T.s) (kron T.s T.s) +
      vecMulVec (M *ᵥ kron T.s T.n) (kron T.s T.n) +
      vecMulVec (M *ᵥ kron T.n T.s) (kron T.n T.s) +
      vecMulVec (M *ᵥ kron T.n T.n) (kron T.n T.n) := by
  conv_lhs => rw [← h, PP_expand]
  simp only [Matrix.mul_add, mul_vecMulVec]

/-- Two plane-supported dyadic matrices with the same truth table are
equal. -/
theorem dyadic_ext {M₁ M₂ : Matrix ι (ι × ι) ℝ}
    (h₁ : M₁ * (T.P ⊗ₖ T.P) = M₁) (h₂ : M₂ * (T.P ⊗ₖ T.P) = M₂)
    (hss : M₁ *ᵥ kron T.s T.s = M₂ *ᵥ kron T.s T.s)
    (hsn : M₁ *ᵥ kron T.s T.n = M₂ *ᵥ kron T.s T.n)
    (hns : M₁ *ᵥ kron T.n T.s = M₂ *ᵥ kron T.n T.s)
    (hnn : M₁ *ᵥ kron T.n T.n = M₂ *ᵥ kron T.n T.n) : M₁ = M₂ := by
  rw [T.dyadic_repr M₁ h₁, T.dyadic_repr M₂ h₂, hss, hsn, hns, hnn]

/-- The conjunction matrix is the unique plane-supported solution of the
AND truth table. -/
theorem eq_C_of_truth_table (M : Matrix ι (ι × ι) ℝ)
    (h : M * (T.P ⊗ₖ T.P) = M)
    (hss : M *ᵥ kron T.s T.s = T.s) (hsn : M *ᵥ kron T.s T.n = T.n)
    (hns : M *ᵥ kron T.n T.s = T.n) (hnn : M *ᵥ kron T.n T.n = T.n) :
    M = T.C :=
  T.dyadic_ext h T.C_mul_PP (hss.trans T.C_ss.symm) (hsn.trans T.C_sn.symm)
    (hns.trans T.C_ns.symm) (hnn.trans T.C_nn.symm)

/-! ## Tautologies as computations -/

/-- Modus ponens: `(p ∧ (p → q)) → q` evaluates to true on all crisp
inputs. -/
example (u v : ι → ℝ) (hu : T.IsTruth u) (hv : T.IsTruth v) :
    T.L *ᵥ kron (T.C *ᵥ kron u (T.L *ᵥ kron u v)) v = T.s := by
  rcases hu with h | h <;> rcases hv with h' | h' <;> subst h <;> subst h' <;>
    simp

/-- The law of excluded middle in NAND form: `p ↑ ¬p` is true on all crisp
inputs. -/
example (u : ι → ℝ) (hu : T.IsTruth u) :
    T.Nand *ᵥ kron u (T.N *ᵥ u) = T.s := by
  rcases hu with h | h <;> subst h <;> simp

end TruthPair

end VectorLogic
