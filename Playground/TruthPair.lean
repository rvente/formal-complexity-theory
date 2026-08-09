import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Playground.VectorLogic

/-!
# Vector logic over an arbitrary orthonormal truth pair

Generalizes `Playground.VectorLogic` from `ℝ²` to any finite index type:
a `TruthPair ι` is a pair of orthonormal vectors `s`, `n` in `ι → ℝ`, and
every connective, truth table, and law is derived from orthonormality alone.

The one law that does *not* survive the generalization is `N * N = 1`:
in general `N² = s sᵀ + n nᵀ` is the orthogonal projector onto
`span {s, n}`, which is the identity exactly when the ambient space is
two-dimensional. Double negation still holds pointwise on truth vectors.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix Kronecker

/-! ## More generic outer-product and Kronecker infrastructure -/

/-- A row vector times an outer product collapses to a scaled row:
`u (w vᵀ) = ⟨u, w⟩ vᵀ`. -/
lemma vecMul_vecMulVec {m k : Type*} [Fintype m] (u w : m → ℝ) (v : k → ℝ) :
    u ᵥ* vecMulVec w v = (u ⬝ᵥ w) • v := by
  ext j
  simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An outer product times a matrix: `(w vᵀ) M = w (vᵀ M)`. -/
lemma vecMulVec_mul {m k o : Type*} [Fintype k] (w : m → ℝ) (v : k → ℝ)
    (M : Matrix k o ℝ) :
    vecMulVec w v * M = vecMulVec w (v ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- A matrix times an outer product: `M (w vᵀ) = (M w) vᵀ`. -/
lemma mul_vecMulVec {m k o : Type*} [Fintype k] (M : Matrix m k ℝ)
    (w : k → ℝ) (v : o → ℝ) :
    M * vecMulVec w v = vecMulVec (M *ᵥ w) v := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Mixed-product property for row vectors:
`(u ⊗ v) (A ⊗ B) = (u A) ⊗ (v B)`. -/
lemma kron_vecMul_kronecker {α β γ δ : Type*} [Fintype α] [Fintype γ]
    (u : α → ℝ) (v : γ → ℝ) (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) :
    kron u v ᵥ* (A ⊗ₖ B) = kron (u ᵥ* A) (v ᵥ* B) := by
  ext ⟨i, j⟩
  simp only [vecMul, dotProduct, kron, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-! ## Truth pairs -/

/-- An orthonormal pair of truth vectors in `ι → ℝ`: `s` plays "true",
`n` plays "false". -/
structure TruthPair (ι : Type*) [Fintype ι] where
  s : ι → ℝ
  n : ι → ℝ
  s_dot_s : s ⬝ᵥ s = 1
  n_dot_n : n ⬝ᵥ n = 1
  s_dot_n : s ⬝ᵥ n = 0

attribute [simp] TruthPair.s_dot_s TruthPair.n_dot_n TruthPair.s_dot_n

namespace TruthPair

variable {ι : Type*} [Fintype ι] (T : TruthPair ι)

@[simp] lemma n_dot_s : T.n ⬝ᵥ T.s = 0 := by
  rw [dotProduct_comm]; exact T.s_dot_n

/-- A vector is a truth value of `T` if it is `T.s` or `T.n`. -/
def IsTruth (v : ι → ℝ) : Prop := v = T.s ∨ v = T.n

/-! ### The connective matrices -/

/-- Negation, `N = n sᵀ + s nᵀ`. -/
def N : Matrix ι ι ℝ := vecMulVec T.n T.s + vecMulVec T.s T.n

/-- Conjunction. -/
def C : Matrix ι (ι × ι) ℝ :=
  vecMulVec T.s (kron T.s T.s) + vecMulVec T.n (kron T.s T.n) +
    vecMulVec T.n (kron T.n T.s) + vecMulVec T.n (kron T.n T.n)

/-- Disjunction. -/
def D : Matrix ι (ι × ι) ℝ :=
  vecMulVec T.s (kron T.s T.s) + vecMulVec T.s (kron T.s T.n) +
    vecMulVec T.s (kron T.n T.s) + vecMulVec T.n (kron T.n T.n)

/-- Material implication. -/
def L : Matrix ι (ι × ι) ℝ :=
  vecMulVec T.s (kron T.s T.s) + vecMulVec T.n (kron T.s T.n) +
    vecMulVec T.s (kron T.n T.s) + vecMulVec T.s (kron T.n T.n)

/-! ### Truth tables -/

@[simp] theorem N_s : T.N *ᵥ T.s = T.n := by
  simp [N, add_mulVec, outer_mulVec]

@[simp] theorem N_n : T.N *ᵥ T.n = T.s := by
  simp [N, add_mulVec, outer_mulVec]

@[simp] theorem C_ss : T.C *ᵥ kron T.s T.s = T.s := by
  simp [C, add_mulVec, outer_mulVec]

@[simp] theorem C_sn : T.C *ᵥ kron T.s T.n = T.n := by
  simp [C, add_mulVec, outer_mulVec]

@[simp] theorem C_ns : T.C *ᵥ kron T.n T.s = T.n := by
  simp [C, add_mulVec, outer_mulVec]

@[simp] theorem C_nn : T.C *ᵥ kron T.n T.n = T.n := by
  simp [C, add_mulVec, outer_mulVec]

@[simp] theorem D_ss : T.D *ᵥ kron T.s T.s = T.s := by
  simp [D, add_mulVec, outer_mulVec]

@[simp] theorem D_sn : T.D *ᵥ kron T.s T.n = T.s := by
  simp [D, add_mulVec, outer_mulVec]

@[simp] theorem D_ns : T.D *ᵥ kron T.n T.s = T.s := by
  simp [D, add_mulVec, outer_mulVec]

@[simp] theorem D_nn : T.D *ᵥ kron T.n T.n = T.n := by
  simp [D, add_mulVec, outer_mulVec]

@[simp] theorem L_ss : T.L *ᵥ kron T.s T.s = T.s := by
  simp [L, add_mulVec, outer_mulVec]

@[simp] theorem L_sn : T.L *ᵥ kron T.s T.n = T.n := by
  simp [L, add_mulVec, outer_mulVec]

@[simp] theorem L_ns : T.L *ᵥ kron T.n T.s = T.s := by
  simp [L, add_mulVec, outer_mulVec]

@[simp] theorem L_nn : T.L *ᵥ kron T.n T.n = T.s := by
  simp [L, add_mulVec, outer_mulVec]

/-! ### Row-vector actions, needed for the matrix identities -/

@[simp] theorem s_vecMul_N : T.s ᵥ* T.N = T.n := by
  simp [N, vecMul_add, vecMul_vecMulVec]

@[simp] theorem n_vecMul_N : T.n ᵥ* T.N = T.s := by
  simp [N, vecMul_add, vecMul_vecMulVec]

/-! ### Laws -/

/-- In general `N²` is not the identity but the orthogonal projector onto
`span {s, n}`. -/
theorem N_mul_N : T.N * T.N = vecMulVec T.s T.s + vecMulVec T.n T.n := by
  simp only [N, Matrix.add_mul, vecMulVec_mul, vecMul_add, vecMul_vecMulVec,
    n_dot_s, s_dot_n, s_dot_s, n_dot_n, zero_smul, one_smul, add_zero, zero_add]
  abel

/-- The projector `N²` fixes every truth vector, so double negation holds
where it should. -/
theorem N_N (v : ι → ℝ) (hv : T.IsTruth v) : T.N *ᵥ (T.N *ᵥ v) = v := by
  rcases hv with h | h <;> subst h <;> simp

/-- De Morgan on truth vectors. -/
theorem deMorgan_vec (u v : ι → ℝ) (hu : T.IsTruth u) (hv : T.IsTruth v) :
    T.N *ᵥ (T.C *ᵥ kron u v) = T.D *ᵥ kron (T.N *ᵥ u) (T.N *ᵥ v) := by
  rcases hu with h | h <;> rcases hv with h' | h' <;> subst h <;> subst h' <;>
    simp

/-- De Morgan as a dimension-free matrix identity: `D = N C (N ⊗ N)`. -/
theorem deMorgan_matrix : T.D = T.N * T.C * (T.N ⊗ₖ T.N) := by
  rw [Matrix.mul_assoc]
  have h : T.C * (T.N ⊗ₖ T.N) =
      vecMulVec T.s (kron T.n T.n) + vecMulVec T.n (kron T.n T.s) +
        vecMulVec T.n (kron T.s T.n) + vecMulVec T.n (kron T.s T.s) := by
    simp only [C, Matrix.add_mul, vecMulVec_mul, kron_vecMul_kronecker,
      s_vecMul_N, n_vecMul_N]
  rw [h]
  simp only [D, Matrix.mul_add, mul_vecMulVec, N_s, N_n]
  abel

/-- Material implication from disjunction, dimension-free: `L = D (N ⊗ 1)`. -/
theorem impl_eq_disj_neg [DecidableEq ι] :
    T.L = T.D * (T.N ⊗ₖ (1 : Matrix ι ι ℝ)) := by
  simp only [L, D, Matrix.add_mul, vecMulVec_mul, kron_vecMul_kronecker,
    s_vecMul_N, n_vecMul_N, Matrix.vecMul_one]
  abel

/-- Conjunction of truth values is a truth value. -/
theorem isTruth_conj (u v : ι → ℝ) (hu : T.IsTruth u) (hv : T.IsTruth v) :
    T.IsTruth (T.C *ᵥ kron u v) := by
  rcases hu with h | h <;> rcases hv with h' | h' <;> subst h <;> subst h' <;>
    simp [IsTruth]

end TruthPair

/-! ## The standard pair in `ℝ²` recovers the concrete development -/

/-- The standard truth pair `s = ![1,0]`, `n = ![0,1]`. -/
def stdPair : TruthPair (Fin 2) where
  s := s
  n := n
  s_dot_s := s_dot_s
  n_dot_n := n_dot_n
  s_dot_n := s_dot_n

example : stdPair.N = N := rfl
example : stdPair.C = C := rfl
example : stdPair.D = D := rfl
example : stdPair.L = L := rfl

end VectorLogic
