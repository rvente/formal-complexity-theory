import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mizraji's vector logic

Truth values are represented by two orthonormal vectors `s` ("true") and
`n` ("false") in `ℝ²`. Monadic connectives are matrices built from outer
products (`N = n sᵀ + s nᵀ`); dyadic connectives are matrices acting on the
Kronecker product of the two argument vectors
(`C = s (s⊗s)ᵀ + n (s⊗n)ᵀ + n (n⊗s)ᵀ + n (n⊗n)ᵀ`).

Reference: E. Mizraji, *Vector logics: the matrix-vector representation of
logical calculus*, Fuzzy Sets and Systems 50 (1992), 179–185.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace VectorLogic

open Matrix Kronecker

/-- The truth vector for "true". -/
def s : Fin 2 → ℝ := ![1, 0]

/-- The truth vector for "false". -/
def n : Fin 2 → ℝ := ![0, 1]

/-- A vector is a truth value if it is `s` or `n`. -/
def IsTruth (v : Fin 2 → ℝ) : Prop := v = s ∨ v = n

/-- Kronecker product of vectors, `(u ⊗ v) (i, j) = u i * v j`. -/
def kron {α β : Type*} (u : α → ℝ) (v : β → ℝ) : α × β → ℝ :=
  fun p => u p.1 * v p.2

@[simp] lemma s_val_zero : s 0 = 1 := rfl
@[simp] lemma s_val_one : s 1 = 0 := rfl
@[simp] lemma n_val_zero : n 0 = 0 := rfl
@[simp] lemma n_val_one : n 1 = 1 := rfl

@[simp] lemma s_dot_s : s ⬝ᵥ s = 1 := by
  norm_num [s, dotProduct, Fin.sum_univ_two]

@[simp] lemma n_dot_n : n ⬝ᵥ n = 1 := by
  norm_num [n, dotProduct, Fin.sum_univ_two]

@[simp] lemma s_dot_n : s ⬝ᵥ n = 0 := by
  norm_num [s, n, dotProduct, Fin.sum_univ_two]

@[simp] lemma n_dot_s : n ⬝ᵥ s = 0 := by
  norm_num [s, n, dotProduct, Fin.sum_univ_two]

/-- An outer product acts on a vector by projecting: `(w vᵀ) u = ⟨v, u⟩ w`. -/
lemma outer_mulVec {m k : Type*} [Fintype k] (w : m → ℝ) (v u : k → ℝ) :
    vecMulVec w v *ᵥ u = (v ⬝ᵥ u) • w := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Dot products factor through the Kronecker product of vectors. -/
@[simp] lemma kron_dot_kron {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    kron a b ⬝ᵥ kron c d = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  simp only [kron, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Mixed-product property in the form we use: a Kronecker product of
matrices acts on a Kronecker product of vectors componentwise. -/
lemma kronecker_mulVec {α β γ δ : Type*} [Fintype β] [Fintype δ]
    (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) (u : β → ℝ) (v : δ → ℝ) :
    (A ⊗ₖ B) *ᵥ kron u v = kron (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kron, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-! ## The connective matrices -/

/-- Negation, `N = n sᵀ + s nᵀ`. -/
def N : Matrix (Fin 2) (Fin 2) ℝ :=
  vecMulVec n s + vecMulVec s n

/-- Conjunction, `C = s (s⊗s)ᵀ + n (s⊗n)ᵀ + n (n⊗s)ᵀ + n (n⊗n)ᵀ`. -/
def C : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  vecMulVec s (kron s s) + vecMulVec n (kron s n) +
    vecMulVec n (kron n s) + vecMulVec n (kron n n)

/-- Disjunction, `D = s (s⊗s)ᵀ + s (s⊗n)ᵀ + s (n⊗s)ᵀ + n (n⊗n)ᵀ`. -/
def D : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  vecMulVec s (kron s s) + vecMulVec s (kron s n) +
    vecMulVec s (kron n s) + vecMulVec n (kron n n)

/-- Material implication, `L = s (s⊗s)ᵀ + n (s⊗n)ᵀ + s (n⊗s)ᵀ + s (n⊗n)ᵀ`. -/
def L : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  vecMulVec s (kron s s) + vecMulVec n (kron s n) +
    vecMulVec s (kron n s) + vecMulVec s (kron n n)

/-! ## Truth tables -/

@[simp] theorem N_s : N *ᵥ s = n := by
  ext i; fin_cases i <;> norm_num [N, add_mulVec, outer_mulVec, s, n]

@[simp] theorem N_n : N *ᵥ n = s := by
  ext i; fin_cases i <;> norm_num [N, add_mulVec, outer_mulVec, s, n]

@[simp] theorem C_ss : C *ᵥ kron s s = s := by
  simp only [C, add_mulVec, outer_mulVec]
  simp

@[simp] theorem C_sn : C *ᵥ kron s n = n := by
  simp only [C, add_mulVec, outer_mulVec]
  simp

@[simp] theorem C_ns : C *ᵥ kron n s = n := by
  simp only [C, add_mulVec, outer_mulVec]
  simp

@[simp] theorem C_nn : C *ᵥ kron n n = n := by
  simp only [C, add_mulVec, outer_mulVec]
  simp

@[simp] theorem D_ss : D *ᵥ kron s s = s := by
  simp only [D, add_mulVec, outer_mulVec]
  simp

@[simp] theorem D_sn : D *ᵥ kron s n = s := by
  simp only [D, add_mulVec, outer_mulVec]
  simp

@[simp] theorem D_ns : D *ᵥ kron n s = s := by
  simp only [D, add_mulVec, outer_mulVec]
  simp

@[simp] theorem D_nn : D *ᵥ kron n n = n := by
  simp only [D, add_mulVec, outer_mulVec]
  simp

@[simp] theorem L_ss : L *ᵥ kron s s = s := by
  simp only [L, add_mulVec, outer_mulVec]
  simp

@[simp] theorem L_sn : L *ᵥ kron s n = n := by
  simp only [L, add_mulVec, outer_mulVec]
  simp

@[simp] theorem L_ns : L *ᵥ kron n s = s := by
  simp only [L, add_mulVec, outer_mulVec]
  simp

@[simp] theorem L_nn : L *ᵥ kron n n = s := by
  simp only [L, add_mulVec, outer_mulVec]
  simp

/-! ## Laws -/

/-- Double negation, as an identity of matrices. -/
theorem N_mul_N : N * N = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N, Matrix.mul_apply, vecMulVec_apply, s, n, Matrix.one_apply]

/-- Double negation on truth vectors. -/
theorem N_N (v : Fin 2 → ℝ) (hv : IsTruth v) : N *ᵥ (N *ᵥ v) = v := by
  rcases hv with h | h <;> subst h <;> simp

/-- De Morgan on truth vectors: `¬(u ∧ v) = ¬u ∨ ¬v`. -/
theorem deMorgan_vec (u v : Fin 2 → ℝ) (hu : IsTruth u) (hv : IsTruth v) :
    N *ᵥ (C *ᵥ kron u v) = D *ᵥ kron (N *ᵥ u) (N *ᵥ v) := by
  rcases hu with h | h <;> rcases hv with h' | h' <;> subst h <;> subst h' <;>
    simp

/-- De Morgan as an identity of matrices: `D = N C (N ⊗ N)`. -/
theorem deMorgan_matrix : D = N * C * (N ⊗ₖ N) := by
  ext i p
  obtain ⟨j, k⟩ := p
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [D, N, C, Matrix.mul_apply, kroneckerMap_apply, vecMulVec_apply,
      kron, s, n, Fin.sum_univ_two, Fintype.sum_prod_type]

/-- Material implication from disjunction: `u → v = ¬u ∨ v`,
as an identity of matrices: `L = D (N ⊗ 1)`. -/
theorem impl_eq_disj_neg : L = D * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext i p
  obtain ⟨j, k⟩ := p
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [L, D, N, Matrix.mul_apply, kroneckerMap_apply, vecMulVec_apply,
      kron, s, n, Fin.sum_univ_two, Fintype.sum_prod_type, Matrix.one_apply]

/-- Conjunction of truth values is a truth value. -/
theorem isTruth_conj (u v : Fin 2 → ℝ) (hu : IsTruth u) (hv : IsTruth v) :
    IsTruth (C *ᵥ kron u v) := by
  rcases hu with h | h <;> rcases hv with h' | h' <;> subst h <;> subst h' <;>
    simp [IsTruth]

end VectorLogic
