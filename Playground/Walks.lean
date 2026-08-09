import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Playground.FuzzyLogic

/-!
# Graphs, matrices, and the semiring axis of tensor logic

The same einsum read in two semirings. Over `ℝ`, powers of a graph's
adjacency matrix *count*: `(A^n) u v` is the number of length-`n` walks
(mathlib's `adjMatrix_pow_apply_eq_card_walk`). Thresholding with a
Heaviside step turns counting into *existence*: `step ∘ matmul` on 0/1
matrices computes the OR-of-ANDs composition of relations
(`step_mul_apply`), so `step ((A²) u v)` decides whether a two-step path
exists (`step_adjMatrix_sq_eq_one_iff`), and `(A^n) u v ≠ 0` decides
length-`n` reachability (`adjMatrix_pow_ne_zero_iff`).

This quantitative-vs-Boolean axis — one bilinear operation, two readings —
is the core equivalence claimed by tensor logic (Domingos 2025) between
Einstein summation and rule application. Here it is stated for graphs
only; the Datalog side is deliberately not formalized yet.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix BigOperators
open scoped Classical

/-! ## Boolean matrices and the Heaviside step -/

/-- Heaviside step, the crisp read-out of a nonnegative accumulation. -/
noncomputable def step (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- A real matrix with 0/1 entries — a relation presented numerically. -/
def IsBooleanMatrix {α β : Type*} (M : Matrix α β ℝ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

lemma IsBooleanMatrix.nonneg {α β : Type*} {M : Matrix α β ℝ}
    (h : IsBooleanMatrix M) (i : α) (j : β) : 0 ≤ M i j := by
  rcases h i j with h' | h' <;> simp [h']

/-- Thresholded matrix multiplication computes relational composition:
the sum-of-products collapses to an OR-of-ANDs. -/
theorem step_mul_apply {α β γ : Type*} [Fintype β]
    {A : Matrix α β ℝ} {B : Matrix β γ ℝ}
    (hA : IsBooleanMatrix A) (hB : IsBooleanMatrix B) (i : α) (k : γ) :
    step ((A * B) i k) = if ∃ j, A i j = 1 ∧ B j k = 1 then 1 else 0 := by
  unfold step
  rw [Matrix.mul_apply]
  by_cases h : ∃ j, A i j = 1 ∧ B j k = 1
  · obtain ⟨j, hj1, hj2⟩ := h
    have hpos : 0 < ∑ j', A i j' * B j' k :=
      Finset.sum_pos' (fun j' _ => mul_nonneg (hA.nonneg i j') (hB.nonneg j' k))
        ⟨j, Finset.mem_univ j, by rw [hj1, hj2]; norm_num⟩
    rw [if_pos hpos, if_pos ⟨j, hj1, hj2⟩]
  · have hz : ∑ j', A i j' * B j' k = 0 :=
      Finset.sum_eq_zero fun j' _ => by
        rcases hA i j' with h1 | h1
        · rw [h1, zero_mul]
        · rcases hB j' k with h2 | h2
          · rw [h2, mul_zero]
          · exact absurd ⟨j', h1, h2⟩ h
    rw [hz, if_neg (lt_irrefl 0), if_neg h]

/-! ## Adjacency matrices: counting vs reachability -/

section Graphs

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
theorem adjMatrix_isBoolean : IsBooleanMatrix (G.adjMatrix ℝ) := by
  intro i j
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [Fintype V] in
lemma adjMatrix_eq_one_iff (i j : V) :
    G.adjMatrix ℝ i j = 1 ↔ G.Adj i j := by
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs with h <;> simp [h]

/-- Existence of a length-`n` walk is the nonvanishing of the counting
matrix: the Boolean reading of the real einsum. -/
theorem adjMatrix_pow_ne_zero_iff [DecidableEq V] (n : ℕ) (u v : V) :
    (G.adjMatrix ℝ ^ n) u v ≠ 0
      ↔ Nonempty {p : G.Walk u v | p.length = n} := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_ne_zero,
    ← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]

/-- Thresholded square of the adjacency matrix decides two-step
connectivity. -/
theorem step_adjMatrix_sq_eq_one_iff (u v : V) :
    step ((G.adjMatrix ℝ * G.adjMatrix ℝ) u v) = 1
      ↔ ∃ w, G.Adj u w ∧ G.Adj w v := by
  rw [step_mul_apply (adjMatrix_isBoolean G) (adjMatrix_isBoolean G)]
  simp only [adjMatrix_eq_one_iff]
  split_ifs with h
  · simp [h]
  · simp [h]

end Graphs

end VectorLogic
