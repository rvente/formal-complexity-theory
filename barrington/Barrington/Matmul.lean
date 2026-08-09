/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.BP

/-!
# The matrix-multiplication bridge

A width-5 permutation branching program *is* iterated multiplication of
permutation matrices.  This file makes that slogan a theorem: mapping each
instruction's contribution through `Matrix.permMatrixHom` (the monoid
homomorphism sending a permutation to its 5×5 zero-one matrix, over any
semiring), the product of the instruction matrices equals the permutation
matrix of the program's product permutation:

* `Program.matrices_prod` — `(P.matrices R x).prod = permMatrixHom (P.eval x)`.
* `Program.gComputes.matrices_prod_eq` — if `P` `σ`-computes `f`, the matrix
  product is `σ`'s permutation matrix where `f` is true and the identity
  matrix where `f` is false.
* `Program.gComputes.matmul_iff` — over a nontrivial semiring, the matrix
  product equals the designated matrix *iff* `f x` is true: iterated matrix
  multiplication of zero-one matrices computes the Boolean function.

Together with `barrington_theorem` this says: iterated multiplication of
constant-size (5×5) permutation matrices, with the factor selected by one
input bit each, computes exactly the functions in (non-uniform) `NC¹`.
-/

namespace Barrington

variable {n : ℕ} (R : Type*) [Semiring R]

/-- The 5×5 zero-one matrix an instruction contributes on input `x`: the
permutation matrix (in the column convention of `Matrix.permMatrixHom`, which
makes matrix multiplication match composition) of its permutation
contribution. -/
def Instr.toMatrix (ins : Instr n) (x : Fin n → Bool) :
    Matrix (Fin 5) (Fin 5) R :=
  Matrix.permMatrixHom (ins.eval x)

/-- The sequence of instruction matrices of a program on input `x`. -/
def Program.matrices (P : Program n) (x : Fin n → Bool) :
    List (Matrix (Fin 5) (Fin 5) R) :=
  P.map fun ins => ins.toMatrix R x

@[simp] theorem Program.length_matrices (P : Program n) (x : Fin n → Bool) :
    (P.matrices R x).length = P.length :=
  List.length_map ..

/-- **The bridge**: evaluating a width-5 permutation branching program is
iterated matrix multiplication — the product of the instruction matrices is
the permutation matrix of the program's product permutation. -/
theorem Program.matrices_prod (P : Program n) (x : Fin n → Bool) :
    (P.matrices R x).prod = Matrix.permMatrixHom (P.eval x) := by
  rw [Program.matrices, Program.eval,
    ← List.prod_hom _ (Matrix.permMatrixHom (n := Fin 5) (R := R)),
    List.map_map]
  rfl

/-- Permutation matrices over a nontrivial semiring determine the
permutation. -/
theorem permMatrixHom_injective [Nontrivial R] :
    Function.Injective (Matrix.permMatrixHom (n := Fin 5) (R := R)) := by
  intro σ τ h
  have key : ∀ i, σ⁻¹ i = τ⁻¹ i := by
    intro i
    have h2 := Matrix.ext_iff.mpr h i (σ⁻¹ i)
    simp only [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq] at h2
    by_contra hne
    rw [if_pos trivial, if_neg (fun hh => hne hh.symm)] at h2
    exact one_ne_zero h2
  have : σ⁻¹ = τ⁻¹ := Equiv.ext key
  calc σ = (σ⁻¹)⁻¹ := (inv_inv σ).symm
    _ = (τ⁻¹)⁻¹ := by rw [this]
    _ = τ := inv_inv τ

/-- If `P` `σ`-computes `f`, then the product of the instruction matrices is
`σ`'s permutation matrix on accepting inputs and the identity matrix on
rejecting ones. -/
theorem Program.gComputes.matrices_prod_eq {P : Program n}
    {f : (Fin n → Bool) → Bool} {σ : S5} (h : P.gComputes f σ)
    (x : Fin n → Bool) :
    (P.matrices R x).prod =
      if f x then Matrix.permMatrixHom σ else 1 := by
  rw [P.matrices_prod R x, h x, apply_ite Matrix.permMatrixHom, map_one]

/-- **Iterated matrix multiplication computes Boolean functions**: over a
nontrivial semiring, the product of the zero-one instruction matrices equals
the designated permutation matrix exactly on the inputs where `f` is true. -/
theorem Program.gComputes.matmul_iff [Nontrivial R] {P : Program n}
    {f : (Fin n → Bool) → Bool} {σ : S5} (hσ : IsFiveCycle σ)
    (h : P.gComputes f σ) (x : Fin n → Bool) :
    (P.matrices R x).prod = Matrix.permMatrixHom σ ↔ f x = true := by
  rw [h.matrices_prod_eq R x]
  cases hf : f x with
  | true => simp
  | false =>
      simp only [Bool.false_eq_true, if_false, iff_false]
      intro h1
      exact hσ.ne_one (permMatrixHom_injective R (by rw [map_one]; exact h1.symm))

end Barrington
