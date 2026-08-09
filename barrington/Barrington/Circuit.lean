/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Mathlib

/-!
# Boolean circuits and depth

Fan-in-2 Boolean circuits over `n` inputs, as trees: an `input` leaf reads one
variable, and `not`/`and`/`or` nodes combine subcircuits.  `Circuit.eval`
evaluates on an assignment, `Circuit.depth` is the longest path to a leaf.

Because circuits here are *trees* with fan-in 2, a circuit of depth `d` has at
most `2 ^ d` leaves, so "depth `O(log n)`" already implies polynomial size; the
`NC¹` class (defined in `Barrington/Main.lean`) is therefore a condition on
depth alone.  Any DAG circuit can be unfolded into a tree of the same depth, so
this is the standard non-uniform `NC¹`.

There are no constant gates: constants are expressible as `x₀ ∧ ¬x₀` and
`x₀ ∨ ¬x₀` as soon as `n ≥ 1`, and circuits on `0` inputs play no role in the
theorem (a width-5 permutation branching program on `0` variables cannot accept,
so both sides of the equivalence are stated for `n ≥ 1`).
-/

namespace Barrington

/-- A fan-in-2 Boolean circuit (as a tree) over `n` input variables. -/
inductive Circuit (n : ℕ) : Type
  /-- Read input variable `i`. -/
  | input : Fin n → Circuit n
  /-- Negation gate. -/
  | not : Circuit n → Circuit n
  /-- Conjunction gate. -/
  | and : Circuit n → Circuit n → Circuit n
  /-- Disjunction gate. -/
  | or : Circuit n → Circuit n → Circuit n

namespace Circuit

variable {n : ℕ}

/-- Evaluate a circuit on the input assignment `x`. -/
def eval : Circuit n → (Fin n → Bool) → Bool
  | input i, x => x i
  | not C, x => !(C.eval x)
  | and C D, x => C.eval x && D.eval x
  | or C D, x => C.eval x || D.eval x

@[simp] theorem eval_input (i : Fin n) (x : Fin n → Bool) :
    (input i).eval x = x i := rfl

@[simp] theorem eval_not (C : Circuit n) (x : Fin n → Bool) :
    C.not.eval x = !(C.eval x) := rfl

@[simp] theorem eval_and (C D : Circuit n) (x : Fin n → Bool) :
    (C.and D).eval x = (C.eval x && D.eval x) := rfl

@[simp] theorem eval_or (C D : Circuit n) (x : Fin n → Bool) :
    (C.or D).eval x = (C.eval x || D.eval x) := rfl

/-- The depth of a circuit: the number of gates on the longest input-to-output
path.  Inputs have depth `0`; every gate (including `not`) adds one. -/
def depth : Circuit n → ℕ
  | input _ => 0
  | not C => C.depth + 1
  | and C D => max C.depth D.depth + 1
  | or C D => max C.depth D.depth + 1

@[simp] theorem depth_input (i : Fin n) : (input i).depth = 0 := rfl

@[simp] theorem depth_not (C : Circuit n) : C.not.depth = C.depth + 1 := rfl

@[simp] theorem depth_and (C D : Circuit n) :
    (C.and D).depth = max C.depth D.depth + 1 := rfl

@[simp] theorem depth_or (C D : Circuit n) :
    (C.or D).depth = max C.depth D.depth + 1 := rfl

/-- The size of a circuit: its total number of gates (input leaves count). -/
def size : Circuit n → ℕ
  | input _ => 1
  | not C => C.size + 1
  | and C D => C.size + D.size + 1
  | or C D => C.size + D.size + 1

/-- A fan-in-2 tree circuit of depth `d` has size less than `2 ^ (d + 1)`:
logarithmic depth forces polynomial size. -/
theorem size_lt_two_pow_depth (C : Circuit n) : C.size < 2 ^ (C.depth + 1) := by
  induction C with
  | input i => simp [size, depth]
  | not C ih =>
      have : (2 : ℕ) ^ (C.depth + 1) + 1 ≤ 2 ^ (C.depth + 1 + 1) := by
        have h1 : (1 : ℕ) ≤ 2 ^ (C.depth + 1) := Nat.one_le_two_pow
        calc 2 ^ (C.depth + 1) + 1 ≤ 2 ^ (C.depth + 1) + 2 ^ (C.depth + 1) :=
              Nat.add_le_add_left h1 _
          _ = 2 ^ (C.depth + 1 + 1) := (Nat.two_pow_succ _).symm
      exact lt_of_lt_of_le (by simpa [size, depth] using Nat.add_lt_add_right ih 1)
        this
  | and C D ihC ihD =>
      have hC : C.size < 2 ^ (max C.depth D.depth + 1) :=
        lt_of_lt_of_le ihC (Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add_right (le_max_left _ _) 1))
      have hD : D.size < 2 ^ (max C.depth D.depth + 1) :=
        lt_of_lt_of_le ihD (Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add_right (le_max_right _ _) 1))
      have : C.size + D.size + 1 < 2 ^ (max C.depth D.depth + 1 + 1) := by
        have := Nat.add_lt_add hC hD
        rw [Nat.two_pow_succ]
        omega
      simpa [size, depth] using this
  | or C D ihC ihD =>
      have hC : C.size < 2 ^ (max C.depth D.depth + 1) :=
        lt_of_lt_of_le ihC (Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add_right (le_max_left _ _) 1))
      have hD : D.size < 2 ^ (max C.depth D.depth + 1) :=
        lt_of_lt_of_le ihD (Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add_right (le_max_right _ _) 1))
      have : C.size + D.size + 1 < 2 ^ (max C.depth D.depth + 1 + 1) := by
        have := Nat.add_lt_add hC hD
        rw [Nat.two_pow_succ]
        omega
      simpa [size, depth] using this

end Circuit

end Barrington
