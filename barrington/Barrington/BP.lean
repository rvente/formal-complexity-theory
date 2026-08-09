/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.GroupCore

/-!
# Width-5 permutation branching programs

A width-5 permutation branching program on `n` Boolean variables is a list of
instructions `⟨i, σ, τ⟩` with `σ τ : S5`.  On input `x : Fin n → Bool` an
instruction contributes `τ` if `x i` is true and `σ` otherwise, and the
program evaluates to the product of its instructions' contributions (in list
order, via `List.prod`).

* `Program.gComputes P f σ` — `P` evaluates to the 5-cycle `σ` on inputs where
  `f` is true and to `1` where `f` is false (Barrington's `σ`-computation).
* `Program.computes P f` — `P` `σ`-computes `f` for *some* 5-cycle `σ`; this is
  the acceptance criterion from the theorem statement (product equals a
  designated 5-cycle on accept, identity on reject).

We also build the three program transformations the hard direction needs, with
their evaluation and length lemmas:

* `Program.conj γ P` — conjugate every instruction by `γ`; renormalizes the
  output cycle (`eval = γ * P.eval x * γ⁻¹`), preserving length.
* `Program.inv P` — reverse the list and invert every instruction;
  `eval = (P.eval x)⁻¹`, preserving length.
* `Program.mulLeft γ P` — absorb a constant left factor into the head
  instruction (`eval = γ * P.eval x`); this makes NOT length-free on nonempty
  programs.  On the empty program it emits a constant instruction reading
  variable `0`, which is why it requires `NeZero n`.
-/

namespace Barrington

open scoped commutatorElement

variable {n : ℕ}

/-- One instruction of a width-5 permutation branching program: read variable
`var` and contribute `ifTrue` or `ifFalse` accordingly. -/
structure Instr (n : ℕ) : Type where
  /-- The input variable this instruction reads. -/
  var : Fin n
  /-- The permutation contributed when the variable is false. -/
  ifFalse : S5
  /-- The permutation contributed when the variable is true. -/
  ifTrue : S5

namespace Instr

/-- The permutation an instruction contributes on input `x`. -/
def eval (ins : Instr n) (x : Fin n → Bool) : S5 :=
  if x ins.var then ins.ifTrue else ins.ifFalse

/-- The constant instruction: contributes `σ` regardless of the input. -/
def const [NeZero n] (σ : S5) : Instr n := ⟨0, σ, σ⟩

@[simp] theorem eval_const [NeZero n] (σ : S5) (x : Fin n → Bool) :
    (const σ).eval x = σ := by
  simp [eval, const]

/-- Conjugate both permutations of an instruction by `γ`. -/
def conj (γ : S5) (ins : Instr n) : Instr n :=
  ⟨ins.var, γ * ins.ifFalse * γ⁻¹, γ * ins.ifTrue * γ⁻¹⟩

@[simp] theorem eval_conj (γ : S5) (ins : Instr n) (x : Fin n → Bool) :
    (ins.conj γ).eval x = γ * ins.eval x * γ⁻¹ := by
  simp only [eval, conj]
  split <;> rfl

/-- Invert both permutations of an instruction. -/
def inv (ins : Instr n) : Instr n := ⟨ins.var, ins.ifFalse⁻¹, ins.ifTrue⁻¹⟩

@[simp] theorem eval_inv (ins : Instr n) (x : Fin n → Bool) :
    ins.inv.eval x = (ins.eval x)⁻¹ := by
  simp only [eval, inv]
  split <;> rfl

/-- Left-multiply both permutations of an instruction by `γ`. -/
def mulLeft (γ : S5) (ins : Instr n) : Instr n :=
  ⟨ins.var, γ * ins.ifFalse, γ * ins.ifTrue⟩

@[simp] theorem eval_mulLeft (γ : S5) (ins : Instr n) (x : Fin n → Bool) :
    (ins.mulLeft γ).eval x = γ * ins.eval x := by
  simp only [eval, mulLeft]
  split <;> rfl

end Instr

/-- A width-5 permutation branching program: a list of instructions. -/
abbrev Program (n : ℕ) : Type := List (Instr n)

namespace Program

/-- Evaluation: the product, in list order, of the instructions'
contributions on input `x`. -/
def eval (P : Program n) (x : Fin n → Bool) : S5 :=
  (P.map (Instr.eval · x)).prod

@[simp] theorem eval_nil (x : Fin n → Bool) : eval ([] : Program n) x = 1 := rfl

@[simp] theorem eval_cons (ins : Instr n) (P : Program n) (x : Fin n → Bool) :
    eval (ins :: P) x = ins.eval x * eval P x := by
  simp [eval]

@[simp] theorem eval_append (P Q : Program n) (x : Fin n → Bool) :
    eval (P ++ Q) x = eval P x * eval Q x := by
  simp [eval]

/-- `P` *`σ`-computes* `f`: the program evaluates to `σ` where `f` is true and
to the identity where `f` is false. -/
def gComputes (P : Program n) (f : (Fin n → Bool) → Bool) (σ : S5) : Prop :=
  ∀ x, P.eval x = if f x then σ else 1

/-- `P` *computes* `f`: it `σ`-computes `f` for some designated 5-cycle `σ`
(accept iff the product is that 5-cycle, identity on reject). -/
def computes (P : Program n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ σ : S5, IsFiveCycle σ ∧ P.gComputes f σ

/-- Conjugate every instruction of a program by `γ`. -/
def conj (γ : S5) (P : Program n) : Program n := P.map (Instr.conj γ)

@[simp] theorem length_conj (γ : S5) (P : Program n) :
    (conj γ P).length = P.length := P.length_map ..

@[simp] theorem eval_conj (γ : S5) (P : Program n) (x : Fin n → Bool) :
    (conj γ P).eval x = γ * P.eval x * γ⁻¹ := by
  induction P with
  | nil => simp [conj]
  | cons ins P ih =>
      simp only [conj, List.map_cons, eval_cons] at ih ⊢
      rw [ih, Instr.eval_conj]
      group

/-- Reverse the program and invert every instruction. -/
def inv (P : Program n) : Program n := (P.map Instr.inv).reverse

@[simp] theorem length_inv (P : Program n) : P.inv.length = P.length := by
  simp [inv]

@[simp] theorem eval_inv (P : Program n) (x : Fin n → Bool) :
    P.inv.eval x = (P.eval x)⁻¹ := by
  induction P with
  | nil => simp [inv]
  | cons ins P ih =>
      simp only [inv, List.map_cons, List.reverse_cons] at ih ⊢
      rw [eval_append, ih, eval_cons, eval_nil, Instr.eval_inv, mul_one,
        eval_cons, mul_inv_rev]

/-- Left-multiply the program's product by a constant `γ`, absorbing it into
the head instruction (or emitting a constant instruction if the program is
empty). -/
def mulLeft [NeZero n] (γ : S5) : Program n → Program n
  | [] => [Instr.const γ]
  | ins :: P => Instr.mulLeft γ ins :: P

@[simp] theorem eval_mulLeft [NeZero n] (γ : S5) (P : Program n)
    (x : Fin n → Bool) : (mulLeft γ P).eval x = γ * P.eval x := by
  cases P <;> simp [mulLeft, mul_assoc]

@[simp] theorem length_mulLeft [NeZero n] (γ : S5) (P : Program n) :
    (mulLeft γ P).length = max 1 P.length := by
  cases P <;> simp [mulLeft]

theorem gComputes.congr {P : Program n} {f g : (Fin n → Bool) → Bool} {σ : S5}
    (h : P.gComputes f σ) (hfg : ∀ x, f x = g x) : P.gComputes g σ :=
  fun x => by rw [h x, hfg x]

theorem computes.congr {P : Program n} {f g : (Fin n → Bool) → Bool}
    (h : P.computes f) (hfg : ∀ x, f x = g x) : P.computes g := by
  obtain ⟨σ, hσ, hg⟩ := h
  exact ⟨σ, hσ, hg.congr hfg⟩

/-! ### The gadget lemmas -/

/-- Renormalization: conjugating a program that `σ`-computes `f` yields one
that `(γ * σ * γ⁻¹)`-computes `f`. -/
theorem gComputes.conj {P : Program n} {f : (Fin n → Bool) → Bool} {σ : S5}
    (h : P.gComputes f σ) (γ : S5) :
    (Program.conj γ P).gComputes f (γ * σ * γ⁻¹) := by
  intro x
  rw [eval_conj, h x]
  split <;> simp

/-- The NOT gadget: absorbing `σ⁻¹` on the left of a program that `σ`-computes
`f` yields a program that `σ⁻¹`-computes `!f`, adding no length (on nonempty
programs). -/
theorem gComputes.not [NeZero n] {P : Program n} {f : (Fin n → Bool) → Bool}
    {σ : S5} (h : P.gComputes f σ) :
    (mulLeft σ⁻¹ P).gComputes (fun x => !f x) σ⁻¹ := by
  intro x
  rw [eval_mulLeft, h x]
  cases hf : f x <;> simp [hf]

/-- **The AND gadget** (the crux): if `P` `σ`-computes `f` and `Q` `τ`-computes
`g`, then `P ++ Q ++ P⁻¹ ++ Q⁻¹` `⁅σ,τ⁆`-computes `f && g` — its product is the
commutator of the products, and a commutator with an identity argument
collapses to the identity. -/
theorem gComputes.and {P Q : Program n} {f g : (Fin n → Bool) → Bool}
    {σ τ : S5} (hP : P.gComputes f σ) (hQ : Q.gComputes g τ) :
    (P ++ Q ++ P.inv ++ Q.inv).gComputes (fun x => f x && g x) ⁅σ, τ⁆ := by
  intro x
  rw [eval_append, eval_append, eval_append, eval_inv, eval_inv, hP x, hQ x,
    ← commutator_ite σ τ (f x) (g x), commutatorElement_def]

end Program

end Barrington
