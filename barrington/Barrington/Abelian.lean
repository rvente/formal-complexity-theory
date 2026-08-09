/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.AndOr

/-!
# The first rung of Barrington–Thérien: abelian programs cannot compute AND

Barrington's construction uses the *non-solvability* of `S₅`: the AND gadget
is a commutator, and iterated commutators survive only in groups whose derived
series never dies.  This file proves the impossibility at the first level of
the derived series, sharply and with **no length bound**:

* `MProgram M n` — branching programs over an arbitrary monoid `M` (the
  width-5 `Program` is the special case `M = S5` via `Program.toM`).
* `MProgram.eval_inf_mul_eval_sup` — the structural obstruction: when all
  instruction values pairwise commute, evaluation satisfies
  `eval (x ⊓ y) * eval (x ⊔ y) = eval x * eval y` (pointwise `&&`/`||`).
  Each instruction contributes the same multiset `{eval x, eval y}` on both
  sides, and commutativity lets the product forget the interleaving.
* `MProgram.gComputes_and_eq_one` — hence a commuting-instruction program of
  **any length** that `δ`-computes the `n`-ary AND (`n ≥ 2`) has `δ = 1`:
  AND violates the identity on the inputs "all but `i` true".
  (`gComputes_or_eq_one` is the same for OR, needing cancellation.)
* `Program.not_computes_and` — the width-5 reading: a width-5 permutation
  branching program whose instruction permutations pairwise commute cannot
  compute `andFun n` — the accept value would be the identity, never a
  5-cycle.  *The commutator gadget is necessary, not just convenient.*
* Sharpness: one step up the derived series already suffices for AND of two
  bits — `s3And` is a 4-instruction commutator program over the **solvable**
  group `S₃` computing `x₀ && x₁` with a non-identity accept value
  (`s3And_gComputes`, by `decide`).

So the abelian/non-abelian boundary is exactly where AND₂ becomes expressible;
Barrington's theorem is the statement that the non-solvable/solvable boundary
is where *unbounded-fan-in* logic becomes expressible.  The general
Barrington–Straubing–Thérien theorem (programs over any solvable group cannot
compute AND of sufficiently many bits; each level of the derived series buys
roughly one doubling of fan-in) is future work.
-/

namespace Barrington

variable {n : ℕ} {M : Type*}

/-- One instruction of a branching program over the monoid `M`. -/
structure MInstr (M : Type*) (n : ℕ) : Type _ where
  /-- The input variable this instruction reads. -/
  var : Fin n
  /-- The value contributed when the variable is false. -/
  ifFalse : M
  /-- The value contributed when the variable is true. -/
  ifTrue : M

namespace MInstr

/-- The value an instruction contributes on input `x`. -/
def eval (ins : MInstr M n) (x : Fin n → Bool) : M :=
  if x ins.var then ins.ifTrue else ins.ifFalse

/-- The two values an instruction can contribute. -/
def vals (ins : MInstr M n) : List M := [ins.ifFalse, ins.ifTrue]

theorem eval_mem_vals (ins : MInstr M n) (x : Fin n → Bool) :
    ins.eval x ∈ ins.vals := by
  rw [eval, vals]
  split <;> simp

end MInstr

/-- A branching program over the monoid `M`: a list of instructions. -/
abbrev MProgram (M : Type*) (n : ℕ) := List (MInstr M n)

namespace MProgram

/-- Evaluation: the product, in list order, of the instructions'
contributions. -/
def eval [Monoid M] (P : MProgram M n) (x : Fin n → Bool) : M :=
  (P.map (MInstr.eval · x)).prod

@[simp] theorem eval_nil [Monoid M] (x : Fin n → Bool) :
    eval ([] : MProgram M n) x = 1 := rfl

@[simp] theorem eval_cons [Monoid M] (ins : MInstr M n) (P : MProgram M n)
    (x : Fin n → Bool) : eval (ins :: P) x = ins.eval x * eval P x := by
  simp [eval]

/-- `P` `δ`-computes `f`: the program evaluates to `δ` where `f` is true and
to the identity where `f` is false. -/
def gComputes [Monoid M] (P : MProgram M n) (f : (Fin n → Bool) → Bool)
    (δ : M) : Prop :=
  ∀ x, P.eval x = if f x then δ else 1

/-- All instruction values of `P` pairwise commute. -/
def CommValues [Monoid M] (P : MProgram M n) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ a ∈ p.vals, ∀ b ∈ q.vals, Commute a b

theorem CommValues.tail [Monoid M] {ins : MInstr M n} {P : MProgram M n}
    (H : CommValues (ins :: P)) : CommValues P :=
  fun p hp q hq => H p (by simp [hp]) q (by simp [hq])

private theorem mul_mul_mul_of_commute [Monoid M] {a b c d : M}
    (h : Commute b c) : a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc a b, ← mul_assoc b c d, h.eq, mul_assoc c b d, ← mul_assoc a c]

/-- **The structural obstruction.**  When all instruction values pairwise
commute, evaluation satisfies the meet/join identity
`eval (x ⊓ y) * eval (x ⊔ y) = eval x * eval y`: every instruction contributes
the same *multiset* of two values on both sides, and commutativity lets the
product forget the interleaving. -/
theorem eval_inf_mul_eval_sup [Monoid M] :
    ∀ P : MProgram M n, CommValues P → ∀ x y : Fin n → Bool,
      P.eval (fun i => x i && y i) * P.eval (fun i => x i || y i)
        = P.eval x * P.eval y
  | [], _, x, y => by simp
  | ins :: P, H, x, y => by
      have Hcross : ∀ u v : Fin n → Bool, Commute (ins.eval u) (MProgram.eval P v) := by
        intro u v
        unfold MProgram.eval
        apply Commute.list_prod_right
        intro z hz
        rw [List.mem_map] at hz
        obtain ⟨q, hq, rfl⟩ := hz
        exact H ins (by simp) q (by simp [hq]) _ (ins.eval_mem_vals u) _
          (q.eval_mem_vals v)
      have hFT : Commute ins.ifFalse ins.ifTrue :=
        H ins (by simp) ins (by simp) _ (by simp [MInstr.vals]) _
          (by simp [MInstr.vals])
      have hinstr : ins.eval (fun i => x i && y i) * ins.eval (fun i => x i || y i)
          = ins.eval x * ins.eval y := by
        simp only [MInstr.eval]
        rcases Bool.eq_false_or_eq_true (x ins.var) with hx | hx <;>
          rcases Bool.eq_false_or_eq_true (y ins.var) with hy | hy <;>
          simp [hx, hy, hFT.eq]
      have ih := eval_inf_mul_eval_sup P H.tail x y
      simp only [eval_cons]
      rw [mul_mul_mul_of_commute ((Hcross _ _).symm), hinstr, ih,
        mul_mul_mul_of_commute (Hcross _ _)]

/-! ### AND and OR are not computable with commuting values -/

/-- **Abelian programs cannot compute AND** — with *no length bound*.  A
program with pairwise-commuting instruction values that `δ`-computes the
`n`-ary conjunction (`n ≥ 2`) has `δ = 1`.  (Contrast the commutator gadget
`Program.gComputes.and`, which is exactly a violation of the meet/join
identity by non-commuting values.) -/
theorem gComputes_and_eq_one [Monoid M] (hn : 2 ≤ n) {P : MProgram M n}
    {δ : M} (H : CommValues P)
    (h : P.gComputes (fun x => decide (∀ i, x i = true)) δ) : δ = 1 := by
  have h0 : (0 : ℕ) < n := by omega
  have h1 : (1 : ℕ) < n := by omega
  have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
  obtain ⟨xv, hxv⟩ : ∃ v : Fin n → Bool, v = fun j => !decide (j = ⟨0, h0⟩) :=
    ⟨_, rfl⟩
  obtain ⟨yv, hyv⟩ : ∃ v : Fin n → Bool, v = fun j => !decide (j = ⟨1, h1⟩) :=
    ⟨_, rfl⟩
  have key := P.eval_inf_mul_eval_sup H xv yv
  obtain ⟨zv, hzv⟩ : ∃ v : Fin n → Bool, v = fun i => xv i && yv i := ⟨_, rfl⟩
  obtain ⟨wv, hwv⟩ : ∃ v : Fin n → Bool, v = fun i => xv i || yv i := ⟨_, rfl⟩
  rw [← hzv, ← hwv, h zv, h wv, h xv, h yv] at key
  beta_reduce at key
  have hz : decide (∀ i, zv i = true) = false := by
    rw [decide_eq_false_iff_not]
    intro hall
    have h00 := hall ⟨0, h0⟩
    simp [hzv, hxv, hyv] at h00
  have hw : decide (∀ i, wv i = true) = true := by
    rw [decide_eq_true_eq]
    intro i
    rcases eq_or_ne i ⟨0, h0⟩ with rfl | hi
    · simp [hwv, hxv, hyv, hne]
    · simp [hwv, hxv, hyv, hi]
  have hx : decide (∀ i, xv i = true) = false := by
    rw [decide_eq_false_iff_not]
    intro hall
    have h00 := hall ⟨0, h0⟩
    simp [hxv] at h00
  have hy : decide (∀ i, yv i = true) = false := by
    rw [decide_eq_false_iff_not]
    intro hall
    have h11 := hall ⟨1, h1⟩
    simp [hyv] at h11
  rw [hz, hw, hx, hy] at key
  simpa using key

/-- **Abelian programs cannot compute OR** either (here cancellation is
needed: the violated instance is `1 · δ = δ · δ`). -/
theorem gComputes_or_eq_one [CancelMonoid M] (hn : 2 ≤ n) {P : MProgram M n}
    {δ : M} (H : CommValues P)
    (h : P.gComputes (fun x => decide (∃ i, x i = true)) δ) : δ = 1 := by
  have h0 : (0 : ℕ) < n := by omega
  have h1 : (1 : ℕ) < n := by omega
  have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
  obtain ⟨xv, hxv⟩ : ∃ v : Fin n → Bool, v = fun j => decide (j = ⟨0, h0⟩) :=
    ⟨_, rfl⟩
  obtain ⟨yv, hyv⟩ : ∃ v : Fin n → Bool, v = fun j => decide (j = ⟨1, h1⟩) :=
    ⟨_, rfl⟩
  have key := P.eval_inf_mul_eval_sup H xv yv
  obtain ⟨zv, hzv⟩ : ∃ v : Fin n → Bool, v = fun i => xv i && yv i := ⟨_, rfl⟩
  obtain ⟨wv, hwv⟩ : ∃ v : Fin n → Bool, v = fun i => xv i || yv i := ⟨_, rfl⟩
  rw [← hzv, ← hwv, h zv, h wv, h xv, h yv] at key
  beta_reduce at key
  have hz : decide (∃ i, zv i = true) = false := by
    rw [decide_eq_false_iff_not]
    rintro ⟨i, hi⟩
    rw [hzv] at hi
    simp only [hxv, hyv, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hne (hi.1.symm.trans hi.2)
  have hw : decide (∃ i, wv i = true) = true := by
    rw [decide_eq_true_eq]
    exact ⟨⟨0, h0⟩, by simp [hwv, hxv]⟩
  have hx : decide (∃ i, xv i = true) = true := by
    rw [decide_eq_true_eq]
    exact ⟨⟨0, h0⟩, by simp [hxv]⟩
  have hy : decide (∃ i, yv i = true) = true := by
    rw [decide_eq_true_eq]
    exact ⟨⟨1, h1⟩, by simp [hyv]⟩
  rw [hz, hw, hx, hy] at key
  simp only [Bool.false_eq_true, if_false, if_true, one_mul] at key
  exact (mul_left_cancel (a := δ) (by rw [mul_one]; exact key)).symm

end MProgram

/-! ### The width-5 reading: the commutator gadget is necessary -/

/-- View a width-5 instruction as an instruction over the monoid `S5`. -/
def Instr.toM (ins : Instr n) : MInstr S5 n := ⟨ins.var, ins.ifFalse, ins.ifTrue⟩

/-- View a width-5 program as a program over the monoid `S5`. -/
def Program.toM (P : Program n) : MProgram S5 n := P.map Instr.toM

@[simp] theorem Program.eval_toM (P : Program n) (x : Fin n → Bool) :
    P.toM.eval x = P.eval x := by
  induction P with
  | nil => rfl
  | cons ins P ih =>
      simp only [Program.toM, List.map_cons, MProgram.eval_cons, Program.eval_cons]
      simp only [Program.toM] at ih
      rw [ih]
      rfl

/-- The `n`-ary AND family, as the decidable universal. -/
theorem andFun_eq_decide (n : ℕ) (x : Fin n → Bool) :
    andFun n x = decide (∀ i, x i = true) := by
  have hlist : ∀ l : List Bool, l.foldr (· && ·) true = decide (∀ b ∈ l, b = true) := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih => cases b <;> simp [ih]
  rw [andFun, hlist, decide_eq_decide]
  constructor
  · intro hall i
    exact hall (x i) (by rw [List.mem_ofFn]; exact ⟨i, rfl⟩)
  · intro hall b hb
    rw [List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    exact hall i

/-- **No width-5 permutation branching program with pairwise-commuting
instruction permutations computes the `n`-ary AND** (`n ≥ 2`), at any length:
its accept value would be forced to `1`, never a 5-cycle.  Barrington's
commutator gadget does not just happen to use non-commuting 5-cycles — nothing
commutative can work. -/
theorem Program.not_computes_and (hn : 2 ≤ n) (P : Program n)
    (H : MProgram.CommValues P.toM) : ¬ P.computes (andFun n) := by
  rintro ⟨σ, hσ, hg⟩
  refine hσ.ne_one ?_
  refine MProgram.gComputes_and_eq_one hn H fun x => ?_
  rw [Program.eval_toM, hg x, andFun_eq_decide]

/-! ### Sharpness: one derived step up, AND₂ appears

Over the *solvable* (but non-abelian) group `S₃`, the commutator of the
transpositions `(0 1)` and `(0 2)` is a 3-cycle, and the 4-instruction
commutator program below computes `x₀ && x₁` with that non-identity accept
value.  So the boundary for AND₂ is exactly abelian vs non-abelian — the
first rung of the derived series, where Barrington's width-5 construction
climbs all the way up. -/

/-- The transposition `(0 1)` in `S₃`. -/
def s3a : Equiv.Perm (Fin 3) := List.formPerm [0, 1]

/-- The transposition `(0 2)` in `S₃`. -/
def s3b : Equiv.Perm (Fin 3) := List.formPerm [0, 2]

/-- The commutator program `[a] [b] [a⁻¹] [b⁻¹]` over `S₃`, reading bits
`0, 1, 0, 1`. -/
def s3And : MProgram (Equiv.Perm (Fin 3)) 2 :=
  [⟨0, 1, s3a⟩, ⟨1, 1, s3b⟩, ⟨0, 1, s3a⁻¹⟩, ⟨1, 1, s3b⁻¹⟩]

/-- `s3And` computes AND₂ with accept value the commutator `⁅(01),(02)⁆`. -/
theorem s3And_gComputes :
    s3And.gComputes (fun x => x 0 && x 1) (s3a * s3b * s3a⁻¹ * s3b⁻¹) := by
  intro x
  revert x
  decide

/-- The accept value of `s3And` is not the identity: `S₃` is non-abelian
(though solvable), so its commutators survive one level. -/
theorem s3And_value_ne_one : s3a * s3b * s3a⁻¹ * s3b⁻¹ ≠ 1 := by decide

end Barrington
