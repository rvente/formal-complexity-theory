import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Playground.Walks

/-!
# Chain Datalog is Einstein summation plus a step function

The core of Domingos's tensor-logic claim, mechanized for *chain Datalog*:
binary predicates, rule bodies that chain them, unions of rules, and
recursion. Relations are presented as 0/1 real matrices (`relMatrix`), and
every Datalog construct becomes linear algebra read through a threshold:

* **One rule application** `t(x,z) :- r(x,y), s(y,z)` is the einsum
  `ij,jk->ik` followed by the step function:
  `step_relMatrix_mul : stepM (R * S) = relMatrix (Relation.Comp r s)`.
* **Two rules with one head** combine by matrix *addition*
  (`step_add_pos`, `step_relMatrix_add`): sum is OR before thresholding.
* **`n`-fold recursion unrolling** is the matrix power:
  `relMatrix_pow_pos_iff : 0 < (R ^ n) a b ↔ relPow r n a b`.
* **The recursive query itself** — `path = TransGen edge`, the
  ancestor/reachability program — is positivity of some power:
  `transGen_iff_pow_pos : TransGen r a b ↔ ∃ n, 0 < (R ^ (n+1)) a b`.

Scope is deliberately the chain fragment: bodies are compositions of
binary relations. General Horn clauses need higher-arity tensors and
arbitrary einsum contraction patterns — not attempted here.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix
open scoped Classical

variable {α β γ : Type*}

/-! ## Relations as Boolean matrices -/

/-- The 0/1 matrix presenting a relation. -/
noncomputable def relMatrix (r : α → β → Prop) : Matrix α β ℝ :=
  Matrix.of fun i j => if r i j then 1 else 0

lemma relMatrix_apply (r : α → β → Prop) (i : α) (j : β) :
    relMatrix r i j = if r i j then 1 else 0 := rfl

lemma relMatrix_isBoolean (r : α → β → Prop) :
    IsBooleanMatrix (relMatrix r) := by
  intro i j
  rw [relMatrix_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

@[simp] lemma relMatrix_eq_one_iff {r : α → β → Prop} {i : α} {j : β} :
    relMatrix r i j = 1 ↔ r i j := by
  rw [relMatrix_apply]
  split_ifs with h <;> simp [h]

@[simp] lemma relMatrix_pos_iff {r : α → β → Prop} {i : α} {j : β} :
    0 < relMatrix r i j ↔ r i j := by
  rw [relMatrix_apply]
  split_ifs with h <;> simp [h]

lemma relMatrix_nonneg (r : α → β → Prop) (i : α) (j : β) :
    0 ≤ relMatrix r i j :=
  (relMatrix_isBoolean r).nonneg i j

/-! ## Positivity through products and sums of nonnegative matrices -/

/-- For entrywise-nonnegative matrices, positivity of a product entry is
existence of a positive middle index: the einsum accumulates witnesses. -/
theorem mul_pos_iff_of_nonneg [Fintype β] {A : Matrix α β ℝ} {B : Matrix β γ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j k, 0 ≤ B j k) (i : α) (k : γ) :
    0 < (A * B) i k ↔ ∃ j, 0 < A i j ∧ 0 < B j k := by
  rw [Matrix.mul_apply]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hz : ∑ j, A i j * B j k = 0 :=
      Finset.sum_eq_zero fun j _ => by
        by_cases hAj : 0 < A i j
        · rw [le_antisymm (hc j hAj) (hB j k), mul_zero]
        · rw [le_antisymm (not_lt.mp hAj) (hA i j), zero_mul]
    rw [hz] at h
    exact lt_irrefl 0 h
  · rintro ⟨j, hj1, hj2⟩
    exact Finset.sum_pos' (fun j' _ => mul_nonneg (hA i j') (hB j' k))
      ⟨j, Finset.mem_univ j, mul_pos hj1 hj2⟩

/-- Positivity of a sum entry is disjunction: addition is OR before the
threshold. -/
theorem add_pos_iff_of_nonneg {A B : Matrix α β ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i : α) (j : β) :
    0 < (A + B) i j ↔ 0 < A i j ∨ 0 < B i j := by
  rw [Matrix.add_apply]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h1 := le_antisymm hc.1 (hA i j)
    have h2 := le_antisymm hc.2 (hB i j)
    rw [h1, h2] at h
    linarith
  · rintro (h | h)
    · linarith [hB i j]
    · linarith [hA i j]

/-! ## One rule application: einsum + step -/

/-- The chain rule `t(x,z) :- r(x,y), s(y,z)`: thresholded matrix product
is the matrix of the composed relation. -/
theorem step_relMatrix_mul [Fintype β] (r : α → β → Prop) (s : β → γ → Prop)
    (i : α) (k : γ) :
    step ((relMatrix r * relMatrix s) i k)
      = relMatrix (Relation.Comp r s) i k := by
  have key : 0 < (relMatrix r * relMatrix s) i k ↔ Relation.Comp r s i k := by
    rw [mul_pos_iff_of_nonneg (relMatrix_nonneg r) (relMatrix_nonneg s)]
    simp only [relMatrix_pos_iff]
    exact Iff.rfl
  unfold step
  rw [relMatrix_apply]
  by_cases h : Relation.Comp r s i k
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun hc => h (key.mp hc)), if_neg h]

/-- Two rules with the same head: `t :- r` and `t :- s` combine by matrix
addition. -/
theorem step_relMatrix_add (r s : α → β → Prop) (i : α) (j : β) :
    step ((relMatrix r + relMatrix s) i j)
      = relMatrix (fun a b => r a b ∨ s a b) i j := by
  have key : 0 < (relMatrix r + relMatrix s) i j ↔ (r i j ∨ s i j) := by
    rw [add_pos_iff_of_nonneg (relMatrix_nonneg r) (relMatrix_nonneg s)]
    simp
  unfold step
  rw [relMatrix_apply]
  by_cases h : r i j ∨ s i j
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun hc => h (key.mp hc)), if_neg h]

/-! ## Recursion: unrolling is the matrix power -/

/-- `n`-fold composition of a relation with itself. -/
def relPow (r : α → α → Prop) : ℕ → α → α → Prop
  | 0 => Eq
  | n + 1 => Relation.Comp r (relPow r n)

section Recursion

variable [Fintype α] [DecidableEq α]

lemma relMatrix_pow_nonneg (r : α → α → Prop) :
    ∀ (n : ℕ) (i j : α), 0 ≤ (relMatrix r ^ n) i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (relMatrix_nonneg r i k) (ih k j)

/-- Unrolling the recursion `n` times is the `n`-th matrix power, read
through positivity. -/
theorem relMatrix_pow_pos_iff (r : α → α → Prop) :
    ∀ (n : ℕ) (a b : α), 0 < (relMatrix r ^ n) a b ↔ relPow r n a b := by
  intro n
  induction n with
  | zero =>
    intro a b
    rw [pow_zero, Matrix.one_apply]
    unfold relPow
    split_ifs with h <;> simp [h]
  | succ m ih =>
    intro a b
    rw [pow_succ',
      mul_pos_iff_of_nonneg (relMatrix_nonneg r) (relMatrix_pow_nonneg r m)]
    unfold relPow Relation.Comp
    exact exists_congr fun c => and_congr relMatrix_pos_iff (ih c b)

end Recursion

/-! ## The recursive query: transitive closure -/

/-- A step appended at the tail extends an `n`-chain to an `(n+1)`-chain. -/
lemma relPow_tail {r : α → α → Prop} :
    ∀ {n : ℕ} {a b c : α}, relPow r n a b → r b c → relPow r (n + 1) a c := by
  intro n
  induction n with
  | zero =>
    intro a b c hab hbc
    exact ⟨c, hab ▸ hbc, rfl⟩
  | succ m ih =>
    intro a b c hab hbc
    obtain ⟨d, had, hdb⟩ := hab
    exact ⟨d, had, ih hdb hbc⟩

/-- The recursive Datalog predicate (transitive closure) is exactly "some
unrolling depth succeeds". -/
theorem transGen_iff_relPow (r : α → α → Prop) (a b : α) :
    Relation.TransGen r a b ↔ ∃ n, relPow r (n + 1) a b := by
  constructor
  · intro h
    induction h with
    | single h => exact ⟨0, _, h, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, relPow_tail hn hbc⟩
  · rintro ⟨n, hn⟩
    induction n generalizing a with
    | zero =>
      obtain ⟨c, hac, hcb⟩ := hn
      exact hcb ▸ Relation.TransGen.single hac
    | succ m ih =>
      obtain ⟨c, hac, hcb⟩ := hn
      exact Relation.TransGen.head hac (ih _ hcb)

/-- **Chain Datalog = einsum + step.** The full recursive query
(`path = TransGen edge`) holds iff some power of the relation's matrix has
a positive entry: logical inference is matrix multiplication read through
a threshold. -/
theorem transGen_iff_pow_pos [Fintype α] [DecidableEq α]
    (r : α → α → Prop) (a b : α) :
    Relation.TransGen r a b ↔ ∃ n, 0 < (relMatrix r ^ (n + 1)) a b := by
  rw [transGen_iff_relPow]
  exact exists_congr fun n => (relMatrix_pow_pos_iff r (n + 1) a b).symm

/-! ## Unary predicates are vectors

Binary predicates are matrices; unary predicates are the vectors the rest
of this repository has been about. A rule with a unary head is a
matrix-vector product — the einsum `ij,j->i` — read through the step
function, and a transposed body atom is the einsum `ij->ji`. -/

/-- The 0/1 vector presenting a unary predicate. -/
noncomputable def predVec (s : α → Prop) : α → ℝ := fun a => if s a then 1 else 0

@[simp] lemma predVec_pos_iff {s : α → Prop} {a : α} :
    0 < predVec s a ↔ s a := by
  unfold predVec
  split_ifs with h <;> simp [h]

lemma predVec_nonneg (s : α → Prop) (a : α) : 0 ≤ predVec s a := by
  unfold predVec
  split_ifs <;> norm_num

theorem mulVec_pos_iff_of_nonneg [Fintype β] {A : Matrix α β ℝ} {v : β → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ j, 0 ≤ v j) (i : α) :
    0 < (A *ᵥ v) i ↔ ∃ j, 0 < A i j ∧ 0 < v j := by
  rw [show (A *ᵥ v) i = ∑ j, A i j * v j from rfl]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hz : ∑ j, A i j * v j = 0 :=
      Finset.sum_eq_zero fun j _ => by
        by_cases hAj : 0 < A i j
        · rw [le_antisymm (hc j hAj) (hv j), mul_zero]
        · rw [le_antisymm (not_lt.mp hAj) (hA i j), zero_mul]
    rw [hz] at h
    exact lt_irrefl 0 h
  · rintro ⟨j, hj1, hj2⟩
    exact Finset.sum_pos' (fun j' _ => mul_nonneg (hA i j') (hv j'))
      ⟨j, Finset.mem_univ j, mul_pos hj1 hj2⟩

/-- The rule `t(x) :- r(x,y), s(y)`: unary inference is a thresholded
matrix-vector product. -/
theorem step_relMatrix_mulVec [Fintype β] (r : α → β → Prop) (s : β → Prop)
    (a : α) :
    step ((relMatrix r *ᵥ predVec s) a)
      = predVec (fun x => ∃ y, r x y ∧ s y) a := by
  have key : 0 < (relMatrix r *ᵥ predVec s) a ↔ ∃ y, r a y ∧ s y := by
    rw [mulVec_pos_iff_of_nonneg (relMatrix_nonneg r) (predVec_nonneg s)]
    simp only [relMatrix_pos_iff, predVec_pos_iff]
  by_cases h : ∃ y, r a y ∧ s y
  · have hR : predVec (fun x => ∃ y, r x y ∧ s y) a = 1 := if_pos h
    unfold step
    rw [if_pos (key.mpr h), hR]
  · have hR : predVec (fun x => ∃ y, r x y ∧ s y) a = 0 := if_neg h
    unfold step
    rw [if_neg (fun hc => h (key.mp hc)), hR]

/-- A transposed body atom `r(y,x)` is the einsum `ij->ji`. -/
theorem relMatrix_flip (r : α → β → Prop) :
    relMatrix (fun b a => r a b) = (relMatrix r)ᵀ := by
  ext b a
  rw [relMatrix_apply, Matrix.transpose_apply, relMatrix_apply]

/-- A repeated variable `t(x) :- r(x,x)` is the einsum `ii->i`: diagonal
extraction. -/
theorem relMatrix_diag (r : α → α → Prop) :
    Matrix.diag (relMatrix r) = predVec fun a => r a a := by
  funext a
  by_cases h : r a a <;> simp [Matrix.diag, relMatrix_apply, predVec, h]

/-- Guarding a product with a diagonal keeps positivity iff the guard
holds at the contracted index. -/
lemma mul_diagonal_pos_iff [Fintype β] [DecidableEq β]
    {A : Matrix α β ℝ} {v : β → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i : α) (j : β) :
    0 < (A * Matrix.diagonal v) i j ↔ 0 < A i j ∧ 0 < v j := by
  rw [Matrix.mul_diagonal, mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exact absurd h1 (not_lt.mpr (hA i j))
  · exact fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2⟩

/-- The guarded chain rule `t(x,z) :- p(x,y), s(y), q(y,z)` — a three-atom
body, einsum `ij,j,jk->ik` — is a thresholded product with the guard as a
diagonal matrix: relational algebra's selection operator. -/
theorem step_relMatrix_guarded [Fintype β] [DecidableEq β]
    (p : α → β → Prop) (s : β → Prop) (q : β → γ → Prop) (x : α) (z : γ) :
    step ((relMatrix p * Matrix.diagonal (predVec s) * relMatrix q) x z)
      = relMatrix (fun x z => ∃ y, p x y ∧ s y ∧ q y z) x z := by
  have hPD : ∀ i j, 0 ≤ (relMatrix p * Matrix.diagonal (predVec s)) i j := by
    intro i j
    rw [Matrix.mul_diagonal]
    exact mul_nonneg (relMatrix_nonneg p i j) (predVec_nonneg s j)
  have key : 0 < (relMatrix p * Matrix.diagonal (predVec s) * relMatrix q) x z
      ↔ ∃ y, p x y ∧ s y ∧ q y z := by
    rw [mul_pos_iff_of_nonneg hPD (relMatrix_nonneg q)]
    refine exists_congr fun y => ?_
    rw [mul_diagonal_pos_iff (relMatrix_nonneg p)]
    simp only [relMatrix_pos_iff, predVec_pos_iff, and_assoc]
  by_cases h : ∃ y, p x y ∧ s y ∧ q y z
  · have hR : relMatrix (fun x z => ∃ y, p x y ∧ s y ∧ q y z) x z = 1 :=
      if_pos h
    unfold step
    rw [if_pos (key.mpr h), hR]
  · have hR : relMatrix (fun x z => ∃ y, p x y ∧ s y ∧ q y z) x z = 0 :=
      if_neg h
    unfold step
    rw [if_neg (fun hc => h (key.mp hc)), hR]

/-! ## Fixed-point semantics: the immediate consequence operator -/

/-- The immediate consequence operator `T_P` of the program
`path(x,z) :- edge(x,z)` / `path(x,z) :- edge(x,y), path(y,z)`,
as a monotone map on the complete lattice of relations. -/
def consequenceOp (r : α → α → Prop) :
    (α → α → Prop) →o (α → α → Prop) where
  toFun X := fun a c => r a c ∨ Relation.Comp r X a c
  monotone' := by
    intro X Y hXY a c h
    rcases h with h | ⟨b, hab, hbc⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, hab, hXY b c hbc⟩

/-- Datalog's model-theoretic semantics agrees with its proof-theoretic
one: the least fixed point of `T_P` is the transitive closure. -/
theorem lfp_consequenceOp (r : α → α → Prop) :
    (consequenceOp r).lfp = Relation.TransGen r := by
  apply le_antisymm
  · apply OrderHom.lfp_le
    intro a c h
    rcases h with h | ⟨b, hab, hbc⟩
    · exact Relation.TransGen.single h
    · exact Relation.TransGen.head hab hbc
  · intro a c h
    induction h using Relation.TransGen.head_induction_on with
    | single h =>
      rw [← (consequenceOp r).map_lfp]
      exact Or.inl h
    | head h' _ ih =>
      rw [← (consequenceOp r).map_lfp]
      exact Or.inr ⟨_, h', ih⟩

/-- **The full pipeline.** Model-theoretic semantics (least fixed point of
the consequence operator) = proof-theoretic derivability (transitive
closure) = algebra (positivity of einsum powers). -/
theorem lfp_iff_pow_pos [Fintype α] [DecidableEq α]
    (r : α → α → Prop) (a b : α) :
    (consequenceOp r).lfp a b ↔ ∃ n, 0 < (relMatrix r ^ (n + 1)) a b := by
  rw [lfp_consequenceOp]
  exact transGen_iff_pow_pos r a b

/-- Naive bottom-up evaluation: `k` rounds of the consequence operator
starting from the empty relation derive exactly the facts provable by
unrolling the recursion to depth `≤ k` — i.e. the einsum powers up to `k`. -/
theorem iterate_consequenceOp_bot (r : α → α → Prop) :
    ∀ (k : ℕ) (a b : α),
      ((consequenceOp r)^[k] ⊥) a b ↔ ∃ m, 0 < m ∧ m ≤ k ∧ relPow r m a b := by
  intro k
  induction k with
  | zero =>
    intro a b
    simp only [Function.iterate_zero, id_eq]
    constructor
    · intro h
      exact h.elim
    · rintro ⟨m, hm, hmk, -⟩
      omega
  | succ k ih =>
    intro a b
    rw [Function.iterate_succ_apply']
    constructor
    · intro h
      rcases h with h | ⟨c, hac, hcb⟩
      · exact ⟨1, one_pos, by omega, ⟨b, h, rfl⟩⟩
      · obtain ⟨m, hm, hmk, hpow⟩ := (ih c b).mp hcb
        exact ⟨m + 1, by omega, by omega, ⟨c, hac, hpow⟩⟩
    · rintro ⟨m, hm, hmk, hpow⟩
      cases m with
      | zero => omega
      | succ m' =>
        obtain ⟨c, hac, hpow'⟩ := hpow
        cases Nat.eq_zero_or_pos m' with
        | inl h0 =>
          subst h0
          exact Or.inl (hpow' ▸ hac)
        | inr hpos =>
          exact Or.inr ⟨c, hac, (ih c b).mpr ⟨m', hpos, by omega, hpow'⟩⟩

/-- The matrix reading of naive evaluation: `k` rounds derive exactly the
entries where some power `≤ k` of the einsum is positive. -/
theorem iterate_consequenceOp_bot_iff_pow [Fintype α] [DecidableEq α]
    (r : α → α → Prop) (k : ℕ) (a b : α) :
    ((consequenceOp r)^[k] ⊥) a b
      ↔ ∃ m, 0 < m ∧ m ≤ k ∧ 0 < (relMatrix r ^ m) a b := by
  rw [iterate_consequenceOp_bot]
  exact exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ =>
    (relMatrix_pow_pos_iff r m a b).symm

/-! ## Saturation: derivations never need depth beyond the domain size -/

/-- A derivation of depth `n` yields a chain function through the domain. -/
lemma relPow_chain {r : α → α → Prop} :
    ∀ {n : ℕ} {a b : α}, relPow r n a b →
      ∃ f : ℕ → α, f 0 = a ∧ f n = b ∧ ∀ i < n, r (f i) (f (i + 1)) := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    exact ⟨fun _ => a, rfl, hab, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro a b hab
    obtain ⟨c, hac, hcb⟩ := hab
    obtain ⟨f, hf0, hfn, hstep⟩ := ih hcb
    refine ⟨fun i => if i = 0 then a else f (i - 1), if_pos rfl, ?_, ?_⟩
    · simp only [if_neg (by omega : n + 1 ≠ 0), Nat.add_sub_cancel]
      exact hfn
    · intro i hi
      by_cases h0 : i = 0
      · subst h0
        simpa [hf0] using hac
      · have harith : i + 1 - 1 = i - 1 + 1 := by omega
        simp only [if_neg h0, if_neg (by omega : i + 1 ≠ 0), harith]
        exact hstep (i - 1) (by omega)

/-- A chain function yields a derivation. -/
lemma chain_relPow {r : α → α → Prop} :
    ∀ (n : ℕ) (f : ℕ → α), (∀ i < n, r (f i) (f (i + 1))) →
      relPow r n (f 0) (f n) := by
  intro n
  induction n with
  | zero => intro f _; rfl
  | succ n ih =>
    intro f hstep
    exact ⟨f 1, hstep 0 (by omega),
      ih (fun i => f (i + 1)) fun i hi => hstep (i + 1) (by omega)⟩

/-- **Saturation.** On a finite domain, any derivable fact has a
derivation of depth at most `|α|`: a longer chain revisits a vertex and
can be cut. -/
theorem relPow_le_card [Fintype α] {r : α → α → Prop} :
    ∀ (m : ℕ) {a b : α}, 0 < m → relPow r m a b →
      ∃ p, 0 < p ∧ p ≤ Fintype.card α ∧ relPow r p a b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hm hpow
    by_cases hle : m ≤ Fintype.card α
    · exact ⟨m, hm, hle, hpow⟩
    · push Not at hle
      obtain ⟨f, hf0, hfm, hstep⟩ := relPow_chain hpow
      obtain ⟨i, j, hij, hfij⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin m => f i)
          (by simpa using hle)
      obtain ⟨i, j, hlt, hfij⟩ : ∃ i j : Fin m, i < j ∧ f i = f j := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨i, j, hlt, hfij⟩
        · exact ⟨j, i, hgt, hfij.symm⟩
      have hij' : (i : ℕ) < (j : ℕ) := hlt
      have hjm : (j : ℕ) < m := j.isLt
      set d := (j : ℕ) - (i : ℕ) with hd
      have hsteps : ∀ t < m - d,
          r ((fun t => if t ≤ (i : ℕ) then f t else f (t + d)) t)
            ((fun t => if t ≤ (i : ℕ) then f t else f (t + d)) (t + 1)) := by
        intro t ht
        by_cases h1 : t + 1 ≤ (i : ℕ)
        · simp only [if_pos (by omega : t ≤ (i : ℕ)), if_pos h1]
          exact hstep t (by omega)
        · by_cases h2 : t ≤ (i : ℕ)
          · have hti : t = (i : ℕ) := by omega
            simp only [if_pos h2, if_neg h1]
            rw [hti, hfij, show (i : ℕ) + 1 + d = (j : ℕ) + 1 from by omega]
            exact hstep j hjm
          · simp only [if_neg h2, if_neg (by omega : ¬t + 1 ≤ (i : ℕ)),
              show t + 1 + d = t + d + 1 from by omega]
            exact hstep (t + d) (by omega)
      have hchain := chain_relPow (m - d)
        (fun t => if t ≤ (i : ℕ) then f t else f (t + d)) hsteps
      simp only [if_pos (Nat.zero_le (i : ℕ)),
        if_neg (by omega : ¬m - d ≤ (i : ℕ)), hf0,
        show m - d + d = m from by omega, hfm] at hchain
      exact ih (m - d) (by omega) (by omega) hchain

/-- Bounded matrix form: reachability needs only the first `|α|` powers. -/
theorem transGen_iff_pow_le_card [Fintype α] [DecidableEq α]
    (r : α → α → Prop) (a b : α) :
    Relation.TransGen r a b
      ↔ ∃ m, 0 < m ∧ m ≤ Fintype.card α ∧ 0 < (relMatrix r ^ m) a b := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (transGen_iff_relPow r a b).mp h
    obtain ⟨p, hp, hpc, hpow⟩ := relPow_le_card (n + 1) (by omega) hn
    exact ⟨p, hp, hpc, (relMatrix_pow_pos_iff r p a b).mpr hpow⟩
  · rintro ⟨m, hm, -, hpow⟩
    cases m with
    | zero => omega
    | succ n =>
      exact (transGen_iff_relPow r a b).mpr
        ⟨n, (relMatrix_pow_pos_iff r (n + 1) a b).mp hpow⟩

/-- **Termination of naive evaluation.** On a finite domain the least
fixed point is reached after exactly `|α|` rounds of the consequence
operator: Datalog evaluation of the path program terminates. -/
theorem lfp_eq_iterate_card [Fintype α] (r : α → α → Prop) :
    (consequenceOp r).lfp = (consequenceOp r)^[Fintype.card α] ⊥ := by
  classical
  funext a b
  rw [lfp_consequenceOp]
  apply propext
  rw [iterate_consequenceOp_bot, transGen_iff_relPow]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨p, hp, hpc, hpow⟩ := relPow_le_card (n + 1) (by omega) hn
    exact ⟨p, hp, hpc, hpow⟩
  · rintro ⟨m, hm, -, hpow⟩
    cases m with
    | zero => omega
    | succ n => exact ⟨n, hpow⟩

/-! ## Back to graphs -/

/-- The relation matrix of a graph's adjacency relation is its adjacency
matrix. -/
theorem relMatrix_adj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    relMatrix G.Adj = G.adjMatrix ℝ := by
  ext i j
  rw [relMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [h]

/-- Graph reachability (in ≥ 1 step) is positivity of adjacency powers:
the Datalog path program run on a graph. -/
theorem reachable_iff_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Relation.TransGen G.Adj u v ↔ ∃ n, 0 < (G.adjMatrix ℝ ^ (n + 1)) u v := by
  rw [← relMatrix_adj]
  exact transGen_iff_pow_pos G.Adj u v

end VectorLogic
