/-
Copyright (c) 2026 Blake Vente. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Blake Vente, Claude
-/
import Barrington.BP
import Barrington.Circuit

/-!
# The easy direction: width-5 poly-length branching programs ⊆ `NC¹`

A length-`L` program evaluates to a product of `L` permutations in `S5`.  We
evaluate that product with a balanced binary tree of group multiplications:

* pad the program to length `2 ^ k` with identity instructions (`padTo`);
* for each segment and each target `g : S5`, build a circuit `segCircuit`
  deciding "the segment's product equals `g`": at a leaf this is a
  constant-size circuit reading one variable (`Instr.circuit`), and a segment
  of length `2 ^ (k+1)` splits in half, with
  `[prod = g] = ⋁_{h ∈ S5} [prodₗ = h] ∧ [prodᵣ = h⁻¹ * g]`,
  a 120-way OR of ANDs.  The OR is a *linear* chain (`bigOr`): it adds only a
  constant (`120 + 1`) to the depth per level, so the total depth is
  `O(k) = O(log L)`; concretely `depth ≤ 122 * k + 2`.

Since our circuits are trees, logarithmic depth already implies polynomial
size (`Circuit.size_lt_two_pow_depth`), so this places the program in `NC¹`.
-/

namespace Barrington

variable {n : ℕ}

/-! ### Generic circuit combinators -/

/-- The constant-false circuit `x₀ ∧ ¬x₀` (needs an input variable to read). -/
def Circuit.constFalse [NeZero n] : Circuit n :=
  (Circuit.input 0).and (Circuit.input 0).not

@[simp] theorem Circuit.eval_constFalse [NeZero n] (x : Fin n → Bool) :
    (Circuit.constFalse (n := n)).eval x = false := by
  simp [Circuit.constFalse]

@[simp] theorem Circuit.depth_constFalse [NeZero n] :
    (Circuit.constFalse (n := n)).depth = 2 := rfl

/-- Left fold of `or` over a list of circuits, starting from `acc`. -/
def Circuit.bigOr (acc : Circuit n) (l : List (Circuit n)) : Circuit n :=
  l.foldl Circuit.or acc

theorem Circuit.eval_bigOr (acc : Circuit n) (l : List (Circuit n))
    (x : Fin n → Bool) :
    (Circuit.bigOr acc l).eval x = (acc.eval x || l.any fun c => c.eval x) := by
  induction l generalizing acc with
  | nil => simp [Circuit.bigOr]
  | cons c l ih =>
      simp only [Circuit.bigOr, List.foldl_cons] at ih ⊢
      rw [ih, List.any_cons, Circuit.eval_or, Bool.or_assoc]

theorem Circuit.depth_bigOr_le {D : ℕ} (acc : Circuit n) (l : List (Circuit n))
    (hacc : acc.depth ≤ D) (hl : ∀ c ∈ l, c.depth ≤ D) :
    (Circuit.bigOr acc l).depth ≤ D + l.length := by
  induction l generalizing acc D with
  | nil => simpa [Circuit.bigOr] using hacc
  | cons c l ih =>
      simp only [Circuit.bigOr, List.foldl_cons, List.length_cons]
      have h1 : (acc.or c).depth ≤ D + 1 := by
        simp only [Circuit.depth_or]
        have := hl c List.mem_cons_self
        omega
      have h2 : ∀ c' ∈ l, c'.depth ≤ D + 1 :=
        fun c' hc' => (hl c' (List.mem_cons_of_mem _ hc')).trans (Nat.le_succ D)
      exact (ih (acc.or c) h1 h2).trans (by omega)

/-! ### Leaf circuits: one instruction -/

/-- The circuit deciding, for a single instruction, whether its contribution
equals `g`.  All four combinations of the hardwired tests `ifFalse = g`,
`ifTrue = g` are expressible over the single variable `var` without constant
gates. -/
def Instr.circuit (ins : Instr n) (g : S5) : Circuit n :=
  if ins.ifFalse = g then
    if ins.ifTrue = g then (Circuit.input ins.var).or (Circuit.input ins.var).not
    else (Circuit.input ins.var).not
  else
    if ins.ifTrue = g then Circuit.input ins.var
    else (Circuit.input ins.var).and (Circuit.input ins.var).not

theorem Instr.eval_circuit (ins : Instr n) (g : S5) (x : Fin n → Bool) :
    (ins.circuit g).eval x = decide (ins.eval x = g) := by
  unfold Instr.circuit Instr.eval
  split_ifs <;> cases hx : x ins.var <;> simp_all

theorem Instr.depth_circuit_le (ins : Instr n) (g : S5) :
    (ins.circuit g).depth ≤ 2 := by
  unfold Instr.circuit
  split_ifs <;> simp [Circuit.depth]

/-! ### The balanced segment evaluator -/

/-- A computable enumeration of all permutations of `Fin m`, via the
decomposition `Perm (Fin (m+1)) ≃ Fin (m+1) × Perm (Fin m)`. -/
def permsOfFin : (m : ℕ) → List (Equiv.Perm (Fin m))
  | 0 => [1]
  | m + 1 =>
      (List.finRange (m + 1) ×ˢ permsOfFin m).map fun p =>
        Equiv.Perm.decomposeFin.symm p

theorem mem_permsOfFin : ∀ (m : ℕ) (g : Equiv.Perm (Fin m)), g ∈ permsOfFin m
  | 0, g => by
      have hg : g = 1 := by
        ext i
        exact i.elim0
      simp [permsOfFin, hg]
  | m + 1, g => by
      have hg : Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin g) = g :=
        Equiv.symm_apply_apply _ _
      refine List.mem_map.mpr ⟨Equiv.Perm.decomposeFin g, ?_, hg⟩
      exact List.mem_product.mpr ⟨List.mem_finRange _, mem_permsOfFin m _⟩

theorem length_permsOfFin : ∀ m : ℕ, (permsOfFin m).length = Nat.factorial m
  | 0 => rfl
  | m + 1 => by
      rw [permsOfFin, List.length_map, List.length_product,
        List.length_finRange, length_permsOfFin m, Nat.factorial_succ]

/-- The list of all 120 elements of `S5`. -/
def allPerms : List S5 := permsOfFin 5

theorem length_allPerms : allPerms.length = 120 := by
  rw [allPerms, length_permsOfFin]
  norm_num [Nat.factorial]

theorem mem_allPerms (g : S5) : g ∈ allPerms := mem_permsOfFin 5 g

/-- `segCircuit k P g` decides whether the product of the length-`2 ^ k`
program `P` equals `g`, by halving: a leaf is `Instr.circuit`, and a split is
the 120-way OR of ANDs over the possible values of the left half's product.
(On programs of the wrong length the output is unspecified junk.) -/
def segCircuit [NeZero n] : ℕ → Program n → S5 → Circuit n
  | 0, [ins], g => ins.circuit g
  | 0, _, _ => Circuit.constFalse
  | k + 1, P, g =>
      Circuit.bigOr Circuit.constFalse <| allPerms.map fun h =>
        (segCircuit k (P.take (2 ^ k)) h).and
          (segCircuit k (P.drop (2 ^ k)) (h⁻¹ * g))

private theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) :
    a = b := by
  cases a <;> cases b <;> simp_all

theorem eval_segCircuit [NeZero n] :
    ∀ (k : ℕ) (P : Program n), P.length = 2 ^ k → ∀ (g : S5) (x : Fin n → Bool),
      (segCircuit k P g).eval x = decide (P.eval x = g)
  | 0, P, hP => by
      match P, hP with
      | [ins], _ =>
          intro g x
          simp [segCircuit, Instr.eval_circuit]
  | k + 1, P, hP => by
      intro g x
      have hpow : (2 : ℕ) ^ k ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
      have hA : (P.take (2 ^ k)).length = 2 ^ k := by
        rw [List.length_take, hP]
        exact min_eq_left hpow
      have hB : (P.drop (2 ^ k)).length = 2 ^ k := by
        rw [List.length_drop, hP, pow_succ]
        omega
      have hsplit : P.eval x =
          Program.eval (P.take (2 ^ k)) x * Program.eval (P.drop (2 ^ k)) x := by
        conv_lhs => rw [← List.take_append_drop (2 ^ k) P]
        rw [Program.eval_append]
      rw [segCircuit, Circuit.eval_bigOr, hsplit]
      apply bool_eq_of_iff
      simp only [Circuit.eval_constFalse, Bool.false_or, List.any_map,
        List.any_eq_true, Function.comp_apply, Circuit.eval_and,
        eval_segCircuit k _ hA, eval_segCircuit k _ hB, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨h, -, rfl, hb⟩
        rw [hb, mul_inv_cancel_left]
      · intro hab
        exact ⟨Program.eval (P.take (2 ^ k)) x, mem_allPerms _, rfl, by
          rw [← hab, inv_mul_cancel_left]⟩

theorem depth_segCircuit_le [NeZero n] :
    ∀ (k : ℕ) (P : Program n) (g : S5),
      (segCircuit k P g).depth ≤ 122 * k + 2
  | 0, P, g => by
      match P with
      | [ins] => exact ins.depth_circuit_le g
      | [] => simp [segCircuit]
      | _ :: _ :: _ => simp [segCircuit]
  | k + 1, P, g => by
      have hmem : ∀ c ∈ allPerms.map fun h =>
          (segCircuit k (P.take (2 ^ k)) h).and
            (segCircuit k (P.drop (2 ^ k)) (h⁻¹ * g)),
          c.depth ≤ 122 * k + 3 := by
        rintro c hc
        obtain ⟨h, -, rfl⟩ := List.mem_map.mp hc
        rw [Circuit.depth_and]
        have h1 := depth_segCircuit_le k (P.take (2 ^ k)) h
        have h2 := depth_segCircuit_le k (P.drop (2 ^ k)) (h⁻¹ * g)
        omega
      have := Circuit.depth_bigOr_le Circuit.constFalse _
        (by simp only [Circuit.depth_constFalse]; omega) hmem
      rw [segCircuit]
      refine this.trans ?_
      rw [List.length_map, length_allPerms]
      omega

/-! ### Padding to a power of two -/

/-- Pad a program to length `2 ^ k` with identity instructions. -/
def Program.padTo [NeZero n] (P : Program n) (k : ℕ) : Program n :=
  P ++ List.replicate (2 ^ k - P.length) (Instr.const 1)

theorem Program.eval_padTo [NeZero n] (P : Program n) (k : ℕ)
    (x : Fin n → Bool) : (P.padTo k).eval x = P.eval x := by
  rw [Program.padTo, Program.eval_append]
  suffices h : Program.eval (List.replicate (2 ^ k - P.length) (Instr.const 1)) x = 1 by
    rw [h, mul_one]
  rw [Program.eval, List.map_replicate, Instr.eval_const, List.prod_replicate,
    one_pow]

theorem Program.length_padTo [NeZero n] (P : Program n) (k : ℕ)
    (h : P.length ≤ 2 ^ k) : (P.padTo k).length = 2 ^ k := by
  rw [Program.padTo, List.length_append, List.length_replicate]
  omega

/-! ### The easy direction -/

/-- **Barrington, easy direction (per program).**  If a width-5 permutation
branching program `σ`-computes `f`, then `f` is computed by a Boolean circuit
of depth `O(log length)` — concretely `122 * ⌈log₂ (max length 1)⌉ + 2`. -/
theorem Program.exists_circuit [NeZero n] {P : Program n}
    {f : (Fin n → Bool) → Bool} {σ : S5} (hσ : IsFiveCycle σ)
    (hP : P.gComputes f σ) :
    ∃ C : Circuit n, (∀ x, C.eval x = f x) ∧
      C.depth ≤ 122 * Nat.clog 2 (max P.length 1) + 2 := by
  set k := Nat.clog 2 (max P.length 1) with hk
  have hle : P.length ≤ 2 ^ k :=
    le_trans (le_max_left _ _) (Nat.le_pow_clog (by norm_num) _)
  refine ⟨segCircuit k (P.padTo k) σ, fun x => ?_, depth_segCircuit_le ..⟩
  rw [eval_segCircuit k _ (P.length_padTo k hle) σ x, P.eval_padTo k x, hP x]
  have h1σ : (1 : S5) ≠ σ := fun h => hσ.ne_one h.symm
  cases hf : f x <;> simp [h1σ]

end Barrington
