import Playground.ThresholdCircuits

/-!
# Circuit composition for the Allender-Koucky amplification (step 3)

This module supplies the *composition machinery* the Allender-Koucky (AK) amplification
(`paper/notes/attack-kernel-and-harmony.md` §2.3, Theorem 11) runs on: multi-output circuit
bundles, substitution of a bundle into a circuit's inputs, and the three accounting lemmas
(depth adds, wires add with a clean over-approximation, eval composes). It builds directly on
`Playground/ThresholdCircuits.lean` (`TCircuit`, `eval`, `depth`, `wires`).

AK Theorem 11 is a **one-shot** substitution: a downward self-reduction expresses `f_n` with
`s(n)` oracle gates (each on `n^ε` sub-inputs) plus bounded-fan-in glue, then each oracle gate
is replaced by the assumed circuit for `f_{n^ε}`. The wire accounting is exactly
"number-of-substitution-points × max-sub-circuit-wires", which is the clean bound proved here
as `wires_subst_le`.

## Milestone M1 contents

* **`TBundle n m`** — a bundle of `m` threshold circuits over `n` inputs (`Fin m → TCircuit n`),
  with `TBundle.eval` (`Fin m → Bool`), `TBundle.depth` (`sup`), `TBundle.wires` (`∑`).
* **`TCircuit.subst`** — plug a bundle's `m` outputs into the `m` input-leaves of an outer
  `TCircuit m`, yielding a `TCircuit n`.
* **`leafCount`** — the number of input-leaf occurrences in a circuit (the count of
  substitution points), and `maxWires` — `sup` of a bundle's per-output wire counts.
* **Accounting lemmas.** `eval_subst` (eval of substitution = composition of evals);
  `depth_subst_le` (`depth (subst C B) ≤ C.depth + B.depth`); `wires_subst_le`
  (`wires (subst C B) ≤ C.wires + leafCount C * maxWires B`), plus the exact per-index
  version `wires_subst_eq`.

## Design choice for the wire bound

The *exact* accounting is `wires (subst C B) = C.wires + ∑ᵢ leafCountIdx C i · (B i).wires`
(`wires_subst_eq` below, with a per-input leaf-count `leafCountIdx`). Collapsing the per-index
sum to `leafCount C · maxWires B` (each `(B i).wires ≤ maxWires B`) gives the clean bound
`wires_subst_le`, which is the shape AK's proof uses (`s(n)` substitution points, each an
`n^k`-wire sub-circuit). Both are proved; downstream milestones use the clean over-approximation.

Zero `sorry`.
-/

set_option autoImplicit false

namespace ThresholdCircuits

open scoped BigOperators

/-! ## 1. Multi-output bundles -/

/-- A bundle of `m` threshold circuits over `n` Boolean inputs: a multi-output circuit whose
`j`-th output is the circuit `B j`. -/
abbrev TBundle (n m : ℕ) : Type := Fin m → TCircuit n

/-- Evaluate a bundle: the `j`-th output bit is `(B j).eval x`. -/
def TBundle.eval {n m : ℕ} (B : TBundle n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (B j).eval x

/-- Bundle depth: the max over outputs (a bundle is a parallel composition, so depth is the
deepest single output). -/
def TBundle.depth {n m : ℕ} (B : TBundle n m) : ℕ :=
  Finset.univ.sup fun j => (B j).depth

/-- Bundle wires: the sum over outputs (wires are additive across the parallel outputs; this is
an over-count when outputs share sub-circuits, matching the `wires` size measure). -/
def TBundle.wires {n m : ℕ} (B : TBundle n m) : ℕ :=
  ∑ j, (B j).wires

@[simp] lemma TBundle.eval_apply {n m : ℕ} (B : TBundle n m) (x : Fin n → Bool) (j : Fin m) :
    B.eval x j = (B j).eval x := rfl

lemma TBundle.depth_eq {n m : ℕ} (B : TBundle n m) :
    B.depth = Finset.univ.sup fun j => (B j).depth := rfl

lemma TBundle.wires_eq {n m : ℕ} (B : TBundle n m) :
    B.wires = ∑ j, (B j).wires := rfl

/-- Each output's depth is at most the bundle depth. -/
lemma TBundle.depth_le {n m : ℕ} (B : TBundle n m) (j : Fin m) : (B j).depth ≤ B.depth :=
  Finset.le_sup (f := fun j => (B j).depth) (Finset.mem_univ j)

/-! ## 2. Substitution: plug a bundle into a circuit's inputs -/

/-- **Substitution.** Replace every input-leaf `input i` of an outer circuit `C : TCircuit m`
by the bundle output `B i : TCircuit n`, producing a `TCircuit n`. Threshold gates are copied
structurally; only the leaves change. -/
def TCircuit.subst {n m : ℕ} : TCircuit m → TBundle n m → TCircuit n
  | .input i, B => B i
  | .thr k w θ c, B => TCircuit.thr k w θ (fun j => (c j).subst B)

@[simp] lemma subst_input {n m : ℕ} (i : Fin m) (B : TBundle n m) :
    (TCircuit.input i).subst B = B i := rfl

@[simp] lemma subst_thr {n m k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (c : Fin k → TCircuit m)
    (B : TBundle n m) :
    (TCircuit.thr k w θ c).subst B = TCircuit.thr k w θ (fun j => (c j).subst B) := rfl

/-! ## 3. `eval_subst`: substitution composes evaluations -/

/-- **Evaluation of a substitution is the composition of evaluations.** Running `subst C B` on
`x` equals running the outer circuit `C` on the bundle's output vector `B.eval x`. -/
theorem eval_subst {n m : ℕ} (C : TCircuit m) (B : TBundle n m) (x : Fin n → Bool) :
    (C.subst B).eval x = C.eval (B.eval x) := by
  induction C with
  | input i => rfl
  | thr k w θ c ih =>
      simp only [subst_thr, eval_thr]
      congr 1
      funext j
      exact ih j

/-! ## 4. `depth_subst_le`: depths add -/

/-- **Depth of a substitution adds.** The substituted circuit is at most as deep as the outer
circuit stacked on top of the bundle. -/
theorem depth_subst_le {n m : ℕ} (C : TCircuit m) (B : TBundle n m) :
    (C.subst B).depth ≤ C.depth + B.depth := by
  induction C with
  | input i =>
      simpa using B.depth_le i
  | thr k w θ c ih =>
      rw [subst_thr, depth_thr, depth_thr]
      -- goal: (sup_j (subst (c j) B).depth) + 1 ≤ (sup_j (c j).depth + 1) + B.depth
      have hsup : (Finset.univ.sup fun j => ((c j).subst B).depth)
          ≤ (Finset.univ.sup fun j => (c j).depth) + B.depth := by
        refine Finset.sup_le fun j _ => ?_
        exact le_trans (ih j)
          (Nat.add_le_add_right
            (Finset.le_sup (f := fun j => (c j).depth) (Finset.mem_univ j)) B.depth)
      calc (Finset.univ.sup fun j => ((c j).subst B).depth) + 1
          ≤ ((Finset.univ.sup fun j => (c j).depth) + B.depth) + 1 :=
            Nat.add_le_add_right hsup 1
        _ = ((Finset.univ.sup fun j => (c j).depth) + 1) + B.depth := by ring

/-! ## 5. Leaf counting and `wires_subst`: wires add -/

/-- The number of input-leaf occurrences in a circuit — the count of substitution points a
bundle plugs into. -/
def TCircuit.leafCount {n : ℕ} : TCircuit n → ℕ
  | .input _ => 1
  | .thr _ _ _ c => ∑ j, (c j).leafCount

/-- Per-input leaf count: the number of occurrences of the specific input `i`. Summing
`leafCountIdx C i` over `i` recovers `leafCount C`. -/
def TCircuit.leafCountIdx {n : ℕ} : TCircuit n → Fin n → ℕ
  | .input i, i' => if i = i' then 1 else 0
  | .thr _ _ _ c, i' => ∑ j, (c j).leafCountIdx i'

@[simp] lemma leafCount_input {n : ℕ} (i : Fin n) : (TCircuit.input i).leafCount = 1 := rfl

lemma leafCount_thr {n k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (c : Fin k → TCircuit n) :
    (TCircuit.thr k w θ c).leafCount = ∑ j, (c j).leafCount := rfl

/-- The max per-output wire count of a bundle: the size of the largest sub-circuit that
substitution splices in. -/
def TBundle.maxWires {n m : ℕ} (B : TBundle n m) : ℕ :=
  Finset.univ.sup fun i => (B i).wires

lemma TBundle.wires_le_maxWires {n m : ℕ} (B : TBundle n m) (i : Fin m) :
    (B i).wires ≤ B.maxWires :=
  Finset.le_sup (f := fun i => (B i).wires) (Finset.mem_univ i)

/-- `leafCount` is the sum of the per-input leaf counts. -/
lemma leafCount_eq_sum_leafCountIdx {n : ℕ} (C : TCircuit n) :
    C.leafCount = ∑ i, C.leafCountIdx i := by
  induction C with
  | input i =>
      simp only [leafCount_input, TCircuit.leafCountIdx]
      rw [Finset.sum_eq_single i] <;> simp_all [Ne.symm]
  | thr k w θ c ih =>
      simp only [leafCount_thr, TCircuit.leafCountIdx]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => ih j

/-- **Exact wire accounting.** Substitution keeps all of the outer circuit's own wires and adds,
for each input `i`, `leafCountIdx C i` copies of the sub-circuit `B i`'s wires. -/
theorem wires_subst_eq {n m : ℕ} (C : TCircuit m) (B : TBundle n m) :
    (C.subst B).wires = C.wires + ∑ i, (C.leafCountIdx i) * (B i).wires := by
  induction C with
  | input i =>
      simp only [subst_input, wires_input, Nat.zero_add, TCircuit.leafCountIdx]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ i) h
  | thr k w θ c ih =>
      rw [subst_thr, wires_thr, wires_thr]
      -- ∑_j (subst (c j) B).wires  vs  ∑_j (c j).wires
      have hstep : (∑ j, ((c j).subst B).wires)
          = (∑ j, (c j).wires) + ∑ i, ((TCircuit.thr k w θ c).leafCountIdx i) * (B i).wires := by
        simp only [ih]
        rw [Finset.sum_add_distrib]
        congr 1
        -- ∑_j ∑_i (leafCountIdx (c j) i)*(B i).wires = ∑_i (∑_j leafCountIdx (c j) i)*(B i).wires
        rw [Finset.sum_comm]
        simp only [TCircuit.leafCountIdx, Finset.sum_mul]
      rw [hstep]
      ring

/-- **Clean wire accounting (the AK bound).** Substitution adds at most `leafCount C · maxWires B`
wires on top of the outer circuit: the number of substitution points times the largest
sub-circuit spliced in. This is the shape of the Allender-Koucky Theorem 11 wire count
(`s(n)` oracle gates each replaced by the assumed `n^k`-wire circuit). -/
theorem wires_subst_le {n m : ℕ} (C : TCircuit m) (B : TBundle n m) :
    (C.subst B).wires ≤ C.wires + C.leafCount * B.maxWires := by
  rw [wires_subst_eq]
  refine Nat.add_le_add_left ?_ _
  calc (∑ i, (C.leafCountIdx i) * (B i).wires)
      ≤ ∑ i, (C.leafCountIdx i) * B.maxWires :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (B.wires_le_maxWires i)
    _ = (∑ i, C.leafCountIdx i) * B.maxWires := by rw [Finset.sum_mul]
    _ = C.leafCount * B.maxWires := by rw [leafCount_eq_sum_leafCountIdx]

/-! # Milestone M2 — decision ↔ product transfer for `WordS5`

The S5 word problem has two circuit shapes:

* a **product bundle** — `7` output bits encoding the S5 product `∏ wᵢ` (7 bits because
  `Fintype.card (Equiv.Perm (Fin 5)) = 120 ≤ 128 = 2⁷`, `card_permFive`/`exists_encoding`);
* the **decision family** — for each target `γ`, one bit `[∏ wᵢ = γ]`.

We prove the two *cheap* transfer directions with constant-factor accounting, following the
coordinator's steer: the correctness contract is a **`Prop`** (`BundleComputesEnc` /
`DecidesEq`) over an abstract `prodOf : (Fin N → Bool) → Equiv.Perm (Fin 5)` — "the S5 product
the input encodes" — rather than baked into a structure, so M3's product-tree induction can
thread the same contract. The bit encoding `enc` is an injective
`Equiv.Perm (Fin 5) → Fin 7 → Bool`; its 7-bit width is *justified* (not assumed) by the
card fact.

* **(product ⇒ decision).** From a product bundle `B` computing `enc (prodOf x)`, each decision
  circuit `decideEqCirc enc γ B` is `B` plus **one comparison gate** (a single threshold gate on
  the 7 output bits): `depth = B.depth + 1`, `wires = 7 + B.wires`.
* **(decision ⇒ product).** From decision circuits `D γ` for all `120` targets, product bit `j`
  is an **OR over the fixed set `{γ : enc γ j = true}`** — at most `card (Perm (Fin 5)) = 120`
  decisions — realized as one OR gate `orGateFin`: `depth ≤ (maxⱼ decision depth) + 1`,
  `wires = card (Perm (Fin 5)) + ∑ decision wires`.
-/

open Equiv

/-! ## 6. The letter count as a card fact (not a magic number) -/

/-- `S₅` has `120` letters — proved once, reused. Kept as `Fintype.card (Equiv.Perm (Fin 5))`
everywhere below so the `120` is never a bare literal. -/
lemma card_permFive : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
  simp only [Fintype.card_perm, Fintype.card_fin]; decide

/-- `7` bits suffice to encode an `S₅` letter: `120 ≤ 2⁷ = 128`. -/
lemma card_permFive_le_bits :
    Fintype.card (Equiv.Perm (Fin 5)) ≤ Fintype.card (Fin 7 → Bool) := by
  rw [card_permFive]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  decide

/-- **The 7-bit width is justified, not assumed.** Because `card (Perm (Fin 5)) = 120 ≤ 2⁷`
there is an injective encoding of `S₅` letters into `7` bits — the `enc` the transfer theorems
below take as data. -/
lemma exists_encoding :
    ∃ enc : Equiv.Perm (Fin 5) → (Fin 7 → Bool), Function.Injective enc := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card_permFive_le_bits
  exact ⟨e, e.injective⟩

/-! ## 7. Bool/integer helper facts -/

lemma decide_eq_self (b : Bool) : decide (b = true) = b := by cases b <;> rfl

lemma boolToInt_nonneg (b : Bool) : 0 ≤ boolToInt b := by cases b <;> simp [boolToInt]

lemma boolToInt_mul (a b : Bool) : boolToInt a * boolToInt b = boolToInt (a && b) := by
  cases a <;> cases b <;> simp [boolToInt]

/-- A sum of `0/1` indicator weights is `≥ 1` iff some indicator fires. -/
lemma one_le_sum_boolToInt_iff {ι : Type*} [Fintype ι] (p : ι → Bool) :
    1 ≤ ∑ i, boolToInt (p i) ↔ ∃ i, p i = true := by
  constructor
  · intro h
    by_contra hne
    simp only [not_exists, Bool.not_eq_true] at hne
    have hz : ∀ i, boolToInt (p i) = 0 := fun i => by simp [hne i, boolToInt]
    rw [Finset.sum_congr rfl (fun i _ => hz i)] at h
    simp at h
  · rintro ⟨i₀, hi₀⟩
    calc (1 : ℤ) = boolToInt (p i₀) := by rw [hi₀]; simp
      _ ≤ ∑ i, boolToInt (p i) :=
        Finset.single_le_sum (fun i _ => boolToInt_nonneg (p i)) (Finset.mem_univ i₀)

/-! ## 8. The contracts (Props threading into M3) -/

/-- **Product-bundle contract (a `Prop`).** `B` computes the S5 product bits: on every input,
the `j`-th output bit is the `j`-th bit of `enc (prodOf x)`, the encoding of the S5 product the
input represents. Stated as a `Prop` over an abstract `prodOf` so M3's product-tree induction
threads it unchanged. -/
def BundleComputesEnc {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (prodOf : (Fin N → Bool) → Equiv.Perm (Fin 5)) (B : TBundle N 7) : Prop :=
  ∀ x j, (B j).eval x = enc (prodOf x) j

/-- **Decision contract (a `Prop`).** `C` decides whether the encoded S5 product equals `γ`. -/
def DecidesEq {N : ℕ} (prodOf : (Fin N → Bool) → Equiv.Perm (Fin 5)) (γ : Equiv.Perm (Fin 5))
    (C : TCircuit N) : Prop :=
  ∀ x, C.eval x = decide (prodOf x = γ)

/-! ## 9. Product ⇒ decision: one comparison gate -/

/-- **The comparison gate.** One threshold gate over the `7` product-bundle outputs that fires
iff the `7` bits equal `enc γ`: weight `+1` on bits where `enc γ` is `1`, `-1` where it is `0`,
threshold = number of `1`-bits. The weighted sum is maximal (`= θ`) exactly when every bit
matches `enc γ`. -/
def decideEqCirc {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool) (γ : Equiv.Perm (Fin 5))
    (B : TBundle N 7) : TCircuit N :=
  TCircuit.thr 7 (fun j => if enc γ j then (1 : ℤ) else -1)
    (∑ j, boolToInt (enc γ j)) (fun j => B j)

/-- **Product ⇒ decision correctness.** A comparison gate on a product bundle decides `= γ`. -/
theorem decideEqCirc_decides {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (henc : Function.Injective enc) (prodOf : (Fin N → Bool) → Equiv.Perm (Fin 5))
    (B : TBundle N 7) (hB : BundleComputesEnc enc prodOf B) (γ : Equiv.Perm (Fin 5)) :
    DecidesEq prodOf γ (decideEqCirc enc γ B) := by
  intro x
  -- the 7 bundle outputs equal `enc (prodOf x)`
  have hy : (fun j => (B j).eval x) = (fun j => enc (prodOf x) j) := funext (hB x)
  rw [decideEqCirc, eval_thr, hy, thrEval]
  -- pointwise: term j ≤ boolToInt (enc γ j)
  set w : Fin 7 → ℤ := fun j => if enc γ j then (1 : ℤ) else -1 with hw
  have hle : ∀ j, w j * boolToInt (enc (prodOf x) j) ≤ boolToInt (enc γ j) := by
    intro j; simp only [hw]
    cases hg : enc γ j <;> cases hp : enc (prodOf x) j <;> simp [boolToInt]
  have hsum_le : weightedSum w (fun j => enc (prodOf x) j) ≤ ∑ j, boolToInt (enc γ j) := by
    rw [weightedSum]; exact Finset.sum_le_sum (fun j _ => hle j)
  rw [decide_eq_decide]
  constructor
  · intro hge
    have heq : weightedSum w (fun j => enc (prodOf x) j) = ∑ j, boolToInt (enc γ j) :=
      le_antisymm hsum_le hge
    rw [weightedSum] at heq
    have hpt := (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp heq
    apply henc
    funext j
    have hj := hpt j (Finset.mem_univ j)
    simp only [hw] at hj
    cases hg : enc γ j <;> cases hp : enc (prodOf x) j <;>
      simp [boolToInt, hg, hp] at hj ⊢
  · intro hPγ
    have hmatch : weightedSum w (fun j => enc (prodOf x) j) = ∑ j, boolToInt (enc γ j) := by
      rw [weightedSum, hPγ]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [hw]; cases enc γ j <;> simp [boolToInt]
    rw [hmatch]

/-- Depth of a comparison gate: one above the bundle. -/
lemma decideEqCirc_depth {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (γ : Equiv.Perm (Fin 5)) (B : TBundle N 7) :
    (decideEqCirc enc γ B).depth = B.depth + 1 := rfl

/-- Wires of a comparison gate: the bundle wires plus the `7`-wire comparison. -/
lemma decideEqCirc_wires {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (γ : Equiv.Perm (Fin 5)) (B : TBundle N 7) :
    (decideEqCirc enc γ B).wires = 7 + B.wires := rfl

/-! ## 10. Decision ⇒ product: an OR of ≤ 120 decisions per bit -/

/-- **A selected-OR gate over a finite index.** One threshold gate (weights `= boolToInt (sel i)`,
threshold `1`) that fires iff some selected input fires. The fan-in is `Fintype.card ι`; used
below with `ι = Equiv.Perm (Fin 5)` so each product bit is an OR over the `120` targets. -/
noncomputable def orGateFin {N : ℕ} {ι : Type*} [Fintype ι] (sel : ι → Bool)
    (f : ι → TCircuit N) : TCircuit N :=
  TCircuit.thr (Fintype.card ι)
    (fun k => boolToInt (sel ((Fintype.equivFin ι).symm k))) 1
    (fun k => f ((Fintype.equivFin ι).symm k))

/-- The selected-OR gate fires iff some *selected* input fires. -/
theorem eval_orGateFin {N : ℕ} {ι : Type*} [Fintype ι] (sel : ι → Bool) (f : ι → TCircuit N)
    (x : Fin N → Bool) :
    (orGateFin sel f).eval x = decide (∃ i, sel i = true ∧ (f i).eval x = true) := by
  have hsum : weightedSum (fun k => boolToInt (sel ((Fintype.equivFin ι).symm k)))
        (fun k => (f ((Fintype.equivFin ι).symm k)).eval x)
      = ∑ i, boolToInt (sel i && (f i).eval x) := by
    rw [weightedSum, ← Equiv.sum_comp (Fintype.equivFin ι).symm
      (fun i => boolToInt (sel i && (f i).eval x))]
    exact Finset.sum_congr rfl (fun k _ => boolToInt_mul _ _)
  simp only [orGateFin, eval_thr, thrEval, hsum]
  rw [decide_eq_decide, one_le_sum_boolToInt_iff]
  simp only [Bool.and_eq_true]

/-- Depth of a selected-OR gate: one above the deepest input. -/
theorem depth_orGateFin_le {N : ℕ} {ι : Type*} [Fintype ι] (sel : ι → Bool)
    (f : ι → TCircuit N) :
    (orGateFin sel f).depth ≤ (Finset.univ.sup fun i => (f i).depth) + 1 := by
  rw [orGateFin, depth_thr]
  refine Nat.add_le_add_right (Finset.sup_le fun k _ => ?_) 1
  exact Finset.le_sup (f := fun i => (f i).depth) (Finset.mem_univ _)

/-- Wires of a selected-OR gate: `card ι` (the fan-in) plus the input wires. -/
theorem wires_orGateFin {N : ℕ} {ι : Type*} [Fintype ι] (sel : ι → Bool)
    (f : ι → TCircuit N) :
    (orGateFin sel f).wires = Fintype.card ι + ∑ i, (f i).wires := by
  rw [orGateFin, wires_thr]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => (f i).wires)

/-- **The product bundle from decision circuits.** Bit `j` is the OR, over the fixed set of
targets `γ` with `enc γ j = true`, of the decision circuits `D γ`. -/
noncomputable def productBundleCirc {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → TCircuit N) : TBundle N 7 :=
  fun j => orGateFin (fun γ => enc γ j) D

/-- **Decision ⇒ product correctness.** ORing the decision circuits over `{γ : enc γ j = true}`
recovers the product bit `enc (prodOf x) j`. Uses that exactly one `γ` (namely `prodOf x`)
satisfies `prodOf x = γ`. -/
theorem productBundleCirc_computes {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (prodOf : (Fin N → Bool) → Equiv.Perm (Fin 5)) (D : Equiv.Perm (Fin 5) → TCircuit N)
    (hD : ∀ γ, DecidesEq prodOf γ (D γ)) :
    BundleComputesEnc enc prodOf (productBundleCirc enc D) := by
  intro x j
  have hiff : (∃ γ, enc γ j = true ∧ (D γ).eval x = true) ↔ enc (prodOf x) j = true := by
    constructor
    · rintro ⟨γ, hγ, hDγ⟩
      rw [hD γ x] at hDγ
      have : prodOf x = γ := of_decide_eq_true hDγ
      rw [this]; exact hγ
    · intro h
      exact ⟨prodOf x, h, by rw [hD (prodOf x) x]; simp⟩
  have hev : (productBundleCirc enc D j).eval x
      = decide (∃ γ, enc γ j = true ∧ (D γ).eval x = true) := eval_orGateFin _ _ x
  rw [hev, decide_eq_decide.mpr hiff]
  exact decide_eq_self _

/-- Depth accounting for the product bundle: one above the deepest decision circuit. -/
theorem productBundleCirc_depth_le {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → TCircuit N) :
    (productBundleCirc enc D).depth ≤ (Finset.univ.sup fun γ => (D γ).depth) + 1 := by
  refine Finset.sup_le fun j _ => ?_
  exact depth_orGateFin_le (fun γ => enc γ j) D

/-- Wire accounting for the product bundle: each of the `7` bits is an OR over the
`card (Perm (Fin 5)) = 120` targets, so total `= 7 · (120 + ∑ decision wires)`. -/
theorem productBundleCirc_wires {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → TCircuit N) :
    (productBundleCirc enc D).wires
      = 7 * (Fintype.card (Equiv.Perm (Fin 5)) + ∑ γ, (D γ).wires) := by
  rw [TBundle.wires_eq]
  have hbit : ∀ j : Fin 7, (productBundleCirc enc D j).wires
      = Fintype.card (Equiv.Perm (Fin 5)) + ∑ γ, (D γ).wires :=
    fun j => wires_orGateFin (fun γ => enc γ j) D
  rw [Finset.sum_congr rfl (fun j _ => hbit j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-! # Milestone M3 (a) — the block-splitting product identity (load-bearing)

The combinatorial core of the AK product-tree self-reduction, done first and in pure monoid
generality (it is the associativity fact the whole tree rests on): splitting a word into
consecutive blocks and multiplying the block-products recovers the whole product.

* `chunk b l` splits `l` into consecutive blocks of size `b + 1` (the `+1` keeps the block size
  positive, so the well-founded recursion terminates; the *last* block may be shorter, which the
  M3(c) accounting will handle honestly). `flatten_chunk` proves the partition property
  `(chunk b l).flatten = l`.
* `prod_blocks` is the general identity `(blocks.map prod).prod = blocks.flatten.prod`
  (`= List.prod_flatten.symm`); `prod_map_prod_chunk` specializes it to `chunk`:
  `((chunk b l).map prod).prod = l.prod` — one product-tree level preserves the product.

The tree (M3(b)/(c)) will iterate `fun l => (chunk b l).map List.prod` (branching `b + 1 ≥ 2`),
using `prod_map_prod_chunk` at each level for correctness. Kept over `List M` for any monoid `M`;
the `WordS5` instantiation (`M = Equiv.Perm (Fin 5)`, `l = List.ofFn w`) plugs in at circuit
time via the M2 `prodOf` contract.
-/

section BlockSplitting

variable {M : Type*}

/-- Split a list into consecutive blocks of size `b + 1` (last block possibly shorter). -/
def chunk (b : ℕ) : List M → List (List M)
  | [] => []
  | (x :: xs) => (x :: xs).take (b + 1) :: chunk b ((x :: xs).drop (b + 1))
  termination_by l => l.length
  decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- **Partition property.** Flattening the blocks recovers the original list. -/
lemma flatten_chunk (b : ℕ) (l : List M) : (chunk b l).flatten = l := by
  match l with
  | [] => simp [chunk]
  | x :: xs =>
    rw [chunk, List.flatten_cons, flatten_chunk b ((x :: xs).drop (b + 1))]
    exact List.take_append_drop (b + 1) (x :: xs)
  termination_by l.length
  decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- **The general block-splitting identity.** The product of the block-products equals the
product of the concatenation. (A named wrapper of `List.prod_flatten`.) -/
lemma prod_blocks [Monoid M] (blocks : List (List M)) :
    (blocks.map List.prod).prod = blocks.flatten.prod :=
  (List.prod_flatten).symm

/-- **One product-tree level preserves the product.** Replacing each block of `l` by its product
does not change the overall product — the associativity fact the tree rests on. -/
lemma prod_map_prod_chunk [Monoid M] (b : ℕ) (l : List M) :
    ((chunk b l).map List.prod).prod = l.prod := by
  rw [prod_blocks, flatten_chunk]

/-! ### Length bounds on `chunk` (height existence; exact blocks-count deferred to M3(c)) -/

/-- Chunking never increases the length (number of blocks ≤ number of elements). -/
lemma length_chunk_le_self (b : ℕ) (l : List M) : (chunk b l).length ≤ l.length := by
  match l with
  | [] => simp [chunk]
  | x :: xs =>
    rw [chunk, List.length_cons]
    have ih := length_chunk_le_self b ((x :: xs).drop (b + 1))
    simp only [List.length_drop, List.length_cons] at ih ⊢
    omega
  termination_by l.length
  decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- **Terminal collapse.** A nonempty word that fits in one block chunks to `[l]`. -/
lemma chunk_of_length_le (b : ℕ) {l : List M} (hne : l ≠ []) (h : l.length ≤ b + 1) :
    chunk b l = [l] := by
  match l with
  | [] => exact absurd rfl hne
  | x :: xs =>
    rw [chunk, List.take_of_length_le h, List.drop_eq_nil_of_le h, chunk]

/-- **The exact blocks-count** (the M3(c) wire-accounting seed): chunking a length-`L` word
into blocks of size `b + 1` produces `⌈L/(b+1)⌉ = (L + b)/(b + 1)` blocks. Kept in Nat division
so `omega`/`Nat` arithmetic can consume it at assembly; no real-valued division. -/
lemma length_chunk (b : ℕ) (l : List M) : (chunk b l).length = (l.length + b) / (b + 1) := by
  match l with
  | [] => simp [chunk, Nat.div_eq_of_lt (Nat.lt_succ_self b)]
  | x :: xs =>
    rw [chunk, List.length_cons, length_chunk b ((x :: xs).drop (b + 1))]
    rw [List.length_drop, List.length_cons]
    rcases Nat.lt_or_ge (xs.length + 1) (b + 1) with hL | hL
    · have hz1 : xs.length + 1 - (b + 1) + b = b := by omega
      have hz3 : (xs.length + 1 + b) / (b + 1) = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hz1, hz3, Nat.div_eq_of_lt (Nat.lt_succ_self b)]
    · have h1 : xs.length + 1 - (b + 1) + b = (xs.length + 1 + b) - (b + 1) := by omega
      have h2 : (xs.length + 1 + b) - (b + 1) + (b + 1) = xs.length + 1 + b := by omega
      rw [h1]
      conv_rhs => rw [← h2, Nat.add_div_right _ (Nat.succ_pos b)]
  termination_by l.length
  decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- With branching `b + 1 ≥ 2` (`1 ≤ b`), a list of `≥ 2` elements strictly shrinks under
chunking — the product tree makes progress, so a finite height reaches a single block. -/
lemma length_chunk_lt (b : ℕ) {l : List M} (hb : 1 ≤ b) (h : 2 ≤ l.length) :
    (chunk b l).length < l.length := by
  match l with
  | [] => simp at h
  | x :: xs =>
    rw [chunk, List.length_cons]
    have ih := length_chunk_le_self b ((x :: xs).drop (b + 1))
    simp only [List.length_drop, List.length_cons] at ih h ⊢
    omega

/-- **The `j`-th block explicitly.** Block `j` of `chunk b l` is the `(b+1)`-sized window of `l`
starting at `j·(b+1)`: `l.drop (j·(b+1)) |>.take (b+1)`. This is the identity that ties each
product-tree node to a concrete slice of the input word (the seed of the M3(c) wire accounting
and of Step B's per-block routing correctness). -/
lemma getElem_chunk (b : ℕ) (l : List M) (j : ℕ) (hj : j < (chunk b l).length) :
    (chunk b l)[j] = (l.drop (j * (b + 1))).take (b + 1) := by
  match l with
  | [] => simp [chunk] at hj
  | x :: xs =>
      match j with
      | 0 => simp only [chunk, List.getElem_cons_zero, Nat.zero_mul, List.drop_zero]
      | j + 1 =>
          have hce : chunk b (x :: xs)
              = (x :: xs).take (b + 1) :: chunk b ((x :: xs).drop (b + 1)) := by rw [chunk]
          rw [hce, List.length_cons] at hj
          have hlen : j < (chunk b ((x :: xs).drop (b + 1))).length := by omega
          simp only [hce, List.getElem_cons_succ]
          rw [getElem_chunk b ((x :: xs).drop (b + 1)) j hlen, List.drop_drop]
          congr 2
          ring
  termination_by l.length
  decreasing_by simp only [List.length_drop, List.length_cons]; omega

end BlockSplitting

/-! # Milestone M3 (b) — the height-iterated product tree (pure-math correctness)

The product tree, at the word level: one *level* replaces every block of `b + 1` consecutive
letters by that block's product (`level b := fun l => (chunk b l).map List.prod`); the tree is
`level b` iterated by the tree height. This is the induction backbone the circuit tree (M3(c))
mirrors gate-for-gate.

* `level_prod` — one level preserves the product (`= prod_map_prod_chunk`).
* `iterate_level_prod` — **the tree computes the product**: iterating the level map any number of
  heights preserves the product, proved by induction on height.
* `level_of_length_le` — the terminal case: once a level's word fits in one block it collapses to
  the singleton `[l.prod]` (the tree's single output node).
* `length_level` / shrink — each level's word length is the number of blocks
  (`= (chunk b l).length`), which strictly shrinks for `≥ 2` letters, so a finite height reaches
  the singleton. The exact blocks-count `(len + b)/(b + 1)` — the M3(c) wire-accounting seed — is
  proved there, not here.
-/

section ProductTree

variable {M : Type*} [Monoid M]

/-- One product-tree level: replace each block of `b + 1` letters by its product. -/
def level (b : ℕ) (l : List M) : List M := (chunk b l).map List.prod

@[simp] lemma length_level (b : ℕ) (l : List M) : (level b l).length = (chunk b l).length :=
  List.length_map _

/-- The blocks-count as the next level's word length: `(L + b)/(b + 1)`. -/
lemma length_level_eq (b : ℕ) (l : List M) : (level b l).length = (l.length + b) / (b + 1) := by
  rw [length_level, length_chunk]

/-- **One level preserves the product.** -/
@[simp] lemma level_prod (b : ℕ) (l : List M) : (level b l).prod = l.prod :=
  prod_map_prod_chunk b l

/-- **The product tree computes the product.** Iterating the level map for any height `h`
preserves the product — proved by induction on the height. -/
theorem iterate_level_prod (b h : ℕ) (l : List M) : ((level b)^[h] l).prod = l.prod := by
  induction h generalizing l with
  | zero => simp
  | succ h ih => rw [Function.iterate_succ_apply, ih (level b l), level_prod]

/-- The tree's single output node: once the word fits in one block, the level is `[l.prod]`. -/
lemma level_of_length_le (b : ℕ) {l : List M} (hne : l ≠ []) (h : l.length ≤ b + 1) :
    level b l = [l.prod] := by
  rw [level, chunk_of_length_le b hne h]; simp

/-- Each level strictly shrinks a `≥ 2`-letter word (branching `b + 1 ≥ 2`). -/
lemma length_level_lt (b : ℕ) {l : List M} (hb : 1 ≤ b) (h : 2 ≤ l.length) :
    (level b l).length < l.length := by
  rw [length_level]; exact length_chunk_lt b hb h

/-- **The `j`-th product-tree node value explicitly.** Entry `j` of one level is the product of
the `(b+1)`-window of `l` starting at `j·(b+1)` — the value the `j`-th node of that level computes.
This is the fact Step B's per-block correctness matches its routed product bundle against. -/
lemma getElem_level (b : ℕ) (l : List M) (j : ℕ) (hj : j < (level b l).length) :
    (level b l)[j] = ((l.drop (j * (b + 1))).take (b + 1)).prod := by
  have hj' : j < (chunk b l).length := by rwa [length_level] at hj
  simp only [level, List.getElem_map]
  rw [getElem_chunk b l j hj']

end ProductTree

/-! # Milestone M3 (c) — groundwork: wire-free input routing

The product-tree circuit assembly routes each block's input bits into an assumed product bundle.
Realizing routing as `TCircuit.subst` by a bundle of pure **input-leaves** makes it *free* — no
extra gates, no extra depth, no extra wires — which is what lets the tree's wire count be exactly
`∑ levels (#nodes · bundle wires)` with nothing lost to plumbing. These three lemmas are the
primitive; the block index map and level assembly that consume them are specified in the handoff
comment at the end of this file.
-/

section Routing

/-- Route the `m` inputs of an inner circuit to `m` chosen input-leaves of an `N`-input space:
the wire-free projection bundle. -/
def routeInputs {n N : ℕ} (r : Fin n → Fin N) : TBundle N n := fun i => TCircuit.input (r i)

@[simp] lemma routeInputs_depth {n N : ℕ} (r : Fin n → Fin N) : (routeInputs r).depth = 0 :=
  le_antisymm (Finset.sup_le fun _ _ => le_refl 0) (Nat.zero_le _)

@[simp] lemma routeInputs_wires {n N : ℕ} (r : Fin n → Fin N) : (routeInputs r).wires = 0 := by
  simp [TBundle.wires, routeInputs]

/-- **Routing composes as reindexing.** Substituting a routing bundle into `C` evaluates `C` on
the reindexed input. -/
theorem eval_subst_routeInputs {n N : ℕ} (C : TCircuit n) (r : Fin n → Fin N)
    (x : Fin N → Bool) :
    (C.subst (routeInputs r)).eval x = C.eval (fun i => x (r i)) := by
  rw [eval_subst]
  rfl

/-- **Routing is wire-free.** Substituting an input-leaf bundle adds no wires. -/
theorem wires_subst_routeInputs {n N : ℕ} (C : TCircuit n) (r : Fin n → Fin N) :
    (C.subst (routeInputs r)).wires = C.wires := by
  rw [wires_subst_eq]
  simp [routeInputs]

/-- **Routing is depth-free.** Substituting an input-leaf bundle adds no depth. -/
theorem depth_subst_routeInputs_le {n N : ℕ} (C : TCircuit n) (r : Fin n → Fin N) :
    (C.subst (routeInputs r)).depth ≤ C.depth := by
  have := depth_subst_le C (routeInputs r)
  simpa using this

end Routing

/-! # Milestone M3 (c)(ii) — Step A: word bit-layout plumbing (7 bits per letter)

A length-`L` word of `S₅` letters is laid out as `7 · L` bits: letter `i : Fin L`, bit
`c : Fin 7` sit at the global index `finFlatten i c = 7·i + c`. `finSplitLetter`/`finSplitBit`
are its inverse (letter = `idx / 7`, bit = `idx % 7`); together they exhibit `finFlatten` as the
bijection `Fin L × Fin 7 ≃ Fin (7·L)` in the split form the block-routing of Step B consumes.

`decodeWord dec L` reads the `i`-th letter off the layout via a decoder `dec`, and `wordProd dec L`
takes the ordered `S₅` product of the decoded letters — the concrete `prodOf` that instantiates
every M2 contract (`BundleComputesEnc enc (wordProd dec m) B`).
-/

section WordPlumbing

/-- Global bit index of letter `i`'s bit `c` in a 7-bits-per-letter layout of a length-`L` word:
`7·i + c`. -/
def finFlatten {L : ℕ} (i : Fin L) (c : Fin 7) : Fin (7 * L) :=
  ⟨7 * i.val + c.val, by have hi := i.isLt; have hc := c.isLt; omega⟩

@[simp] lemma finFlatten_val {L : ℕ} (i : Fin L) (c : Fin 7) :
    (finFlatten i c).val = 7 * i.val + c.val := rfl

/-- The bit coordinate of a global index: `idx % 7`. -/
def finSplitBit {L : ℕ} (idx : Fin (7 * L)) : Fin 7 :=
  ⟨idx.val % 7, Nat.mod_lt _ (by norm_num)⟩

/-- The letter coordinate of a global index: `idx / 7`. -/
def finSplitLetter {L : ℕ} (idx : Fin (7 * L)) : Fin L :=
  ⟨idx.val / 7, by have := idx.isLt; omega⟩

@[simp] lemma finSplitBit_val {L : ℕ} (idx : Fin (7 * L)) : (finSplitBit idx).val = idx.val % 7 :=
  rfl

@[simp] lemma finSplitLetter_val {L : ℕ} (idx : Fin (7 * L)) :
    (finSplitLetter idx).val = idx.val / 7 := rfl

@[simp] lemma finSplitLetter_finFlatten {L : ℕ} (i : Fin L) (c : Fin 7) :
    finSplitLetter (finFlatten i c) = i := by
  apply Fin.ext
  have hc := c.isLt
  simp only [finSplitLetter_val, finFlatten_val]
  omega

@[simp] lemma finSplitBit_finFlatten {L : ℕ} (i : Fin L) (c : Fin 7) :
    finSplitBit (finFlatten i c) = c := by
  apply Fin.ext
  have hc := c.isLt
  simp only [finSplitBit_val, finFlatten_val]
  omega

@[simp] lemma finFlatten_finSplit {L : ℕ} (idx : Fin (7 * L)) :
    finFlatten (finSplitLetter idx) (finSplitBit idx) = idx := by
  apply Fin.ext
  simp only [finFlatten_val, finSplitLetter_val, finSplitBit_val]
  omega

/-- Decode the `i`-th letter from a 7-bits-per-letter layout `x` via a decoder `dec`. -/
def decodeWord (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (L : ℕ)
    (x : Fin (7 * L) → Bool) : Fin L → Equiv.Perm (Fin 5) :=
  fun i => dec (fun c => x (finFlatten i c))

/-- The ordered `S₅` product a laid-out word encodes: the concrete `prodOf` that instantiates the
M2 contracts (`BundleComputesEnc enc (wordProd dec m) B`, `DecidesEq (wordProd dec m) γ C`). -/
def wordProd (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (L : ℕ)
    (x : Fin (7 * L) → Bool) : Equiv.Perm (Fin 5) :=
  (List.ofFn (decodeWord dec L x)).prod

lemma decodeWord_apply (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (L : ℕ)
    (x : Fin (7 * L) → Bool) (i : Fin L) :
    decodeWord dec L x i = dec (fun c => x (finFlatten i c)) := rfl

lemma wordProd_eq (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (L : ℕ)
    (x : Fin (7 * L) → Bool) :
    wordProd dec L x = (List.ofFn (decodeWord dec L x)).prod := rfl

end WordPlumbing

/-! # Milestone M3 (c)(ii) — Step B: the single-level circuit constructor

`levelBundle b L PB` takes a length-`L` word laid out in `7·L` bits and outputs the next product
level laid out in `7·(nextL b L)` bits, where `nextL b L = (L + b)/(b+1)` is the block count.
Output group `j` (letter `j` of the next level) is the assumed product bundle `PB (blocklen b L j)`
routed onto block `j`'s input bits by the wire-free `routeInputs (blockRoute b L j)` (Step A's
plumbing). The correctness statement is the **decoded-word-commutes** identity (as `List`s, so no
`Fin`-length casts): decoding the output recovers `level b` of the decoded input — the invariant
Step C iterates. The last block is priced honestly by its true length `blocklen b L j ≤ b+1`.
-/

section LevelBundle

open Equiv

/-- Block count of the next level: `⌈L/(b+1)⌉ = (L + b)/(b+1)` (`= (level b word).length`). -/
def nextL (b L : ℕ) : ℕ := (L + b) / (b + 1)

/-- Start index (in letters) of block `j`: `j·(b+1)`. -/
def blockStart (b j : ℕ) : ℕ := j * (b + 1)

/-- Length of block `j` of a length-`L` word: `b+1`, except the last block which may be shorter
(`min (b+1) (L - j·(b+1))`). This is the *true* per-block length, so the last block is priced
honestly. -/
def blocklen (b L j : ℕ) : ℕ := min (b + 1) (L - blockStart b j)

lemma blocklen_le (b L j : ℕ) : blocklen b L j ≤ b + 1 := Nat.min_le_left _ _

lemma blocklen_le_sub (b L j : ℕ) : blocklen b L j ≤ L - blockStart b j := Nat.min_le_right _ _

/-- `nextL` is the length of one product level of any length-`L` word. -/
lemma length_level_ofFn {M : Type*} [Monoid M] (b L : ℕ) (w : Fin L → M) :
    (level b (List.ofFn w)).length = nextL b L := by
  rw [length_level_eq, List.length_ofFn, nextL]

/-- **Block routing.** Map a block-local bit `loc` (local letter `loc/7`, bit `loc%7`) of block `j`
to its global position in the length-`L` layout: global letter `blockStart b j + loc/7`, bit
`loc%7`. Wire-free (used only through `routeInputs`). -/
def blockRoute (b L j : ℕ) (loc : Fin (7 * blocklen b L j)) : Fin (7 * L) :=
  finFlatten
    (⟨blockStart b j + (finSplitLetter loc).val, by
      have h1 := (finSplitLetter loc).isLt
      have h2 := blocklen_le_sub b L j
      omega⟩ : Fin L)
    (finSplitBit loc)

/-- **The block-routing index identity.** Routing the local flatten of `(k, c)` lands at the global
flatten of the shifted letter `blockStart b j + k` and the same bit `c`. The single `Fin.ext` fact
Step B's correctness rides on (via the Step A round-trip simp lemmas). -/
lemma blockRoute_finFlatten (b L j : ℕ) (k : Fin (blocklen b L j)) (c : Fin 7)
    (hk : blockStart b j + k.val < L) :
    blockRoute b L j (finFlatten k c) = finFlatten (⟨blockStart b j + k.val, hk⟩ : Fin L) c := by
  apply Fin.ext
  simp only [blockRoute, finFlatten_val, finSplitLetter_finFlatten, finSplitBit_finFlatten]

/-- The layout bijection `Fin L × Fin 7 ≃ Fin (7·L)` in split form, from Step A's round-trips. Used
to regroup the per-output wire sum of `levelBundle` into a per-letter sum. -/
def finFlattenEquiv (L : ℕ) : Fin L × Fin 7 ≃ Fin (7 * L) where
  toFun p := finFlatten p.1 p.2
  invFun idx := (finSplitLetter idx, finSplitBit idx)
  left_inv p := by simp
  right_inv idx := by simp

/-- Every block-local letter `k` sits at a valid global letter position. -/
lemma blockStart_add_lt (b L j : ℕ) (k : Fin (blocklen b L j)) : blockStart b j + k.val < L := by
  have h1 := k.isLt
  have h2 := blocklen_le_sub b L j
  omega

/-- **Block `j` as a window of the word.** The `List.ofFn` of the block-`j` letters (letter
`blockStart b j + k` of a length-`L` word `w`) is exactly the `(b+1)`-window
`(List.ofFn w).drop (blockStart b j) |>.take (b+1)` — the same window `getElem_level` names. -/
lemma ofFn_block_slice {M : Type*} (b L j : ℕ) (w : Fin L → M) :
    List.ofFn (fun k : Fin (blocklen b L j) => w ⟨blockStart b j + k.val, blockStart_add_lt b L j k⟩)
      = ((List.ofFn w).drop (blockStart b j)).take (b + 1) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_take, List.length_drop, List.length_ofFn, blocklen]
  · intro i h1 h2
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_ofFn]

/-- **The single product-tree level as a circuit bundle.** Over `7·L` input bits it produces
`7·(nextL b L)` output bits: output group `j = p/7`, bit `c = p%7` is the assumed product bundle
`PB (blocklen b L j)`'s bit `c`, with block `j`'s input bits routed in by the wire-free
`routeInputs (blockRoute b L j)`. -/
def levelBundle (b L : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7) : TBundle (7 * L) (7 * nextL b L) :=
  fun p => (PB (blocklen b L (finSplitLetter p).val) (finSplitBit p)).subst
    (routeInputs (blockRoute b L (finSplitLetter p).val))

/-- Evaluate one `levelBundle` output group `(j, c)`: route block `j`'s bits into `PB` and read bit
`c` of its product, via `hPB`. -/
lemma levelBundle_eval_finFlatten (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (b L : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7)
    (hPB : ∀ m, BundleComputesEnc enc (wordProd dec m) (PB m)) (x : Fin (7 * L) → Bool)
    (j : Fin (nextL b L)) (c : Fin 7) :
    (levelBundle b L PB (finFlatten j c)).eval x
      = enc (wordProd dec (blocklen b L j.val)
          (fun loc => x (blockRoute b L j.val loc))) c := by
  simp only [levelBundle]
  rw [eval_subst_routeInputs, finSplitBit_finFlatten, finSplitLetter_finFlatten]
  exact hPB (blocklen b L j.val) (fun loc => x (blockRoute b L j.val loc)) c

/-- Decoding the routed block bits recovers the length-`L` word restricted to block `j`. -/
lemma decodeWord_blockbits (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (b L j : ℕ)
    (x : Fin (7 * L) → Bool) :
    decodeWord dec (blocklen b L j) (fun loc => x (blockRoute b L j loc))
      = fun k : Fin (blocklen b L j) =>
          decodeWord dec L x ⟨blockStart b j + k.val, blockStart_add_lt b L j k⟩ := by
  funext k
  simp only [decodeWord_apply]
  congr 1
  funext c
  rw [blockRoute_finFlatten b L j k c (blockStart_add_lt b L j k)]

/-- **Step B correctness (decoded-word-commutes).** Decoding the `levelBundle` output word recovers
`level b` of the decoded input word — as `List`s, so no `Fin`-length casts. This is the invariant
Step C iterates. Needs only that `dec` left-inverts `enc` (`hdec`) and the per-length product
bundles (`hPB`); `enc` injectivity is not used. -/
theorem levelBundle_computes (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (hdec : ∀ σ, dec (enc σ) = σ)
    (b L : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7)
    (hPB : ∀ m, BundleComputesEnc enc (wordProd dec m) (PB m)) (x : Fin (7 * L) → Bool) :
    List.ofFn (decodeWord dec (nextL b L) (fun p => (levelBundle b L PB p).eval x))
      = level b (List.ofFn (decodeWord dec L x)) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_level_ofFn]
  · intro i h1 h2
    have hi : i < nextL b L := by rw [List.length_ofFn] at h1; exact h1
    rw [getElem_level b (List.ofFn (decodeWord dec L x)) i h2,
      show (List.ofFn (decodeWord dec (nextL b L) (fun p => (levelBundle b L PB p).eval x)))[i]
          = decodeWord dec (nextL b L) (fun p => (levelBundle b L PB p).eval x) ⟨i, hi⟩
        from List.getElem_ofFn _,
      decodeWord_apply]
    simp only [levelBundle_eval_finFlatten enc dec b L PB hPB x ⟨i, hi⟩]
    rw [hdec, wordProd_eq, decodeWord_blockbits, ofFn_block_slice, blockStart]

/-- **Step B depth accounting.** Routing is depth-free, so one level adds at most one product
bundle's depth: if every `PB m` (for `m ≤ b+1`) has depth `≤ dPB`, so does the whole level. -/
theorem levelBundle_depth_le (b L : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7) (dPB : ℕ)
    (hdepth : ∀ m, m ≤ b + 1 → (PB m).depth ≤ dPB) :
    (levelBundle b L PB).depth ≤ dPB := by
  rw [TBundle.depth_eq]
  refine Finset.sup_le fun p _ => ?_
  simp only [levelBundle]
  refine le_trans (depth_subst_routeInputs_le _ _) ?_
  refine le_trans (TBundle.depth_le (PB (blocklen b L (finSplitLetter p).val)) (finSplitBit p)) ?_
  exact hdepth _ (blocklen_le b L (finSplitLetter p).val)

/-- The wires of one output node `finFlatten j c` — an atomic `ℕ` rewrite, so the `finSplitLetter`
reduction in `PB`'s (type-level) block-length argument goes through where `simp` would balk. -/
lemma levelBundle_node_wires (b L : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7)
    (j : Fin (nextL b L)) (c : Fin 7) :
    (PB (blocklen b L (finSplitLetter (finFlatten j c)).val) (finSplitBit (finFlatten j c))).wires
      = (PB (blocklen b L j.val) c).wires := by
  rw [finSplitLetter_finFlatten, finSplitBit_finFlatten]

/-- **Step B wire accounting (exact).** Routing is wire-free, so a level's wires are exactly the
sum, over its `nextL b L` output groups, of the product bundle's wires at that group's true block
length. -/
theorem levelBundle_wires (b L : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7) :
    (levelBundle b L PB).wires
      = ∑ j : Fin (nextL b L), (PB (blocklen b L j.val)).wires := by
  rw [TBundle.wires_eq]
  have h1 : ∀ p : Fin (7 * nextL b L), (levelBundle b L PB p).wires
      = (PB (blocklen b L (finSplitLetter p).val) (finSplitBit p)).wires := by
    intro p; simp only [levelBundle]; rw [wires_subst_routeInputs]
  rw [Finset.sum_congr rfl (fun p _ => h1 p),
    ← Equiv.sum_comp (finFlattenEquiv (nextL b L))
      (fun p => (PB (blocklen b L (finSplitLetter p).val) (finSplitBit p)).wires)]
  simp only [finFlattenEquiv, Equiv.coe_fn_mk, levelBundle_node_wires]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (TBundle.wires_eq (PB (blocklen b L j.val))).symm

/-- **Step B wire accounting (clean bound).** With `PB m` of wire size `≤ s(b+1)` for every block
length `m ≤ b+1` (the honest short-last-block price), one level costs `≤ nextL b L · s(b+1)` wires. -/
theorem levelBundle_wires_le (b L : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7) (sPB : ℕ)
    (hwires : ∀ m, m ≤ b + 1 → (PB m).wires ≤ sPB) :
    (levelBundle b L PB).wires ≤ nextL b L * sPB := by
  rw [levelBundle_wires]
  calc ∑ j : Fin (nextL b L), (PB (blocklen b L j.val)).wires
      ≤ ∑ _j : Fin (nextL b L), sPB :=
        Finset.sum_le_sum fun j _ => hwires _ (blocklen_le b L j.val)
    _ = nextL b L * sPB := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end LevelBundle

/-! # Milestone M3 (c)(ii) — Step C: iterate the level to height H

`treeUpTo b PB n h` composes `h` copies of `levelBundle` by substitution, reducing a length-`n`
word (in `7·n` bits) to a length-`lenAfter b n h` word. `treeUpTo_computes` is the height induction:
its decoded output is `level b` iterated `h` times on the decoded input — proved by threading
`levelBundle_computes` (the list form makes the inner tree's decoded output exactly the next level's
input word). Depth adds one bundle per level (`treeUpTo_depth_le : ≤ h·dPB`).

WIRE ACCOUNTING IS DEFERRED — see the handoff note: substitution builds a *formula* (tree), so each
level duplicates the sub-tree at every leaf and the naive `(∑ level lengths)·sPB` bound does NOT
hold as stated. That is a genuine design question (share via DAG vs. one-shot substitution) flagged
for the coordinator, not silently patched.
-/

section TreeAssembly

/-- Word length after `h` product-tree levels: `n`, then `nextL b` applied `h` times (structural,
so `lenAfter b n (h+1) = nextL b (lenAfter b n h)` holds definitionally). -/
def lenAfter (b n : ℕ) : ℕ → ℕ
  | 0 => n
  | (h + 1) => nextL b (lenAfter b n h)

@[simp] lemma lenAfter_zero (b n : ℕ) : lenAfter b n 0 = n := rfl

lemma lenAfter_succ (b n h : ℕ) : lenAfter b n (h + 1) = nextL b (lenAfter b n h) := rfl

/-- **The height-`h` product-tree bundle.** `h = 0` is the identity (input wires); each further
level substitutes `levelBundle` over the tree built so far. Type: `TBundle (7·n) (7·lenAfter b n h)`.
-/
def treeUpTo (b : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7) (n : ℕ) :
    (h : ℕ) → TBundle (7 * n) (7 * lenAfter b n h)
  | 0 => fun p => TCircuit.input p
  | (h + 1) => fun p => (levelBundle b (lenAfter b n h) PB p).subst (treeUpTo b PB n h)

/-- **Step C correctness (iteration invariant).** Decoding the height-`h` tree's output recovers
`level b` iterated `h` times on the decoded input word — as `List`s (no `Fin`-length casts). Proved
by induction on `h`, threading `levelBundle_computes`; needs only `hdec` and `hPB`. -/
theorem treeUpTo_computes (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (hdec : ∀ σ, dec (enc σ) = σ)
    (b : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7)
    (hPB : ∀ m, BundleComputesEnc enc (wordProd dec m) (PB m)) (n : ℕ) (x : Fin (7 * n) → Bool) :
    ∀ h, List.ofFn (decodeWord dec (lenAfter b n h) (fun p => (treeUpTo b PB n h p).eval x))
        = (level b)^[h] (List.ofFn (decodeWord dec n x)) := by
  intro h
  induction h with
  | zero =>
      show List.ofFn (decodeWord dec n (fun p => (TCircuit.input p).eval x))
          = (level b)^[0] (List.ofFn (decodeWord dec n x))
      simp
  | succ h ih =>
      have hstep : (fun p => (treeUpTo b PB n (h + 1) p).eval x)
          = fun p => (levelBundle b (lenAfter b n h) PB p).eval
              (fun q => (treeUpTo b PB n h q).eval x) := by
        funext p
        show ((levelBundle b (lenAfter b n h) PB p).subst (treeUpTo b PB n h)).eval x = _
        rw [eval_subst]; rfl
      calc List.ofFn (decodeWord dec (lenAfter b n (h + 1))
              (fun p => (treeUpTo b PB n (h + 1) p).eval x))
          = List.ofFn (decodeWord dec (nextL b (lenAfter b n h))
              (fun p => (levelBundle b (lenAfter b n h) PB p).eval
                (fun q => (treeUpTo b PB n h q).eval x))) := by rw [hstep]; rfl
        _ = level b ((level b)^[h] (List.ofFn (decodeWord dec n x))) := by
              rw [levelBundle_computes enc dec hdec b (lenAfter b n h) PB hPB
                (fun q => (treeUpTo b PB n h q).eval x), ih]
        _ = (level b)^[h + 1] (List.ofFn (decodeWord dec n x)) :=
              (Function.iterate_succ_apply' (level b) h _).symm

/-- **Step C depth accounting.** Depth adds one bundle per level (substitution depth adds, routing
is free), so the height-`h` tree has depth `≤ h · dPB` when every `PB m` (block length `m ≤ b+1`)
has depth `≤ dPB`. -/
theorem treeUpTo_depth_le (b : ℕ) (PB : (m : ℕ) → TBundle (7 * m) 7) (dPB : ℕ)
    (hdepth : ∀ m, m ≤ b + 1 → (PB m).depth ≤ dPB) (n : ℕ) :
    ∀ h, (treeUpTo b PB n h).depth ≤ h * dPB := by
  intro h
  induction h with
  | zero =>
      rw [Nat.zero_mul, TBundle.depth_eq]
      exact Finset.sup_le fun p _ => Nat.le_zero.mpr (by simp [treeUpTo])
  | succ h ih =>
      have hb : (treeUpTo b PB n (h + 1)).depth ≤ dPB + (treeUpTo b PB n h).depth := by
        rw [TBundle.depth_eq]
        refine Finset.sup_le fun p _ => ?_
        show ((levelBundle b (lenAfter b n h) PB p).subst (treeUpTo b PB n h)).depth ≤ _
        refine le_trans (depth_subst_le _ _) (Nat.add_le_add_right ?_ _)
        exact le_trans (TBundle.depth_le (levelBundle b (lenAfter b n h) PB) p)
          (levelBundle_depth_le b (lenAfter b n h) PB dPB hdepth)
      calc (treeUpTo b PB n (h + 1)).depth ≤ dPB + (treeUpTo b PB n h).depth := hb
        _ ≤ dPB + h * dPB := Nat.add_le_add_left ih _
        _ = (h + 1) * dPB := by ring

end TreeAssembly

end ThresholdCircuits

/-!
# ============================================================================================
# INTRA-FILE HANDOFF — Milestone M3(c)(ii): product-tree circuit assembly  (N1, resume here)
# ============================================================================================

STATE (all green, zero real `sorry`, axioms ⊆ {propext, Classical.choice, Quot.sound}):
  M1  composition machinery — `TBundle`, `TCircuit.subst`, `eval_subst`, `depth_subst_le`,
      `wires_subst_le`/`wires_subst_eq`, `leafCount`/`leafCountIdx`.
  M2  decision↔product transfer — contracts `BundleComputesEnc enc prodOf B`,
      `DecidesEq prodOf γ C` (Props over abstract `prodOf : (Fin N → Bool) → Perm (Fin 5)`);
      `decideEqCirc`/`decideEqCirc_decides` (product⇒decision, one gate, depth+1, wires+7);
      `orGateFin`/`productBundleCirc`/`productBundleCirc_computes` (decision⇒product, OR of
      ≤120 per bit); `card_permFive = 120`, `exists_encoding`.
  M3a block-splitting — `chunk` (block size b+1, total, WF), `flatten_chunk`, `prod_blocks`,
      `prod_map_prod_chunk`.
  M3b product tree — `level b l = (chunk b l).map List.prod`, `iterate_level_prod`
      (`((level b)^[h] l).prod = l.prod`), `level_of_length_le` (collapse to `[l.prod]`),
      shrink lemmas.
  M3c(i) blocks-count — `length_chunk : (chunk b l).length = (l.length + b)/(b+1)`,
      `length_level_eq`.
  M3c(ii) groundwork — `routeInputs` + wire-free/depth-free/reindex lemmas.
  M3c(ii) STEP A ✅ LANDED (§11 `WordPlumbing`, all green, axioms ⊆ standard three):
      `finFlatten (i : Fin L) (c : Fin 7) : Fin (7*L) := ⟨7*i + c, …⟩`  (layout: letter i, bit c);
      inverse split `finSplitLetter idx = idx/7`, `finSplitBit idx = idx%7`; round-trips
      `finSplitLetter_finFlatten` / `finSplitBit_finFlatten` (both `@[simp]`) and
      `finFlatten_finSplit` (`@[simp]`) — so `finFlatten` is the split-form bijection
      `Fin L × Fin 7 ≃ Fin (7*L)` that Step B's `blockRoute` needs.
      `decodeWord (dec) (L) (x : Fin (7*L) → Bool) : Fin L → Perm (Fin 5)` (reads letter i via dec);
      `wordProd (dec) (L) (x) : Perm (Fin 5) := (List.ofFn (decodeWord dec L x)).prod`  — the
      concrete `prodOf`. Note: `dec` and `L` are EXPLICIT args (so `wordProd dec m` is the plain
      `(Fin (7*m) → Bool) → Perm (Fin 5)` that unifies with M2's `prodOf` at N=7*m).
  M3c(ii) STEP-B GROUNDWORK ✅ LANDED (pure-math block identity, green):
      `getElem_chunk (b) (l) (j) (hj) : (chunk b l)[j] = (l.drop (j*(b+1))).take (b+1)`  and
      `getElem_level (b) (l) (j) (hj) : (level b l)[j] = ((l.drop (j*(b+1))).take (b+1)).prod`.
      These identify the j-th tree node's value with a concrete window of the word — the fact
      Step B's per-block correctness matches its routed bundle against.

  M3c(ii) STEP B ✅ LANDED (§ `LevelBundle`, all green, axioms ⊆ standard three):
      Assumes per-length bundles `PB : (m:ℕ) → TBundle (7*m) 7`,
        `hPB : ∀ m, BundleComputesEnc enc (wordProd dec m) (PB m)`, and `hdec : ∀ σ, dec (enc σ) = σ`.
      `nextL b L := (L+b)/(b+1)`;  `blockStart b j := j*(b+1)`;
        `blocklen b L j := min (b+1) (L - blockStart b j)` (TRUE per-block length; last block ≤ b+1)
        — `blocklen_le : blocklen b L j ≤ b+1`, `blocklen_le_sub`, `blockStart_add_lt`.
      `length_level_ofFn : (level b (List.ofFn w)).length = nextL b L`.
      `blockRoute b L j : Fin (7*blocklen b L j) → Fin (7*L)` (wire-free) with the isolated index
        identity `blockRoute_finFlatten : blockRoute b L j (finFlatten k c)
          = finFlatten ⟨blockStart b j + k, _⟩ c`.
      `finFlattenEquiv L : Fin L × Fin 7 ≃ Fin (7*L)` (from Step A round-trips; regroups wire sums).
      `ofFn_block_slice : List.ofFn (fun k => w ⟨blockStart b j + k, _⟩)
          = ((List.ofFn w).drop (blockStart b j)).take (b+1)`.
      `levelBundle b L PB : TBundle (7*L) (7 * nextL b L)`  (output p → block (finSplitLetter p),
        bit (finSplitBit p); PB routed by `routeInputs (blockRoute …)`).
      CORRECTNESS (as the coordinator confirmed — NOT M2's single-product `BundleComputesEnc`;
      `levelBundle` has 7·nextL outputs.  The right statement is decoded-word-commutes, as LISTS,
      so no `Fin`-length casts):
        `levelBundle_computes : List.ofFn (decodeWord dec (nextL b L) (fun p => (levelBundle b L PB p).eval x))
            = level b (List.ofFn (decodeWord dec L x))`.
        (helpers `levelBundle_eval_finFlatten` — one node's eval via hPB; `decodeWord_blockbits`.)
      `levelBundle_depth_le (dPB) (hdepth : ∀ m ≤ b+1, (PB m).depth ≤ dPB) : (levelBundle b L PB).depth ≤ dPB`.
      `levelBundle_wires : (levelBundle b L PB).wires = ∑ j : Fin (nextL b L), (PB (blocklen b L j)).wires`
        (exact) and `levelBundle_wires_le (sPB) (hwires : ∀ m ≤ b+1, (PB m).wires ≤ sPB)
          : (levelBundle b L PB).wires ≤ nextL b L * sPB` (honest short-last-block bound).
      FRICTION NOTE for Step C: rewriting `finSplitLetter (finFlatten j c) → j` is BLOCKED by `simp`
        wherever the result sits in a `PB`-type position (the `blocklen` inside `Fin (7*blocklen…)`);
        use `rw` (motive is type-correct at value level) or an atomic ℕ-valued helper lemma
        (`levelBundle_node_wires` is the pattern).  This will recur in Step C's composition proofs.

  M3c(ii) STEP C CORE ✅ LANDED (§ `TreeAssembly`, all green, axioms ⊆ standard three):
      `lenAfter b n : ℕ → ℕ`  (0 ↦ n, h+1 ↦ nextL b (lenAfter b n h); structural, so
        `lenAfter b n (h+1) = nextL b (lenAfter b n h)` DEFINITIONALLY — `lenAfter_succ`).
      `treeUpTo b PB n : (h) → TBundle (7*n) (7 * lenAfter b n h)`  (0 ↦ input wires;
        h+1 ↦ `fun p => (levelBundle b (lenAfter b n h) PB p).subst (treeUpTo b PB n h)`).
      `treeUpTo_computes (enc dec hdec b PB hPB n x) : ∀ h,
        List.ofFn (decodeWord dec (lenAfter b n h) (fun p => (treeUpTo b PB n h p).eval x))
          = (level b)^[h] (List.ofFn (decodeWord dec n x))`  — the iteration invariant, induction on h,
        threading `levelBundle_computes` + `Function.iterate_succ_apply'`.
      `treeUpTo_depth_le (b PB dPB) (hdepth : ∀ m ≤ b+1, (PB m).depth ≤ dPB) (n) :
        ∀ h, (treeUpTo b PB n h).depth ≤ h * dPB`  (via `depth_subst_le` + `levelBundle_depth_le`).
      GOTCHA that bit here (recorded for the terminal step): do NOT `show` the goal with the length
        rewritten to `nextL b (lenAfter b n h)` — elaborating `treeUpTo b PB n (h+1) p` then wants
        `p : Fin (7 * lenAfter b n (h+1))` and the defeq is not seen under `instances` transparency.
        Keep the length as `lenAfter b n (h+1)` and bridge to `nextL …` with `rfl` at the END of a
        `calc`/`rw` step (see the `by rw [hstep]; rfl` in `treeUpTo_computes`).

WHAT REMAINS (M3c(ii) STEP C, second hop): (1) terminal collapse to a 7-output bundle, and
(2) WIRE ACCOUNTING — which needs a real design decision (see ⚠ below), NOT the naive bound.

STEP C (2nd hop) — terminal `treeBundle` + accounting.
  TERMINAL: choose H with `lenAfter b n H = 1` (strict shrink `length_level_lt` for len ≥ 2 when
    1 ≤ b; len 1 is fixed — an `H`-existence lemma by well-founded/`Nat.rec` on the shrink).  Then
    `treeUpTo b PB n H : TBundle (7*n) (7 * lenAfter b n H)` and `7 * lenAfter b n H = 7 * 1 = 7`.
    Define `treeBundle := (Fin-cast of) treeUpTo b PB n H : TBundle (7*n) 7`.  The 7*1 = 7 cast is
    the friction (a `Fin.cast`/`finCongr` on the output index, or carry `lenAfter b n H = 1` and use
    `Fin (7*1) ≃ Fin 7`).  Correctness: `treeUpTo_computes … H` gives the decoded output list =
    `(level b)^[H] (List.ofFn (decodeWord dec n x))`, a length-1 list; its single letter is that
    list's `.prod` = (by `iterate_level_prod`) `(List.ofFn (decodeWord dec n x)).prod = wordProd dec n x`.
    Read bit c off via `hdec`/enc to conclude the M2 single-product contract
    `BundleComputesEnc enc (wordProd dec n) treeBundle` (NOW valid — exactly 7 outputs).
  DEPTH: `≤ H · dPB` is DONE up to the cast (`treeUpTo_depth_le … H`); the Fin-cast preserves depth.
  ⚠ WIRE ACCOUNTING — THE OPEN DESIGN QUESTION (flag to coordinator; the original sketch's
    `(∑ lenAfter ℓ)·sPB` bound is WRONG as stated, so I did NOT prove a false lemma):
      `TCircuit.subst` builds a FORMULA (tree): each level's outer circuit references each of its
      input leaves, and `subst` DUPLICATES the entire inner sub-tree at every such leaf
      (`wires_subst_eq : (C.subst B).wires = C.wires + ∑ i, leafCountIdx C i · (B i).wires`).  So
      composing H levels multiplies wires by the per-node leaf-count each level — the classic
      formula-vs-circuit blow-up — and the total is NOT `(∑ level lengths)·sPB`; it is
      ~ ∏(leaf-counts), generally super-polynomial.  Options for the coordinator to choose:
        (a) the AK amplification is ONE-SHOT (module docstring: "AK Theorem 11 is a one-shot
            substitution") — then the iterated `treeUpTo` is a correctness/depth device only and the
            poly-wire bound comes from a single `wires_subst_le`, NOT the H-fold tree.  If so, the
            wire target belongs to M4/one-shot assembly, not here, and Step C's wire obligation is
            just the per-level `levelBundle_wires_le` (DONE) — treeUpTo wires can be left unstated.
        (b) switch the circuit model to a DAG with sharing (a new size measure counting distinct
            gates) so re-use across leaves is free — a larger refactor of `TCircuit.wires`.
      Until this is decided, treeUpTo carries NO wire lemma.  Recommend (a): keep `levelBundle_wires`
      /`levelBundle_wires_le` as the per-level law and let M4 do the one-shot wire count.
  Accounting parameters stay in b (NO n^ε — that is M4/orchestrator, base b+1).

KEY REUSE / GOTCHAS:
  * Routing MUST go through `routeInputs` + `eval_subst_routeInputs`/`wires_subst_routeInputs`
    (proved above) to keep it free; do not build identity gates.
  * Keep `120` as `Fintype.card (Equiv.Perm (Fin 5))` (`card_permFive`).
  * `Fin`-index arithmetic (`finFlatten`, `blockStart`, `blockRoute`) is the bulk of the work;
    isolate each with its own `Fin.ext`/`omega` bound lemma before assembling. A short last
    block means `blocklen j ≤ b+1` with equality except possibly the last — price it with `≤ s`.
  * `set_option autoImplicit false` is on; annotate all binders.
-/
