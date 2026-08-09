import Playground.CircuitCompose

/-!
# Layered threshold circuits: the additive-size model (AK amplification, step 4)

The tree/formula model of `Playground/ThresholdCircuits.lean` +
`Playground/CircuitCompose.lean` proved the product-tree correctness and depth accounting, but
its size measure `TCircuit.wires` **duplicates** every substituted sub-circuit
(`wires_subst_eq : (C.subst B).wires = C.wires + ∑ i, leafCountIdx C i · (B i).wires`), so an
`H`-fold composition multiplies wires by the per-node leaf-count at each level — the classic
formula-vs-circuit blow-up. Allender–Koucky Theorem 11 lives in the DAG/circuit model where
sizes **add**. This module supplies exactly that model.

## The model (this file, milestone L1)

A **layered threshold circuit** over `n` Boolean inputs is a `List` of *layers*; a layer is a
`List` of threshold `LGate`s. Evaluation threads a single running *pool* — a `List Bool` whose
positions `0 … n-1` are the inputs and whose later positions are the outputs of earlier layers,
appended layer by layer. A gate in a layer reads the pool **as it stood before that layer**
(`layerStep` feeds every gate the same `a`), so a gate sees strictly-earlier layers only — this
is what makes "depth = number of layers" honest. Gate references are plain `ℕ` pool positions,
total via a `false` default for out-of-range (`List.getD`); validity is not required for
evaluation.

* Gate semantics **reuses `ThresholdCircuits.thrEval`** (`LGate.eval_eq_thrEval`), so the
  load-bearing identification of the gate primitive with `VectorLogic.netStep`
  (`thrEval_eq_netStep`) is preserved unchanged.
* `LCircuit.depth = layers.length`; `LCircuit.wires = ∑ layers ∑ gates, gate.k` (sum of fan-ins,
  the same wire measure as the tree model, but now **additive** under the composition of
  milestone L2 because composition concatenates gate lists rather than substituting formulas).

Zero `sorry`.
-/

set_option autoImplicit false

namespace ThresholdLayered

open ThresholdCircuits
open scoped BigOperators

/-! ## 1. The layered threshold gate -/

/-- A threshold gate inside a layered circuit: fan-in `k`, integer weights `w`, integer
threshold `θ`, and `idx j` = the pool position that input wire `j` reads. The reference is a
plain `ℕ`; out-of-range reads default to `false`, so evaluation is total without a validity
side-condition. -/
structure LGate where
  k : ℕ
  w : Fin k → ℤ
  θ : ℤ
  idx : Fin k → ℕ

/-- Evaluate a gate against a pool lookup `pool : ℕ → Bool`. **Reuses `thrEval`** — the gate
primitive is byte-for-byte the tree model's, hence one coordinate of `VectorLogic.netStep`. -/
def LGate.eval (g : LGate) (pool : ℕ → Bool) : Bool :=
  thrEval g.w g.θ (fun j => pool (g.idx j))

/-- **The gate primitive is `thrEval`.** The layered gate evaluates exactly as the tree model's
threshold gate, so `thrEval_eq_netStep` identifies it with a `netStep` coordinate unchanged. -/
lemma LGate.eval_eq_thrEval (g : LGate) (pool : ℕ → Bool) :
    g.eval pool = thrEval g.w g.θ (fun j => pool (g.idx j)) := rfl

/-- Wire count of a gate: its fan-in (the number of read connections). -/
def LGate.wires (g : LGate) : ℕ := g.k

@[simp] lemma LGate.wires_def (g : LGate) : g.wires = g.k := rfl

/-! ## 2. Running the layers over a pool -/

/-- Pool lookup from a running value list: position `i` reads `a[i]`, defaulting to `false`. -/
def poolGet (a : List Bool) (i : ℕ) : Bool := a.getD i false

/-- Run one layer: every gate reads the current pool `a` (inputs plus all earlier layers'
outputs — so it sees strictly-earlier layers), and the layer's outputs are appended in order. -/
def layerStep (a : List Bool) (layer : List LGate) : List Bool :=
  a ++ layer.map (fun g => g.eval (poolGet a))

/-- Run all layers left-to-right over an initial pool. -/
def runLayers (layers : List (List LGate)) (a : List Bool) : List Bool :=
  layers.foldl layerStep a

@[simp] lemma runLayers_nil (a : List Bool) : runLayers [] a = a := rfl

lemma runLayers_cons (l : List LGate) (ls : List (List LGate)) (a : List Bool) :
    runLayers (l :: ls) a = runLayers ls (layerStep a l) := rfl

/-- Running a concatenation of layer-lists runs the second block on the pool produced by the
first — the seed of sequential composition (L2). -/
lemma runLayers_append (ls₁ ls₂ : List (List LGate)) (a : List Bool) :
    runLayers (ls₁ ++ ls₂) a = runLayers ls₂ (runLayers ls₁ a) :=
  List.foldl_append

/-- One layer only appends, so the incoming pool is a prefix of the outgoing pool. -/
lemma layerStep_prefix (a : List Bool) (l : List LGate) : a <+: layerStep a l :=
  ⟨_, rfl⟩

/-- **Pool monotonicity.** The initial pool is a prefix of the pool after any number of layers:
earlier values never move, which is what lets a stacked circuit's outputs stay put. -/
lemma runLayers_prefix (layers : List (List LGate)) (a : List Bool) : a <+: runLayers layers a := by
  induction layers generalizing a with
  | nil => simp
  | cons l ls ih =>
      rw [runLayers_cons]
      exact (layerStep_prefix a l).trans (ih (layerStep a l))

/-- The pool length after one layer grows by the layer's gate count. -/
lemma length_layerStep (a : List Bool) (l : List LGate) :
    (layerStep a l).length = a.length + l.length := by
  simp [layerStep]

/-! ## 3. The layered circuit, its evaluation, depth, and wires -/

/-- A **layered threshold circuit** over `n` Boolean inputs with `m` designated outputs: a list
of layers, plus `out j` = the pool position that output `j` reads (into the final pool). -/
structure LCircuit (n m : ℕ) where
  /-- The layers, run left to right. -/
  layers : List (List LGate)
  /-- Output routing: output `j` reads final-pool position `out j`. -/
  out : Fin m → ℕ

/-- Evaluate a layered circuit: run every layer over the input pool `List.ofFn x`, then read the
`m` designated output positions. -/
def LCircuit.eval {n m : ℕ} (C : LCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => poolGet (runLayers C.layers (List.ofFn x)) (C.out j)

/-- Circuit depth: the number of layers. -/
def LCircuit.depth {n m : ℕ} (C : LCircuit n m) : ℕ := C.layers.length

/-- Circuit size in wires: the total fan-in over all gates in all layers. Additive across the
compositions of milestone L2 (concatenation of gate lists), unlike the tree model's `wires`. -/
def LCircuit.wires {n m : ℕ} (C : LCircuit n m) : ℕ :=
  (C.layers.map fun layer => (layer.map LGate.wires).sum).sum

@[simp] lemma LCircuit.depth_def {n m : ℕ} (C : LCircuit n m) : C.depth = C.layers.length := rfl

lemma LCircuit.wires_def {n m : ℕ} (C : LCircuit n m) :
    C.wires = (C.layers.map fun layer => (layer.map LGate.wires).sum).sum := rfl

lemma LCircuit.eval_def {n m : ℕ} (C : LCircuit n m) (x : Fin n → Bool) (j : Fin m) :
    C.eval x j = poolGet (runLayers C.layers (List.ofFn x)) (C.out j) := rfl

/-- The final pool length: `n` inputs plus every gate's output. Deterministic (bit-independent);
`length_runLayers` shows it is the length of the pool after `eval`. -/
def LCircuit.poolLen {n m : ℕ} (C : LCircuit n m) : ℕ := n + (C.layers.map List.length).sum

/-- **Output-pointer validity.** Every designated output reads a real pool position (`< poolLen`).
Baked into every constructor's API because sequential stacking's correctness (`seqComp_eval`)
requires the fed circuit's outputs to be in range — a dangling pointer would read the stacked
circuit's own later gates. -/
def LCircuit.Valid {n m : ℕ} (C : LCircuit n m) : Prop := ∀ j, C.out j < C.poolLen

lemma LCircuit.poolLen_def {n m : ℕ} (C : LCircuit n m) :
    C.poolLen = n + (C.layers.map List.length).sum := rfl

/-! ## 4. Reading the input pool -/

/-- Reading position `i` of the input pool `List.ofFn x`: input `x ⟨i,·⟩` when in range, else
`false`. -/
lemma poolGet_ofFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) :
    poolGet (List.ofFn x) i = if h : i < n then x ⟨i, h⟩ else false := by
  unfold poolGet
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < n
  · rw [dif_pos h]
    have hlen : i < (List.ofFn x).length := by rwa [List.length_ofFn]
    rw [List.getElem?_eq_getElem hlen]
    simp [List.getElem_ofFn]
  · rw [dif_neg h, List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]
    rfl

/-! ## 5. Baby circuits (the model is workable; all proved) -/

/-- The wire-free **projection bundle**: `0` layers, output `j` reads input position `j`. This is
the layered analogue of `CircuitCompose.routeInputs` — depth `0`, wires `0`, identity semantics
(and, with a reindexing `r`, an arbitrary input routing). -/
def routeBundle {n m : ℕ} (r : Fin m → Fin n) : LCircuit n m where
  layers := []
  out := fun j => (r j).val

@[simp] lemma routeBundle_depth {n m : ℕ} (r : Fin m → Fin n) : (routeBundle r).depth = 0 := rfl

@[simp] lemma routeBundle_wires {n m : ℕ} (r : Fin m → Fin n) : (routeBundle r).wires = 0 := rfl

@[simp] lemma routeBundle_poolLen {n m : ℕ} (r : Fin m → Fin n) : (routeBundle r).poolLen = n := by
  simp [routeBundle, LCircuit.poolLen]

lemma routeBundle_valid {n m : ℕ} (r : Fin m → Fin n) : (routeBundle r).Valid := by
  intro j; rw [routeBundle_poolLen]; exact (r j).isLt

@[simp] lemma routeBundle_eval {n m : ℕ} (r : Fin m → Fin n) (x : Fin n → Bool) (j : Fin m) :
    (routeBundle r).eval x j = x (r j) := by
  rw [LCircuit.eval_def, routeBundle, runLayers_nil, poolGet_ofFn]
  rw [dif_pos (r j).isLt]

/-- The identity bundle: `routeBundle id`. -/
def idBundle (n : ℕ) : LCircuit n n := routeBundle id

@[simp] lemma idBundle_eval {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    (idBundle n).eval x j = x j := by
  simp [idBundle]

@[simp] lemma idBundle_depth {n : ℕ} : (idBundle n).depth = 0 := rfl

@[simp] lemma idBundle_wires {n : ℕ} : (idBundle n).wires = 0 := rfl

lemma idBundle_valid {n : ℕ} : (idBundle n).Valid := routeBundle_valid _

/-! ## 6. List/pool infrastructure for composition -/

/-- Reading position `i` of a concatenated pool: the left block if `i` is in range, else the
right block shifted down. -/
lemma poolGet_append (c d : List Bool) (i : ℕ) :
    poolGet (c ++ d) i = if i < c.length then poolGet c i else poolGet d (i - c.length) := by
  unfold poolGet
  by_cases h : i < c.length
  · rw [if_pos h, List.getD_eq_getElem?_getD, List.getElem?_append_left h,
      ← List.getD_eq_getElem?_getD]
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      ← List.getD_eq_getElem?_getD]

/-- Out-of-range pool reads are `false`. -/
lemma poolGet_of_length_le (a : List Bool) (i : ℕ) (h : a.length ≤ i) : poolGet a i = false := by
  unfold poolGet
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- The pool length after running layers grows by the total gate count. -/
lemma length_runLayers (layers : List (List LGate)) (a : List Bool) :
    (runLayers layers a).length = a.length + (layers.map List.length).sum := by
  induction layers generalizing a with
  | nil => simp
  | cons l ls ih =>
      rw [runLayers_cons, ih, length_layerStep, List.map_cons, List.sum_cons]
      omega

/-! ## 7. Gate reindexing (the wire-free relabel that makes sizes add) -/

/-- Relabel every read position of a gate through `σ`. Preserves fan-in `k`, weights, threshold —
so it preserves the gate's wire count; only the *addresses* move. -/
def LGate.remap (σ : ℕ → ℕ) (g : LGate) : LGate where
  k := g.k
  w := g.w
  θ := g.θ
  idx := fun j => σ (g.idx j)

@[simp] lemma LGate.remap_wires (σ : ℕ → ℕ) (g : LGate) : (g.remap σ).wires = g.wires := rfl

/-- A relabelled gate reads the relabelled pool. -/
lemma LGate.eval_remap (σ : ℕ → ℕ) (g : LGate) (pool : ℕ → Bool) :
    (g.remap σ).eval pool = g.eval (fun i => pool (σ i)) := rfl

/-- Relabelling a whole layer preserves its total fan-in (wire count). -/
lemma sumwires_map_remap (σ : ℕ → ℕ) (layer : List LGate) :
    (List.map LGate.wires (layer.map (LGate.remap σ))).sum = (List.map LGate.wires layer).sum := by
  rw [List.map_map]
  rfl

/-! ## 8. Sequential stacking: wires add EXACTLY, depths add, eval composes

`seqComp A B` feeds `A`'s `p` outputs into `B`'s `p` inputs by relabelling `B`'s addresses onto
`A`'s output pool positions (inputs) and shifting `B`'s internal gates past `A`'s pool
(`nA`). The layers are `A.layers ++ (relabelled B.layers)` — a *concatenation of gate lists*, so
`wires (seqComp A B) = A.wires + B.wires` with **no duplication**: this is the property the tree
model could not give. -/

/-- The reindexing that stacks `B` on `A`: an input `q < p` reads `A`'s output pointer `A.out q`;
an internal `B`-address `q ≥ p` shifts past `A`'s whole pool (`nA = n + total A gates`). -/
def seqReindex {n p : ℕ} (A : LCircuit n p) (q : ℕ) : ℕ :=
  if h : q < p then A.out ⟨q, h⟩ else (n + (A.layers.map List.length).sum) + (q - p)

/-- **Sequential composition.** `A`'s `p` outputs feed `B`'s `p` inputs. -/
def seqComp {n p m : ℕ} (A : LCircuit n p) (B : LCircuit p m) : LCircuit n m where
  layers := A.layers ++ B.layers.map (fun layer => layer.map (LGate.remap (seqReindex A)))
  out := fun j => seqReindex A (B.out j)

/-- **Depths add.** -/
theorem seqComp_depth {n p m : ℕ} (A : LCircuit n p) (B : LCircuit p m) :
    (seqComp A B).depth = A.depth + B.depth := by
  simp [seqComp, LCircuit.depth]

/-- **Wires add — EXACTLY.** The concatenated, relabelled gate lists keep every fan-in, so the
size is the plain sum. No formula-style duplication. -/
theorem seqComp_wires {n p m : ℕ} (A : LCircuit n p) (B : LCircuit p m) :
    (seqComp A B).wires = A.wires + B.wires := by
  simp only [seqComp, LCircuit.wires, List.map_append, List.sum_append]
  congr 1
  -- the relabelled B block keeps its per-layer fan-ins
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro layer _
  exact sumwires_map_remap (seqReindex A) layer

/-- Relabelling layers preserves each layer's width, so the per-layer length list is unchanged. -/
lemma length_map_remap_layers (σ : ℕ → ℕ) (layers : List (List LGate)) :
    (layers.map (fun l => l.map (LGate.remap σ))).map List.length = layers.map List.length := by
  rw [List.map_map]
  apply List.map_congr_left
  intro l _
  simp

/-- The stacked circuit's pool is `A`'s pool plus `B`'s gates (relabelling preserves layer
widths). -/
lemma seqComp_poolLen {n p m : ℕ} (A : LCircuit n p) (B : LCircuit p m) :
    (seqComp A B).poolLen = A.poolLen + (B.layers.map List.length).sum := by
  simp only [seqComp, LCircuit.poolLen, List.map_append, List.sum_append]
  rw [length_map_remap_layers]
  ring

/-- **Validity composes.** If both `A` and `B` have in-range output pointers, so does `seqComp A B`
— the API obligation the stack's `seqComp_eval` needs is discharged structurally. -/
lemma seqComp_valid {n p m : ℕ} (A : LCircuit n p) (B : LCircuit p m)
    (hA : A.Valid) (hB : B.Valid) : (seqComp A B).Valid := by
  intro j
  have hBj : B.out j < p + (B.layers.map List.length).sum := hB j
  rw [seqComp_poolLen, LCircuit.poolLen]
  show seqReindex A (B.out j)
      < (n + (A.layers.map List.length).sum) + (B.layers.map List.length).sum
  by_cases hqp : B.out j < p
  · rw [seqReindex, dif_pos hqp]
    have hAj : A.out ⟨B.out j, hqp⟩ < n + (A.layers.map List.length).sum := hA ⟨B.out j, hqp⟩
    omega
  · rw [seqReindex, dif_neg hqp]
    omega

/-! ### The simulation lemma (eval correctness of the stack) -/

/-- **Simulation core.** Running the relabelled `B`-layers on a combined pool `c` tracks running
`B`-layers on a standalone pool `s`, provided the reindex `σ` sends `B`-inputs (`q < p`) into
valid `A`-pool positions (`hσlo`) and shifts internal addresses (`hσhi`), and `c`/`s` already
agree under `σ` (`hinv`). The agreement is preserved through every layer. -/
lemma runLayers_remap_sim (σ : ℕ → ℕ) (nA p : ℕ)
    (hσlo : ∀ q, q < p → σ q < nA)
    (hσhi : ∀ q, p ≤ q → σ q = nA + (q - p))
    (Blayers : List (List LGate)) :
    ∀ (c s : List Bool), c.length = nA + (s.length - p) → p ≤ s.length →
      (∀ q, poolGet c (σ q) = poolGet s q) →
      (∀ q, poolGet (runLayers (Blayers.map (fun layer => layer.map (LGate.remap σ))) c) (σ q)
        = poolGet (runLayers Blayers s) q) := by
  induction Blayers with
  | nil => intro c s _ _ hinv; simpa using hinv
  | cons layer rest ih =>
      intro c s hlen hp hinv
      -- the appended bits coincide because the read functions agree pointwise (funext of hinv)
      have hread : (fun i => poolGet c (σ i)) = poolGet s := funext hinv
      set nb : List Bool := layer.map (fun g => g.eval (poolGet s)) with hnb
      have hcstep : layerStep c (layer.map (LGate.remap σ)) = c ++ nb := by
        simp only [layerStep, List.map_map, hnb]
        congr 1
        apply List.map_congr_left
        intro g _
        rw [Function.comp_apply, LGate.eval_remap, hread]
      have hsstep : layerStep s layer = s ++ nb := by rw [layerStep, hnb]
      -- new agreement invariant at (c', s')
      have hlen' : (c ++ nb).length = nA + ((s ++ nb).length - p) := by
        simp only [List.length_append, hnb, List.length_map]
        omega
      have hp' : p ≤ (s ++ nb).length := by simp only [List.length_append]; omega
      have hinv' : ∀ q, poolGet (c ++ nb) (σ q) = poolGet (s ++ nb) q := by
        intro q
        rw [poolGet_append, poolGet_append]
        by_cases hqp : q < p
        · -- input reference: lands in A's valid region, below c.length
          have h1 : σ q < c.length := lt_of_lt_of_le (hσlo q hqp) (by omega)
          have h2 : q < s.length := lt_of_lt_of_le hqp hp
          rw [if_pos h1, if_pos h2]; exact hinv q
        · have hpq : p ≤ q := by omega
          rw [hσhi q hpq]
          by_cases hqs : q < s.length
          · have h1 : nA + (q - p) < c.length := by omega
            rw [if_pos h1, if_pos hqs]
            have := hinv q; rwa [hσhi q hpq] at this
          · have h1 : ¬ nA + (q - p) < c.length := by omega
            have h2 : ¬ q < s.length := hqs
            rw [if_neg h1, if_neg h2]
            congr 1
            omega
      rw [List.map_cons, runLayers_cons, runLayers_cons, hcstep, hsstep]
      exact ih (c ++ nb) (s ++ nb) hlen' hp' hinv'

/-- **Sequential stacking computes the composition.** With `A`'s output pointers valid
(`hAvalid`), `seqComp A B` evaluates to `B ∘ A`. -/
theorem seqComp_eval {n p m : ℕ} (A : LCircuit n p) (B : LCircuit p m)
    (hAvalid : A.Valid)
    (x : Fin n → Bool) (j : Fin m) :
    (seqComp A B).eval x j = B.eval (A.eval x) j := by
  -- σ's two shapes
  have hσlo : ∀ q, q < p → seqReindex A q < n + (A.layers.map List.length).sum := by
    intro q hq; rw [seqReindex, dif_pos hq]; exact hAvalid ⟨q, hq⟩
  have hσhi : ∀ q, p ≤ q →
      seqReindex A q = (n + (A.layers.map List.length).sum) + (q - p) := by
    intro q hq; rw [seqReindex, dif_neg (by omega)]
  set nA : ℕ := n + (A.layers.map List.length).sum with hnA
  set aA : List Bool := runLayers A.layers (List.ofFn x) with haA
  set bInit : List Bool := List.ofFn (A.eval x) with hbInit
  have haAlen : aA.length = nA := by rw [haA, length_runLayers, List.length_ofFn]
  have hbInitlen : bInit.length = p := by rw [hbInit, List.length_ofFn]
  -- base agreement between aA and bInit under σ
  have hbase : ∀ q, poolGet aA (seqReindex A q) = poolGet bInit q := by
    intro q
    by_cases hq : q < p
    · rw [seqReindex, dif_pos hq, hbInit, poolGet_ofFn, dif_pos hq, LCircuit.eval_def, ← haA]
    · rw [poolGet_of_length_le aA _ (by rw [haAlen]; have := hσhi q (by omega); omega),
        poolGet_of_length_le bInit _ (by rw [hbInitlen]; omega)]
  -- apply the simulation to the actual pools
  have hsim := runLayers_remap_sim (seqReindex A) nA p hσlo hσhi B.layers aA bInit
    (by rw [haAlen, hbInitlen]; omega) (by rw [hbInitlen]) hbase
  -- unfold both sides
  rw [LCircuit.eval_def, seqComp]
  show poolGet (runLayers
      (A.layers ++ B.layers.map (fun layer => layer.map (LGate.remap (seqReindex A))))
      (List.ofFn x)) (seqReindex A (B.out j)) = _
  rw [runLayers_append, ← haA, hsim (B.out j), LCircuit.eval_def, ← hbInit]

/-! ## 8b. Input routing (free): pull a sub-circuit's inputs from a larger input space

The level's blocks each read only their own input window of the `7·L` global bits. Routing a
`LCircuit n' m` onto `n` global inputs through `r : Fin n' → Fin n` is exactly `seqComp` with the
wire-free, depth-free `routeBundle r` (0 layers), so it costs nothing and its correctness/accounting
are corollaries of the L2(ii) lemmas — no new induction. This is the per-block plumbing L4 uses. -/

/-- Route the inputs of `C : LCircuit n' m` through `r`, over an `n`-input space. Free: `seqComp`
with the projection bundle. -/
def routeIn {n n' m : ℕ} (r : Fin n' → Fin n) (C : LCircuit n' m) : LCircuit n m :=
  seqComp (routeBundle r) C

@[simp] lemma routeIn_depth {n n' m : ℕ} (r : Fin n' → Fin n) (C : LCircuit n' m) :
    (routeIn r C).depth = C.depth := by
  rw [routeIn, seqComp_depth, routeBundle_depth, Nat.zero_add]

@[simp] lemma routeIn_wires {n n' m : ℕ} (r : Fin n' → Fin n) (C : LCircuit n' m) :
    (routeIn r C).wires = C.wires := by
  rw [routeIn, seqComp_wires, routeBundle_wires, Nat.zero_add]

lemma routeIn_valid {n n' m : ℕ} (r : Fin n' → Fin n) (C : LCircuit n' m) (hC : C.Valid) :
    (routeIn r C).Valid :=
  seqComp_valid (routeBundle r) C (routeBundle_valid r) hC

/-- **Input routing computes the reindexed circuit.** -/
theorem routeIn_eval {n n' m : ℕ} (r : Fin n' → Fin n) (C : LCircuit n' m)
    (x : Fin n → Bool) (j : Fin m) :
    (routeIn r C).eval x j = C.eval (fun i => x (r i)) j := by
  rw [routeIn, seqComp_eval (routeBundle r) C (routeBundle_valid r) x j]
  congr 1
  funext i
  exact routeBundle_eval r x i

/-! ## 9. The class and the criterion, layered (milestone L3 — statement objects)

These mirror `ThresholdCircuits.InTC0`/`AK_criterion`/`MissingLemma` verbatim in shape, but over
the **layered** wire measure `LCircuit.wires` (the one that ADDS under composition). A layered
circuit computing a single Boolean function has one designated output, read at index `0`. None of
these is a theorem: each *names* a piece of the open problem. No separation or containment is
proved or assumed. -/

/-- **Definition (TC0, layered, non-uniform).** A family is in `InTC0_L` if it is computed by
*layered* threshold circuits of *constant depth* `d` and *polynomial wires* `c·nᵏ`. Same content
as `ThresholdCircuits.InTC0`, but the size is the additive layered `wires`. -/
def InTC0_L (F : ThresholdCircuits.BoolFamily) : Prop :=
  ∃ d c k : ℕ, ∀ n, 0 < n → ∃ C : LCircuit n 1,
    (∀ x, C.eval x 0 = F n x) ∧ C.depth ≤ d ∧ C.wires ≤ c * n ^ k

/-- **The Allender-Koucky separation criterion (Cor 12.1), layered.** `F` requires, for some
`ε > 0` *independent of depth*, more than `c·n^{1+ε}` *layered* wires at every constant depth `d`
on all large inputs. Mirror of `ThresholdCircuits.AK_criterion` on `LCircuit.wires`. NOT proved. -/
def AK_criterion_L (F : ThresholdCircuits.BoolFamily) : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ∀ d c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ¬ ∃ C : LCircuit n 1, (∀ x, C.eval x 0 = F n x) ∧ C.depth ≤ d ∧
      (C.wires : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ (1 + (ε : ℝ))

/-- **The Missing Lemma, layered: the whole separation, concentrated.** `AK_criterion_L` at (a
binary encoding of) the S5 word problem. Mirror of `ThresholdCircuits.MissingLemma`. NOT proved:
this `Prop` *is* the open problem, now stated over the additive layered size measure. -/
def MissingLemma_L (wordS5Bits : ThresholdCircuits.BoolFamily) : Prop := AK_criterion_L wordS5Bits

/-- **(Stated, not proved) tree → layered compile, the size-non-increasing direction.** A tree
`TCircuit` of depth `d` and wires `w` unfolds INTO layers with depth `≤ d` and wires `≤ w`: the
tree→layered direction loses nothing (each tree gate becomes one layered gate; sharing only ever
helps, and this direction introduces none). The reverse (layered→tree) is exactly where the
formula-vs-circuit blow-up lives and is NOT claimed. Left as a named statement object (the L4
product-tree assembly does not consume it; it is a bridge for later). -/
def TreeCompilesToLayered : Prop :=
  ∀ (n : ℕ) (C : ThresholdCircuits.TCircuit n), ∃ L : LCircuit n 1,
    (∀ x, L.eval x 0 = C.eval x) ∧ L.depth ≤ C.depth ∧ L.wires ≤ C.wires

/-! ## 10. Padding to a uniform grid (milestone D1)

To merge per-block bundles into a single constant-depth level (D2) via the clean 3-D
`Fin dPB × Fin nextL × Fin W ≃ Fin (dPB·nextL·W)` addressing, every block must be a *regular grid*:
exactly `d` layers, each of exactly `W` gates. `padTo d W` regularizes an arbitrary `LCircuit` to
that shape by (i) `padWidth W` — widen every layer to `W` gates with **fan-in-0** padding gates and
remap all addresses onto the resulting uniform grid — and (ii) `padDepth d W` — append fan-in-0
layers to reach depth `d`. Padding gates read no wires (`k = 0`) and output a fixed `false`, so wires
are unchanged, evaluation is unchanged, and validity is preserved; only the geometry is regularized.
-/

/-- The **padding gate**: fan-in `0`, threshold `1`. Fires on the empty sum (`1 ≤ 0` is false), so it
outputs a fixed `false`; it reads no wires (`wires = 0`). Used to regularize geometry, not semantics. -/
def padGate : LGate where
  k := 0
  w := Fin.elim0
  θ := 1
  idx := Fin.elim0

@[simp] lemma padGate_wires : padGate.wires = 0 := rfl

@[simp] lemma padGate_eval (pool : ℕ → Bool) : padGate.eval pool = false := by
  simp [padGate, LGate.eval, thrEval, weightedSum]

/-! ### The grid address remap (recursive, no division)

`gridOffset ws W o` places an original pool *offset* `o` (into the concatenated per-layer outputs, of
widths `ws`) onto a uniform grid of stride `W`: an offset landing in layer `t` (of width `ws[t]`) goes
to `t·W + (local offset)`. Padding positions (`ws[t] ≤ local < W`) are never in the image. Defined by
structural recursion on `ws`, so all facts are simple inductions. -/
def gridOffset : List ℕ → ℕ → ℕ → ℕ
  | [], _, o => o
  | (g :: gs), W, o => if o < g then o else W + gridOffset gs W (o - g)

lemma gridOffset_nil (W o : ℕ) : gridOffset [] W o = o := rfl

lemma gridOffset_cons_lt (g : ℕ) (gs : List ℕ) (W o : ℕ) (h : o < g) :
    gridOffset (g :: gs) W o = o := by
  rw [gridOffset]; exact if_pos h

lemma gridOffset_cons_ge (g : ℕ) (gs : List ℕ) (W o : ℕ) (h : g ≤ o) :
    gridOffset (g :: gs) W o = W + gridOffset gs W (o - g) := by
  rw [gridOffset]; exact if_neg (not_lt.mpr h)

/-- Consuming a prefix of widths shifts the grid by `pre.length · W` and drops `pre.sum` from the
offset. The key affine step of the inversion. -/
lemma gridOffset_append (pre rest : List ℕ) (W o : ℕ) :
    gridOffset (pre ++ rest) W (pre.sum + o) = pre.length * W + gridOffset rest W o := by
  induction pre with
  | nil => simp
  | cons g gs ih =>
      rw [List.cons_append, List.sum_cons]
      rw [gridOffset_cons_ge g (gs ++ rest) W (g + gs.sum + o) (by omega)]
      rw [show g + gs.sum + o - g = gs.sum + o from by omega, ih, List.length_cons]
      ring

/-- Offsets strictly inside the first `pre` layers land strictly below the padded prefix length
`pre.length · W` (needs every prefix width `≤ W`). This is the range fact validity/`Fact C` ride on. -/
lemma gridOffset_lt (pre rest : List ℕ) (W o : ℕ)
    (hW : ∀ w ∈ pre, w ≤ W) (ho : o < pre.sum) :
    gridOffset (pre ++ rest) W o < pre.length * W := by
  induction pre generalizing o with
  | nil => simp at ho
  | cons g gs ih =>
      rw [List.sum_cons] at ho
      rw [List.cons_append, List.length_cons]
      by_cases hog : o < g
      · rw [gridOffset_cons_lt g (gs ++ rest) W o hog]
        have hgW : g ≤ W := hW g (by simp)
        calc o < g := hog
          _ ≤ W := hgW
          _ ≤ (gs.length + 1) * W := Nat.le_mul_of_pos_left W (by omega)
      · rw [not_lt] at hog
        rw [gridOffset_cons_ge g (gs ++ rest) W o hog]
        have hlt : o - g < gs.sum := by omega
        have hb := ih (o - g) (fun w hw => hW w (List.mem_cons_of_mem g hw)) hlt
        calc W + gridOffset (gs ++ rest) W (o - g) < W + gs.length * W := by omega
          _ = (gs.length + 1) * W := by ring

/-- The global address remap: inputs (`q < n`) stay put; a pool offset `q - n` is placed on the
uniform grid via `gridOffset`. -/
def padRemap (n W : ℕ) (ws : List ℕ) (q : ℕ) : ℕ :=
  if q < n then q else n + gridOffset ws W (q - n)

lemma padRemap_lt (n W : ℕ) (ws : List ℕ) (q : ℕ) (h : q < n) :
    padRemap n W ws q = q := if_pos h

lemma padRemap_ge (n W : ℕ) (ws : List ℕ) (q : ℕ) (h : n ≤ q) :
    padRemap n W ws q = n + gridOffset ws W (q - n) := if_neg (not_lt.mpr h)

/-! ### Padding one layer, and the width/wire bookkeeping -/

/-- Widen a layer to `W` gates: remap every gate's addresses through `σ`, then append
`W - L.length` fan-in-0 padding gates. -/
def padLayer (W : ℕ) (σ : ℕ → ℕ) (L : List LGate) : List LGate :=
  L.map (LGate.remap σ) ++ List.replicate (W - L.length) padGate

lemma padLayer_length (W : ℕ) (σ : ℕ → ℕ) (L : List LGate) (h : L.length ≤ W) :
    (padLayer W σ L).length = W := by
  rw [padLayer, List.length_append, List.length_map, List.length_replicate]; omega

lemma padLayer_wires (W : ℕ) (σ : ℕ → ℕ) (L : List LGate) :
    ((padLayer W σ L).map LGate.wires).sum = (L.map LGate.wires).sum := by
  rw [padLayer, List.map_append, List.sum_append, sumwires_map_remap, List.map_replicate,
    padGate_wires]
  simp

/-- The **new-block identity**: evaluating a padded layer over the padded pool `c` (whose reads agree
with the original pool `s` under `σ`) produces the *original* layer's outputs followed by `false`
padding. This is what lets the padded and original pools stay in lock-step. -/
lemma padLayer_new_block (W : ℕ) (σ : ℕ → ℕ) (L : List LGate) (c s : List Bool)
    (h : ∀ a, poolGet c (σ a) = poolGet s a) :
    (padLayer W σ L).map (fun g => g.eval (poolGet c))
      = L.map (fun g => g.eval (poolGet s)) ++ List.replicate (W - L.length) false := by
  rw [padLayer, List.map_append]
  congr 1
  · rw [List.map_map]
    apply List.map_congr_left
    intro g _
    show (LGate.remap σ g).eval (poolGet c) = g.eval (poolGet s)
    rw [LGate.eval_remap]
    have hfun : (fun i => poolGet c (σ i)) = poolGet s := funext h
    rw [hfun]
  · rw [List.map_replicate, padGate_eval]

/-- Total padded width of a list of layers: each layer becomes exactly `W`, so `Ls.length · W`. -/
lemma sum_length_padLayers (W : ℕ) (σ : ℕ → ℕ) (Ls : List (List LGate))
    (hW : ∀ L ∈ Ls, L.length ≤ W) :
    ((Ls.map (padLayer W σ)).map List.length).sum = Ls.length * W := by
  induction Ls with
  | nil => simp
  | cons L Ls' ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons,
        padLayer_length W σ L (hW L (by simp)),
        ih (fun L' hL' => hW L' (List.mem_cons_of_mem L hL'))]
      ring

/-! ### The padding simulation (eval correctness of `padWidth`)

`PeelFacts σ W lc ls Ls` bundles exactly the address facts the layer-by-layer simulation consumes when
the padded pool has length `lc` and the original pool has length `ls`: a real gate at original offset
`i < |L|` maps to grid slot `lc + i`; a beyond-width offset maps out of range (`≥ lc + W`); old
positions stay below `lc`; and the same holds for the tail after advancing by `(W, |L|)`. -/
def PeelFacts (σ : ℕ → ℕ) (W : ℕ) : ℕ → ℕ → List (List LGate) → Prop
  | _, _, [] => True
  | lc, ls, (L :: Ls) =>
      (∀ i, i < L.length → σ (ls + i) = lc + i) ∧
      (∀ i, L.length ≤ i → lc + W ≤ σ (ls + i)) ∧
      (∀ q, q < ls → σ q < lc) ∧
      PeelFacts σ W (lc + W) (ls + L.length) Ls

lemma PeelFacts_cons (σ : ℕ → ℕ) (W lc ls : ℕ) (L : List LGate) (Ls : List (List LGate)) :
    PeelFacts σ W lc ls (L :: Ls) =
      ((∀ i, i < L.length → σ (ls + i) = lc + i) ∧
       (∀ i, L.length ≤ i → lc + W ≤ σ (ls + i)) ∧
       (∀ q, q < ls → σ q < lc) ∧
       PeelFacts σ W (lc + W) (ls + L.length) Ls) := rfl

/-- **Padding simulation.** Running the padded layers on the padded pool tracks running the original
layers on the original pool, under the address remap `σ` — provided `σ` satisfies `PeelFacts`. -/
lemma padWidth_sim (W : ℕ) (σ : ℕ → ℕ) :
    ∀ (Ls : List (List LGate)) (c s : List Bool),
      (∀ L ∈ Ls, L.length ≤ W) →
      (∀ q, poolGet c (σ q) = poolGet s q) →
      PeelFacts σ W c.length s.length Ls →
      ∀ q, poolGet (runLayers (Ls.map (padLayer W σ)) c) (σ q)
          = poolGet (runLayers Ls s) q := by
  intro Ls
  induction Ls with
  | nil => intro c s _ hinv _ q; simp only [List.map_nil, runLayers_nil]; exact hinv q
  | cons L Ls' ih =>
      intro c s hW hinv hpeel q
      rw [PeelFacts_cons] at hpeel
      obtain ⟨hA, hB, hC, htail⟩ := hpeel
      have hLW : L.length ≤ W := hW L (by simp)
      set SN := L.map (fun g => g.eval (poolGet s)) with hSN
      have hcstep : layerStep c (padLayer W σ L)
          = c ++ (SN ++ List.replicate (W - L.length) false) := by
        rw [layerStep, padLayer_new_block W σ L c s hinv, hSN]
      have hsstep : layerStep s L = s ++ SN := by rw [layerStep, hSN]
      have hinv' : ∀ q', poolGet (c ++ (SN ++ List.replicate (W - L.length) false)) (σ q')
          = poolGet (s ++ SN) q' := by
        intro q'
        rw [poolGet_append s SN q',
          poolGet_append c (SN ++ List.replicate (W - L.length) false) (σ q')]
        by_cases hq : q' < s.length
        · rw [if_pos (hC q' hq), if_pos hq]; exact hinv q'
        · rw [not_lt] at hq
          set i := q' - s.length with hi
          have hqi : q' = s.length + i := by omega
          rw [if_neg (by omega : ¬ q' < s.length)]
          by_cases hig : i < L.length
          · have hAeq : σ q' = c.length + i := by rw [hqi]; exact hA i hig
            rw [if_neg (by omega : ¬ σ q' < c.length),
              show σ q' - c.length = i from by omega,
              poolGet_append SN (List.replicate (W - L.length) false) i,
              if_pos (by rw [hSN, List.length_map]; omega : i < SN.length)]
          · rw [not_lt] at hig
            have hBge : c.length + W ≤ σ q' := by rw [hqi]; exact hB i hig
            rw [if_neg (by omega : ¬ σ q' < c.length),
              poolGet_of_length_le SN i (by rw [hSN, List.length_map]; omega),
              poolGet_of_length_le (SN ++ List.replicate (W - L.length) false) (σ q' - c.length)
                (by rw [List.length_append, hSN, List.length_map, List.length_replicate]; omega)]
      rw [List.map_cons, runLayers_cons, runLayers_cons, hcstep, hsstep]
      have hclen : (c ++ (SN ++ List.replicate (W - L.length) false)).length = c.length + W := by
        rw [List.length_append, List.length_append, hSN, List.length_map, List.length_replicate]
        omega
      have hslen : (s ++ SN).length = s.length + L.length := by
        rw [List.length_append, hSN, List.length_map]
      refine ih (c ++ (SN ++ List.replicate (W - L.length) false)) (s ++ SN)
        (fun L' hL' => hW L' (List.mem_cons_of_mem L hL')) hinv' ?_ q
      rw [hclen, hslen]; exact htail

/-- `padRemap` over the width list of `pre ++ Ls` satisfies `PeelFacts` for the suffix `Ls`, at the
grid/original lengths reached after the prefix `pre`. Proved by induction on `Ls`, moving the head
into the prefix. -/
lemma padRemap_peelFacts (n W : ℕ) :
    ∀ (pre Ls : List (List LGate)),
      (∀ L ∈ pre ++ Ls, L.length ≤ W) →
      PeelFacts (padRemap n W ((pre ++ Ls).map List.length)) W
        (n + pre.length * W) (n + (pre.map List.length).sum) Ls := by
  intro pre Ls
  induction Ls generalizing pre with
  | nil => intro _; exact trivial
  | cons L Ls' ih =>
      intro hW
      set σ := padRemap n W ((pre ++ (L :: Ls')).map List.length) with hσ
      have hsplit : (pre ++ (L :: Ls')).map List.length
          = (pre.map List.length) ++ (L.length :: (Ls'.map List.length)) := by
        rw [List.map_append, List.map_cons]
      rw [PeelFacts_cons]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [hσ, hsplit,
          padRemap_ge n W _ (n + (pre.map List.length).sum + i) (by omega),
          show n + (pre.map List.length).sum + i - n = (pre.map List.length).sum + i from by omega,
          gridOffset_append (pre.map List.length) (L.length :: Ls'.map List.length) W i,
          gridOffset_cons_lt L.length (Ls'.map List.length) W i hi, List.length_map]
        ring
      · intro i hi
        rw [hσ, hsplit,
          padRemap_ge n W _ (n + (pre.map List.length).sum + i) (by omega),
          show n + (pre.map List.length).sum + i - n = (pre.map List.length).sum + i from by omega,
          gridOffset_append (pre.map List.length) (L.length :: Ls'.map List.length) W i,
          gridOffset_cons_ge L.length (Ls'.map List.length) W i hi, List.length_map]
        omega
      · intro q hq
        rw [hσ]
        by_cases hqn : q < n
        · rw [padRemap_lt n W _ q hqn]; omega
        · rw [not_lt] at hqn
          rw [padRemap_ge n W _ q hqn, hsplit]
          have hlt : q - n < (pre.map List.length).sum := by omega
          have hb := gridOffset_lt (pre.map List.length) (L.length :: Ls'.map List.length) W (q - n)
            (by intro w hw; rw [List.mem_map] at hw; obtain ⟨L', hL', rfl⟩ := hw
                exact hW L' (by simp [hL'])) hlt
          rw [List.length_map] at hb
          omega
      · have hL_eq : ((pre ++ [L]) ++ Ls') = pre ++ (L :: Ls') := by
          rw [List.append_assoc]; rfl
        have hlen_eq : (pre ++ [L]).length = pre.length + 1 := by simp
        have hsum_eq : ((pre ++ [L]).map List.length).sum
            = (pre.map List.length).sum + L.length := by simp
        have key := ih (pre ++ [L]) (by
          intro L' hL'; apply hW; rw [hL_eq] at hL'; exact hL')
        rw [hL_eq, hlen_eq, hsum_eq, ← hσ] at key
        rw [show n + (pre.length + 1) * W = n + pre.length * W + W from by ring,
          ← Nat.add_assoc n (List.map List.length pre).sum L.length] at key
        exact key

/-! ### `padWidth`: regularize every layer to exactly `W` gates -/

/-- Widen every layer of `C` to exactly `W` gates and remap all addresses onto the resulting uniform
grid (stride `W`). Same depth, same wires, same evaluation; only the geometry changes. -/
def padWidth (W : ℕ) {n m : ℕ} (C : LCircuit n m) : LCircuit n m where
  layers := C.layers.map (padLayer W (padRemap n W (C.layers.map List.length)))
  out := fun j => padRemap n W (C.layers.map List.length) (C.out j)

@[simp] lemma padWidth_depth (W : ℕ) {n m : ℕ} (C : LCircuit n m) :
    (padWidth W C).depth = C.depth := by
  show (C.layers.map (padLayer W (padRemap n W (C.layers.map List.length)))).length = C.depth
  rw [List.length_map, ← LCircuit.depth_def]

lemma padWidth_wires (W : ℕ) {n m : ℕ} (C : LCircuit n m) :
    (padWidth W C).wires = C.wires := by
  rw [LCircuit.wires_def, LCircuit.wires_def]
  show ((C.layers.map (padLayer W (padRemap n W (C.layers.map List.length)))).map
        fun layer => (layer.map LGate.wires).sum).sum
      = (C.layers.map fun layer => (layer.map LGate.wires).sum).sum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro L _
  exact padLayer_wires W _ L

lemma padWidth_poolLen (W : ℕ) {n m : ℕ} (C : LCircuit n m)
    (hW : ∀ L ∈ C.layers, L.length ≤ W) :
    (padWidth W C).poolLen = n + C.layers.length * W := by
  rw [LCircuit.poolLen_def]
  congr 1
  show ((C.layers.map (padLayer W (padRemap n W (C.layers.map List.length)))).map List.length).sum
      = C.layers.length * W
  exact sum_length_padLayers W _ C.layers hW

lemma padWidth_layer_length (W : ℕ) {n m : ℕ} (C : LCircuit n m)
    (hW : ∀ L ∈ C.layers, L.length ≤ W) :
    ∀ L ∈ (padWidth W C).layers, L.length = W := by
  intro L hL
  simp only [padWidth, List.mem_map] at hL
  obtain ⟨L0, hL0, rfl⟩ := hL
  exact padLayer_length W _ L0 (hW L0 hL0)

lemma padWidth_valid (W : ℕ) {n m : ℕ} (C : LCircuit n m)
    (hW : ∀ L ∈ C.layers, L.length ≤ W) (hC : C.Valid) :
    (padWidth W C).Valid := by
  intro j
  rw [padWidth_poolLen W C hW]
  show padRemap n W (C.layers.map List.length) (C.out j) < n + C.layers.length * W
  by_cases hq : C.out j < n
  · rw [padRemap_lt n W _ (C.out j) hq]; omega
  · rw [not_lt] at hq
    rw [padRemap_ge n W _ (C.out j) hq]
    have hv : C.out j < n + (C.layers.map List.length).sum := by
      have := hC j; rwa [LCircuit.poolLen_def] at this
    have hb := gridOffset_lt (C.layers.map List.length) [] W (C.out j - n)
      (by intro w hw; rw [List.mem_map] at hw; obtain ⟨L', hL', rfl⟩ := hw; exact hW L' hL')
      (by omega)
    rw [List.append_nil, List.length_map] at hb
    omega

theorem padWidth_eval (W : ℕ) {n m : ℕ} (C : LCircuit n m)
    (hW : ∀ L ∈ C.layers, L.length ≤ W) (x : Fin n → Bool) (j : Fin m) :
    (padWidth W C).eval x j = C.eval x j := by
  set σ := padRemap n W (C.layers.map List.length) with hσ
  have hinv0 : ∀ q, poolGet (List.ofFn x) (σ q) = poolGet (List.ofFn x) q := by
    intro q
    by_cases hq : q < n
    · rw [hσ, padRemap_lt n W _ q hq]
    · rw [not_lt] at hq
      rw [hσ, padRemap_ge n W _ q hq,
        poolGet_of_length_le (List.ofFn x) _ (by rw [List.length_ofFn]; omega),
        poolGet_of_length_le (List.ofFn x) q (by rw [List.length_ofFn]; exact hq)]
  have hpeel0 : PeelFacts σ W (List.ofFn x).length (List.ofFn x).length C.layers := by
    have h := padRemap_peelFacts n W [] C.layers (by simpa using hW)
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, Nat.add_zero,
      List.map_nil, List.sum_nil] at h
    rw [List.length_ofFn, hσ]
    exact h
  have hsim := padWidth_sim W σ C.layers (List.ofFn x) (List.ofFn x) hW hinv0 hpeel0 (C.out j)
  rw [LCircuit.eval_def (padWidth W C), LCircuit.eval_def C]
  show poolGet (runLayers (C.layers.map (padLayer W σ)) (List.ofFn x)) (σ (C.out j))
     = poolGet (runLayers C.layers (List.ofFn x)) (C.out j)
  exact hsim

/-! ### `padDepth`: append fan-in-0 layers to reach depth `d` -/

/-- Append `d - C.depth` fan-in-0 layers (each of `W` padding gates) to `C`. Appending at the pool's
end shifts no earlier position, so evaluation, wires and validity are all preserved; only depth grows
to `d` (when `C.depth ≤ d`). -/
def padDepth (d W : ℕ) {n m : ℕ} (C : LCircuit n m) : LCircuit n m where
  layers := C.layers ++ List.replicate (d - C.depth) (List.replicate W padGate)
  out := C.out

lemma padDepth_depth (d W : ℕ) {n m : ℕ} (C : LCircuit n m) (hd : C.depth ≤ d) :
    (padDepth d W C).depth = d := by
  show (C.layers ++ List.replicate (d - C.depth) (List.replicate W padGate)).length = d
  rw [List.length_append, List.length_replicate, ← LCircuit.depth_def]
  omega

lemma padDepth_wires (d W : ℕ) {n m : ℕ} (C : LCircuit n m) :
    (padDepth d W C).wires = C.wires := by
  rw [LCircuit.wires_def, LCircuit.wires_def]
  show ((C.layers ++ List.replicate (d - C.depth) (List.replicate W padGate)).map
        fun layer => (layer.map LGate.wires).sum).sum
      = (C.layers.map fun layer => (layer.map LGate.wires).sum).sum
  rw [List.map_append, List.sum_append, List.map_replicate, List.map_replicate, padGate_wires]
  simp

lemma padDepth_valid (d W : ℕ) {n m : ℕ} (C : LCircuit n m) (hC : C.Valid) :
    (padDepth d W C).Valid := by
  intro j
  have hv := hC j
  rw [LCircuit.poolLen_def] at hv
  show C.out j < (padDepth d W C).poolLen
  rw [LCircuit.poolLen_def]
  show C.out j < n + ((C.layers ++ List.replicate (d - C.depth) (List.replicate W padGate)).map
    List.length).sum
  rw [List.map_append, List.sum_append]
  omega

lemma padDepth_eval (d W : ℕ) {n m : ℕ} (C : LCircuit n m) (hC : C.Valid)
    (x : Fin n → Bool) (j : Fin m) :
    (padDepth d W C).eval x j = C.eval x j := by
  rw [LCircuit.eval_def (padDepth d W C), LCircuit.eval_def C]
  show poolGet (runLayers (C.layers ++ List.replicate (d - C.depth) (List.replicate W padGate))
      (List.ofFn x)) (C.out j)
     = poolGet (runLayers C.layers (List.ofFn x)) (C.out j)
  rw [runLayers_append]
  set base := runLayers C.layers (List.ofFn x) with hbase
  obtain ⟨t, ht⟩ := runLayers_prefix
    (List.replicate (d - C.depth) (List.replicate W padGate)) base
  have hlen : C.out j < base.length := by
    rw [hbase, length_runLayers, List.length_ofFn]; exact hC j
  rw [← ht, poolGet_append, if_pos hlen]

lemma padDepth_layer_length (d W : ℕ) {n m : ℕ} (C : LCircuit n m)
    (hCW : ∀ L ∈ C.layers, L.length = W) :
    ∀ L ∈ (padDepth d W C).layers, L.length = W := by
  intro L hL
  simp only [padDepth, List.mem_append] at hL
  rcases hL with h | h
  · exact hCW L h
  · rw [List.mem_replicate] at h
    rw [h.2, List.length_replicate]

/-! ### `padTo`: the uniform `d × W` grid (the D1 deliverable) -/

/-- Regularize `C` to exactly `d` layers of exactly `W` gates: widen then deepen. -/
def padTo (d W : ℕ) {n m : ℕ} (C : LCircuit n m) : LCircuit n m :=
  padDepth d W (padWidth W C)

/-- **Depth is exactly `d`** (given the original depth is `≤ d`). -/
lemma padTo_depth (d W : ℕ) {n m : ℕ} (C : LCircuit n m) (hd : C.depth ≤ d) :
    (padTo d W C).depth = d := by
  rw [padTo, padDepth_depth _ _ _ (by rw [padWidth_depth]; exact hd)]

/-- **Wires are unchanged** — fan-in-0 padding adds no wires and remapping preserves fan-ins. -/
lemma padTo_wires (d W : ℕ) {n m : ℕ} (C : LCircuit n m) :
    (padTo d W C).wires = C.wires := by
  rw [padTo, padDepth_wires, padWidth_wires]

/-- **Evaluation is unchanged.** -/
theorem padTo_eval (d W : ℕ) {n m : ℕ} (C : LCircuit n m)
    (hW : ∀ L ∈ C.layers, L.length ≤ W) (hC : C.Valid) (x : Fin n → Bool) (j : Fin m) :
    (padTo d W C).eval x j = C.eval x j := by
  rw [padTo, padDepth_eval d W (padWidth W C) (padWidth_valid W C hW hC) x j,
    padWidth_eval W C hW x j]

/-- **Validity is preserved.** -/
lemma padTo_valid (d W : ℕ) {n m : ℕ} (C : LCircuit n m)
    (hW : ∀ L ∈ C.layers, L.length ≤ W) (hC : C.Valid) :
    (padTo d W C).Valid :=
  padDepth_valid d W (padWidth W C) (padWidth_valid W C hW hC)

/-- **Every layer has exactly `W` gates** — the uniform-grid property D2 consumes. -/
lemma padTo_layer_length (d W : ℕ) {n m : ℕ} (C : LCircuit n m)
    (hW : ∀ L ∈ C.layers, L.length ≤ W) :
    ∀ L ∈ (padTo d W C).layers, L.length = W :=
  padDepth_layer_length d W (padWidth W C) (padWidth_layer_length W C hW)

/-! ## 11. The padded, routed per-block circuit (D2 groundwork)

The level merge (D2) runs `nextL b L` blocks in parallel; block `j` is the assumed product bundle
`PBL (blocklen b L j)`, regularized to the uniform `dPB × W` grid by `padTo` (D1) and pulled onto its
disjoint input window by `routeIn` (L4 groundwork, free). `paddedBlock` names that composite and
records the four accounting facts the merge sums/maxes over: constant depth `dPB`, uniform width `W`,
wires `= (PBL …).wires` (routing and padding are both free), and validity. The actual layer-merge into
one `LCircuit (7*L) (7 * nextL b L)` is D2 proper (see the in-file handoff). -/

/-- `routeIn` only relabels addresses, so it preserves every layer's width. -/
lemma routeIn_layer_length {n n' m : ℕ} (r : Fin n' → Fin n) (C : LCircuit n' m) (W : ℕ)
    (hC : ∀ L ∈ C.layers, L.length = W) :
    ∀ L ∈ (routeIn r C).layers, L.length = W := by
  intro L hL
  have hlay : (routeIn r C).layers
      = C.layers.map (fun layer => layer.map (LGate.remap (seqReindex (routeBundle r)))) := by
    simp only [routeIn, seqComp, routeBundle, List.nil_append]
  rw [hlay, List.mem_map] at hL
  obtain ⟨L0, hL0, rfl⟩ := hL
  rw [List.length_map]
  exact hC L0 hL0

/-- Block `j` of the level: `PBL (blocklen b L j)`, padded to the `dPB × W` grid and routed onto its
input window `blockRoute b L j`. A `LCircuit (7*L) 7`. -/
def paddedBlock (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (j : ℕ) : LCircuit (7 * L) 7 :=
  routeIn (blockRoute b L j) (padTo dPB W (PBL (blocklen b L j)))

/-- **Constant depth `dPB`** (the point of the D1 padding). -/
lemma paddedBlock_depth (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (j : ℕ)
    (hdepth : (PBL (blocklen b L j)).depth ≤ dPB) :
    (paddedBlock b L dPB W PBL j).depth = dPB := by
  rw [paddedBlock, routeIn_depth, padTo_depth dPB W (PBL (blocklen b L j)) hdepth]

/-- **Wires unchanged** — routing and fan-in-0 padding are both free. -/
lemma paddedBlock_wires (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (j : ℕ) :
    (paddedBlock b L dPB W PBL j).wires = (PBL (blocklen b L j)).wires := by
  rw [paddedBlock, routeIn_wires, padTo_wires]

/-- **Validity** of the block (needed for the merge's `seqComp`/output-pointer obligations). -/
lemma paddedBlock_valid (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (j : ℕ)
    (hW : ∀ La ∈ (PBL (blocklen b L j)).layers, La.length ≤ W)
    (hV : (PBL (blocklen b L j)).Valid) :
    (paddedBlock b L dPB W PBL j).Valid := by
  rw [paddedBlock]
  exact routeIn_valid _ _ (padTo_valid dPB W (PBL (blocklen b L j)) hW hV)

/-- **Uniform width `W`** on every layer — the regular geometry the 3-D merge addressing consumes. -/
lemma paddedBlock_layer_length (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (j : ℕ)
    (hW : ∀ La ∈ (PBL (blocklen b L j)).layers, La.length ≤ W) :
    ∀ La ∈ (paddedBlock b L dPB W PBL j).layers, La.length = W := by
  rw [paddedBlock]
  exact routeIn_layer_length _ _ W (padTo_layer_length dPB W (PBL (blocklen b L j)) hW)

/-! ## 12. Merge bookkeeping: a per-layer additive measure over zipWith-appended layer stacks

The level merge (§13) builds its layers by `List.zipWith (· ++ ·)`-appending the (remapped) layers of
each block onto an accumulator seeded at `List.replicate dPB []`. Both accounting quantities the merge
reports — the total fan-in (`LCircuit.wires`) and the total gate count (feeding `poolLen`) — are
*per-layer additive measures* `layersMeasure μ Ls = ∑ over layers, μ layer` with `μ (a ++ b) = μ a +
μ b`. This section proves, once for all such `μ`, that the measure distributes over the `zipWith`-append
and hence over the whole `foldr` merge, reducing the merged measure to the plain sum over blocks. -/

/-- Sum a per-layer measure `μ` over all layers. `LCircuit.wires` is `layersMeasure (fun l => (l.map
LGate.wires).sum)` and the gate count `(layers.map length).sum` is `layersMeasure List.length`. -/
def layersMeasure (μ : List LGate → ℕ) (Ls : List (List LGate)) : ℕ := (Ls.map μ).sum

@[simp] lemma layersMeasure_nil (μ : List LGate → ℕ) : layersMeasure μ [] = 0 := rfl

lemma layersMeasure_cons (μ : List LGate → ℕ) (l : List LGate) (Ls : List (List LGate)) :
    layersMeasure μ (l :: Ls) = μ l + layersMeasure μ Ls := by
  simp [layersMeasure]

/-- An additive per-layer measure vanishes on the empty layer (from `μ ([] ++ []) = μ [] + μ []`). -/
lemma measure_nil_of_additive (μ : List LGate → ℕ)
    (hμ : ∀ a b : List LGate, μ (a ++ b) = μ a + μ b) : μ [] = 0 := by
  have h := hμ [] []
  simp only [List.append_nil] at h
  omega

/-- **The measure distributes over a `zipWith`-append of equal-length layer stacks.** -/
lemma layersMeasure_zipWith_append (μ : List LGate → ℕ)
    (hμ : ∀ a b : List LGate, μ (a ++ b) = μ a + μ b) :
    ∀ (A B : List (List LGate)), A.length = B.length →
      layersMeasure μ (List.zipWith (· ++ ·) A B) = layersMeasure μ A + layersMeasure μ B := by
  intro A
  induction A with
  | nil => intro B hB; cases B with
    | nil => simp
    | cons b bs => simp at hB
  | cons a as ih => intro B hB; cases B with
    | nil => simp at hB
    | cons b bs =>
        have hlen : as.length = bs.length := by simpa using hB
        simp only [List.zipWith_cons_cons, layersMeasure_cons, hμ, ih bs hlen]
        omega

/-- Length of the merged layer stack after folding blocks in: `dPB` throughout, since every block
has `dPB` layers and the seed `List.replicate dPB []` has `dPB` layers. -/
lemma length_mergeFold {nl : ℕ} (dPB : ℕ) (f : Fin nl → List (List LGate))
    (hf : ∀ j, (f j).length = dPB) :
    ∀ js : List (Fin nl),
      (js.foldr (fun j acc => List.zipWith (· ++ ·) (f j) acc) (List.replicate dPB [])).length
        = dPB := by
  intro js
  induction js with
  | nil => simp
  | cons j js ih => simp only [List.foldr_cons, List.length_zipWith, hf j, ih, Nat.min_self]

/-- **The merged measure is the sum of the per-block measures.** -/
lemma layersMeasure_mergeFold (μ : List LGate → ℕ)
    (hμ : ∀ a b : List LGate, μ (a ++ b) = μ a + μ b)
    {nl : ℕ} (dPB : ℕ) (f : Fin nl → List (List LGate)) (hf : ∀ j, (f j).length = dPB) :
    ∀ js : List (Fin nl),
      layersMeasure μ
        (js.foldr (fun j acc => List.zipWith (· ++ ·) (f j) acc) (List.replicate dPB []))
        = (js.map (fun j => layersMeasure μ (f j))).sum := by
  intro js
  induction js with
  | nil =>
      simp only [List.foldr_nil, List.map_nil, List.sum_nil, layersMeasure, List.map_replicate]
      rw [measure_nil_of_additive μ hμ]
      simp
  | cons j js ih =>
      have hlen : (f j).length =
          (js.foldr (fun j acc => List.zipWith (· ++ ·) (f j) acc)
            (List.replicate dPB [])).length := by
        rw [hf j, length_mergeFold dPB f hf js]
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [layersMeasure_zipWith_append μ hμ (f j) _ hlen, ih]

/-- Remapping every gate's addresses preserves any per-layer measure that is invariant under
`LGate.remap` (both `wires` and `length` are). -/
lemma layersMeasure_map_remap (μ : List LGate → ℕ) (σ : ℕ → ℕ) (Ls : List (List LGate))
    (h : ∀ l : List LGate, μ (l.map (LGate.remap σ)) = μ l) :
    layersMeasure μ (Ls.map (fun l => l.map (LGate.remap σ))) = layersMeasure μ Ls := by
  simp only [layersMeasure, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  exact h l

/-- A stack of uniform-width layers has gate-count `#layers · W`. -/
lemma layersMeasure_length_uniform (W : ℕ) (Ls : List (List LGate))
    (h : ∀ l ∈ Ls, l.length = W) :
    layersMeasure List.length Ls = Ls.length * W := by
  induction Ls with
  | nil => simp [layersMeasure]
  | cons l ls ih =>
      rw [layersMeasure_cons, h l (by simp),
        ih (fun l' hl' => h l' (List.mem_cons_of_mem l hl')), List.length_cons]
      ring

/-- **The pool length of a padded block** is `7·L + dPB·W`: `dPB` uniform-width-`W` layers on top of
the `7·L` inputs. The exact grid dimension the merge's validity bound rides on. -/
lemma paddedBlock_poolLen (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (j : ℕ)
    (hW : ∀ La ∈ (PBL (blocklen b L j)).layers, La.length ≤ W)
    (hdepth : (PBL (blocklen b L j)).depth ≤ dPB) :
    (paddedBlock b L dPB W PBL j).poolLen = 7 * L + dPB * W := by
  rw [LCircuit.poolLen_def]
  have huni := layersMeasure_length_uniform W (paddedBlock b L dPB W PBL j).layers
    (paddedBlock_layer_length b L dPB W PBL j hW)
  simp only [layersMeasure] at huni
  have hlen : (paddedBlock b L dPB W PBL j).layers.length = dPB := by
    have := paddedBlock_depth b L dPB W PBL j hdepth
    rwa [LCircuit.depth_def] at this
  rw [huni, hlen]

/-! ## 13. The level merge: `nextL b L` blocks run in parallel at constant depth `dPB` (E1)

`levelL b L dPB W PBL : LCircuit (7·L) (7 · nextL b L)` runs the `nextL b L` assumed product blocks
(`paddedBlock b L dPB W PBL j`, each regularized to the `dPB × W` grid) **in parallel**, merging them
into one constant-depth circuit. Merging (not `seqComp`-stacking) is what keeps depth `= dPB` rather
than `nextL · dPB`. Block `j`'s pool positions land on a 3-D grid via `mergeRemap`: original grid slot
`(layer s, gate i)` of block `j` goes to global position `n + s·(nl·W) + j·W + i` (inputs `q < n`
shared, unchanged). Output `finFlatten j c = 7·j + c` reads block `j`'s bit `c`.

E1 lands the **accounting + validity** (structural, no eval): depth `= dPB`, wires additive
`= ∑ⱼ (PBL …).wires ≤ nextL · sPB`, and `Valid`. Evaluation correctness is E2 (`levelL_computes`). -/

/-- The 3-D grid address remap for block `j` of the merge: input references (`q < n`) are shared and
unchanged; a block-`j` pool offset `q - n` at grid slot `(layer (q-n)/W, gate (q-n)%W)` is placed at
the global position `n + ((q-n)/W)·(nl·W) + j·W + (q-n)%W`. -/
def mergeRemap (n W nl j : ℕ) (q : ℕ) : ℕ :=
  if q < n then q else n + ((q - n) / W) * (nl * W) + j * W + (q - n) % W

/-- **The merged level circuit.** The `nextL b L` padded blocks folded together by
`List.zipWith (· ++ ·)` over each block's `mergeRemap`-relabelled layers, seeded at `dPB` empty
layers. -/
def levelL (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) :
    LCircuit (7 * L) (7 * nextL b L) where
  layers := (List.finRange (nextL b L)).foldr
    (fun j acc => List.zipWith (· ++ ·)
      ((paddedBlock b L dPB W PBL j.val).layers.map
        (fun layer => layer.map (LGate.remap (mergeRemap (7 * L) W (nextL b L) j.val)))) acc)
    (List.replicate dPB [])
  out := fun p =>
    mergeRemap (7 * L) W (nextL b L) (finSplitLetter p).val
      ((paddedBlock b L dPB W PBL (finSplitLetter p).val).out (finSplitBit p))

/-- **Constant depth `dPB`** — the whole point of merging rather than stacking. -/
lemma levelL_depth (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB) :
    (levelL b L dPB W PBL).depth = dPB := by
  let F : Fin (nextL b L) → List (List LGate) := fun j =>
    (paddedBlock b L dPB W PBL j.val).layers.map
      (fun layer => layer.map (LGate.remap (mergeRemap (7 * L) W (nextL b L) j.val)))
  have hf : ∀ j, (F j).length = dPB := by
    intro j
    show ((paddedBlock b L dPB W PBL j.val).layers.map _).length = dPB
    rw [List.length_map]
    have hd := paddedBlock_depth b L dPB W PBL j.val (hdepth _ (blocklen_le b L j.val))
    rwa [LCircuit.depth_def] at hd
  show (levelL b L dPB W PBL).layers.length = dPB
  have hlayers : (levelL b L dPB W PBL).layers
      = (List.finRange (nextL b L)).foldr
          (fun j acc => List.zipWith (· ++ ·) (F j) acc) (List.replicate dPB []) := rfl
  rw [hlayers]
  exact length_mergeFold dPB F hf (List.finRange (nextL b L))

/-- **Wires add — exactly.** The merged level's wires are the sum over blocks of each block's wires
(routing and fan-in-0 padding are free, and the grid relabel preserves every fan-in). -/
lemma levelL_wires (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB) :
    (levelL b L dPB W PBL).wires
      = ∑ j : Fin (nextL b L), (PBL (blocklen b L j.val)).wires := by
  let μW : List LGate → ℕ := fun layer => (layer.map LGate.wires).sum
  have hμW : ∀ a b : List LGate, μW (a ++ b) = μW a + μW b := by
    intro a b; simp only [μW, List.map_append, List.sum_append]
  let F : Fin (nextL b L) → List (List LGate) := fun j =>
    (paddedBlock b L dPB W PBL j.val).layers.map
      (fun layer => layer.map (LGate.remap (mergeRemap (7 * L) W (nextL b L) j.val)))
  have hf : ∀ j, (F j).length = dPB := by
    intro j
    show ((paddedBlock b L dPB W PBL j.val).layers.map _).length = dPB
    rw [List.length_map]
    have hd := paddedBlock_depth b L dPB W PBL j.val (hdepth _ (blocklen_le b L j.val))
    rwa [LCircuit.depth_def] at hd
  have hterm : ∀ j : Fin (nextL b L), layersMeasure μW (F j) = (PBL (blocklen b L j.val)).wires := by
    intro j
    show layersMeasure μW ((paddedBlock b L dPB W PBL j.val).layers.map _) = _
    rw [layersMeasure_map_remap μW _ _ (fun l => sumwires_map_remap _ l)]
    show (paddedBlock b L dPB W PBL j.val).wires = (PBL (blocklen b L j.val)).wires
    exact paddedBlock_wires b L dPB W PBL j.val
  show layersMeasure μW (levelL b L dPB W PBL).layers = _
  have hlayers : (levelL b L dPB W PBL).layers
      = (List.finRange (nextL b L)).foldr
          (fun j acc => List.zipWith (· ++ ·) (F j) acc) (List.replicate dPB []) := rfl
  rw [hlayers, layersMeasure_mergeFold μW hμW dPB F hf (List.finRange (nextL b L)),
    List.map_congr_left (fun j _ => hterm j), ← List.ofFn_eq_map, List.sum_ofFn]

/-- **The additive wire bound.** With each `PBL m` (`m ≤ b+1`) of wires `≤ sPB`, the level costs
`≤ nextL b L · sPB` wires — the honest additive accounting AK Theorem 11 needs. -/
lemma levelL_wires_le (b L dPB W sPB : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hwires : ∀ m, m ≤ b + 1 → (PBL m).wires ≤ sPB) :
    (levelL b L dPB W PBL).wires ≤ nextL b L * sPB := by
  rw [levelL_wires b L dPB W PBL hdepth]
  calc ∑ j : Fin (nextL b L), (PBL (blocklen b L j.val)).wires
      ≤ ∑ _j : Fin (nextL b L), sPB :=
        Finset.sum_le_sum fun j _ => hwires _ (blocklen_le b L j.val)
    _ = nextL b L * sPB := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Pool length of the merged level:** `7·L + nextL b L · (dPB · W)` — `dPB` merged layers, each of
`nextL b L · W` gates (`nextL` blocks × uniform width `W`). -/
lemma levelL_poolLen (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W) :
    (levelL b L dPB W PBL).poolLen = 7 * L + nextL b L * (dPB * W) := by
  let F : Fin (nextL b L) → List (List LGate) := fun j =>
    (paddedBlock b L dPB W PBL j.val).layers.map
      (fun layer => layer.map (LGate.remap (mergeRemap (7 * L) W (nextL b L) j.val)))
  have hf : ∀ j, (F j).length = dPB := by
    intro j
    show ((paddedBlock b L dPB W PBL j.val).layers.map _).length = dPB
    rw [List.length_map]
    have hd := paddedBlock_depth b L dPB W PBL j.val (hdepth _ (blocklen_le b L j.val))
    rwa [LCircuit.depth_def] at hd
  have hterm : ∀ j : Fin (nextL b L), layersMeasure List.length (F j) = dPB * W := by
    intro j
    show layersMeasure List.length ((paddedBlock b L dPB W PBL j.val).layers.map _) = dPB * W
    rw [layersMeasure_map_remap List.length _ _ (fun l => by rw [List.length_map]),
      layersMeasure_length_uniform W _
        (paddedBlock_layer_length b L dPB W PBL j.val (hWlayers _ (blocklen_le b L j.val)))]
    have hd := paddedBlock_depth b L dPB W PBL j.val (hdepth _ (blocklen_le b L j.val))
    rw [LCircuit.depth_def] at hd
    rw [hd]
  have hpool : (levelL b L dPB W PBL).poolLen
      = 7 * L + layersMeasure List.length (levelL b L dPB W PBL).layers := rfl
  rw [hpool]
  have hlayers : (levelL b L dPB W PBL).layers
      = (List.finRange (nextL b L)).foldr
          (fun j acc => List.zipWith (· ++ ·) (F j) acc) (List.replicate dPB []) := rfl
  rw [hlayers, layersMeasure_mergeFold List.length (fun a b => by simp) dPB F hf
    (List.finRange (nextL b L)), List.map_congr_left (fun j _ => hterm j)]
  simp only [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

/-- **Validity of the merge.** Every output pointer lands in range: input references stay below `7·L`,
and a block-`j` grid position `n + s·(nl·W) + j·W + r` (with `s < dPB`, `j < nl`, `r < W`) is bounded
by `7·L + nextL b L · (dPB · W) = poolLen`. -/
lemma levelL_valid (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W)
    (hV : ∀ m, (PBL m).Valid) :
    (levelL b L dPB W PBL).Valid := by
  intro p
  rw [levelL_poolLen b L dPB W PBL hdepth hWlayers]
  have hjlt : (finSplitLetter p).val < nextL b L := (finSplitLetter p).isLt
  have hbv := paddedBlock_valid b L dPB W PBL (finSplitLetter p).val
    (hWlayers _ (blocklen_le b L (finSplitLetter p).val)) (hV _)
  have hbpool := paddedBlock_poolLen b L dPB W PBL (finSplitLetter p).val
    (hWlayers _ (blocklen_le b L (finSplitLetter p).val))
    (hdepth _ (blocklen_le b L (finSplitLetter p).val))
  have hposLt : (paddedBlock b L dPB W PBL (finSplitLetter p).val).out (finSplitBit p)
      < 7 * L + dPB * W := by
    have := hbv (finSplitBit p); rwa [hbpool] at this
  show mergeRemap (7 * L) W (nextL b L) (finSplitLetter p).val
      ((paddedBlock b L dPB W PBL (finSplitLetter p).val).out (finSplitBit p))
    < 7 * L + nextL b L * (dPB * W)
  set jv := (finSplitLetter p).val
  set pos := (paddedBlock b L dPB W PBL (finSplitLetter p).val).out (finSplitBit p)
  simp only [mergeRemap]
  split_ifs with hn
  · omega
  · have hW0 : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · exfalso; rw [h, Nat.mul_zero] at hposLt; omega
      · exact h
    set o := pos - 7 * L with ho
    have hoLt : o < dPB * W := by omega
    have hs : o / W < dPB := (Nat.div_lt_iff_lt_mul hW0).mpr hoLt
    have hr : o % W < W := Nat.mod_lt o hW0
    have hjr : jv * W + o % W < nextL b L * W := by
      have h1 : (jv + 1) * W ≤ nextL b L * W := by gcongr; omega
      rw [Nat.succ_mul] at h1
      omega
    have key : (o / W) * (nextL b L * W) + (jv * W + o % W) < dPB * (nextL b L * W) := by
      calc (o / W) * (nextL b L * W) + (jv * W + o % W)
          < (o / W) * (nextL b L * W) + nextL b L * W := by omega
        _ = (o / W + 1) * (nextL b L * W) := by rw [Nat.succ_mul]
        _ ≤ dPB * (nextL b L * W) := by gcongr; omega
    have hcomm : nextL b L * (dPB * W) = dPB * (nextL b L * W) := by ring
    rw [hcomm]
    omega

/-! ## 14. Evaluation of the merge: `levelL_computes` (E2)

The eval correctness of the merge is the layered analogue of `CircuitCompose.levelBundle_computes`.
Its hard core is a **merge simulation** (`merge_sim`): for a fixed block `j`, the merged pool read
through `mergeRemap j` tracks block `j`'s standalone run — because block `j`'s (remapped) gates only
ever read shared inputs and block-`j` grid positions, never the other blocks' slots. The proof mirrors
`padWidth_sim` but with the "padding" of a layer replaced by the *other blocks' gates* (arbitrary fill
block `j` never reads), and a per-layer stride of `nl·W` instead of `W`.

Structurally: each merged layer is the concatenation over blocks of that block's layer (block `j` at
offset `j·W`) — `mergeFold_getElem` + `flatten_finRange_split` supply that decomposition, packaged as
`List.Forall₂ (MergeRel …)`. `merge_sim` threads it through the layer-by-layer run. From there,
`levelL_eval_block` reduces a merge output to the standalone block output, and `routeIn_eval` +
`padTo_eval` + the layered product-bundle contract `BundleComputesEnc'` finish the node-level identity
`levelL_eval_finFlatten`, which the `levelBundle_computes`-shaped list induction assembles. -/

/-- **The layered product-bundle contract.** The LCircuit analogue of `BundleComputesEnc`: `C`'s `j`-th
output bit is the `j`-th bit of `enc (prodOf x)`. -/
def BundleComputesEnc' {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (prodOf : (Fin N → Bool) → Equiv.Perm (Fin 5)) (C : LCircuit N 7) : Prop :=
  ∀ x c, C.eval x c = enc (prodOf x) c

/-- **The merged layer at index `t` is the block-wise concatenation** of each block's layer `t` — the
`zipWith (· ++ ·)` foldr, read at a fixed layer, flattens the per-block layers in block order. -/
lemma mergeFold_getElem {nl : ℕ} (dPB t : ℕ) (f : Fin nl → List (List LGate))
    (hf : ∀ j, (f j).length = dPB) (ht : t < dPB) :
    ∀ (js : List (Fin nl)),
      (js.foldr (fun j acc => List.zipWith (· ++ ·) (f j) acc) (List.replicate dPB []))[t]'(by
          rw [length_mergeFold dPB f hf js]; exact ht)
        = (js.map (fun j => (f j)[t]'(by rw [hf j]; exact ht))).flatten := by
  intro js
  induction js with
  | nil =>
      simp only [List.foldr_nil, List.map_nil, List.flatten_nil]
      rw [List.getElem_replicate]
  | cons j js ih =>
      simp only [List.foldr_cons, List.map_cons, List.flatten_cons]
      rw [List.getElem_zipWith, ih]

/-- Splitting the block-wise flatten at block `j`: the concatenation is `pre ++ (block j's layer) ++
post` with `|pre| = j·W`, and the whole thing has length `nl·W` (each block contributes exactly `W`). -/
lemma flatten_finRange_split (nl W : ℕ) (j : Fin nl) (g : Fin nl → List LGate)
    (hw : ∀ j', (g j').length = W) :
    ∃ pre post : List LGate, ((List.finRange nl).map g).flatten = pre ++ g j ++ post
      ∧ pre.length = j.val * W ∧ ((List.finRange nl).map g).flatten.length = nl * W := by
  have hsplit : (List.finRange nl)
      = (List.finRange nl).take j.val ++ j :: (List.finRange nl).drop (j.val + 1) := by
    conv_lhs => rw [← List.take_append_drop j.val (List.finRange nl)]
    rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact j.isLt)]
    congr 2
    simp [List.getElem_finRange]
  refine ⟨(((List.finRange nl).take j.val).map g).flatten,
    (((List.finRange nl).drop (j.val + 1)).map g).flatten, ?_, ?_, ?_⟩
  · conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc]
  · rw [List.length_flatten, List.map_map]
    have : ((List.finRange nl).take j.val).map (List.length ∘ g)
        = ((List.finRange nl).take j.val).map (fun _ => W) := by
      apply List.map_congr_left; intro j' _; simp [Function.comp, hw j']
    rw [this, List.map_const', List.sum_replicate, List.length_take, List.length_finRange,
      Nat.min_eq_left (by omega), smul_eq_mul]
  · rw [List.length_flatten, List.map_map]
    have : (List.finRange nl).map (List.length ∘ g) = (List.finRange nl).map (fun _ => W) := by
      apply List.map_congr_left; intro j' _; simp [Function.comp, hw j']
    rw [this, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

/-- The per-layer decomposition relation the merge simulation threads: a merged layer `ML` is block
`j`'s layer `BJ` (remapped by `mergeRemap j`) placed at offset `jv·W` inside a width-`nl·W` layer. -/
def MergeRel (n W nl jv : ℕ) (ML BJ : List LGate) : Prop :=
  ∃ pre post : List LGate, ML = pre ++ BJ.map (LGate.remap (mergeRemap n W nl jv)) ++ post
    ∧ pre.length = jv * W ∧ BJ.length = W ∧ ML.length = nl * W

/-- **The merge simulation.** Running the merged layers on the combined pool `c` tracks running block
`j`'s layers on the standalone pool `s`, under `mergeRemap j` — provided each merged layer decomposes as
`MergeRel` and the pools already agree. The other blocks' gates (`pre`/`post`) are arbitrary fill that
block `j` never reads. Mirrors `padWidth_sim`; the stride is `nl·W` per layer. -/
lemma merge_sim (n W nl jv : ℕ) (hjv : jv < nl) (hW0 : 0 < W) :
    ∀ (MLs BJs : List (List LGate)) (s_idx : ℕ),
      List.Forall₂ (MergeRel n W nl jv) MLs BJs →
      ∀ (c s : List Bool),
        c.length = n + s_idx * (nl * W) → s.length = n + s_idx * W →
        (∀ q, poolGet c (mergeRemap n W nl jv q) = poolGet s q) →
        ∀ q, poolGet (runLayers MLs c) (mergeRemap n W nl jv q)
            = poolGet (runLayers BJs s) q := by
  intro MLs BJs s_idx hF
  induction hF generalizing s_idx with
  | nil => intro c s _ _ hinv q; simpa [runLayers] using hinv q
  | @cons ML BJ MLs' BJs' hrel hFtail ih =>
      intro c s hc hs hinv q
      obtain ⟨pre, post, hML, hprelen, hBJlen, hMLlen⟩ := hrel
      set σ := mergeRemap n W nl jv with hσ
      set SN := BJ.map (fun g => g.eval (poolGet s)) with hSN
      set preE := pre.map (fun g => g.eval (poolGet c)) with hpreE
      set postE := post.map (fun g => g.eval (poolGet c)) with hpostE
      have hread : (fun i => poolGet c (σ i)) = poolGet s := funext hinv
      have hmid : (BJ.map (LGate.remap σ)).map (fun g => g.eval (poolGet c)) = SN := by
        rw [List.map_map, hSN]
        apply List.map_congr_left
        intro g _
        show (g.remap σ).eval (poolGet c) = g.eval (poolGet s)
        rw [LGate.eval_remap, hread]
      have hcstep : layerStep c ML = c ++ (preE ++ SN ++ postE) := by
        rw [layerStep, hML]; simp only [List.map_append, hpreE, hpostE, hmid]
      have hsstep : layerStep s BJ = s ++ SN := by rw [layerStep, hSN]
      have hpreElen : preE.length = jv * W := by rw [hpreE, List.length_map, hprelen]
      have hSNlen : SN.length = W := by rw [hSN, List.length_map, hBJlen]
      have hchunklen : (preE ++ SN ++ postE).length = nl * W := by
        have hpostlen : post.length = nl * W - jv * W - W := by
          have : ML.length = pre.length + (BJ.map (LGate.remap σ)).length + post.length := by
            rw [hML, List.length_append, List.length_append]
          rw [hMLlen, hprelen, List.length_map, hBJlen] at this; omega
        rw [List.length_append, List.length_append, hpreElen, hSNlen, hpostE, List.length_map,
          hpostlen]
        have hjvW : jv * W + W ≤ nl * W := by
          have : (jv + 1) * W ≤ nl * W := by gcongr; omega
          rwa [Nat.succ_mul] at this
        omega
      have hinv' : ∀ q', poolGet (c ++ (preE ++ SN ++ postE)) (σ q') = poolGet (s ++ SN) q' := by
        intro q'
        rw [poolGet_append s SN q', poolGet_append c (preE ++ SN ++ postE) (σ q')]
        by_cases hq : q' < s.length
        · have hσlt : σ q' < c.length := by
            rw [hσ, mergeRemap]
            by_cases hqn : q' < n
            · rw [if_pos hqn]; omega
            · rw [if_neg hqn]
              have hoq : q' - n < s_idx * W := by omega
              have hdiv : (q' - n) / W ≤ s_idx - 1 := by
                have h := (Nat.div_lt_iff_lt_mul hW0).mpr (show q' - n < s_idx * W by exact hoq)
                omega
              have hmod : (q' - n) % W < W := Nat.mod_lt _ hW0
              have hjvW : jv * W + W ≤ nl * W := by
                have : (jv + 1) * W ≤ nl * W := by gcongr; omega
                rwa [Nat.succ_mul] at this
              have hbound : ((q' - n) / W) * (nl * W) ≤ (s_idx - 1) * (nl * W) := by gcongr
              have h2 : (s_idx - 1) * (nl * W) + nl * W = s_idx * (nl * W) := by
                cases s_idx with
                | zero => simp at hoq
                | succ kk => rw [Nat.succ_sub_one, Nat.succ_mul]
              omega
          rw [if_pos hσlt, if_pos hq]; exact hinv q'
        · rw [not_lt] at hq
          set i := q' - s.length with hi
          have hqi : q' = s.length + i := by omega
          have hqn : ¬ q' < n := by omega
          by_cases hib : i < W
          · have hσval : σ q' = c.length + jv * W + i := by
              rw [hσ, mergeRemap, if_neg hqn]
              have hqn2 : q' - n = i + s_idx * W := by omega
              rw [hqn2, Nat.add_mul_div_right i s_idx hW0, Nat.div_eq_of_lt hib,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hib, hc]
              ring
            rw [if_neg (by rw [hσval]; omega), if_neg (by omega), hσval,
              show c.length + jv * W + i - c.length = jv * W + i from by omega,
              List.append_assoc preE SN postE,
              poolGet_append preE (SN ++ postE) (jv * W + i), if_neg (by rw [hpreElen]; omega),
              hpreElen, show jv * W + i - jv * W = i from by omega,
              poolGet_append SN postE i, if_pos (by rw [hSNlen]; exact hib)]
          · rw [not_lt] at hib
            have hσge : c.length + nl * W ≤ σ q' := by
              rw [hσ, mergeRemap, if_neg hqn]
              have hqn2 : q' - n = i + s_idx * W := by omega
              rw [hqn2]
              have hone : 1 ≤ i / W := (Nat.one_le_div_iff hW0).mpr hib
              have hdiv : s_idx + 1 ≤ (i + s_idx * W) / W := by
                rw [Nat.add_mul_div_right i s_idx hW0]; omega
              have hmul : (s_idx + 1) * (nl * W) ≤ ((i + s_idx * W) / W) * (nl * W) := by gcongr
              rw [hc]
              have : n + s_idx * (nl * W) + nl * W = n + (s_idx + 1) * (nl * W) := by ring
              omega
            rw [if_neg (by omega), if_neg (by omega),
              poolGet_of_length_le (preE ++ SN ++ postE) _ (by rw [hchunklen]; omega),
              poolGet_of_length_le SN _ (by rw [hSNlen]; omega)]
      rw [runLayers_cons, runLayers_cons, hcstep, hsstep]
      exact ih (s_idx + 1) (c ++ (preE ++ SN ++ postE)) (s ++ SN)
        (by rw [List.length_append, hchunklen, hc]; ring)
        (by rw [List.length_append, hSNlen, hs]; ring)
        hinv' q

/-- **The merge output routing** at `finFlatten j c`: reads block `j`'s output `c` through
`mergeRemap j` (the `finSplitLetter`/`finSplitBit` round-trips collapse). -/
lemma levelL_out_finFlatten (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (j : Fin (nextL b L)) (c : Fin 7) :
    (levelL b L dPB W PBL).out (finFlatten j c)
      = mergeRemap (7 * L) W (nextL b L) j.val ((paddedBlock b L dPB W PBL j.val).out c) := by
  show mergeRemap (7 * L) W (nextL b L) (finSplitLetter (finFlatten j c)).val
      ((paddedBlock b L dPB W PBL (finSplitLetter (finFlatten j c)).val).out
        (finSplitBit (finFlatten j c))) = _
  rw [finSplitLetter_finFlatten, finSplitBit_finFlatten]

/-- Block `j'`'s layers, each gate relabelled by `mergeRemap j'` — the per-block summand the merge
folds together. Named (not inlined) so the getElem decomposition avoids `let`/whnf blowups; it unfolds
to exactly the `levelL` foldr's summand, so `(levelL …).layers` is defeq to its `foldr`. -/
def levelBlockLayers (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (j' : Fin (nextL b L)) : List (List LGate) :=
  (paddedBlock b L dPB W PBL j'.val).layers.map
    (fun layer => layer.map (LGate.remap (mergeRemap (7 * L) W (nextL b L) j'.val)))

lemma levelBlockLayers_length (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB) (j' : Fin (nextL b L)) :
    (levelBlockLayers b L dPB W PBL j').length = dPB := by
  rw [levelBlockLayers, List.length_map]
  have hd := paddedBlock_depth b L dPB W PBL j'.val (hdepth _ (blocklen_le b L j'.val))
  rwa [LCircuit.depth_def] at hd

lemma levelBlockLayers_getElem (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (j' : Fin (nextL b L)) (t : ℕ) (hb : t < (paddedBlock b L dPB W PBL j'.val).layers.length)
    (hb' : t < (levelBlockLayers b L dPB W PBL j').length) :
    (levelBlockLayers b L dPB W PBL j')[t]'hb'
      = ((paddedBlock b L dPB W PBL j'.val).layers[t]'hb).map
          (LGate.remap (mergeRemap (7 * L) W (nextL b L) j'.val)) := by
  simp only [levelBlockLayers, List.getElem_map]

/-- **Each merged layer decomposes as `MergeRel`.** The layer `t` of `levelL` is block `j`'s layer `t`
(remapped) sandwiched at offset `j·W`, from `mergeFold_getElem` + `flatten_finRange_split`. -/
lemma levelL_mergeRel (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W)
    (j : Fin (nextL b L)) (t : ℕ) (ht : t < dPB)
    (h1 : t < (levelL b L dPB W PBL).layers.length)
    (h2 : t < (paddedBlock b L dPB W PBL j.val).layers.length) :
    MergeRel (7 * L) W (nextL b L) j.val
      ((levelL b L dPB W PBL).layers[t]) ((paddedBlock b L dPB W PBL j.val).layers[t]) := by
  have hf : ∀ j', (levelBlockLayers b L dPB W PBL j').length = dPB :=
    levelBlockLayers_length b L dPB W PBL hdepth
  have hbP : ∀ j' : Fin (nextL b L), t < (paddedBlock b L dPB W PBL j'.val).layers.length := by
    intro j'
    have hd := paddedBlock_depth b L dPB W PBL j'.val (hdepth _ (blocklen_le b L j'.val))
    rw [LCircuit.depth_def] at hd; omega
  have hgw : ∀ j', ((levelBlockLayers b L dPB W PBL j')[t]'(by rw [hf j']; exact ht)).length = W := by
    intro j'
    rw [levelBlockLayers_getElem b L dPB W PBL j' t (hbP j'), List.length_map]
    exact paddedBlock_layer_length b L dPB W PBL j'.val (hWlayers _ (blocklen_le b L j'.val)) _
      (List.getElem_mem _)
  have hML : (levelL b L dPB W PBL).layers[t]'h1
      = ((List.finRange (nextL b L)).map
          (fun j' : Fin (nextL b L) =>
            (levelBlockLayers b L dPB W PBL j')[t]'(by rw [hf j']; exact ht))).flatten :=
    mergeFold_getElem dPB t (levelBlockLayers b L dPB W PBL) hf ht (List.finRange (nextL b L))
  obtain ⟨pre, post, hsplit, hprelen, hflen⟩ :=
    flatten_finRange_split (nextL b L) W j
      (fun j' : Fin (nextL b L) =>
        (levelBlockLayers b L dPB W PBL j')[t]'(by rw [hf j']; exact ht)) hgw
  refine ⟨pre, post, ?_, hprelen, ?_, ?_⟩
  · rw [hML, hsplit, levelBlockLayers_getElem b L dPB W PBL j t h2]
  · exact paddedBlock_layer_length b L dPB W PBL j.val (hWlayers _ (blocklen_le b L j.val)) _
      (List.getElem_mem _)
  · rw [hML]; exact hflen

/-- **The full `MergeRel` alignment** between `levelL`'s layers and block `j`'s layers, as a
`Forall₂` — the hypothesis the merge simulation consumes. -/
lemma levelL_forall2 (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W) (j : Fin (nextL b L)) :
    List.Forall₂ (MergeRel (7 * L) W (nextL b L) j.val)
      (levelL b L dPB W PBL).layers (paddedBlock b L dPB W PBL j.val).layers := by
  have hLL : (levelL b L dPB W PBL).layers.length = dPB := by
    have := levelL_depth b L dPB W PBL hdepth; rwa [LCircuit.depth_def] at this
  have hBB : (paddedBlock b L dPB W PBL j.val).layers.length = dPB := by
    have := paddedBlock_depth b L dPB W PBL j.val (hdepth _ (blocklen_le b L j.val))
    rwa [LCircuit.depth_def] at this
  rw [List.forall₂_iff_get]
  refine ⟨by rw [hLL, hBB], fun t h1 h2 => ?_⟩
  exact levelL_mergeRel b L dPB W PBL hdepth hWlayers j t (by rw [hLL] at h1; exact h1) h1 h2

/-- **A merge output equals the standalone block output.** From `merge_sim` at the trivial base pool
`List.ofFn x` (both pools equal, `s_idx = 0`), block `j`'s output read through `mergeRemap j` in the
merged pool coincides with block `j`'s own evaluation. -/
lemma levelL_eval_block (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (hW0 : 0 < W)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W)
    (x : Fin (7 * L) → Bool) (j : Fin (nextL b L)) (c : Fin 7) :
    (levelL b L dPB W PBL).eval x (finFlatten j c)
      = (paddedBlock b L dPB W PBL j.val).eval x c := by
  rw [LCircuit.eval_def, LCircuit.eval_def, levelL_out_finFlatten]
  have hbase : ∀ q, poolGet (List.ofFn x) (mergeRemap (7 * L) W (nextL b L) j.val q)
      = poolGet (List.ofFn x) q := by
    intro q
    by_cases hq : q < 7 * L
    · rw [mergeRemap, if_pos hq]
    · rw [poolGet_of_length_le (List.ofFn x) _
          (by rw [List.length_ofFn, mergeRemap, if_neg hq]; omega),
        poolGet_of_length_le (List.ofFn x) q (by rw [List.length_ofFn]; omega)]
  exact merge_sim (7 * L) W (nextL b L) j.val j.isLt hW0
    (levelL b L dPB W PBL).layers (paddedBlock b L dPB W PBL j.val).layers 0
    (levelL_forall2 b L dPB W PBL hdepth hWlayers j)
    (List.ofFn x) (List.ofFn x) (by rw [List.length_ofFn]; ring) (by rw [List.length_ofFn]; ring)
    hbase ((paddedBlock b L dPB W PBL j.val).out c)

/-- **Node-level correctness of the merge.** Merge output group `(j, c)` reads bit `c` of block `j`'s
product bundle on block `j`'s routed input window — chaining `levelL_eval_block`, `routeIn_eval`,
`padTo_eval`, and the layered contract `hPB`. The layered analogue of `levelBundle_eval_finFlatten`. -/
lemma levelL_eval_finFlatten (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (b L dPB W : ℕ)
    (PBL : (m : ℕ) → LCircuit (7 * m) 7) (hW0 : 0 < W)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W)
    (hV : ∀ m, (PBL m).Valid)
    (hPB : ∀ m, BundleComputesEnc' enc (wordProd dec m) (PBL m))
    (x : Fin (7 * L) → Bool) (j : Fin (nextL b L)) (c : Fin 7) :
    (levelL b L dPB W PBL).eval x (finFlatten j c)
      = enc (wordProd dec (blocklen b L j.val) (fun loc => x (blockRoute b L j.val loc))) c := by
  rw [levelL_eval_block b L dPB W PBL hW0 hdepth hWlayers x j c, paddedBlock, routeIn_eval,
    padTo_eval dPB W (PBL (blocklen b L j.val)) (hWlayers _ (blocklen_le b L j.val)) (hV _)]
  exact hPB (blocklen b L j.val) (fun i => x (blockRoute b L j.val i)) c

/-- **E2 — the merge computes one product level.** Decoding the merge's output word recovers `level b`
of the decoded input, as `List`s. The exact layered mirror of `CircuitCompose.levelBundle_computes`,
now over the additive-wire merged circuit. Needs `dec` left-inverts `enc` (`hdec`), the layered product
bundles (`hPB`), and the M4-discharged geometry hypotheses (`hW0`, `hdepth`, `hWlayers`, `hV`). -/
theorem levelL_computes (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (hdec : ∀ σ, dec (enc σ) = σ)
    (b L dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (hW0 : 0 < W)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W)
    (hV : ∀ m, (PBL m).Valid)
    (hPB : ∀ m, BundleComputesEnc' enc (wordProd dec m) (PBL m)) (x : Fin (7 * L) → Bool) :
    List.ofFn (decodeWord dec (nextL b L) (fun p => (levelL b L dPB W PBL).eval x p))
      = level b (List.ofFn (decodeWord dec L x)) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_level_ofFn]
  · intro i h1 h2
    have hi : i < nextL b L := by rw [List.length_ofFn] at h1; exact h1
    rw [getElem_level b (List.ofFn (decodeWord dec L x)) i h2,
      show (List.ofFn (decodeWord dec (nextL b L) (fun p => (levelL b L dPB W PBL).eval x p)))[i]
          = decodeWord dec (nextL b L) (fun p => (levelL b L dPB W PBL).eval x p) ⟨i, hi⟩
        from List.getElem_ofFn _,
      decodeWord_apply]
    simp only [levelL_eval_finFlatten enc dec b L dPB W PBL hW0 hdepth hWlayers hV hPB x ⟨i, hi⟩]
    rw [hdec, wordProd_eq, decodeWord_blockbits, ofFn_block_slice, blockStart]

/-! ## 15. The H-level stack: `treeL` (E3)

The full product tree is `H` levels stacked by `seqComp` (L2(ii)) — additive wires (`seqComp_wires`),
additive depth (`seqComp_depth`). Correctness threads `levelL_computes` through the height induction on
the `treeUpTo_computes` template, keeping the length as `lenAfter b n (h+1)` and bridging to
`nextL b (lenAfter b n h)` with `rfl` at the end (the defeq the predecessor flagged). The terminal
collapse (`lenAfter b n H = 1`) yields a 7-output single-product circuit satisfying the layered
`BundleComputesEnc'` contract — the object the coordinator's M4 pairs with a comparison gate. -/

/-- **The height-`h` layered product tree.** `h = 0` is the identity bundle; each further level
`seqComp`-stacks `levelL` on top of the tree so far. Wires add (no formula-style duplication). -/
def treeL (b dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (n : ℕ) :
    (h : ℕ) → LCircuit (7 * n) (7 * lenAfter b n h)
  | 0 => idBundle (7 * n)
  | (h + 1) => seqComp (treeL b dPB W PBL n h) (levelL b (lenAfter b n h) dPB W PBL)

/-- **Depth adds one level's worth per height:** `≤ H · dPB` (constant-depth levels stacked). -/
lemma treeL_depth_le (b dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB) (n : ℕ) :
    ∀ h, (treeL b dPB W PBL n h).depth ≤ h * dPB := by
  intro h
  induction h with
  | zero =>
      show (idBundle (7 * n)).depth ≤ 0 * dPB
      rw [idBundle_depth]; omega
  | succ h ih =>
      show (seqComp (treeL b dPB W PBL n h) (levelL b (lenAfter b n h) dPB W PBL)).depth ≤ _
      rw [seqComp_depth, levelL_depth b (lenAfter b n h) dPB W PBL hdepth,
        show (h + 1) * dPB = h * dPB + dPB from by ring]
      omega

/-- **Validity composes up the stack** (needed for each `seqComp_eval`). -/
lemma treeL_valid (b dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W)
    (hV : ∀ m, (PBL m).Valid) (n : ℕ) :
    ∀ h, (treeL b dPB W PBL n h).Valid := by
  intro h
  induction h with
  | zero => exact idBundle_valid
  | succ h ih =>
      show (seqComp (treeL b dPB W PBL n h) (levelL b (lenAfter b n h) dPB W PBL)).Valid
      exact seqComp_valid _ _ ih
        (levelL_valid b (lenAfter b n h) dPB W PBL hdepth hWlayers hV)

/-- **The additive wire bound.** Total wires `≤ ∑_{i<H} (nextL b (lenAfter b n i)) · sPB` — each level
contributes its own `≤ nextL · sPB`, summed with no duplication (`seqComp_wires` is exact). -/
lemma treeL_wires_le (b dPB W sPB : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hwires : ∀ m, m ≤ b + 1 → (PBL m).wires ≤ sPB) (n : ℕ) :
    ∀ h, (treeL b dPB W PBL n h).wires ≤ ∑ i ∈ Finset.range h, nextL b (lenAfter b n i) * sPB := by
  intro h
  induction h with
  | zero =>
      show (idBundle (7 * n)).wires ≤ ∑ i ∈ Finset.range 0, nextL b (lenAfter b n i) * sPB
      rw [idBundle_wires]
      exact Nat.zero_le _
  | succ h ih =>
      show (seqComp (treeL b dPB W PBL n h) (levelL b (lenAfter b n h) dPB W PBL)).wires ≤ _
      rw [seqComp_wires, Finset.sum_range_succ]
      have hlvl := levelL_wires_le b (lenAfter b n h) dPB W sPB PBL hdepth hwires
      omega

/-- **E3 correctness (iteration invariant).** Decoding the height-`h` tree's output recovers `level b`
iterated `h` times on the decoded input — as `List`s. The layered mirror of `treeUpTo_computes`,
threading `levelL_computes`; now over the additive-wire circuit. -/
theorem treeL_computes (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (hdec : ∀ σ, dec (enc σ) = σ)
    (b dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (hW0 : 0 < W)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W)
    (hV : ∀ m, (PBL m).Valid)
    (hPB : ∀ m, BundleComputesEnc' enc (wordProd dec m) (PBL m)) (n : ℕ) (x : Fin (7 * n) → Bool) :
    ∀ h, List.ofFn (decodeWord dec (lenAfter b n h) (fun p => (treeL b dPB W PBL n h).eval x p))
        = (level b)^[h] (List.ofFn (decodeWord dec n x)) := by
  intro h
  induction h with
  | zero =>
      show List.ofFn (decodeWord dec n (fun p => (treeL b dPB W PBL n 0).eval x p))
          = (level b)^[0] (List.ofFn (decodeWord dec n x))
      simp only [Function.iterate_zero, id_eq]
      congr 1
      funext i
      simp only [decodeWord_apply]
      congr 1
      funext c
      exact idBundle_eval x (finFlatten i c)
  | succ h ih =>
      have hstep : (fun p => (treeL b dPB W PBL n (h + 1)).eval x p)
          = fun p => (levelL b (lenAfter b n h) dPB W PBL).eval
              (fun q => (treeL b dPB W PBL n h).eval x q) p := by
        funext p
        show (seqComp (treeL b dPB W PBL n h) (levelL b (lenAfter b n h) dPB W PBL)).eval x p = _
        rw [seqComp_eval _ _ (treeL_valid b dPB W PBL hdepth hWlayers hV n h)]
      calc List.ofFn (decodeWord dec (lenAfter b n (h + 1))
              (fun p => (treeL b dPB W PBL n (h + 1)).eval x p))
          = List.ofFn (decodeWord dec (nextL b (lenAfter b n h))
              (fun p => (levelL b (lenAfter b n h) dPB W PBL).eval
                (fun q => (treeL b dPB W PBL n h).eval x q) p)) := by rw [hstep]; rfl
        _ = level b ((level b)^[h] (List.ofFn (decodeWord dec n x))) := by
              rw [levelL_computes enc dec hdec b (lenAfter b n h) dPB W PBL hW0 hdepth hWlayers hV hPB
                (fun q => (treeL b dPB W PBL n h).eval x q), ih]
        _ = (level b)^[h + 1] (List.ofFn (decodeWord dec n x)) :=
              (Function.iterate_succ_apply' (level b) h _).symm

/-- The word-length after `h` product levels: `lenAfter b l.length h`. -/
lemma length_iterate_level {M : Type*} [Monoid M] (b : ℕ) (l : List M) :
    ∀ h, ((level b)^[h] l).length = lenAfter b l.length h := by
  intro h
  induction h with
  | zero => rfl
  | succ h ih =>
      rw [Function.iterate_succ_apply', length_level_eq, ih, lenAfter_succ, nextL]

/-- **The top level of an `(H'+1)`-tree reads block `j`'s product** on block `j`'s routed window of
the height-`H'` tree's output — `seqComp_eval` peels the last level, then `levelL_eval_finFlatten`. -/
lemma treeL_succ_eval (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (b dPB W : ℕ)
    (PBL : (m : ℕ) → LCircuit (7 * m) 7) (hW0 : 0 < W)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W)
    (hV : ∀ m, (PBL m).Valid)
    (hPB : ∀ m, BundleComputesEnc' enc (wordProd dec m) (PBL m)) (n : ℕ) (x : Fin (7 * n) → Bool)
    (H' : ℕ) (j : Fin (lenAfter b n (H' + 1))) (c : Fin 7) :
    (treeL b dPB W PBL n (H' + 1)).eval x (finFlatten j c)
      = enc (wordProd dec (blocklen b (lenAfter b n H') j.val)
          (fun loc => (treeL b dPB W PBL n H').eval x
            (blockRoute b (lenAfter b n H') j.val loc))) c := by
  show (seqComp (treeL b dPB W PBL n H') (levelL b (lenAfter b n H') dPB W PBL)).eval x
      (finFlatten j c) = _
  rw [seqComp_eval _ _ (treeL_valid b dPB W PBL hdepth hWlayers hV n H')]
  exact levelL_eval_finFlatten enc dec b (lenAfter b n H') dPB W PBL hW0 hdepth hWlayers hV hPB
    (fun q => (treeL b dPB W PBL n H').eval x q) j c

/-- **The terminal circuit.** At a height `H` with `lenAfter b n H = 1`, the tree already has exactly
`7·1 = 7` output bits; `treeCircuit` recasts the output index to `Fin 7`, giving an `LCircuit (7·n) 7`
— the single-product bundle the coordinator's M4 pairs with a comparison gate. -/
def treeCircuit (b dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (n H : ℕ)
    (hH : lenAfter b n H = 1) : LCircuit (7 * n) 7 where
  layers := (treeL b dPB W PBL n H).layers
  out := fun c => (treeL b dPB W PBL n H).out (Fin.cast (by rw [hH, Nat.mul_one]) c)

/-- **E3 terminal — the tree computes the S₅ product.** With `lenAfter b n (H'+1) = 1`, `treeCircuit`
satisfies the layered single-product contract `BundleComputesEnc' enc (wordProd dec n)`: its `7` output
bits are exactly `enc` of the whole word's product. Proof: the terminal output is `enc` of the last
level's single block product (`treeL_succ_eval`), whose decode (`hdec`) equals the word-level product
that `treeL_computes` + `iterate_level_prod` pin to `wordProd dec n x`. -/
theorem treeCircuit_computes (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (hdec : ∀ σ, dec (enc σ) = σ)
    (b dPB W : ℕ) (PBL : (m : ℕ) → LCircuit (7 * m) 7) (hW0 : 0 < W)
    (hdepth : ∀ m, m ≤ b + 1 → (PBL m).depth ≤ dPB)
    (hWlayers : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL m).layers, La.length ≤ W)
    (hV : ∀ m, (PBL m).Valid)
    (hPB : ∀ m, BundleComputesEnc' enc (wordProd dec m) (PBL m))
    (n H' : ℕ) (hH : lenAfter b n (H' + 1) = 1) :
    BundleComputesEnc' enc (wordProd dec n) (treeCircuit b dPB W PBL n (H' + 1) hH) := by
  intro x c
  have h0 : 0 < lenAfter b n (H' + 1) := by rw [hH]; norm_num
  set jz : Fin (lenAfter b n (H' + 1)) := ⟨0, h0⟩ with hjz
  have hcast : (Fin.cast (show (7 : ℕ) = 7 * lenAfter b n (H' + 1) from by rw [hH, Nat.mul_one]) c)
      = finFlatten jz c := by
    apply Fin.ext; simp [finFlatten, hjz]
  have hev : (treeCircuit b dPB W PBL n (H' + 1) hH).eval x c
      = (treeL b dPB W PBL n (H' + 1)).eval x (finFlatten jz c) := by
    show poolGet (runLayers (treeL b dPB W PBL n (H' + 1)).layers (List.ofFn x))
        ((treeL b dPB W PBL n (H' + 1)).out (Fin.cast _ c))
      = (treeL b dPB W PBL n (H' + 1)).eval x (finFlatten jz c)
    rw [hcast, LCircuit.eval_def]
  -- the decoded terminal letter equals the last block's product σ'
  have hdecjz : decodeWord dec (lenAfter b n (H' + 1))
        (fun p => (treeL b dPB W PBL n (H' + 1)).eval x p) jz
      = wordProd dec (blocklen b (lenAfter b n H') jz.val)
          (fun loc => (treeL b dPB W PBL n H').eval x
            (blockRoute b (lenAfter b n H') jz.val loc)) := by
    rw [decodeWord_apply]
    have hfun : (fun c' => (treeL b dPB W PBL n (H' + 1)).eval x (finFlatten jz c'))
        = enc (wordProd dec (blocklen b (lenAfter b n H') jz.val)
            (fun loc => (treeL b dPB W PBL n H').eval x
              (blockRoute b (lenAfter b n H') jz.val loc))) := by
      funext c'
      exact treeL_succ_eval enc dec b dPB W PBL hW0 hdepth hWlayers hV hPB n x H' jz c'
    rw [hfun, hdec]
  -- the word-level product equals wordProd dec n x
  have hL2 : (level b)^[H' + 1] (List.ofFn (decodeWord dec n x)) = [wordProd dec n x] := by
    have hlen : ((level b)^[H' + 1] (List.ofFn (decodeWord dec n x))).length = 1 := by
      rw [length_iterate_level, List.length_ofFn, hH]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have hp := iterate_level_prod b (H' + 1) (List.ofFn (decodeWord dec n x))
    rw [ha, List.prod_singleton, ← wordProd_eq] at hp
    rw [ha, hp]
  have hword2 := (treeL_computes enc dec hdec b dPB W PBL hW0 hdepth hWlayers hV hPB n x
    (H' + 1)).trans hL2
  have hjzwp : decodeWord dec (lenAfter b n (H' + 1))
        (fun p => (treeL b dPB W PBL n (H' + 1)).eval x p) jz = wordProd dec n x := by
    have h1 : (List.ofFn (decodeWord dec (lenAfter b n (H' + 1))
          (fun p => (treeL b dPB W PBL n (H' + 1)).eval x p)))[0]?
        = some (decodeWord dec (lenAfter b n (H' + 1))
          (fun p => (treeL b dPB W PBL n (H' + 1)).eval x p) jz) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h0), List.getElem_ofFn]
    rw [hword2] at h1
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    exact h1.symm
  rw [hev, treeL_succ_eval enc dec b dPB W PBL hW0 hdepth hWlayers hV hPB n x H' jz c]
  congr 1
  exact hdecjz.symm.trans hjzwp

end ThresholdLayered

/-!
# ============================================================================================
# INTRA-FILE HANDOFF — ThresholdLayered (N1c → N1d, resume here)
# ============================================================================================

WHY THIS FILE EXISTS: the tree model (`CircuitCompose.lean`) proves product-tree
correctness/depth but its `wires` DUPLICATES sub-circuits under `subst` (`wires_subst_eq`), so an
H-fold composition blows up super-polynomially — AK Theorem 11 needs sizes that ADD. This file is
the layered/DAG model where composition CONCATENATES gate lists, so wires add exactly.

STATE (all green via `lake env lean Playground/ThresholdLayered.lean`, zero `sorry`,
axioms ⊆ {propext, Classical.choice, Quot.sound}; `seqComp_depth` uses only `propext`):

  D1 ✅ PADDING TO A UNIFORM GRID (N1d, §10 "Padding to a uniform grid"). Coordinator's Option B.
    `padGate` (fan-in 0, θ=1 ⇒ empty sum 0<1 ⇒ outputs false, wires 0). `padGate_eval`/`_wires`.
    `gridOffset (ws : List ℕ) (W o : ℕ) : ℕ` — RECURSIVE (no division) address inversion: offset in
      layer t (width ws[t]) ↦ t·W + local; pad positions never in image. Facts (all simple inductions):
      `gridOffset_cons_lt/ge`, `gridOffset_append (pre rest W o) : gridOffset (pre++rest) W (pre.sum+o)
      = pre.length*W + gridOffset rest W o` (the affine step), `gridOffset_lt` (offsets inside pre land
      < pre.length*W, given widths ≤ W). `padRemap n W ws q = if q<n then q else n+gridOffset ws W (q-n)`.
    `padLayer W σ L = L.map (remap σ) ++ replicate (W-|L|) padGate` (`padLayer_length = W` if |L|≤W;
      `padLayer_wires` = |L|'s; `padLayer_new_block` : padded layer eval'd on padded pool c that agrees
      with orig pool s under σ = orig-layer outputs ++ replicate false — the lock-step key).
    `PeelFacts σ W lc ls Ls` (recursive Prop: real gate i<|L| ↦ σ(ls+i)=lc+i; i≥|L| ↦ σ≥lc+W; old
      q<ls ↦ σq<lc; tail after (W,|L|)). `padWidth_sim` (layer-by-layer simulation; padded pool tracks
      orig pool under σ). `padRemap_peelFacts` (padRemap over (pre++Ls) widths satisfies PeelFacts;
      induction on Ls moving head into prefix — reuses gridOffset_append/lt).
    `padWidth W C` (widen every layer to W, remap onto grid): `padWidth_depth (= C.depth)`,
      `padWidth_wires (= C.wires)`, `padWidth_poolLen (= n+|C.layers|*W)`, `padWidth_layer_length (=W)`,
      `padWidth_valid`, `padWidth_eval (= C.eval)` (needs `∀L∈C.layers, |L|≤W`).
    `padDepth d W C` (append (d-depth) fan-in-0 W-gate layers): `_depth (=d if C.depth≤d)`, `_wires`,
      `_valid`, `_eval` (needs C.Valid — via runLayers_prefix), `_layer_length`.
    `padTo d W C = padDepth d W (padWidth W C)` — THE D1 DELIVERABLE. Trio+valid+width all green:
      `padTo_depth (hd : C.depth≤d) : = d`, `padTo_wires : = C.wires`,
      `padTo_eval (hW : ∀L∈C.layers,|L|≤W) (hC : C.Valid) : = C.eval`,
      `padTo_valid (hW)(hC)`, `padTo_layer_length (hW) : ∀L∈(padTo..).layers, |L|=W`.
    HYPOTHESES M4 discharges: W = max layer width of the PBL bundles (so hW holds); dPB ≥ each depth.

  L1 ✅ THE MODEL.
    `LGate` (fan-in k, weights w, threshold θ, `idx : Fin k → ℕ` = pool addresses, out-of-range
      reads default false); `LGate.eval g pool = thrEval g.w g.θ (fun j => pool (g.idx j))` —
      `LGate.eval_eq_thrEval` PRESERVES the load-bearing `thrEval`/`netStep` identification.
      `LGate.wires g = g.k`.
    Pool = `List Bool`: positions 0..n-1 = inputs (`List.ofFn x`), later = appended gate outputs.
      `poolGet a i = a.getD i false`. `layerStep a layer = a ++ layer.map (·.eval (poolGet a))`
      (ALL gates in a layer read the pre-layer pool `a` ⇒ strictly-earlier-layer semantics ⇒
      depth = #layers honest). `runLayers = foldl layerStep`.
      Infra: `runLayers_append` (foldl_append — seed of seq comp), `runLayers_prefix`
      (pool monotone), `length_runLayers` (grows by total gate count), `poolGet_ofFn`,
      `poolGet_append`, `poolGet_of_length_le`.
    `structure LCircuit (n m) := (layers : List (List LGate)) (out : Fin m → ℕ)`.
      `LCircuit.eval` (run layers on `ofFn x`, read `out j`), `.depth = layers.length`,
      `.wires = (layers.map (fun L => (L.map LGate.wires).sum)).sum`.
    Baby: `routeBundle r` (0 layers, out = r; depth 0, wires 0, eval = x∘r) and `idBundle`.

  L2(ii) ✅ SEQUENTIAL STACKING — the crux (wires ADD exactly).
    `LGate.remap σ g` (relabel addresses through σ; PRESERVES k ⇒ `remap_wires`),
      `LGate.eval_remap`, `sumwires_map_remap` (layer relabel preserves total fan-in).
    `seqReindex A q = if q<p then A.out ⟨q,_⟩ else nA + (q-p)`  (nA = A.poolLen = n + total A gates);
      inputs read A's output pointers, internal B-addresses shift past A's whole pool.
    `seqComp A B : LCircuit n m := layers := A.layers ++ B.layers.map (·.map (remap (seqReindex A)));
      out := seqReindex A ∘ B.out`.
    `seqComp_depth : = A.depth + B.depth`.
    `seqComp_wires : = A.wires + B.wires`  ← EXACT, no duplication. THE POINT of the whole pivot.
    `runLayers_remap_sim` (the simulation: relabelled B on combined pool tracks B on standalone
      pool; ∀-q agreement preserved layer-by-layer) ⇒
      `seqComp_eval (hAvalid : A.Valid) : (seqComp A B).eval x j = B.eval (A.eval x) j`.

  VALIDITY API ✅ (coordinator-approved: baked into every constructor).
    `LCircuit.poolLen = n + total gates` (= final pool length, `length_runLayers`);
    `LCircuit.Valid C := ∀ j, C.out j < C.poolLen` (output pointers in range — REQUIRED for
    `seqComp_eval`, else a stack reads dangling into B's gates). Composed:
    `routeBundle_valid`, `idBundle_valid`, `seqComp_valid (hA hB) : (seqComp A B).Valid`
    (+ `seqComp_poolLen`, `length_map_remap_layers`). EVERY new constructor must ship a `_valid`.

  L3 ✅ CLASS + CRITERION (statement objects, mirror ThresholdCircuits on the ADDITIVE `LCircuit.wires`):
    `InTC0_L`, `AK_criterion_L`, `MissingLemma_L` (single-output `LCircuit n 1`, read at index 0);
    `TreeCompilesToLayered` (stated-not-proved: `TCircuit d,w ↦ LCircuit ≤d,≤w` — the
    size-non-increasing direction; L4 does NOT consume it).

  L2(i) ⏭ SKIPPED per coordinator: binary same-input parallel juxtaposition is not built; only
    the DISJOINT-BLOCK FAMILY form L4 actually needs is (see below). If a binary same-input
    juxtaposition is ever wanted, state it as a remark — do not gold-plate.

  L4-part1 groundwork ✅ `routeIn r C := seqComp (routeBundle r) C` — per-block INPUT ROUTING, FREE
    (0 extra layers/wires; corollary of L2(ii), NO new induction): `routeIn_depth (= C.depth)`,
    `routeIn_wires (= C.wires)`, `routeIn_valid (hC : C.Valid)`,
    `routeIn_eval : (routeIn r C).eval x j = C.eval (fun i => x (r i)) j`. This is the plumbing that
    pulls each block's `PBL (blocklen …)` onto its disjoint input window via `blockRoute b L j`.

✅ N1e COMPLETE (2026-07-19) — E1/E2/E3 ALL LANDED, GREEN, zero sorry, axioms ⊆ {propext, Classical.choice,
Quot.sound}. The plan below is DONE; the sections below record what was built:
  E1 (§12–13): merge bookkeeping (`layersMeasure` + zipWith/foldr distribution lemmas), `mergeRemap`,
    `levelL b L dPB W PBL : LCircuit (7*L) (7*nextL b L)`, accounting `levelL_depth`/`levelL_wires`(=Σ_j)/
    `levelL_wires_le`(≤ nextL·sPB)/`levelL_poolLen`/`levelL_valid` + `paddedBlock_poolLen`.
  E2 (§14): the merge simulation `merge_sim` (padWidth_sim generalized: a layer's "padding" is the
    OTHER blocks' gates; stride nl·W) via `mergeFold_getElem`+`flatten_finRange_split`+`MergeRel`+Forall₂;
    `levelL_eval_finFlatten` (routeIn_eval+padTo_eval+`BundleComputesEnc'`) → `levelL_computes` (mirror of
    levelBundle_computes).
  E3 (§15): `treeL` (H levels via seqComp), `treeL_depth_le`(≤H·dPB)/`treeL_wires_le`(≤Σ_i nextL·sPB,
    ADDITIVE)/`treeL_valid`/`treeL_computes`; terminal `treeCircuit`+`treeCircuit_computes`
    (`BundleComputesEnc' enc (wordProd dec n)` — M4's single-product input, needs lenAfter b n (H'+1)=1).
  Remaining for the COORDINATOR (M4, NOT a worker hop): the n^ε arithmetic discharging W (uniform width),
  dPB (per-level depth), H (tree height with lenAfter=1), sPB (per-bundle wires); and attaching the
  comparison gate (decideEqCirc-analogue) to treeCircuit for the decision family. Also OPEN: constructing
  the concrete layered product bundles PBL satisfying the four hypotheses (BundleComputesEnc', Valid,
  wires≤sPB, depth≤dPB, layer-width≤W) — i.e. the layered M2 (product↔decision) analogue.

WHAT REMAINS — D2 THE LEVEL MERGE (N1d landed D1 padding + the per-block foundation §11 `paddedBlock`;
N1e picks up the actual merge). STATE OF D2 GROUNDWORK (all green):
  §11 `paddedBlock b L dPB W PBL j := routeIn (blockRoute b L j) (padTo dPB W (PBL (blocklen b L j)))`
    : LCircuit (7*L) 7 — block j, regularized to the dPB×W grid and routed onto its input window. FACTS:
    `paddedBlock_depth ((PBL (blocklen b L j)).depth ≤ dPB) : = dPB`  (CONSTANT — the point);
    `paddedBlock_wires : = (PBL (blocklen b L j)).wires`  (routing + fan-in-0 padding both free);
    `paddedBlock_valid (hW)(hV)`;  `paddedBlock_layer_length (hW) : ∀ La ∈ layers, |La| = W`  (uniform).
    Helper `routeIn_layer_length` (routeIn preserves per-layer widths). These 4 facts are exactly what
    the merge sums/maxes over. hW = `∀ La ∈ (PBL (blocklen b L j)).layers, |La| ≤ W`, hdepth, hV are the
    PBL hypotheses M4 discharges (W = max PBL layer width, dPB = max PBL depth).

  N1e — BUILD levelL (accounting-first, then eval). Let nl := nextL b L, n := 7*L. Blocks are
    `blk j := paddedBlock b L dPB W PBL j.val` for j : Fin nl (each dPB layers of nl-independent width W).
    MERGE (RECOMMENDED construction, avoids List.transpose): remap block j's layers by
      `mergeRemap n W nl j q := if q < n then q else n + ((q-n)/W)*(nl*W) + j*W + (q-n)%W`  (3-D grid:
      layer s=(q-n)/W, gate i=(q-n)%W at global n + s*(nl*W) + j*W + i; input refs q<n SHARED, unchanged).
      merged.layers := (List.finRange nl).foldr (fun j acc => List.zipWith (·++·)
        ((blk j).layers.map (fun layer => layer.map (LGate.remap (mergeRemap n W nl j.val)))) acc)
        (List.replicate dPB [])
      merged.out := fun p : Fin (7*nl) =>
        mergeRemap n W nl (finSplitLetter p).val ((blk (finSplitLetter p)).out (finSplitBit p))
      (output finFlatten j c = 7j+c reads block j's bit c; finSplitLetter/finSplitBit from CircuitCompose.)
    ACCOUNTING (structural, do FIRST — no eval sim):
      * KEY LEMMA on the merge helper: for A B : List (List LGate) with |A|=|B|=D,
        `wiresOfLayers (zipWith (·++·) A B) = wiresOfLayers A + wiresOfLayers B`  and
        `(zipWith (·++·) A B).length = D`  (both easy inductions on the zipWith); here
        wiresOfLayers Ls := (Ls.map (fun l => (l.map LGate.wires).sum)).sum. remap preserves each fan-in
        (`sumwires_map_remap` / `length_map_remap_layers`), so a remapped block contributes its own wires.
      * levelL_depth_le : merged has exactly dPB layers (foldr of zipWith from replicate dPB [] keeps
        length dPB, since each blk has dPB layers via paddedBlock_depth) ⇒ depth = dPB ≤ dPB.
      * levelL_wires_le : by the KEY LEMMA + foldr induction, merged.wires = Σ_{j<nl} (blk j).wires
        = Σ_j (PBL (blocklen b L j)).wires ≤ nl·sPB  (paddedBlock_wires + hwires ∀m≤b+1).
      * levelL_valid : merged.poolLen = n + dPB*(nl*W) (dPB layers each width nl*W). For out p:
        pos := (blk j).out c < (blk j).poolLen = n + dPB*W (uniform, from paddedBlock_layer_length ⇒
        poolLen = n + dPB*W). If pos<n: mergeRemap = pos < poolLen. Else s:=(pos-n)/W < dPB, r<W, j<nl ⇒
        n + s*(nl*W)+j*W+r ≤ n + (dPB-1)*nl*W+(nl-1)*W+(W-1) = n + dPB*nl*W - 1 < poolLen. (div/mod bounds
        via Nat.div_lt_iff / Nat.mod_lt; needs (blk j).poolLen = n + dPB*W — prove a `paddedBlock_poolLen`
        from paddedBlock_layer_length like padWidth_poolLen did via sum_length_padLayers.)
    THEN levelL_computes (EVAL — its own checkpoint, mirror CircuitCompose.levelBundle_computes as LISTS):
      per output finFlatten j c, chain `routeIn_eval` (block reads its window) + `padTo_eval` (padding is
      transparent ⇒ (padTo… (PBL m)).eval = (PBL m).eval) + the assumed BundleComputesEnc' contract; the
      merge remap correctness needs a merge-simulation analogous to padWidth_sim (each block runs on its
      grid slice of the merged pool). Reuse getElem_level / ofFn_block_slice / blockRoute_finFlatten /
      decodeWord_blockbits (all pure-math, in CircuitCompose). D3 (H-stack via seqComp) is a later hop.

  == PART 1: FAMILY JUXTAPOSITION = THE LEVEL (coordinator's requested stop point) ==

  == PART 1: FAMILY JUXTAPOSITION = THE LEVEL (coordinator's requested stop point) ==
  Assume per-block layered product bundles `PBL : (m:ℕ) → LCircuit (7*m) 7` with `∀ m, (PBL m).Valid`,
  `(PBL m).wires ≤ sPB`, `(PBL m).depth ≤ dPB`, and the LAYERED M2 contract
  `∀ m, BundleComputesEnc' enc (wordProd dec m) (PBL m)` (BundleComputesEnc' = the LCircuit analogue:
  `∀ x c, (PBL m).eval x c = enc (wordProd dec m x) c`). Build
      `levelL b L PBL : LCircuit (7*L) (7 * nextL b L)`
  = the `nextL b L` blocks run IN PARALLEL, block j = `routeIn (blockRoute b L j) (PBL (blocklen b L j))`
  (7 outputs each; routeIn already proven), outputs concatenated (block j bit c ↦ output finFlatten j c
  = 7·j+c).

  WHY THIS IS HARD (design decision N1c leaves to N1d — VERIFIED by analysis): depth MUST be ≤ dPB
    (constant, independent of nextL) or the final TC0 circuit is not constant-depth. That FORBIDS
    stacking blocks with `seqComp` (which gives depth nextL·dPB). Parallel depth = max REQUIRES layer
    MERGING: merged layer t = ⊕_j (block j's layer t, relabelled). In the flat `List Bool` pool this
    interleaves block gates per layer, so a gate's address remap is LAYER-DEPENDENT (recovering the
    layer of a flat position needs a position→layer inversion over NON-UNIFORM widths — unlike
    seqComp's single affine `nA` offset). The ACCOUNTING (depth = #merged-layers ≤ dPB; wires = Σ
    block wires, additive since remap preserves fan-in k; valid) is STRUCTURAL — provable WITHOUT the
    eval simulation. Only EVAL correctness needs the layer-dependent remap proven correct.
    TWO CONSTRUCTION OPTIONS:
      (A) NON-UNIFORM zip-merge: zip block layer-lists to length dPB (pad short with []),
          merged.layers[t] = ⊕_j (block j.layers[t].map (remap σ_j)); σ_j via cumulative-width prefix
          sums + position→layer inversion (heavy).
      (B) UNIFORM-GRID / padding (RECOMMENDED — plays to the finFlatten div/mod machinery the
          predecessors already mastered): require every `PBL m` to have EXACTLY dPB layers each of
          EXACTLY W gates (pad internally with fan-in-0 `k=0` gates — 0 wires, output false, so
          `wires ≤ sPB` and correctness are preserved; make this a PBL hypothesis M4 discharges by
          padding). Merged pool becomes a regular 3-D grid: block j's (layer s, index i) at global pos
          `n + s*(nextL*W) + j*W + i` (n = 7*L). Addressing = a clean finFlatten-style bijection
          `Fin dPB × Fin nextL × Fin W ≃ Fin (dPB*nextL*W)` (reuse Step-A round-trip technique);
          σ_j q = if q<n then q else n + ((q-n)/W)*(nextL*W) + j*W + (q-n)%W. LIKELY the tractable route.
    EXACT REMAINING STATEMENTS (Part 1 trio + valid), whichever option:
      `levelL b L PBL : LCircuit (7*L) (7 * nextL b L)`                                    [the def]
      `levelL_depth_le (∀ m ≤ b+1, (PBL m).depth ≤ dPB) : (levelL b L PBL).depth ≤ dPB`
      `levelL_wires_le (∀ m ≤ b+1, (PBL m).wires ≤ sPB) : (levelL b L PBL).wires ≤ nextL b L * sPB`
                                                                        ← the ADDITIVE bound (the point)
      `levelL_valid (∀ m, (PBL m).Valid) : (levelL b L PBL).Valid`
      `levelL_computes (hdec) (hPB) : List.ofFn (decodeWord dec (nextL b L)
          (fun p => (levelL b L PBL).eval x p)) = level b (List.ofFn (decodeWord dec L x))`
          ← mirror `levelBundle_computes` EXACTLY; REUSE model-independent `getElem_level`/
          `ofFn_block_slice`/`blockRoute_finFlatten`/`decodeWord_blockbits`/`nextL/blockStart/blocklen/
          finFlatten` from CircuitCompose (pure math). Per-node eval mirrors `levelBundle_eval_finFlatten`
          and `routeIn_eval` already gives the single-block half; the remaining work is assembling the
          nextL blocks in parallel with the merge addressing above.

  == PART 2 (successor's block per coordinator): H-LEVEL STACK via L2(ii) `seqComp` ==
      Compose the `H` levels. Total wires ≤ ∑_{h<H} (lenAfter b n h)·sPB (ADDITIVE — seqComp_wires
      sums them), depth ≤ H·dPB (seqComp_depth), correctness threading `iterate_level_prod` EXACTLY as
      `treeUpTo_computes` did (SAME induction shape — reuse as template; accounting now additive not
      multiplicative). Each `seqComp` needs the fed level's `.Valid` (have `levelL_valid` +
      `seqComp_valid`). Then terminal collapse to 7 outputs + the single-product `BundleComputesEnc'`
      contract (cf. CircuitCompose handoff "Step C 2nd hop"), now with an HONEST poly-wire bound.

CARRIED FRICTIONS (predecessors): 7×letter-vs-bit length; blocklen positivity / short last block
  priced at TRUE length (≤ b+1); `simp` skips index rewrites in TYPE positions (use `rw` or atomic
  ℕ-valued helpers, cf. `levelBundle_node_wires`); keep ε / n^ε OUT — parameterize by b, coordinator
  does M4 arithmetic. NEW (this file): every constructor ships a `_valid` (`Valid`) lemma for
  `seqComp_eval`. `set_option autoImplicit false` is on; annotate binders.
-/
