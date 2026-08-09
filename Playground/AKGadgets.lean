import Playground.ThresholdLayered

/-!
# AK amplification gadgets: the final layer before the kernel (M4a)

The coordinator assembles the machine-checked Allender–Koucky kernel
(`MissingLemma_L → TC0 ≠ NC1`) from the layered additive-wire product tree of
`Playground/ThresholdLayered.lean`. This file supplies the remaining *gadgets* that turn the
single-product bundle `treeCircuit` into a decision family and, conversely, build the product
bundles `PBL` the tree consumes — all kept **generic** over the S₅ encoding `enc`/`dec` (with
`hdec : ∀ σ, dec (enc σ) = σ`, and `henc` injective where forced) and over the group where
concreteness is unavoidable. The coordinator instantiates with `NC1`'s concrete `enc`/`dec7`.

Milestones (each ships the Valid API + eval/depth/wires lemmas):

* **G1 — input fixing (`fixInputs`).** Restrict a `LCircuit (n+k) m` by hard-wiring its `k`
  high-position inputs to constants, folding each fixed read of weight `w` into a threshold shift
  `w · bit`. Fan-in never grows (`wires = original`), depth is unchanged, validity is preserved,
  and the evaluation equals the original on the extended input.

Zero `sorry`. `set_option autoImplicit false`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace AKGadgets

open ThresholdLayered
open ThresholdCircuits
open scoped BigOperators

/-! ## G1. Input fixing: hard-wire the `k` high inputs into gate thresholds

Convention: in `LCircuit (n + k) m` the **free** inputs occupy pool positions `0 … n-1` and the
**fixed** inputs the high positions `n … n+k-1`. Restricting to constants `fix : Fin k → Bool`
drops the `k` fixed positions from the pool, so every gate-output address `≥ n+k` shifts down by
`k` (`fixRemap`), while a wire that used to read a fixed position has its weight zeroed and its
constant contribution `w · ⟦bit⟧` subtracted from the gate threshold (`fixGate`). Fan-in is
preserved, so wires never increase; the layer geometry is untouched, so depth is unchanged. -/

/-- The extended input: free bits `x` at the low positions, fixed bits `fix` at the high ones. -/
def extendInput {n k : ℕ} (x : Fin n → Bool) (fix : Fin k → Bool) : Fin (n + k) → Bool :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else fix ⟨(i : ℕ) - n, by omega⟩

lemma extendInput_lo {n k : ℕ} (x : Fin n → Bool) (fix : Fin k → Bool) (i : Fin (n + k))
    (h : (i : ℕ) < n) : extendInput x fix i = x ⟨(i : ℕ), h⟩ := dif_pos h

lemma extendInput_hi {n k : ℕ} (x : Fin n → Bool) (fix : Fin k → Bool) (i : Fin (n + k))
    (h : ¬ (i : ℕ) < n) : extendInput x fix i = fix ⟨(i : ℕ) - n, by omega⟩ := dif_neg h

/-- The value of the fixed bit sitting at absolute pool position `q` (total; `false` off-range). -/
def fixValAt (n k : ℕ) (fix : Fin k → Bool) (q : ℕ) : Bool :=
  if h : n ≤ q ∧ q < n + k then fix ⟨q - n, by omega⟩ else false

/-- The address remap dropping the `k` fixed positions: free inputs (`q < n`) stay put; everything
`≥ n` shifts down by `k` (gate outputs land correctly; fixed positions map into the free window,
which is harmless because the reading wire's weight is zeroed). -/
def fixRemap (n k : ℕ) (q : ℕ) : ℕ := if q < n then q else q - k

/-- Fold the fixed reads of a single gate into its threshold: a wire that reads a fixed position
gets weight `0` and its constant contribution moved into `θ`; all addresses are remapped. Fan-in
`k`, hence wire count, is unchanged. -/
def fixGate (n k : ℕ) (fix : Fin k → Bool) (g : LGate) : LGate where
  k := g.k
  w := fun j => if n ≤ g.idx j ∧ g.idx j < n + k then 0 else g.w j
  θ := g.θ - ∑ j, (if n ≤ g.idx j ∧ g.idx j < n + k then
      g.w j * boolToInt (fixValAt n k fix (g.idx j)) else 0)
  idx := fun j => fixRemap n k (g.idx j)

@[simp] lemma fixGate_wires (n k : ℕ) (fix : Fin k → Bool) (g : LGate) :
    (fixGate n k fix g).wires = g.wires := rfl

/-- **The gate identity.** Under the free-address agreement `hfree` (the shorter pool `c` read at
remapped free addresses agrees with the original pool `s`) and the fixed-value fact `hfix` (the
original pool holds `fix` at the fixed positions), the folded gate on `c` fires exactly when the
original gate on `s` does. -/
lemma fixGate_eval {n k : ℕ} (fix : Fin k → Bool) (g : LGate) (c s : List Bool)
    (hfree : ∀ q, (q < n ∨ n + k ≤ q) → poolGet c (fixRemap n k q) = poolGet s q)
    (hfix : ∀ q, n ≤ q → q < n + k → poolGet s q = fixValAt n k fix q) :
    (fixGate n k fix g).eval (poolGet c) = g.eval (poolGet s) := by
  show thrEval (fixGate n k fix g).w (fixGate n k fix g).θ
      (fun j => poolGet c ((fixGate n k fix g).idx j))
    = thrEval g.w g.θ (fun j => poolGet s (g.idx j))
  simp only [thrEval, decide_eq_decide]
  -- per-wire: folded term + correction = original term
  set corr : Fin g.k → ℤ := fun j => if n ≤ g.idx j ∧ g.idx j < n + k then
      g.w j * boolToInt (fixValAt n k fix (g.idx j)) else 0 with hcorr
  have hpt : ∀ j, (fixGate n k fix g).w j * boolToInt (poolGet c ((fixGate n k fix g).idx j))
      + corr j = g.w j * boolToInt (poolGet s (g.idx j)) := by
    intro j
    show (if n ≤ g.idx j ∧ g.idx j < n + k then (0 : ℤ) else g.w j)
        * boolToInt (poolGet c (fixRemap n k (g.idx j))) + corr j
      = g.w j * boolToInt (poolGet s (g.idx j))
    by_cases hj : n ≤ g.idx j ∧ g.idx j < n + k
    · rw [if_pos hj, hcorr]
      simp only [if_pos hj, zero_mul, zero_add]
      rw [hfix (g.idx j) hj.1 hj.2]
    · rw [if_neg hj, hcorr]
      simp only [if_neg hj, add_zero]
      have hfreeq : g.idx j < n ∨ n + k ≤ g.idx j := by omega
      rw [hfree (g.idx j) hfreeq]
  have hcomb : (∑ j : Fin g.k,
        ((fixGate n k fix g).w j * boolToInt (poolGet c ((fixGate n k fix g).idx j)) + corr j))
      = ∑ j : Fin g.k, g.w j * boolToInt (poolGet s (g.idx j)) :=
    Finset.sum_congr rfl (fun j _ => hpt j)
  rw [Finset.sum_add_distrib] at hcomb
  have hsum : weightedSum (fixGate n k fix g).w (fun j => poolGet c ((fixGate n k fix g).idx j))
      + ∑ j, corr j = weightedSum g.w (fun j => poolGet s (g.idx j)) := hcomb
  have hθ : (fixGate n k fix g).θ = g.θ - ∑ j, corr j := rfl
  omega

/-- **The input-fixing simulation.** Running the folded layers on the shorter pool `c` tracks the
original layers on `s`, at every free address, provided the two agreement invariants hold. The new
block appended by each layer is *identical* in both runs (that is the content of `fixGate_eval`), so
the invariants are preserved. -/
lemma fixInputs_sim {n k : ℕ} (fix : Fin k → Bool) :
    ∀ (Ls : List (List LGate)) (c s : List Bool),
      c.length + k = s.length → n + k ≤ s.length →
      (∀ q, (q < n ∨ n + k ≤ q) → poolGet c (fixRemap n k q) = poolGet s q) →
      (∀ q, n ≤ q → q < n + k → poolGet s q = fixValAt n k fix q) →
      ∀ q, (q < n ∨ n + k ≤ q) →
        poolGet (runLayers (Ls.map (fun L => L.map (fixGate n k fix))) c) (fixRemap n k q)
          = poolGet (runLayers Ls s) q := by
  intro Ls
  induction Ls with
  | nil => intro c s _ _ hfree _ q hq; simpa using hfree q hq
  | cons L Ls ih =>
      intro c s hlen hslen hfree hfix q hq
      set NB : List Bool := L.map (fun g => g.eval (poolGet s)) with hNB
      have hcstep : layerStep c (L.map (fixGate n k fix)) = c ++ NB := by
        rw [layerStep, List.map_map, hNB]
        congr 1
        apply List.map_congr_left
        intro g _
        exact fixGate_eval fix g c s hfree hfix
      have hsstep : layerStep s L = s ++ NB := by rw [layerStep, hNB]
      have hcn : n ≤ c.length := by omega
      have hfree' : ∀ q', (q' < n ∨ n + k ≤ q') →
          poolGet (c ++ NB) (fixRemap n k q') = poolGet (s ++ NB) q' := by
        intro q' hq'
        rw [poolGet_append, poolGet_append]
        rcases hq' with h | h
        · rw [fixRemap, if_pos h, if_pos (by omega : q' < c.length), if_pos (by omega : q' < s.length)]
          have := hfree q' (Or.inl h)
          rwa [fixRemap, if_pos h] at this
        · rw [fixRemap, if_neg (by omega : ¬ q' < n)]
          by_cases hqs : q' < s.length
          · rw [if_pos (by omega : q' - k < c.length), if_pos hqs]
            have := hfree q' (Or.inr h)
            rwa [fixRemap, if_neg (by omega : ¬ q' < n)] at this
          · rw [if_neg (by omega : ¬ q' - k < c.length), if_neg hqs]
            congr 1
            omega
      have hfix' : ∀ q', n ≤ q' → q' < n + k → poolGet (s ++ NB) q' = fixValAt n k fix q' := by
        intro q' h1 h2
        rw [poolGet_append, if_pos (by omega : q' < s.length)]
        exact hfix q' h1 h2
      rw [List.map_cons, runLayers_cons, runLayers_cons, hcstep, hsstep]
      exact ih (c ++ NB) (s ++ NB)
        (by rw [List.length_append, List.length_append]; omega)
        (by rw [List.length_append]; omega)
        hfree' hfix' q hq

/-- **Restrict a layered circuit's `k` high inputs to constants.** Same layer geometry, addresses
remapped and fixed reads folded into thresholds. -/
def fixInputs {n k m : ℕ} (C : LCircuit (n + k) m) (fix : Fin k → Bool) : LCircuit n m where
  layers := C.layers.map (fun L => L.map (fixGate n k fix))
  out := fun j => fixRemap n k (C.out j)

/-- **Depth is unchanged** — the layer geometry is untouched. -/
@[simp] lemma fixInputs_depth {n k m : ℕ} (C : LCircuit (n + k) m) (fix : Fin k → Bool) :
    (fixInputs C fix).depth = C.depth := by
  show (C.layers.map (fun L => L.map (fixGate n k fix))).length = C.layers.length
  rw [List.length_map]

/-- **Wires are unchanged** — folding preserves every gate's fan-in, so in particular wires never
increase. -/
@[simp] lemma fixInputs_wires {n k m : ℕ} (C : LCircuit (n + k) m) (fix : Fin k → Bool) :
    (fixInputs C fix).wires = C.wires := by
  show ((C.layers.map (fun L => L.map (fixGate n k fix))).map
      fun layer => (layer.map LGate.wires).sum).sum
    = (C.layers.map fun layer => (layer.map LGate.wires).sum).sum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro L _
  simp only [Function.comp, List.map_map]
  rfl

lemma fixInputs_poolLen {n k m : ℕ} (C : LCircuit (n + k) m) (fix : Fin k → Bool) :
    (fixInputs C fix).poolLen = n + (C.layers.map List.length).sum := by
  rw [LCircuit.poolLen_def]
  congr 1
  show ((C.layers.map (fun L => L.map (fixGate n k fix))).map List.length).sum
    = (C.layers.map List.length).sum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro L _
  simp

/-- **Validity is preserved** when the output pointers avoid the fixed window (`hout`): a free-input
pointer stays put (`< n`), a gate pointer shifts down by `k` but stays in range. (A fixed-position
pointer cannot in general be preserved — its constant has no home in the shortened pool — which is
exactly why `hout` is required; real circuits route outputs to gates, so it holds.) -/
lemma fixInputs_valid {n k m : ℕ} (C : LCircuit (n + k) m) (fix : Fin k → Bool)
    (hout : ∀ j, C.out j < n ∨ n + k ≤ C.out j) (hC : C.Valid) : (fixInputs C fix).Valid := by
  intro j
  have hv : C.out j < (n + k) + (C.layers.map List.length).sum := by
    have := hC j; rwa [LCircuit.poolLen_def] at this
  rw [fixInputs_poolLen]
  show fixRemap n k (C.out j) < n + (C.layers.map List.length).sum
  rw [fixRemap]
  rcases hout j with h | h
  · rw [if_pos h]; omega
  · rw [if_neg (by omega : ¬ C.out j < n)]; omega

/-- **Evaluation equals the original on the extended input** — provided each output pointer avoids
the fixed window (`hout`); real circuits route outputs to gates (positions `≥ n+k`), so `hout` is
discharged for free. -/
theorem fixInputs_eval {n k m : ℕ} (C : LCircuit (n + k) m) (fix : Fin k → Bool)
    (hout : ∀ j, C.out j < n ∨ n + k ≤ C.out j)
    (x : Fin n → Bool) (j : Fin m) :
    (fixInputs C fix).eval x j = C.eval (extendInput x fix) j := by
  rw [LCircuit.eval_def, LCircuit.eval_def]
  show poolGet (runLayers (C.layers.map (fun L => L.map (fixGate n k fix))) (List.ofFn x))
      (fixRemap n k (C.out j))
    = poolGet (runLayers C.layers (List.ofFn (extendInput x fix))) (C.out j)
  refine fixInputs_sim fix C.layers (List.ofFn x) (List.ofFn (extendInput x fix))
    (by rw [List.length_ofFn, List.length_ofFn]) (by rw [List.length_ofFn])
    ?_ ?_ (C.out j) (hout j)
  · intro q hq
    rcases hq with h | h
    · rw [fixRemap, if_pos h, poolGet_ofFn, poolGet_ofFn, dif_pos h,
        dif_pos (by omega : q < n + k)]
      show x ⟨q, h⟩ = extendInput x fix ⟨q, by omega⟩
      rw [extendInput]; simp only [dif_pos h]
    · rw [fixRemap, if_neg (by omega : ¬ q < n),
        poolGet_of_length_le _ _ (by rw [List.length_ofFn]; omega),
        poolGet_of_length_le _ _ (by rw [List.length_ofFn]; omega)]
  · intro q h1 h2
    rw [poolGet_ofFn, dif_pos (by omega : q < n + k)]
    show extendInput x fix ⟨q, by omega⟩ = fixValAt n k fix q
    rw [extendInput, fixValAt, dif_neg (by omega : ¬ q < n), dif_pos ⟨h1, h2⟩]

/-! ## G2. Pass-through stacking: many single-output circuits over the same inputs

`seqComp` feeds one circuit's outputs into the next's inputs, which serializes. To run several
circuits **in parallel over the same `n` inputs** and collect their outputs, each stage must keep
the original inputs visible to the next. `extOut C` extends `C`'s outputs to *also* expose the `n`
input positions (free — outputs are only pointers into the pool, and inputs are a permanent pool
prefix). Chaining `extOut`-wrapped, input-routed circuits with `seqComp` then threads the inputs
through the whole stack; `stackMany` collects `c` single-output circuits into one `LCircuit n c`
with depth/wires the exact sums and evaluation the tuple of individual evaluations. -/

/-- An input position is read straight from the input pool, through any number of layers (they only
append). -/
lemma poolGet_runLayers_input {n : ℕ} (layers : List (List LGate)) (x : Fin n → Bool) (i : ℕ)
    (h : i < n) : poolGet (runLayers layers (List.ofFn x)) i = x ⟨i, h⟩ := by
  obtain ⟨t, ht⟩ := runLayers_prefix layers (List.ofFn x)
  rw [← ht, poolGet_append, if_pos (by rw [List.length_ofFn]; exact h), poolGet_ofFn, dif_pos h]

/-- **Output extension.** Expose the `n` input positions alongside `C`'s `m` outputs: output `j < n`
reads input `j`; output `n + i` reads `C`'s output `i`. Zero extra layers/wires — outputs are just
pointers, and inputs live permanently at the pool's front. -/
def extOut {n m : ℕ} (C : LCircuit n m) : LCircuit n (n + m) where
  layers := C.layers
  out := fun j => if h : (j : ℕ) < n then (j : ℕ) else C.out ⟨(j : ℕ) - n, by omega⟩

@[simp] lemma extOut_depth {n m : ℕ} (C : LCircuit n m) : (extOut C).depth = C.depth := rfl

@[simp] lemma extOut_wires {n m : ℕ} (C : LCircuit n m) : (extOut C).wires = C.wires := rfl

lemma extOut_poolLen {n m : ℕ} (C : LCircuit n m) : (extOut C).poolLen = C.poolLen := rfl

lemma extOut_valid {n m : ℕ} (C : LCircuit n m) (hC : C.Valid) : (extOut C).Valid := by
  intro j
  rw [extOut_poolLen]
  show (if h : (j : ℕ) < n then (j : ℕ) else C.out ⟨(j : ℕ) - n, by omega⟩) < C.poolLen
  have hn : n ≤ C.poolLen := by rw [LCircuit.poolLen_def]; omega
  split_ifs with h
  · omega
  · exact hC _

lemma extOut_eval_lo {n m : ℕ} (C : LCircuit n m) (x : Fin n → Bool) (j : Fin (n + m))
    (h : (j : ℕ) < n) : (extOut C).eval x j = x ⟨(j : ℕ), h⟩ := by
  rw [LCircuit.eval_def]
  show poolGet (runLayers C.layers (List.ofFn x))
      (if h' : (j : ℕ) < n then (j : ℕ) else C.out ⟨(j : ℕ) - n, by omega⟩) = _
  rw [dif_pos h]
  exact poolGet_runLayers_input C.layers x (j : ℕ) h

lemma extOut_eval_hi {n m : ℕ} (C : LCircuit n m) (x : Fin n → Bool) (j : Fin (n + m))
    (h : ¬ (j : ℕ) < n) : (extOut C).eval x j = C.eval x ⟨(j : ℕ) - n, by omega⟩ := by
  rw [LCircuit.eval_def, LCircuit.eval_def]
  show poolGet (runLayers C.layers (List.ofFn x))
      (if h' : (j : ℕ) < n then (j : ℕ) else C.out ⟨(j : ℕ) - n, by omega⟩)
    = poolGet (runLayers C.layers (List.ofFn x)) (C.out ⟨(j : ℕ) - n, by omega⟩)
  rw [dif_neg h]

/-- The inclusion of the `n` free inputs into the extended `n + c` input space. -/
def inclHead (n c : ℕ) (i : Fin n) : Fin (n + c) := ⟨(i : ℕ), by omega⟩

@[simp] lemma inclHead_val (n c : ℕ) (i : Fin n) : (inclHead n c i : ℕ) = (i : ℕ) := rfl

/-- **The pass-through stack (internal form).** Runs the first `c` circuits over the same `n`
inputs, laying the pool out as `inputs ++ [(Cs 0).out, …, (Cs (c-1)).out]`. Built by recursion on
`c`: append one more input-routed, output-extended circuit via `seqComp` at each step. -/
def passStack {n : ℕ} : (c : ℕ) → (Fin c → LCircuit n 1) → LCircuit n (n + c)
  | 0, _ => idBundle n
  | (c + 1), Cs =>
      seqComp (passStack c (fun i => Cs i.castSucc))
        (extOut (routeIn (inclHead n c) (Cs (Fin.last c))))

/-- **Validity of the stack** (needs each stacked circuit valid). -/
lemma passStack_valid {n : ℕ} : ∀ (c : ℕ) (Cs : Fin c → LCircuit n 1),
    (∀ i, (Cs i).Valid) → (passStack c Cs).Valid := by
  intro c
  induction c with
  | zero => intro Cs _; exact idBundle_valid
  | succ c ih =>
      intro Cs hCs
      exact seqComp_valid _ _ (ih _ (fun i => hCs i.castSucc))
        (extOut_valid _ (routeIn_valid _ _ (hCs (Fin.last c))))

/-- **Depth is the exact sum** of the stacked depths (constant for constant `c`). -/
lemma passStack_depth {n : ℕ} : ∀ (c : ℕ) (Cs : Fin c → LCircuit n 1),
    (passStack c Cs).depth = ∑ i, (Cs i).depth := by
  intro c
  induction c with
  | zero => intro Cs; show (idBundle n).depth = _; rw [idBundle_depth]; simp
  | succ c ih =>
      intro Cs
      show (seqComp (passStack c (fun i => Cs i.castSucc))
        (extOut (routeIn (inclHead n c) (Cs (Fin.last c))))).depth = _
      rw [seqComp_depth, ih, extOut_depth, routeIn_depth, Fin.sum_univ_castSucc]

/-- **Wires are the exact sum** — `seqComp` adds wires with no duplication. -/
lemma passStack_wires {n : ℕ} : ∀ (c : ℕ) (Cs : Fin c → LCircuit n 1),
    (passStack c Cs).wires = ∑ i, (Cs i).wires := by
  intro c
  induction c with
  | zero => intro Cs; show (idBundle n).wires = _; rw [idBundle_wires]; simp
  | succ c ih =>
      intro Cs
      show (seqComp (passStack c (fun i => Cs i.castSucc))
        (extOut (routeIn (inclHead n c) (Cs (Fin.last c))))).wires = _
      rw [seqComp_wires, ih, extOut_wires, routeIn_wires, Fin.sum_univ_castSucc]

/-- **Evaluation of the stack:** input positions pass through, data position `n + i` is `Cs i`. -/
lemma passStack_eval {n : ℕ} : ∀ (c : ℕ) (Cs : Fin c → LCircuit n 1),
    (∀ i, (Cs i).Valid) → ∀ (x : Fin n → Bool) (j : Fin (n + c)),
      (passStack c Cs).eval x j
        = if h : (j : ℕ) < n then x ⟨(j : ℕ), h⟩ else (Cs ⟨(j : ℕ) - n, by omega⟩).eval x 0 := by
  intro c
  induction c with
  | zero =>
      intro Cs _ x j
      have hj : (j : ℕ) < n := by omega
      rw [dif_pos hj]
      show poolGet (List.ofFn x) ((idBundle n).out j) = x ⟨(j : ℕ), hj⟩
      show poolGet (List.ofFn x) (j : ℕ) = x ⟨(j : ℕ), hj⟩
      rw [poolGet_ofFn, dif_pos hj]
  | succ c ih =>
      intro Cs hCs x j
      have hval := passStack_valid c (fun i => Cs i.castSucc) (fun i => hCs i.castSucc)
      show (seqComp (passStack c (fun i => Cs i.castSucc))
          (extOut (routeIn (inclHead n c) (Cs (Fin.last c))))).eval x j = _
      rw [seqComp_eval _ _ hval]
      by_cases hj : (j : ℕ) < n + c
      · have hlo := extOut_eval_lo (routeIn (inclHead n c) (Cs (Fin.last c)))
          ((passStack c (fun i => Cs i.castSucc)).eval x) j hj
        rw [hlo, ih (fun i => Cs i.castSucc) (fun i => hCs i.castSucc) x ⟨(j : ℕ), hj⟩]
        by_cases hj' : (j : ℕ) < n
        · rw [dif_pos hj', dif_pos hj']
        · rw [dif_neg hj', dif_neg hj']
          rfl
      · have hhi := extOut_eval_hi (routeIn (inclHead n c) (Cs (Fin.last c)))
          ((passStack c (fun i => Cs i.castSucc)).eval x) j (by omega)
        rw [hhi, dif_neg (by omega : ¬ (j : ℕ) < n), routeIn_eval]
        have hyin : (fun i => (passStack c (fun i => Cs i.castSucc)).eval x (inclHead n c i)) = x := by
          funext i
          rw [ih (fun i => Cs i.castSucc) (fun i => hCs i.castSucc) x (inclHead n c i),
            dif_pos (by rw [inclHead_val]; exact i.isLt)]
          simp [inclHead_val]
        rw [hyin]
        have hlast : (Fin.last c) = (⟨(j : ℕ) - n, by omega⟩ : Fin (c + 1)) := by
          apply Fin.ext; simp only [Fin.val_last]; omega
        rw [hlast]
        congr 1
        exact Subsingleton.elim _ _

/-- **Stack `c` single-output circuits over the same inputs into one `LCircuit n c`.** Strips the
input pass-throughs, keeping only the `c` data outputs. -/
def stackMany {n c : ℕ} (Cs : Fin c → LCircuit n 1) : LCircuit n c where
  layers := (passStack c Cs).layers
  out := fun j => (passStack c Cs).out ⟨n + (j : ℕ), by omega⟩

/-- **Depth is the exact sum** of the stacked depths. -/
@[simp] lemma stackMany_depth {n c : ℕ} (Cs : Fin c → LCircuit n 1) :
    (stackMany Cs).depth = ∑ i, (Cs i).depth := passStack_depth c Cs

/-- **Wires are the exact sum** of the stacked wires. -/
@[simp] lemma stackMany_wires {n c : ℕ} (Cs : Fin c → LCircuit n 1) :
    (stackMany Cs).wires = ∑ i, (Cs i).wires := passStack_wires c Cs

lemma stackMany_valid {n c : ℕ} (Cs : Fin c → LCircuit n 1) (hCs : ∀ i, (Cs i).Valid) :
    (stackMany Cs).Valid := by
  intro j
  show (passStack c Cs).out ⟨n + (j : ℕ), by omega⟩ < (stackMany Cs).poolLen
  exact passStack_valid c Cs hCs _

/-- **Evaluation is the tuple of individual evaluations.** -/
theorem stackMany_eval {n c : ℕ} (Cs : Fin c → LCircuit n 1) (hCs : ∀ i, (Cs i).Valid)
    (x : Fin n → Bool) (j : Fin c) : (stackMany Cs).eval x j = (Cs j).eval x 0 := by
  show poolGet (runLayers (passStack c Cs).layers (List.ofFn x))
      ((passStack c Cs).out ⟨n + (j : ℕ), by omega⟩) = _
  rw [show poolGet (runLayers (passStack c Cs).layers (List.ofFn x))
        ((passStack c Cs).out ⟨n + (j : ℕ), by omega⟩)
      = (passStack c Cs).eval x ⟨n + (j : ℕ), by omega⟩ from rfl,
    passStack_eval c Cs hCs x ⟨n + (j : ℕ), by omega⟩, dif_neg (by simp)]
  congr 2
  apply Fin.ext; simp

/-! ## G3. All targets from one target: the constant-letter trick

Given decision circuits `Dfix m` for the *fixed* target `γ₀` (deciding `wordProd dec m x = γ₀`) at
every length, we obtain a decision circuit for *any* target `γ` at length `m` for free. Append one
constant letter `c := γ⁻¹·γ₀` to the length-`m` word: since `(w ++ [c]).prod = w.prod · c`, we have
`w.prod = γ ⟺ w.prod · c = γ₀`. So running `Dfix (m+1)` with its last `7` input bits hard-wired to
`enc c` (via G1's `fixInputs`) decides `= γ` at length `m`, at the depth/wires of `Dfix (m+1)`. -/

/-- Decode of the extended word on the first `m` letters is the original decode. -/
lemma decodeWord_extend_castSucc (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (c : Equiv.Perm (Fin 5)) (m : ℕ)
    (x : Fin (7 * m) → Bool) (i : Fin m) :
    decodeWord dec (m + 1) (extendInput x (enc c)) i.castSucc = decodeWord dec m x i := by
  rw [decodeWord_apply, decodeWord_apply]
  congr 1
  funext bit
  have hlt : (finFlatten i.castSucc bit : ℕ) < 7 * m := by
    simp only [finFlatten_val, Fin.val_castSucc]
    have := i.isLt; have := bit.isLt; omega
  rw [extendInput_lo x (enc c) (finFlatten i.castSucc bit) hlt]
  congr 1

/-- Decode of the extended word on the last letter recovers the appended constant `c`. -/
lemma decodeWord_extend_last (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (hdec : ∀ σ, dec (enc σ) = σ)
    (c : Equiv.Perm (Fin 5)) (m : ℕ) (x : Fin (7 * m) → Bool) :
    decodeWord dec (m + 1) (extendInput x (enc c)) (Fin.last m) = c := by
  rw [decodeWord_apply]
  have hfun : (fun bit => extendInput x (enc c) (finFlatten (Fin.last m) bit)) = enc c := by
    funext bit
    have hge : ¬ (finFlatten (Fin.last m) bit : ℕ) < 7 * m := by
      simp only [finFlatten_val, Fin.val_last]; have := bit.isLt; omega
    rw [extendInput_hi x (enc c) (finFlatten (Fin.last m) bit) hge]
    congr 1
    apply Fin.ext
    simp only [finFlatten_val, Fin.val_last]
    omega
  rw [hfun, hdec]

/-- **The constant-letter word identity.** `wordProd` of the length-`m` word with `enc c` appended
as the `(m+1)`-th letter equals `wordProd dec m x · c`. -/
lemma wordProd_extend (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (hdec : ∀ σ, dec (enc σ) = σ)
    (c : Equiv.Perm (Fin 5)) (m : ℕ) (x : Fin (7 * m) → Bool) :
    wordProd dec (m + 1) (extendInput x (enc c)) = wordProd dec m x * c := by
  have hfun : (fun i : Fin m => decodeWord dec (m + 1) (extendInput x (enc c)) i.castSucc)
      = decodeWord dec m x := funext (fun i => decodeWord_extend_castSucc enc dec c m x i)
  rw [wordProd_eq, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    decodeWord_extend_last enc dec hdec c m x, hfun, wordProd_eq]

/-- **Decision circuit for an arbitrary target `γ`** at length `m`: `Dfix (m+1)` with its last `7`
input bits fixed to `enc (γ⁻¹·γ₀)`. -/
def decideTargetL (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (Dfix : (m : ℕ) → LCircuit (7 * m) 1) (γ₀ γ : Equiv.Perm (Fin 5)) (m : ℕ) :
    LCircuit (7 * m) 1 :=
  fixInputs (Dfix (m + 1)) (enc (γ⁻¹ * γ₀))

/-- **Depth is that of the length-`(m+1)` circuit** — fixing inputs is depth-free. -/
@[simp] lemma decideTargetL_depth (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (Dfix : (m : ℕ) → LCircuit (7 * m) 1) (γ₀ γ : Equiv.Perm (Fin 5)) (m : ℕ) :
    (decideTargetL enc Dfix γ₀ γ m).depth = (Dfix (m + 1)).depth :=
  fixInputs_depth _ _

/-- **Wires are those of the length-`(m+1)` circuit** — fixing inputs never increases fan-in. -/
@[simp] lemma decideTargetL_wires (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (Dfix : (m : ℕ) → LCircuit (7 * m) 1) (γ₀ γ : Equiv.Perm (Fin 5)) (m : ℕ) :
    (decideTargetL enc Dfix γ₀ γ m).wires = (Dfix (m + 1)).wires :=
  fixInputs_wires _ _

/-- **Validity** — given the length-`(m+1)` circuit is valid and its output avoids the fixed
window (`hout`; true for the coordinator's decision circuits, whose output is the top gate). -/
lemma decideTargetL_valid (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (Dfix : (m : ℕ) → LCircuit (7 * m) 1) (γ₀ γ : Equiv.Perm (Fin 5)) (m : ℕ)
    (hout : ∀ j, (Dfix (m + 1)).out j < 7 * m ∨ 7 * m + 7 ≤ (Dfix (m + 1)).out j)
    (hV : (Dfix (m + 1)).Valid) :
    (decideTargetL enc Dfix γ₀ γ m).Valid :=
  fixInputs_valid _ _ hout hV

/-- **All-targets correctness.** With `Dfix` deciding `= γ₀` at every length (`hDfix`), `hdec` a left
inverse, and the length-`(m+1)` output avoiding the fixed window (`hout`), `decideTargetL` decides
`wordProd dec m x = γ`. -/
theorem decideTargetL_decides (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5)) (hdec : ∀ σ, dec (enc σ) = σ)
    (Dfix : (m : ℕ) → LCircuit (7 * m) 1) (γ₀ γ : Equiv.Perm (Fin 5)) (m : ℕ)
    (hDfix : ∀ m' (y : Fin (7 * m') → Bool), (Dfix m').eval y 0 = decide (wordProd dec m' y = γ₀))
    (hout : ∀ j, (Dfix (m + 1)).out j < 7 * m ∨ 7 * m + 7 ≤ (Dfix (m + 1)).out j)
    (x : Fin (7 * m) → Bool) :
    (decideTargetL enc Dfix γ₀ γ m).eval x 0 = decide (wordProd dec m x = γ) := by
  rw [decideTargetL, fixInputs_eval (Dfix (m + 1)) (enc (γ⁻¹ * γ₀)) hout x 0,
    hDfix (m + 1) (extendInput x (enc (γ⁻¹ * γ₀))),
    wordProd_extend enc dec hdec (γ⁻¹ * γ₀) m x, decide_eq_decide]
  set P := wordProd dec m x with hP
  constructor
  · intro h
    have h2 : P * (γ⁻¹ * γ₀) = γ * (γ⁻¹ * γ₀) := by rw [mul_inv_cancel_left]; exact h
    exact mul_right_cancel h2
  · intro h; rw [h, mul_inv_cancel_left]

/-! ## G5. Comparison gate: turn a product bundle into a `= γ` decision

One threshold gate over a `7`-output product bundle's outputs decides whether the encoded product
equals `γ`: weight `+1` on the bits where `enc γ` is `1`, `-1` where it is `0`, threshold the number
of `1`-bits — so the weighted sum is maximal (`= θ`) exactly when the `7` bits equal `enc γ`. This is
the layered mirror of `CircuitCompose.decideEqCirc`: `+1` depth, `+7` wires. -/

/-- **The comparison threshold fires iff the encoded letters agree** (injectivity of `enc`). The
`thrEval`-level core shared with `CircuitCompose.decideEqCirc_decides`. -/
lemma cmp_thrEval (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool) (henc : Function.Injective enc)
    (γ σ : Equiv.Perm (Fin 5)) :
    thrEval (fun j => if enc γ j then (1 : ℤ) else -1) (∑ j, boolToInt (enc γ j))
        (fun j => enc σ j) = decide (σ = γ) := by
  rw [thrEval]
  set w : Fin 7 → ℤ := fun j => if enc γ j then (1 : ℤ) else -1 with hw
  have hle : ∀ j, w j * boolToInt (enc σ j) ≤ boolToInt (enc γ j) := by
    intro j; simp only [hw]
    cases hg : enc γ j <;> cases hp : enc σ j <;> simp [boolToInt]
  have hsum_le : weightedSum w (fun j => enc σ j) ≤ ∑ j, boolToInt (enc γ j) := by
    rw [weightedSum]; exact Finset.sum_le_sum (fun j _ => hle j)
  rw [decide_eq_decide]
  constructor
  · intro hge
    have heq : weightedSum w (fun j => enc σ j) = ∑ j, boolToInt (enc γ j) :=
      le_antisymm hsum_le hge
    rw [weightedSum] at heq
    have hpt := (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp heq
    apply henc
    funext j
    have hj := hpt j (Finset.mem_univ j)
    simp only [hw] at hj
    cases hg : enc γ j <;> cases hp : enc σ j <;> simp [boolToInt, hg, hp] at hj ⊢
  · intro hσγ
    have hmatch : weightedSum w (fun j => enc σ j) = ∑ j, boolToInt (enc γ j) := by
      rw [weightedSum, hσγ]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [hw]; cases enc γ j <;> simp [boolToInt]
    rw [hmatch]

/-- The comparison gate over a `7`-output circuit `C`: reads `C`'s `7` output positions, fires iff
they equal `enc γ`. -/
def cmpGate {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool) (γ : Equiv.Perm (Fin 5))
    (C : LCircuit N 7) : LGate where
  k := 7
  w := fun j => if enc γ j then (1 : ℤ) else -1
  θ := ∑ j, boolToInt (enc γ j)
  idx := fun j => C.out j

/-- **The comparison circuit.** Append a single-gate layer comparing `C`'s outputs to `enc γ`. -/
def decideEqL {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool) (γ : Equiv.Perm (Fin 5))
    (C : LCircuit N 7) : LCircuit N 1 where
  layers := C.layers ++ [[cmpGate enc γ C]]
  out := fun _ => C.poolLen

/-- **Depth is one above the bundle.** -/
@[simp] lemma decideEqL_depth {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (γ : Equiv.Perm (Fin 5)) (C : LCircuit N 7) : (decideEqL enc γ C).depth = C.depth + 1 := by
  show (C.layers ++ [[cmpGate enc γ C]]).length = C.layers.length + 1
  rw [List.length_append]; rfl

/-- **Wires are the bundle's plus the `7`-wire comparison.** -/
@[simp] lemma decideEqL_wires {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (γ : Equiv.Perm (Fin 5)) (C : LCircuit N 7) : (decideEqL enc γ C).wires = C.wires + 7 := by
  show ((C.layers ++ [[cmpGate enc γ C]]).map fun layer => (layer.map LGate.wires).sum).sum
    = (C.layers.map fun layer => (layer.map LGate.wires).sum).sum + 7
  rw [List.map_append, List.sum_append]
  rfl

lemma decideEqL_poolLen {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool) (γ : Equiv.Perm (Fin 5))
    (C : LCircuit N 7) : (decideEqL enc γ C).poolLen = C.poolLen + 1 := by
  show N + ((C.layers ++ [[cmpGate enc γ C]]).map List.length).sum = (N + (C.layers.map List.length).sum) + 1
  rw [List.map_append, List.sum_append]
  simp [Nat.add_assoc]

/-- **Validity** — the single new output reads the freshly-appended gate. -/
lemma decideEqL_valid {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool) (γ : Equiv.Perm (Fin 5))
    (C : LCircuit N 7) : (decideEqL enc γ C).Valid := by
  intro j
  rw [decideEqL_poolLen]
  show C.poolLen < C.poolLen + 1
  omega

/-- **Comparison correctness.** On a product bundle `C` (computing `enc (prodOf x)`), the comparison
circuit decides `prodOf x = γ`. -/
theorem decideEqL_decides {N : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (henc : Function.Injective enc) (prodOf : (Fin N → Bool) → Equiv.Perm (Fin 5))
    (C : LCircuit N 7) (hC : BundleComputesEnc' enc prodOf C) (γ : Equiv.Perm (Fin 5))
    (x : Fin N → Bool) :
    (decideEqL enc γ C).eval x 0 = decide (prodOf x = γ) := by
  rw [LCircuit.eval_def]
  show poolGet (runLayers (C.layers ++ [[cmpGate enc γ C]]) (List.ofFn x)) C.poolLen = _
  rw [runLayers_append]
  set base := runLayers C.layers (List.ofFn x) with hbase
  have hblen : base.length = C.poolLen := by
    rw [hbase, length_runLayers, List.length_ofFn, LCircuit.poolLen_def]
  show poolGet (base ++ [(cmpGate enc γ C).eval (poolGet base)]) C.poolLen = _
  rw [poolGet_append, if_neg (by rw [hblen]; omega), hblen, Nat.sub_self]
  show (cmpGate enc γ C).eval (poolGet base) = decide (prodOf x = γ)
  show thrEval (fun j => if enc γ j then (1 : ℤ) else -1) (∑ j, boolToInt (enc γ j))
      (fun j => poolGet base (C.out j)) = decide (prodOf x = γ)
  have hread : (fun j => poolGet base (C.out j)) = (fun j => enc (prodOf x) j) := by
    funext j
    rw [hbase, ← LCircuit.eval_def, hC x j]
  rw [hread, cmp_thrEval enc henc γ (prodOf x)]

/-! ## G4. Layered product bundles from all-target decision circuits

Given decision circuits `D γ` for *every* target `γ` (deciding `wordProd dec m x = γ`), the product
bundle's bit `j` is the OR over `{γ : enc γ j = true}` of the `D γ`. Realized as: `stackMany` all
`120 = card (Perm (Fin 5))` decisions into one circuit (G2), then a *single* OR-layer of `7` gates
(one per output bit, each a threshold gate of weights `enc γ j` and threshold `1`). Depth is the
stack depth `+1`; wires are the stack wires plus `7 · 120`. This is the `PBL` the coordinator feeds
`treeL`. Mirrors `CircuitCompose.productBundleCirc`. -/

/-- The stacked all-targets decision circuit: `card (Perm (Fin 5))` decision bits over the same
input. Output `k` is decision `(equivFin.symm k)`. -/
noncomputable def prodInner {m : ℕ} (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) :
    LCircuit (7 * m) (Fintype.card (Equiv.Perm (Fin 5))) :=
  stackMany (fun i => D ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm i))

@[simp] lemma prodInner_depth {m : ℕ} (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) :
    (prodInner D).depth = ∑ i, (D ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm i)).depth :=
  stackMany_depth _

@[simp] lemma prodInner_wires {m : ℕ} (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) :
    (prodInner D).wires = ∑ i, (D ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm i)).wires :=
  stackMany_wires _

lemma prodInner_valid {m : ℕ} (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1)
    (hV : ∀ γ, (D γ).Valid) : (prodInner D).Valid :=
  stackMany_valid _ (fun _ => hV _)

/-- The OR gate for output bit `j`: a threshold gate (weights `enc γ j`, threshold `1`) over the
stacked decisions, firing iff some selected decision fires. -/
noncomputable def orGate {m : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) (j : Fin 7) : LGate where
  k := Fintype.card (Equiv.Perm (Fin 5))
  w := fun k => boolToInt (enc ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm k) j)
  θ := 1
  idx := fun k => (prodInner D).out k

/-- **The layered product bundle.** The stacked decisions plus one OR-layer of `7` gates. -/
noncomputable def productBundleL {m : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) : LCircuit (7 * m) 7 where
  layers := (prodInner D).layers ++ [List.ofFn (fun j : Fin 7 => orGate enc D j)]
  out := fun j => (prodInner D).poolLen + (j : ℕ)

/-- **Depth is the stack depth plus one.** -/
@[simp] lemma productBundleL_depth {m : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) :
    (productBundleL enc D).depth = (prodInner D).depth + 1 := by
  show ((prodInner D).layers ++ [List.ofFn (fun j : Fin 7 => orGate enc D j)]).length
    = (prodInner D).layers.length + 1
  rw [List.length_append]; rfl

/-- **Wires are the stack wires plus `7 · card`** (constant, `= 7·120`). -/
@[simp] lemma productBundleL_wires {m : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) :
    (productBundleL enc D).wires
      = (prodInner D).wires + 7 * Fintype.card (Equiv.Perm (Fin 5)) := by
  show ((((prodInner D).layers ++ [List.ofFn (fun j : Fin 7 => orGate enc D j)]).map
      fun layer => (layer.map LGate.wires).sum).sum)
    = ((prodInner D).layers.map fun layer => (layer.map LGate.wires).sum).sum
      + 7 * Fintype.card (Equiv.Perm (Fin 5))
  rw [List.map_append, List.sum_append]
  congr 1

lemma productBundleL_poolLen {m : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) :
    (productBundleL enc D).poolLen = (prodInner D).poolLen + 7 := by
  show 7 * m + (((prodInner D).layers ++ [List.ofFn (fun j : Fin 7 => orGate enc D j)]).map
      List.length).sum = (7 * m + ((prodInner D).layers.map List.length).sum) + 7
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.length_ofFn]
  ring

/-- **Validity** — each of the `7` OR-outputs reads a freshly-appended gate. -/
lemma productBundleL_valid {m : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) : (productBundleL enc D).Valid := by
  intro j
  rw [productBundleL_poolLen]
  show (prodInner D).poolLen + (j : ℕ) < (prodInner D).poolLen + 7
  have := j.isLt; omega

/-- **The OR gate fires iff some selected decision fires.** -/
lemma orGate_fires {m : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) (hV : ∀ γ, (D γ).Valid) (j : Fin 7)
    (x : Fin (7 * m) → Bool) :
    (orGate enc D j).eval (poolGet (runLayers (prodInner D).layers (List.ofFn x)))
      = decide (∃ γ, enc γ j = true ∧ (D γ).eval x 0 = true) := by
  show thrEval (fun k => boolToInt (enc ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm k) j)) 1
      (fun k => poolGet (runLayers (prodInner D).layers (List.ofFn x)) ((prodInner D).out k)) = _
  have hread : (fun k => poolGet (runLayers (prodInner D).layers (List.ofFn x)) ((prodInner D).out k))
      = (fun k => (D ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm k)).eval x 0) := by
    funext k
    rw [← LCircuit.eval_def]
    exact stackMany_eval (fun i => D ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm i))
      (fun i => hV _) x k
  rw [hread]
  have hsum : weightedSum
        (fun k => boolToInt (enc ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm k) j))
        (fun k => (D ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm k)).eval x 0)
      = ∑ γ, boolToInt (enc γ j && (D γ).eval x 0) := by
    rw [weightedSum, ← Equiv.sum_comp (Fintype.equivFin (Equiv.Perm (Fin 5))).symm
      (fun γ => boolToInt (enc γ j && (D γ).eval x 0))]
    exact Finset.sum_congr rfl (fun k _ => boolToInt_mul _ _)
  rw [thrEval, hsum, decide_eq_decide, one_le_sum_boolToInt_iff]
  simp only [Bool.and_eq_true]

/-- Reading output bit `j` of the product bundle equals evaluating the `j`-th OR gate. -/
lemma productBundleL_eval_gate {m : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) (x : Fin (7 * m) → Bool) (j : Fin 7) :
    (productBundleL enc D).eval x j
      = (orGate enc D j).eval (poolGet (runLayers (prodInner D).layers (List.ofFn x))) := by
  rw [LCircuit.eval_def]
  show poolGet (runLayers ((prodInner D).layers ++ [List.ofFn (fun j : Fin 7 => orGate enc D j)])
      (List.ofFn x)) ((prodInner D).poolLen + (j : ℕ)) = _
  rw [runLayers_append]
  set base := runLayers (prodInner D).layers (List.ofFn x) with hbase
  have hblen : base.length = (prodInner D).poolLen := by
    rw [hbase, length_runLayers, List.length_ofFn, LCircuit.poolLen_def]
  show poolGet (base ++ (List.ofFn (fun j : Fin 7 => orGate enc D j)).map
      (fun g => g.eval (poolGet base))) ((prodInner D).poolLen + (j : ℕ)) = _
  rw [poolGet_append, if_neg (by rw [hblen]; omega), hblen,
    show (prodInner D).poolLen + (j : ℕ) - (prodInner D).poolLen = (j : ℕ) from by omega,
    List.map_ofFn, poolGet_ofFn, dif_pos j.isLt]
  rfl

/-- **The product bundle computes the S₅ product.** Bit `j` is bit `j` of `enc (wordProd dec m x)`
— the layered `BundleComputesEnc'` contract the tree consumes. -/
theorem productBundleL_computes {m : ℕ} (enc : Equiv.Perm (Fin 5) → Fin 7 → Bool)
    (dec : (Fin 7 → Bool) → Equiv.Perm (Fin 5))
    (D : Equiv.Perm (Fin 5) → LCircuit (7 * m) 1) (hV : ∀ γ, (D γ).Valid)
    (hD : ∀ γ (x : Fin (7 * m) → Bool), (D γ).eval x 0 = decide (wordProd dec m x = γ)) :
    BundleComputesEnc' enc (wordProd dec m) (productBundleL enc D) := by
  intro x j
  rw [productBundleL_eval_gate, orGate_fires enc D hV j x]
  have hiff : (∃ γ, enc γ j = true ∧ (D γ).eval x 0 = true) ↔ enc (wordProd dec m x) j = true := by
    constructor
    · rintro ⟨γ, hγ, hDγ⟩
      rw [hD γ x] at hDγ
      have : wordProd dec m x = γ := of_decide_eq_true hDγ
      rw [this]; exact hγ
    · intro h
      exact ⟨wordProd dec m x, h, by rw [hD (wordProd dec m x) x]; simp⟩
  rw [decide_eq_decide.mpr hiff]
  exact decide_eq_self _

/-! ## G6. Height and sum arithmetic (pure `ℕ`, no circuits)

Two facts the coordinator's `n^ε` accounting needs about the length recursion `lenAfter b n H`
(`n`, then `nextL b · = (· + b)/(b+1)` applied `H` times).

* `lenAfter_eq_one`: once the height reaches `H` with `n ≤ (b+1)^H`, the word has collapsed to a
  single letter — the terminal condition `treeCircuit` needs.
* `sum_lenAfter_le`: the total width across levels is `≤ n + 2·H` — each level at most halves the
  length (plus one), so the geometric sum is linear in `n`, not `H·n`. -/

/-- **`nextL` drops the exponent by one.** If `n ≤ (b+1)^{k+1}` then `nextL b n ≤ (b+1)^k`. -/
lemma nextL_le (b k n : ℕ) (h : n ≤ (b + 1) ^ (k + 1)) : nextL b n ≤ (b + 1) ^ k := by
  rw [nextL, ← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < b + 1)]
  have hexp : ((b + 1) ^ k + 1) * (b + 1) = (b + 1) ^ (k + 1) + (b + 1) := by rw [pow_succ]; ring
  rw [hexp]
  omega

/-- **`nextL` commutes to the front of the iteration.** -/
lemma lenAfter_front (b n : ℕ) : ∀ h, lenAfter b n (h + 1) = lenAfter b (nextL b n) h := by
  intro h
  induction h with
  | zero => rfl
  | succ h ih => rw [lenAfter_succ, ih, ← lenAfter_succ]

/-- **Positivity of the length.** A nonempty word stays nonempty through any number of levels. -/
lemma lenAfter_pos (b n : ℕ) (hn : 1 ≤ n) : ∀ H, 1 ≤ lenAfter b n H := by
  intro H
  induction H with
  | zero => exact hn
  | succ H ih =>
      rw [lenAfter_succ, nextL]
      exact (Nat.one_le_div_iff (by omega)).mpr (by omega)

/-- **Terminal collapse.** With `1 ≤ b`, `1 ≤ n`, and `n ≤ (b+1)^H`, the length after `H` levels is
exactly `1` — the single-letter condition the terminal `treeCircuit` requires. -/
lemma lenAfter_eq_one (b : ℕ) (hb : 1 ≤ b) (n H : ℕ) (hn : 1 ≤ n)
    (hpow : n ≤ (b + 1) ^ H) : lenAfter b n H = 1 := by
  have key : ∀ H n, n ≤ (b + 1) ^ H → lenAfter b n H ≤ 1 := by
    intro H
    induction H with
    | zero => intro n hn0; simpa using hn0
    | succ H ih =>
        intro n hn1
        rw [lenAfter_front]
        exact ih (nextL b n) (nextL_le b H n hn1)
  have hge := lenAfter_pos b n hn H
  have hle := key H n hpow
  omega

/-- Two `nextL` steps cost at most `n + 2` — the "halve plus one" bound, doubled. -/
lemma two_nextL_le (b n : ℕ) (hb : 1 ≤ b) : 2 * nextL b n ≤ n + 2 := by
  have hhalf : nextL b n ≤ n / 2 + 1 := by
    rw [nextL, ← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < b + 1),
      show (n / 2 + 1 + 1) * (b + 1) = n / 2 * b + n / 2 + (2 * b + 2) from by ring]
    have hm : n / 2 ≤ n / 2 * b := Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

/-- **The total width across `H` levels is linear in `n`.** With `1 ≤ b`, summing the level lengths
gives `≤ n + 2·H` — the geometric (halving) decay, not the naive `H·n`. -/
lemma sum_lenAfter_le (b : ℕ) (hb : 1 ≤ b) (n H : ℕ) :
    ∑ i ∈ Finset.range H, lenAfter b n (i + 1) ≤ n + 2 * H := by
  induction H generalizing n with
  | zero => simp
  | succ H ih =>
      have hreidx : ∑ i ∈ Finset.range (H + 1), lenAfter b n (i + 1)
          = nextL b n + ∑ i ∈ Finset.range H, lenAfter b (nextL b n) (i + 1) := by
        rw [Finset.sum_range_succ', Nat.add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact lenAfter_front b n (i + 1)
      rw [hreidx]
      have ihn := ih (nextL b n)
      have h2 := two_nextL_le b n hb
      omega

end AKGadgets
