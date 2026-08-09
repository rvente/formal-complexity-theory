/-
# AKKernel — the assembled Allender-Koucky kernel

The machine-checked reduction `MissingLemma_L → TC0 ≠ NC1` (layered TC0 vs
fan-in-2 NC1), assembled from:
- `NC1.wordS5_mem_NC1` (the easy direction: the S5 word family is in NC1);
- the layered product tree (`ThresholdLayered.treeCircuit_computes`);
- the gadget layer (`AKGadgets`: fixInputs / stackMany / decideTargetL /
  productBundleL / decideEqL / lenAfter arithmetic).

Architecture (coordinator): Theorem 11 (`thm11`) shows `InTC0_L wordS5Bits`
yields, for EVERY rational ε > 0, constant-depth circuits of `≤ c·N^(1+ε)`
layered wires — via block size `b+1 = 2^(clog₂ n / H + 1)` and constant
height `H = ⌈k₀/ε⌉+1` (so depth stays constant and the wire exponent is
`1 + k₀/H ≤ 1 + ε`). `MissingLemma_L` denies exactly this for its ε;
contradiction. Combined with `wordS5_mem_NC1`, equality of the class
predicates is refuted.

Green, zero `sorry`; `#print axioms missingLemma_implies_TC0L_ne_NC1 =
[propext, Classical.choice, Quot.sound]`.
-/
import Playground.AKGadgets
import Playground.NC1

set_option autoImplicit false
set_option maxRecDepth 4000

namespace AKKernel

open ThresholdCircuits ThresholdLayered AKGadgets

/-! ## 0. The separation statement (layered TC0 vs NC1) -/

/-- `TC0 ≠ NC1`, stated with the honest (additive, layered) TC0 measure
against `NC1.InNC1`. Predicate inequality, as in `NC1.TC0_ne_NC1`. -/
def TC0L_ne_NC1 : Prop := InTC0_L ≠ NC1.InNC1

/-! ## 1. Convention bridge: `NC1.wordS5Bits` vs `CircuitCompose.wordProd` -/

/-- Injection of the low `7·(N/7)` bit positions. -/
def lowBits (N : ℕ) : Fin (7 * (N / 7)) → Fin N :=
  Fin.castLE (by
    calc 7 * (N / 7) = N / 7 * 7 := Nat.mul_comm _ _
    _ ≤ N := Nat.div_mul_le_self N 7)

/-- BRIDGE (finisher): NC1's letter decoding agrees with CircuitCompose's
`decodeWord` on the low bits. Both read bit `c` of letter `ℓ` at flat
position `7ℓ+c`; reconcile `NC1.rawLetterCirc`/`evalTup` with
`decodeWord dec7 (N/7)`. -/
lemma wordLetters_eq_decodeWord {N : ℕ} (x : Fin N → Bool) :
    NC1.wordLetters x =
      List.ofFn (decodeWord NC1.dec7 (N / 7) (fun i => x (lowBits N i))) := by
  have hfun : (fun ℓ : Fin (N / 7) => NC1.dec7 (NC1.evalTup (NC1.rawLetterCirc ℓ) x))
      = decodeWord NC1.dec7 (N / 7) (fun i => x (lowBits N i)) := by
    funext ℓ
    rfl
  rw [NC1.wordLetters, hfun]

/-- The family, rephrased through `wordProd` (what the tree computes). -/
lemma wordS5Bits_eq_wordProd {N : ℕ} (x : Fin N → Bool) :
    NC1.wordS5Bits N x =
      decide (wordProd NC1.dec7 (N / 7) (fun i => x (lowBits N i)) = NC1.γ) := by
  unfold NC1.wordS5Bits wordProd
  rw [wordLetters_eq_decodeWord]

/-! ## 2. Output normalization (discharges `fixInputs`' `hout`) -/

/-- The unit-weight identity gate over a single-output circuit `C`: fan-in `1`,
weight `1`, threshold `1`, reading `C`'s output position. `thrEval ![1] 1 [b] = b`. -/
def idGate {m : ℕ} (C : LCircuit m 1) : LGate where
  k := 1
  w := fun _ => 1
  θ := 1
  idx := fun _ => C.out 0

/-- The identity gate reads and reproduces `C`'s output bit. -/
lemma idGate_eval {m : ℕ} (C : LCircuit m 1) (pool : ℕ → Bool) :
    (idGate C).eval pool = pool (C.out 0) := by
  simp only [LGate.eval, idGate, thrEval, weightedSum, one_mul]
  cases h : pool (C.out 0) <;> simp [boolToInt]

/-- A single unit-weight identity gate: reads one pool position, outputs it.
Used to force a circuit's output pointer onto a genuine gate position
(`≥` all inputs), so `AKGadgets.fixInputs`' `hout` obligation holds. -/
def gateId (m : ℕ) (C : LCircuit m 1) : LCircuit m 1 where
  layers := C.layers ++ [[idGate C]]
  out := fun _ => C.poolLen

@[simp] lemma gateId_depth {m : ℕ} (C : LCircuit m 1) :
    (gateId m C).depth = C.depth + 1 := by
  show (C.layers ++ [[idGate C]]).length = C.layers.length + 1
  rw [List.length_append]; rfl

@[simp] lemma gateId_wires {m : ℕ} (C : LCircuit m 1) :
    (gateId m C).wires = C.wires + 1 := by
  show ((C.layers ++ [[idGate C]]).map fun layer => (layer.map LGate.wires).sum).sum
    = (C.layers.map fun layer => (layer.map LGate.wires).sum).sum + 1
  rw [List.map_append, List.sum_append]; rfl

lemma gateId_poolLen {m : ℕ} (C : LCircuit m 1) :
    (gateId m C).poolLen = C.poolLen + 1 := by
  show m + ((C.layers ++ [[idGate C]]).map List.length).sum
    = (m + (C.layers.map List.length).sum) + 1
  rw [List.map_append, List.sum_append]; simp [Nat.add_assoc]

lemma gateId_eval {m : ℕ} (C : LCircuit m 1) (x : Fin m → Bool) :
    (gateId m C).eval x 0 = C.eval x 0 := by
  rw [LCircuit.eval_def]
  show poolGet (runLayers (C.layers ++ [[idGate C]]) (List.ofFn x)) C.poolLen = _
  rw [runLayers_append]
  set base := runLayers C.layers (List.ofFn x) with hbase
  have hblen : base.length = C.poolLen := by
    rw [hbase, length_runLayers, List.length_ofFn, LCircuit.poolLen_def]
  show poolGet (base ++ [(idGate C).eval (poolGet base)]) C.poolLen = _
  rw [poolGet_append, if_neg (by rw [hblen]; omega), hblen, Nat.sub_self]
  show (idGate C).eval (poolGet base) = C.eval x 0
  rw [idGate_eval, LCircuit.eval_def, ← hbase]

lemma gateId_valid {m : ℕ} (C : LCircuit m 1) :
    (gateId m C).Valid := by
  intro j
  rw [gateId_poolLen]
  show C.poolLen < C.poolLen + 1
  omega

/-- The normalized circuit's output avoids any input window: it points at a
gate position, which sits after ALL inputs (`n + k ≤ out`). Stated in the
disjunctive form `fixInputs` consumes at split `n + k = m`. -/
lemma gateId_hout {n k : ℕ} (C : LCircuit (n + k) 1) :
    ∀ j : Fin 1, (gateId (n + k) C).out j < n ∨ n + k ≤ (gateId (n + k) C).out j := by
  intro j
  right
  show n + k ≤ C.poolLen
  rw [LCircuit.poolLen_def]; omega

/-! ## 2b. A constant-false circuit (the `m = 0` base of `Dfix`) -/

/-- The always-false single-output circuit: one fan-in-0 `padGate` layer (empty weighted sum
`0 < θ = 1` ⇒ false), output pointing at that gate. Total over any input width. -/
def constFalseL (n : ℕ) : LCircuit n 1 where
  layers := [[padGate]]
  out := fun _ => n

@[simp] lemma constFalseL_eval (n : ℕ) (x : Fin n → Bool) :
    (constFalseL n).eval x 0 = false := by
  rw [LCircuit.eval_def]
  show poolGet (runLayers [[padGate]] (List.ofFn x)) n = false
  rw [runLayers_cons, runLayers_nil, layerStep, List.map_cons, List.map_nil, padGate_eval,
    poolGet_append, List.length_ofFn, if_neg (lt_irrefl n), Nat.sub_self]
  rfl

lemma constFalseL_valid (n : ℕ) : (constFalseL n).Valid := by
  intro j
  show n < (constFalseL n).poolLen
  rw [LCircuit.poolLen_def]
  show n < n + ([[padGate]].map List.length).sum
  simp

/-! ## 2c. The S5 word family at a multiple-of-7 length reads exactly `m` letters -/

/-- At bit-length `7·m`, `NC1.wordLetters` (indexed over `Fin ((7·m)/7)`) is literally
`decodeWord dec7 m` (indexed over `Fin m`): both read letter `ℓ`'s bit `c` at flat position
`7ℓ+c`. Bridges the `(7·m)/7 = m` type-index. -/
lemma wordLetters_seven (m : ℕ) (y : Fin (7 * m) → Bool) :
    NC1.wordLetters y = List.ofFn (decodeWord NC1.dec7 m y) := by
  have h7 : 7 * m / 7 = m := Nat.mul_div_cancel_left m (by norm_num)
  apply List.ext_getElem
  · simp only [NC1.wordLetters, List.length_ofFn, h7]
  · intro k hk1 hk2
    simp only [NC1.wordLetters, List.getElem_ofFn]
    rfl

/-- The S5 word family at bit-length `7·m` is exactly the decision `wordProd dec7 m · = γ`. -/
lemma wordS5Bits_seven (m : ℕ) (y : Fin (7 * m) → Bool) :
    NC1.wordS5Bits (7 * m) y = decide (wordProd NC1.dec7 m y = NC1.γ) := by
  show decide ((NC1.wordLetters y).prod = NC1.γ) = decide (wordProd NC1.dec7 m y = NC1.γ)
  rw [wordLetters_seven m y, ← wordProd_eq]

/-! ## 2d. `Dfix`: fixed-target (`= γ`) decisions from the InTC0 base circuits -/

/-- The fixed-target (`= γ`) decision at bit-length `7·m`. For `m ≥ 1`: the InTC0 base circuit
`baseDec m` wrapped by `gateId`, forcing its output onto a gate position (the `hout` shape
`decideTargetL`/`fixInputs` require). For `m = 0`: the constant-false circuit (the empty product
is the identity, never the 5-cycle `γ`). -/
def Dfix (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (m : ℕ) : LCircuit (7 * m) 1 :=
  if 0 < m then gateId (7 * m) (baseDec m) else constFalseL (7 * m)

lemma Dfix_eval (baseDec : (m : ℕ) → LCircuit (7 * m) 1)
    (hbaseEval : ∀ m, 0 < m → ∀ y, (baseDec m).eval y 0 = NC1.wordS5Bits (7 * m) y)
    (m : ℕ) (y : Fin (7 * m) → Bool) :
    (Dfix baseDec m).eval y 0 = decide (wordProd NC1.dec7 m y = NC1.γ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [Dfix, if_neg (lt_irrefl 0), constFalseL_eval]
    have hwp : wordProd NC1.dec7 0 y = 1 := by rw [wordProd_eq]; simp
    rw [hwp]
    symm
    simp only [decide_eq_false_iff_not]
    decide
  · rw [Dfix, if_pos hm, gateId_eval, hbaseEval m hm, wordS5Bits_seven]

lemma Dfix_valid (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (m : ℕ) :
    (Dfix baseDec (m + 1)).Valid := by
  rw [Dfix, if_pos (Nat.succ_pos m)]
  exact gateId_valid _

lemma Dfix_hout (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (m : ℕ) :
    ∀ j : Fin 1, (Dfix baseDec (m + 1)).out j < 7 * m
      ∨ 7 * m + 7 ≤ (Dfix baseDec (m + 1)).out j := by
  intro j
  right
  rw [Dfix, if_pos (Nat.succ_pos m)]
  show 7 * m + 7 ≤ (baseDec (m + 1)).poolLen
  rw [LCircuit.poolLen_def]
  omega

lemma Dfix_depth (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (d0 : ℕ)
    (hbaseDepth : ∀ m, 0 < m → (baseDec m).depth ≤ d0) (m : ℕ) :
    (Dfix baseDec (m + 1)).depth ≤ d0 + 1 := by
  rw [Dfix, if_pos (Nat.succ_pos m), gateId_depth]
  have := hbaseDepth (m + 1) (Nat.succ_pos m)
  omega

lemma Dfix_wires (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (c0 k0 : ℕ)
    (hbaseWires : ∀ m, 0 < m → (baseDec m).wires ≤ c0 * (7 * m) ^ k0) (m : ℕ) :
    (Dfix baseDec (m + 1)).wires ≤ c0 * (7 * (m + 1)) ^ k0 + 1 := by
  rw [Dfix, if_pos (Nat.succ_pos m), gateId_wires]
  have := hbaseWires (m + 1) (Nat.succ_pos m)
  omega

/-! ## 2e. `PBL`: the per-block product bundles the tree consumes -/

/-- The product bundle at block length `m`: OR the 120 all-target decisions
(`decideTargetL` off the fixed-`γ` decisions `Dfix`). This is the `PBL` `treeCircuit` folds. -/
noncomputable def PBL (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (m : ℕ) : LCircuit (7 * m) 7 :=
  productBundleL NC1.enc (fun γ' => decideTargetL NC1.enc (Dfix baseDec) NC1.γ γ' m)

lemma PBL_valid (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (m : ℕ) : (PBL baseDec m).Valid :=
  productBundleL_valid NC1.enc _

lemma PBL_computes (baseDec : (m : ℕ) → LCircuit (7 * m) 1)
    (hbaseEval : ∀ m, 0 < m → ∀ y, (baseDec m).eval y 0 = NC1.wordS5Bits (7 * m) y) (m : ℕ) :
    BundleComputesEnc' NC1.enc (wordProd NC1.dec7 m) (PBL baseDec m) := by
  refine productBundleL_computes NC1.enc NC1.dec7
    (D := fun γ' => decideTargetL NC1.enc (Dfix baseDec) NC1.γ γ' m) ?_ ?_
  · intro γ'
    exact decideTargetL_valid NC1.enc (Dfix baseDec) NC1.γ γ' m
      (Dfix_hout baseDec m) (Dfix_valid baseDec m)
  · intro γ' y
    exact decideTargetL_decides NC1.enc NC1.dec7 NC1.dec7_enc (Dfix baseDec) NC1.γ γ' m
      (Dfix_eval baseDec hbaseEval) (Dfix_hout baseDec m) y

lemma PBL_depth (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (d0 : ℕ)
    (hbaseDepth : ∀ m, 0 < m → (baseDec m).depth ≤ d0) (m : ℕ) :
    (PBL baseDec m).depth ≤ Fintype.card (Equiv.Perm (Fin 5)) * (d0 + 1) + 1 := by
  rw [PBL, productBundleL_depth, prodInner_depth]
  have hb : ∀ i, (decideTargetL NC1.enc (Dfix baseDec) NC1.γ
      ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm i) m).depth ≤ d0 + 1 := by
    intro i; rw [decideTargetL_depth]; exact Dfix_depth baseDec d0 hbaseDepth m
  have hconst : (∑ _i : Fin (Fintype.card (Equiv.Perm (Fin 5))), (d0 + 1))
      = Fintype.card (Equiv.Perm (Fin 5)) * (d0 + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum := le_trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)) (le_of_eq hconst)
  omega

lemma PBL_wires (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (c0 k0 : ℕ)
    (hbaseWires : ∀ m, 0 < m → (baseDec m).wires ≤ c0 * (7 * m) ^ k0) (b m : ℕ) (hm : m ≤ b + 1) :
    (PBL baseDec m).wires ≤ Fintype.card (Equiv.Perm (Fin 5)) * (c0 * (7 * (b + 2)) ^ k0 + 1)
      + 7 * Fintype.card (Equiv.Perm (Fin 5)) := by
  rw [PBL, productBundleL_wires, prodInner_wires]
  have hb : ∀ i, (decideTargetL NC1.enc (Dfix baseDec) NC1.γ
      ((Fintype.equivFin (Equiv.Perm (Fin 5))).symm i) m).wires ≤ c0 * (7 * (b + 2)) ^ k0 + 1 := by
    intro i
    rw [decideTargetL_wires]
    have h1 := Dfix_wires baseDec c0 k0 hbaseWires m
    have h2 : (7 * (m + 1)) ^ k0 ≤ (7 * (b + 2)) ^ k0 := Nat.pow_le_pow_left (by omega) k0
    calc (Dfix baseDec (m + 1)).wires ≤ c0 * (7 * (m + 1)) ^ k0 + 1 := h1
      _ ≤ c0 * (7 * (b + 2)) ^ k0 + 1 := by gcongr
  have hconst : (∑ _i : Fin (Fintype.card (Equiv.Perm (Fin 5))), (c0 * (7 * (b + 2)) ^ k0 + 1))
      = Fintype.card (Equiv.Perm (Fin 5)) * (c0 * (7 * (b + 2)) ^ k0 + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum := le_trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)) (le_of_eq hconst)
  omega

/-- The uniform layer-width cap for the tree at block size `b`: the max total-gate-count over
block lengths `m ≤ b+1`, plus one (so it is positive and bounds each layer, since a layer's
length is at most the total gate count). -/
noncomputable def treeWidth (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (b : ℕ) : ℕ :=
  (Finset.range (b + 2)).sup (fun m => ((PBL baseDec m).layers.map List.length).sum) + 1

lemma treeWidth_pos (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (b : ℕ) :
    0 < treeWidth baseDec b := by rw [treeWidth]; omega

lemma PBL_layers (baseDec : (m : ℕ) → LCircuit (7 * m) 1) (b m : ℕ) (hm : m ≤ b + 1) :
    ∀ La ∈ (PBL baseDec m).layers, La.length ≤ treeWidth baseDec b := by
  intro La hLa
  rw [treeWidth]
  have h1 : La.length ≤ ((PBL baseDec m).layers.map List.length).sum :=
    List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem hLa)
  have h2 : ((PBL baseDec m).layers.map List.length).sum
      ≤ (Finset.range (b + 2)).sup (fun m => ((PBL baseDec m).layers.map List.length).sum) :=
    Finset.le_sup (f := fun m => ((PBL baseDec m).layers.map List.length).sum)
      (by rw [Finset.mem_range]; omega)
  omega

/-! ## 2f. Analytic bounds for the `n^(1+ε)` accounting -/

/-- `2^⌈log₂ n⌉ ≤ 2·n`: the smallest power of two at least `n` is under `2n`. -/
lemma two_pow_clog_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have hn1 : n = 1 := by omega
    subst hn1
    norm_num [Nat.clog_one_right]
  · have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) h
    calc 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * n := by omega

/-- The exponent bound driving Theorem 11: with `k₀ ≤ ε·H`, the block-size power
`2^(⌊clog₂ n / H⌋·k₀)` is at most `2^ε·n^ε` — the wire exponent stays `≤ 1+ε`. -/
lemma pow_qk0_bound (n H k0 : ℕ) (ε : ℝ) (hHpos : 0 < H) (hε : 0 ≤ ε)
    (hk0H : (k0 : ℝ) ≤ ε * H) (hn : 1 ≤ n) :
    ((2 : ℝ) ^ (Nat.clog 2 n / H * k0)) ≤ 2 ^ ε * (n : ℝ) ^ ε := by
  set L := Nat.clog 2 n with hL
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hexp : ((L / H * k0 : ℕ) : ℝ) ≤ ε * L := by
    have hqle : ((L / H : ℕ) : ℝ) ≤ (L : ℝ) / H := Nat.cast_div_le
    have hk0Hdiv : (k0 : ℝ) / H ≤ ε := by rw [div_le_iff₀ hHR]; linarith
    calc ((L / H * k0 : ℕ) : ℝ) = ((L / H : ℕ) : ℝ) * (k0 : ℝ) := by push_cast; ring
      _ ≤ ((L : ℝ) / H) * (k0 : ℝ) := by gcongr
      _ = (L : ℝ) * ((k0 : ℝ) / H) := by ring
      _ ≤ (L : ℝ) * ε := by gcongr
      _ = ε * L := by ring
  calc (2 : ℝ) ^ (L / H * k0) = (2 : ℝ) ^ ((L / H * k0 : ℕ) : ℝ) :=
        (Real.rpow_natCast 2 (L / H * k0)).symm
    _ ≤ (2 : ℝ) ^ (ε * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 : ℝ) ^ (L : ℝ)) ^ ε := by
        rw [mul_comm ε (L : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (2 * (n : ℝ)) ^ ε :=
        Real.rpow_le_rpow (by positivity)
          (by rw [Real.rpow_natCast]; exact_mod_cast two_pow_clog_le n hn) hε
    _ = 2 ^ ε * (n : ℝ) ^ ε := Real.mul_rpow (by norm_num) (by positivity)

/-! ## 3. Theorem 11: poly layered TC0 ⇒ `n^(1+ε)` layered TC0, every ε -/

/-- **AK Theorem 11, mechanized (layered).** If the S5 word family has
polynomial-size constant-depth layered threshold circuits, then for every
rational `ε > 0` it has constant-depth circuits of `≤ c·N^(1+ε)` wires on
all large `N`. Construction: fixed-target decisions from the hypothesis
(bit-lengths `7m`, bridged by §1; `m = 0` and `N < 7` handled by constant
circuits since the empty product misses the 5-cycle `γ`); all 120 targets
via `decideTargetL` (outputs normalized by §2); product bundles via
`productBundleL`; the `H`-level tree via `treeCircuit` with
`b+1 = 2^(Nat.clog 2 n / H + 1)` and `H = ⌈k₀/ε⌉+1`; capped by `decideEqL`
and routed onto the low bits. Wires
`≤ (n + 2H)·sPB + O(1) ≤ c·N^(1+ε)` by the rpow chain; depth `≤ H·dPB + O(1)`
is constant. -/
theorem thm11 (hF : InTC0_L NC1.wordS5Bits) (ε : ℚ) (hε : 0 < ε) :
    ∃ d c N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ C : LCircuit N 1,
      (∀ x, C.eval x 0 = NC1.wordS5Bits N x) ∧ C.depth ≤ d ∧
      (C.wires : ℝ) ≤ (c : ℝ) * (N : ℝ) ^ (1 + (ε : ℝ)) := by
  obtain ⟨d0, c0, k0, hD0⟩ := hF
  classical
  choose baseDec hbaseEval hbaseDepth hbaseWires using hD0
  -- Totalize the base circuits to a plain family `baseDecT m : LCircuit (7*m) 1`.
  set baseDecT : (m : ℕ) → LCircuit (7 * m) 1 :=
    fun m => if h : 0 < m then baseDec (7 * m) (by omega) else constFalseL (7 * m) with hbaseTdef
  have hEvalT : ∀ m, 0 < m → ∀ y, (baseDecT m).eval y 0 = NC1.wordS5Bits (7 * m) y := by
    intro m hm y
    show (if h : 0 < m then baseDec (7 * m) (by omega) else constFalseL (7 * m)).eval y 0 = _
    rw [dif_pos hm]; exact hbaseEval (7 * m) (by omega) y
  have hDepthT : ∀ m, 0 < m → (baseDecT m).depth ≤ d0 := by
    intro m hm
    show (if h : 0 < m then baseDec (7 * m) (by omega) else constFalseL (7 * m)).depth ≤ d0
    rw [dif_pos hm]; exact hbaseDepth (7 * m) (by omega)
  have hWiresT : ∀ m, 0 < m → (baseDecT m).wires ≤ c0 * (7 * m) ^ k0 := by
    intro m hm
    show (if h : 0 < m then baseDec (7 * m) (by omega) else constFalseL (7 * m)).wires ≤ _
    rw [dif_pos hm]; exact hbaseWires (7 * m) (by omega)
  -- Fixed parameters (independent of the input length).
  set cardP := Fintype.card (Equiv.Perm (Fin 5)) with hcardP
  clear_value cardP
  set H' := ⌈(k0 : ℚ) / ε⌉₊ with hH'def
  set H := H' + 1 with hHdef
  have hHpos : 0 < H := by rw [hHdef]; omega
  set dPB := cardP * (d0 + 1) + 1 with hdPBdef
  set Kr : ℝ := (cardP : ℝ) * c0 * (28 : ℝ) ^ k0 with hKrdef
  set Kr2 : ℝ := Kr * (2 : ℝ) ^ (ε : ℝ) with hKr2def
  set Creal : ℝ := (1 + 2 * (H : ℝ)) * Kr2 + (1 + 2 * (H : ℝ)) * 8 * (cardP : ℝ) + 7 with hCrealdef
  refine ⟨H * dPB + 1, ⌈Creal⌉₊, 14, ?_⟩
  intro N hN
  set n := N / 7 with hndef
  have hn1 : 1 ≤ n := by rw [hndef]; omega
  set P := 2 ^ (Nat.clog 2 n / H + 1) with hPdef
  have hP2 : 2 ≤ P := by
    rw [hPdef]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (Nat.clog 2 n / H + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 _)
  set b := P - 1 with hbdef
  have hbp1 : b + 1 = P := by rw [hbdef]; omega
  have hb1 : 1 ≤ b := by rw [hbdef]; omega
  -- Terminal collapse: after `H` levels the word is a single letter.
  have hLH : Nat.clog 2 n ≤ (Nat.clog 2 n / H + 1) * H := by
    have h1 := Nat.div_add_mod (Nat.clog 2 n) H
    have h2 := Nat.mod_lt (Nat.clog 2 n) hHpos
    have h3 : (Nat.clog 2 n / H + 1) * H = H * (Nat.clog 2 n / H) + H := by ring
    omega
  have hHeq : lenAfter b n H = 1 := by
    refine lenAfter_eq_one b hb1 n H hn1 ?_
    rw [hbp1, hPdef, ← pow_mul]
    calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
      _ ≤ 2 ^ ((Nat.clog 2 n / H + 1) * H) := Nat.pow_le_pow_right (by norm_num) hLH
  set W := treeWidth baseDecT b with hWdef
  -- The tree and its cap.
  set tree : LCircuit (7 * n) 7 := treeCircuit b dPB W (PBL baseDecT) n H hHeq with htreedef
  set dec : LCircuit (7 * n) 1 := decideEqL NC1.enc NC1.γ tree with hdecdef
  set final : LCircuit N 1 := routeIn (lowBits N) dec with hfinaldef
  -- The five tree hypotheses.
  have hdepthPBL : ∀ m, m ≤ b + 1 → (PBL baseDecT m).depth ≤ dPB := by
    intro m _
    have h := PBL_depth baseDecT d0 hDepthT m
    rw [hdPBdef, hcardP]; exact h
  have hlayersPBL : ∀ m, m ≤ b + 1 → ∀ La ∈ (PBL baseDecT m).layers, La.length ≤ W :=
    fun m hm => PBL_layers baseDecT b m hm
  have hvalidPBL : ∀ m, (PBL baseDecT m).Valid := PBL_valid baseDecT
  have hcomputesPBL : ∀ m, BundleComputesEnc' NC1.enc (wordProd NC1.dec7 m) (PBL baseDecT m) :=
    PBL_computes baseDecT hEvalT
  have hWpos : 0 < W := treeWidth_pos baseDecT b
  -- The tree computes `enc (wordProd dec7 n ·)`.
  have htreeComputes : BundleComputesEnc' NC1.enc (wordProd NC1.dec7 n) tree := by
    rw [htreedef]
    exact treeCircuit_computes NC1.enc NC1.dec7 NC1.dec7_enc b dPB W (PBL baseDecT) hWpos
      (fun m hm => hdepthPBL m hm) (fun m hm => hlayersPBL m hm) hvalidPBL hcomputesPBL n H' hHeq
  refine ⟨final, ?_, ?_, ?_⟩
  · -- Correctness.
    intro x
    rw [hfinaldef, routeIn_eval, hdecdef,
      decideEqL_decides NC1.enc NC1.enc_injective (wordProd NC1.dec7 n) tree htreeComputes NC1.γ,
      wordS5Bits_eq_wordProd]
  · -- Depth (constant).
    rw [hfinaldef, routeIn_depth, hdecdef, decideEqL_depth]
    have htd : tree.depth ≤ H * dPB := by
      rw [htreedef]
      show (treeL b dPB W (PBL baseDecT) n H).depth ≤ H * dPB
      exact treeL_depth_le b dPB W (PBL baseDecT) (fun m hm => hdepthPBL m hm) n H
    omega
  · -- Wires: the `n^(1+ε)` bound (the AK amplification arithmetic).
    have hfw : final.wires = tree.wires + 7 := by
      rw [hfinaldef, routeIn_wires, hdecdef, decideEqL_wires]
    set sPB := cardP * (c0 * (7 * (b + 2)) ^ k0 + 1) + 7 * cardP with hsPBdef
    have hwiresPBL : ∀ m, m ≤ b + 1 → (PBL baseDecT m).wires ≤ sPB := by
      intro m hm
      have h := PBL_wires baseDecT c0 k0 hWiresT b m hm
      rw [hsPBdef, hcardP]; exact h
    have htw : tree.wires ≤ (n + 2 * H) * sPB := by
      rw [htreedef]
      have h1 : (treeL b dPB W (PBL baseDecT) n H).wires
          ≤ ∑ i ∈ Finset.range H, nextL b (lenAfter b n i) * sPB :=
        treeL_wires_le b dPB W sPB (PBL baseDecT) (fun m hm => hdepthPBL m hm) hwiresPBL n H
      refine le_trans h1 ?_
      rw [← Finset.sum_mul]
      gcongr
      calc ∑ i ∈ Finset.range H, nextL b (lenAfter b n i)
          = ∑ i ∈ Finset.range H, lenAfter b n (i + 1) := by
            apply Finset.sum_congr rfl; intro i _; rw [lenAfter_succ]
        _ ≤ n + 2 * H := sum_lenAfter_le b hb1 n H
    -- Abbreviations for the block-size exponent.
    set q := Nat.clog 2 n / H with hqdef
    have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have hP2q : P = 2 * 2 ^ q := by rw [hPdef, pow_succ']
    -- `k₀ ≤ ε·H`, so the wire exponent stays `≤ 1+ε`.
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    have hk0Hq : (k0 : ℚ) ≤ ε * (H : ℚ) := by
      have h1 : (k0 : ℚ) / ε ≤ (H' : ℚ) := Nat.le_ceil _
      rw [div_le_iff₀ hε] at h1
      have h2 : (H : ℚ) = (H' : ℚ) + 1 := by rw [hHdef]; push_cast; ring
      rw [h2]; nlinarith [h1, hε.le]
    have hk0H : (k0 : ℝ) ≤ (ε : ℝ) * H := by exact_mod_cast hk0Hq
    -- Nat wire bound: `sPB ≤ cardP·c0·28^k0·2^(q·k0) + 8·cardP`.
    have h7b : 7 * (b + 2) ≤ 28 * 2 ^ q := by
      have hb2 : b + 2 = P + 1 := by omega
      rw [hb2, hP2q]; omega
    have hpowb : (7 * (b + 2)) ^ k0 ≤ 28 ^ k0 * 2 ^ (q * k0) := by
      calc (7 * (b + 2)) ^ k0 ≤ (28 * 2 ^ q) ^ k0 := Nat.pow_le_pow_left h7b k0
        _ = 28 ^ k0 * (2 ^ q) ^ k0 := by rw [mul_pow]
        _ = 28 ^ k0 * 2 ^ (q * k0) := by rw [← pow_mul]
    have hsPBnat : sPB ≤ cardP * c0 * 28 ^ k0 * 2 ^ (q * k0) + 8 * cardP := by
      have hstep : cardP * c0 * (7 * (b + 2)) ^ k0 ≤ cardP * c0 * 28 ^ k0 * 2 ^ (q * k0) := by
        calc cardP * c0 * (7 * (b + 2)) ^ k0
            ≤ cardP * c0 * (28 ^ k0 * 2 ^ (q * k0)) := by gcongr
          _ = cardP * c0 * 28 ^ k0 * 2 ^ (q * k0) := by ring
      rw [hsPBdef]
      have hexpand : cardP * (c0 * (7 * (b + 2)) ^ k0 + 1) + 7 * cardP
          = cardP * c0 * (7 * (b + 2)) ^ k0 + 8 * cardP := by ring
      rw [hexpand]; omega
    have hwnat : final.wires
        ≤ (n + 2 * H) * (cardP * c0 * 28 ^ k0 * 2 ^ (q * k0) + 8 * cardP) + 7 := by
      calc final.wires = tree.wires + 7 := hfw
        _ ≤ (n + 2 * H) * sPB + 7 := by omega
        _ ≤ (n + 2 * H) * (cardP * c0 * 28 ^ k0 * 2 ^ (q * k0) + 8 * cardP) + 7 := by gcongr
    -- Cast to ℝ, folding the constant `Kr`.
    have hwR : (final.wires : ℝ)
        ≤ ((n : ℝ) + 2 * H) * (Kr * (2 : ℝ) ^ (q * k0) + 8 * cardP) + 7 := by
      calc (final.wires : ℝ)
          ≤ (((n + 2 * H) * (cardP * c0 * 28 ^ k0 * 2 ^ (q * k0) + 8 * cardP) + 7 : ℕ) : ℝ) := by
            exact_mod_cast hwnat
        _ = ((n : ℝ) + 2 * H) * (Kr * (2 : ℝ) ^ (q * k0) + 8 * cardP) + 7 := by
            rw [hKrdef]; push_cast; ring
    -- The rpow exponent bound and the analytic scaffolding.
    have hpowqk : (2 : ℝ) ^ (q * k0) ≤ 2 ^ (ε : ℝ) * (n : ℝ) ^ (ε : ℝ) := by
      have h := pow_qk0_bound n H k0 (ε : ℝ) hHpos hεR.le hk0H hn1
      rwa [← hqdef] at h
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hXeq : (n : ℝ) * (n : ℝ) ^ (ε : ℝ) = (n : ℝ) ^ (1 + (ε : ℝ)) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    have hnleX : (n : ℝ) ≤ (n : ℝ) ^ (1 + (ε : ℝ)) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (1 + (ε : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1R (by linarith [hεR.le])
    have h1leX : (1 : ℝ) ≤ (n : ℝ) ^ (1 + (ε : ℝ)) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (1 + (ε : ℝ)) := (Real.one_rpow _).symm
        _ ≤ (n : ℝ) ^ (1 + (ε : ℝ)) := Real.rpow_le_rpow (by norm_num) hn1R (by linarith [hεR.le])
    have hn2H : (n : ℝ) + 2 * H ≤ (1 + 2 * H) * (n : ℝ) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (H : ℝ))
        (by linarith [hn1R] : (0 : ℝ) ≤ (n : ℝ) - 1)]
    have hKr0 : (0 : ℝ) ≤ Kr := by rw [hKrdef]; positivity
    have hfac0 : (0 : ℝ) ≤ Kr2 * (n : ℝ) ^ (ε : ℝ) + 8 * cardP := by
      rw [hKr2def]; positivity
    -- Assemble `final.wires ≤ Creal · n^(1+ε)`.
    have hfinalR : (final.wires : ℝ) ≤ Creal * (n : ℝ) ^ (1 + (ε : ℝ)) := by
      calc (final.wires : ℝ)
          ≤ ((n : ℝ) + 2 * H) * (Kr * (2 : ℝ) ^ (q * k0) + 8 * cardP) + 7 := hwR
        _ ≤ ((n : ℝ) + 2 * H) * (Kr2 * (n : ℝ) ^ (ε : ℝ) + 8 * cardP) + 7 := by
            have hinner : Kr * (2 : ℝ) ^ (q * k0) ≤ Kr2 * (n : ℝ) ^ (ε : ℝ) := by
              calc Kr * (2 : ℝ) ^ (q * k0) ≤ Kr * (2 ^ (ε : ℝ) * (n : ℝ) ^ (ε : ℝ)) :=
                    mul_le_mul_of_nonneg_left hpowqk hKr0
                _ = Kr2 * (n : ℝ) ^ (ε : ℝ) := by rw [hKr2def]; ring
            have hnn : (0 : ℝ) ≤ (n : ℝ) + 2 * H := by positivity
            have h3 := mul_le_mul_of_nonneg_left
              (show Kr * (2 : ℝ) ^ (q * k0) + 8 * cardP ≤ Kr2 * (n : ℝ) ^ (ε : ℝ) + 8 * cardP by
                linarith [hinner]) hnn
            linarith [h3]
        _ ≤ (1 + 2 * H) * (n : ℝ) * (Kr2 * (n : ℝ) ^ (ε : ℝ) + 8 * cardP)
              + 7 * (n : ℝ) ^ (1 + (ε : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right hn2H hfac0
            linarith [hmul, h1leX]
        _ = (1 + 2 * H) * (Kr2 * ((n : ℝ) * (n : ℝ) ^ (ε : ℝ)) + 8 * cardP * (n : ℝ))
              + 7 * (n : ℝ) ^ (1 + (ε : ℝ)) := by ring
        _ = (1 + 2 * H) * (Kr2 * (n : ℝ) ^ (1 + (ε : ℝ)) + 8 * cardP * (n : ℝ))
              + 7 * (n : ℝ) ^ (1 + (ε : ℝ)) := by rw [hXeq]
        _ ≤ (1 + 2 * H) * (Kr2 * (n : ℝ) ^ (1 + (ε : ℝ)) + 8 * cardP * (n : ℝ) ^ (1 + (ε : ℝ)))
              + 7 * (n : ℝ) ^ (1 + (ε : ℝ)) := by gcongr
        _ = Creal * (n : ℝ) ^ (1 + (ε : ℝ)) := by rw [hCrealdef]; ring
    -- Finally `n ≤ N` and `Creal ≤ ⌈Creal⌉₊`.
    have hnN : (n : ℝ) ≤ (N : ℝ) := by rw [hndef]; exact_mod_cast Nat.div_le_self N 7
    have hCreal0 : (0 : ℝ) ≤ Creal := by rw [hCrealdef]; positivity
    calc (final.wires : ℝ) ≤ Creal * (n : ℝ) ^ (1 + (ε : ℝ)) := hfinalR
      _ ≤ Creal * (N : ℝ) ^ (1 + (ε : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hnN (by linarith [hεR.le])) hCreal0
      _ ≤ (⌈Creal⌉₊ : ℝ) * (N : ℝ) ^ (1 + (ε : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil Creal) (by positivity)

/-! ## 4. The kernel -/

/-- **The machine-checked Allender-Koucky kernel.** The Missing Lemma —
the depth-independent `n^(1+ε)` layered-wire lower bound for the S5 word
family (`AK_criterion_L`, mirroring AK Corollary 12.1) — implies
`TC0 ≠ NC1`. Proof: if the class predicates were equal, `wordS5_mem_NC1`
would put the family in layered TC0; Theorem 11 then beats the
`n^(1+ε)` bound at the Missing Lemma's own ε, at some `N` beyond both
thresholds — contradiction. -/
theorem missingLemma_implies_TC0L_ne_NC1
    (hML : MissingLemma_L NC1.wordS5Bits) : TC0L_ne_NC1 := by
  intro hEq
  have hTC0 : InTC0_L NC1.wordS5Bits := by
    rw [hEq]; exact NC1.wordS5_mem_NC1
  obtain ⟨ε, hε, hLB⟩ := hML
  obtain ⟨d, c, N₀, hUB⟩ := thm11 hTC0 ε hε
  obtain ⟨N₁, hN₁⟩ := hLB d c
  exact hN₁ (max N₀ N₁) (le_max_right _ _) (hUB (max N₀ N₁) (le_max_left _ _))

end AKKernel
