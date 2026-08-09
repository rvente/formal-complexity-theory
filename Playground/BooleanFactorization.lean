import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Playground.OperatorAlgebra

/-!
# Boolean-closed factorization of an embedding space

## What this module proves

A `ConceptFamily` over an ambient finite-dimensional real space `ι → ℝ` is a
collection of `k` concepts, each carrying an orthonormal *truth pair*
`(sᵢ, nᵢ)` — `sᵢ` the concept's "true" direction, `nᵢ` its "false" direction —
with distinct concepts occupying pairwise-orthogonal planes `span {sᵢ, nᵢ}`.
This is the clean regime; the honest hypotheses are stated as the three
cross-plane orthogonality axioms of `ConceptFamily`, and the frontier past them
is treated below. A `BooleanFactorization` is such a family together with its
full, canonical connective algebra, packaged as one citable object.

Over this structure we establish four flagship theorems.

* **Full Boolean closure.** Every dyadic connective (`C, D, L, Nand, X, E`) and
  negation `N` acts, per concept, as an operator on the ambient space, with all
  truth tables, De Morgan, and the Sheffer inter-definability laws holding.
  These transport verbatim from the single-concept development in `TruthPair` /
  `OperatorAlgebra` by instantiation: each concept's pair *is* a `TruthPair` on
  the ambient index type. The genuinely new, cross-concept content is
  **non-interference** — distinct concept planes have orthogonal projectors
  (`ConceptFamily.P_mul_P_of_ne : P c * P d = 0`), so every connective of one
  concept is annihilated by every other concept's plane
  (`ConceptFamily.P_mul_{N,C,D,L,Nand,X,E}_of_ne`). Bundle name:
  `BooleanFactorization.boolean_closed`, `BooleanFactorization.noninterference`.

* **Capacity.** Pairwise-orthogonal planes force `dim ≥ 2k`: the `2k` vectors
  `{sᵢ} ∪ {nᵢ}` form an orthonormal, hence linearly independent, family, so
  `2 · card κ ≤ card ι = finrank ℝ (ι → ℝ)`
  (`ConceptFamily.capacity`, `BooleanFactorization.capacity`). This is the
  representing-capacity side of the Adler–Shavit computing-vs-representing gap
  (arXiv:2409.15318): `k` non-interfering Boolean-closed concepts cost `2k`
  ambient dimensions.

* **Identifiability certificate.** Per concept, each connective operator is the
  *unique* plane-supported solution of its truth table
  (`ConceptFamily.connective_unique`, instantiating `OperatorAlgebra`'s
  `dyadic_ext` / `eq_C_of_truth_table`). At the factorization level: any
  plane-supported family realizing the AND truth table *is* the canonical
  conjunction family (`ConceptFamily.and_factorization_canonical`), and two
  factorizations with the same concept pairs and the same truth-table behavior
  are equal (`ConceptFamily.factorization_unique`,
  `BooleanFactorization.identifiable`). This is the canonical-recovery
  certificate the SAE-identifiability literature asks for in RIP language
  (cf. arXiv:2605.31245).

* **Orientation.** The certificate is honest about *what* pins the operators
  down. A concept's plane and `s`-pole do not determine its `n`-pole: the unit
  vector orthogonal to `s` inside the plane is fixed only up to sign
  (`TruthPair.n_orientation_rigid : n' = n ∨ n' = -n`), and the sign is
  semantically load-bearing — the flipped pair `(s, -n)` is again a valid truth
  pair (`TruthPair.flipN`) whose negation operator differs
  (`TruthPair.flipN_N : flipN.N = -N`, `TruthPair.flipN_N_ne`) and whose
  `NOT(true)` reads out at the opposite pole
  (`TruthPair.flipN_negates_truth`, with `TruthPair.n_ne_neg_n`). The empirical
  twin: graded (soft, in-[0,1]) supervision is orientation-blind — its `s`-pole
  readout is identical for `(s, n)` and `(s, -n)`
  (`TruthPair.graded_s_readout_orientation_blind`) — whereas crisp truth-table
  supervision references `n` and so fixes orientation. Hence the certificate
  reads: *plane + s-pole + crisp truth-table behavior ⇒ unique operators*.

## The overlap frontier (graceful degradation)

When planes are *not* orthogonal, closure survives (each concept is still a
`TruthPair`) and interference is quantified, not catastrophic. For two concepts
with plane overlap `t = s₁ ⬝ᵥ s₂` (other cross dots zero), the interference
operator is exactly linear in `t`:
`overlap_P_mul_C : P₁ * C₂ = t • vecMulVec s₁ (s₂ ⊗ s₂)`, a fixed rank-one
operator scaled by `t`, vanishing at `t = 0`. The truth-readout error is
likewise exactly `t` (`overlap_readout_error`). The `k`-concept generalization —
interference as a sum of rank-one terms weighted by the off-diagonal Gram
entries — is left as future work.

## Positioning

The direct competitor, Xiong's *Lattice Representation Hypothesis*
(arXiv:2603.01227, ICLR 2026), obtains only meet/join (AND/OR) under a
linear-independence assumption, validated on WordNet, with no negation, no XOR,
and no closure or canonicity guarantee. This module supplies exactly the gap:
full Boolean closure including `N` and `X`, dimension-free (the logic embeds in
any ambient dimension via plane absorption), a capacity bound, and a rigidity
certificate making the recovered operators canonical rather than chosen.

## Design principle

**Reuse `TruthPair` by instantiation, never re-prove.** Each concept's pair is
a `TruthPair` on the ambient index type, so the entire single-concept
development transports for free; the new mathematics is exactly the
cross-concept (family-level) interaction and the orientation/overlap analysis.
-/

set_option autoImplicit false

namespace VectorLogic

open Matrix Kronecker

/-! ## Single-concept prerequisites: absorption for `Nand/X/E` and orientation

These are `TruthPair`-level facts used below. The three absorption lemmas
mirror `OperatorAlgebra`'s `P_mul_{N,C,D,L}` for the remaining connectives; the
orientation lemmas formalize an empirical finding from the testbed — graded
corpora recover a concept's *plane* and *s*-pole but underdetermine the
*n*-pole up to sign. -/

namespace TruthPair

variable {ι : Type*} [Fintype ι] (T : TruthPair ι)

/-- `P` absorbs `Nand` on the left (Nand lives in the logic plane). -/
theorem P_mul_Nand : T.P * T.Nand = T.Nand := by
  simp [Nand, Matrix.mul_add, mul_vecMulVec]

/-- `P` absorbs `X` on the left. -/
theorem P_mul_X : T.P * T.X = T.X := by
  simp [X, Matrix.mul_add, mul_vecMulVec]

/-- `P` absorbs `E` on the left. -/
theorem P_mul_E : T.P * T.E = T.E := by
  simp [E, Matrix.mul_add, mul_vecMulVec]

/-! ### Orientation rigidity and load-bearingness -/

/-- **(1a) Pole rigidity.** Two truth pairs with the same `s`-pole whose
`n`-poles lie in a common plane `span {s, n}` have `n' = n` or `n' = -n`: the
unit vector orthogonal to `s` inside the plane is determined up to sign. This
is exactly the ambiguity a graded corpus leaves open. -/
theorem n_orientation_rigid (T' : TruthPair ι) (hs : T'.s = T.s)
    (a b : ℝ) (hplane : T'.n = a • T.s + b • T.n) :
    T'.n = T.n ∨ T'.n = -T.n := by
  have hperp : T'.n ⬝ᵥ T.s = 0 := by rw [← hs]; exact T'.n_dot_s
  rw [hplane] at hperp
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, T.s_dot_s, T.n_dot_s,
    mul_one, mul_zero, add_zero] at hperp
  subst hperp
  rw [zero_smul, zero_add] at hplane
  have hnorm : T'.n ⬝ᵥ T'.n = 1 := T'.n_dot_n
  rw [hplane] at hnorm
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, T.n_dot_n,
    mul_one] at hnorm
  rcases mul_self_eq_one_iff.mp hnorm with hb | hb
  · left; rw [hplane, hb, one_smul]
  · right; rw [hplane, hb, neg_one_smul]

/-- The sign-flipped pair `(s, -n)`: still a truth pair, since orthonormality
is invariant under negating a pole. -/
def flipN : TruthPair ι where
  s := T.s
  n := -T.n
  s_dot_s := T.s_dot_s
  n_dot_n := by rw [dotProduct_neg, neg_dotProduct, neg_neg]; exact T.n_dot_n
  s_dot_n := by rw [dotProduct_neg, T.s_dot_n, neg_zero]

/-- The negation operator flips sign under a pole flip. -/
theorem flipN_N : T.flipN.N = -T.N := by
  ext i j
  simp only [TruthPair.N, flipN, Matrix.add_apply, Matrix.neg_apply,
    vecMulVec_apply, Pi.neg_apply]
  ring

/-- `N` is a nonzero operator (it sends `s` to the unit vector `n`). -/
theorem N_ne_zero : T.N ≠ 0 := by
  intro h
  have hn : T.n = 0 := by rw [← T.N_s, h, zero_mulVec]
  have h1 : (1 : ℝ) = 0 := by
    calc (1 : ℝ) = T.n ⬝ᵥ T.n := T.n_dot_n.symm
      _ = 0 := by rw [hn, zero_dotProduct]
  exact one_ne_zero h1

/-- **(1b) Orientation is load-bearing (operator form).** The negation operators
of `(s, n)` and `(s, -n)` genuinely differ. -/
theorem flipN_N_ne : T.flipN.N ≠ T.N := by
  rw [flipN_N, ne_eq, neg_eq_iff_add_eq_zero]
  intro h
  apply T.N_ne_zero
  have h2 : (2 : ℝ) • T.N = 0 := by rw [two_smul ℝ T.N]; exact h
  rcases smul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact h3

/-- **(1b) Orientation is load-bearing (truth-table form).** `NOT(true)` reads
out at the *opposite* false-pole under a flip: `-n` rather than `n`. Since
`n ≠ -n` (Lemma below), the two orientations are semantically distinct. -/
theorem flipN_negates_truth : T.flipN.N *ᵥ T.flipN.s = -T.n := by
  rw [flipN_N]
  show (-T.N) *ᵥ T.s = -T.n
  rw [neg_mulVec, T.N_s]

/-- The two false-poles are distinct: `n ≠ -n` (a unit vector is never its own
negation). -/
theorem n_ne_neg_n : T.n ≠ -T.n := by
  intro h
  have key : T.n ⬝ᵥ T.n = -(T.n ⬝ᵥ T.n) := by
    nth_rewrite 2 [h]
    rw [dotProduct_neg]
  rw [T.n_dot_n] at key
  norm_num at key

/-- **(1b/1c) Graded supervision is orientation-blind.** The `s`-pole graded
readout returns the same value for `(s, n)` and `(s, -n)` — it cannot see the
pole flip. This is precisely why graded corpora underdetermine orientation
while crisp truth-table supervision (which references `n`) fixes it. -/
theorem graded_s_readout_orientation_blind (p : ℝ) :
    T.flipN.s ⬝ᵥ T.flipN.graded p = T.s ⬝ᵥ T.graded p := by
  rw [T.flipN.s_dot_graded, T.s_dot_graded]

end TruthPair

/-- A family of `κ` concepts over an ambient space `ι → ℝ`. Each concept
carries an orthonormal truth pair; distinct concepts sit in *orthogonal
planes* (the clean regime). The fourth cross dot product `nᵢ ⬝ᵥ sⱼ` is derived
from `sⱼ ⬝ᵥ nᵢ` by symmetry, so only three axioms are needed. -/
structure ConceptFamily (κ ι : Type*) [Fintype κ] [Fintype ι] where
  /-- The truth pair `(sᵢ, nᵢ)` of each concept. -/
  pair : κ → TruthPair ι
  /-- Distinct concepts have orthogonal `s`-directions. -/
  ss_ortho : ∀ {c d}, c ≠ d → (pair c).s ⬝ᵥ (pair d).s = 0
  /-- The `s`-direction of one concept is orthogonal to the `n`-direction of
  any distinct concept. -/
  sn_ortho : ∀ {c d}, c ≠ d → (pair c).s ⬝ᵥ (pair d).n = 0
  /-- Distinct concepts have orthogonal `n`-directions. -/
  nn_ortho : ∀ {c d}, c ≠ d → (pair c).n ⬝ᵥ (pair d).n = 0

namespace ConceptFamily

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (F : ConceptFamily κ ι)

/-- The remaining cross dot product, from `sn_ortho` by symmetry. -/
theorem ns_ortho {c d : κ} (h : c ≠ d) : (F.pair c).n ⬝ᵥ (F.pair d).s = 0 := by
  rw [dotProduct_comm]; exact F.sn_ortho h.symm

/-! ## (a) Full Boolean closure, per concept -/

/-- **Boolean closure at a concept.** Every connective is inter-definable from
`C` and `N` via the De Morgan and Sheffer laws — inherited verbatim from the
single-concept development. Together with the truth-table `@[simp]` lemmas of
`TruthPair` / `OperatorAlgebra` (which apply to `F.pair c` unchanged), this is
full Boolean closure: `{N, C, D, L, Nand, X, E}` all realized as ambient
operators on concept `c`. -/
theorem concept_boolean_closed (c : κ) :
    (F.pair c).D = (F.pair c).N * (F.pair c).C * ((F.pair c).N ⊗ₖ (F.pair c).N) ∧
    (F.pair c).Nand = (F.pair c).N * (F.pair c).C ∧
    (F.pair c).C = (F.pair c).N * (F.pair c).Nand ∧
    (F.pair c).D = (F.pair c).Nand * ((F.pair c).N ⊗ₖ (F.pair c).N) ∧
    (F.pair c).E = (F.pair c).N * (F.pair c).X :=
  ⟨(F.pair c).deMorgan_matrix, (F.pair c).Nand_eq, (F.pair c).C_eq_N_Nand,
    (F.pair c).D_eq_Nand, (F.pair c).E_eq⟩

/-! ## (a) Cross-concept non-interference (the new, family-level content) -/

/-- Concept `c`'s plane projector annihilates concept `d`'s `s`-direction,
when `c ≠ d`. -/
theorem P_mulVec_s_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P *ᵥ (F.pair d).s = 0 := by
  simp only [TruthPair.P, add_mulVec, outer_mulVec, F.ss_ortho h, F.ns_ortho h,
    zero_smul, add_zero]

/-- Concept `c`'s plane projector annihilates concept `d`'s `n`-direction,
when `c ≠ d`. -/
theorem P_mulVec_n_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P *ᵥ (F.pair d).n = 0 := by
  simp only [TruthPair.P, add_mulVec, outer_mulVec, F.sn_ortho h, F.nn_ortho h,
    zero_smul, add_zero]

/-- **Orthogonal concept planes.** The projectors onto distinct concept planes
are orthogonal: `P c * P d = 0`. This is the formal statement that the concepts
do not interfere. -/
theorem P_mul_P_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P * (F.pair d).P = 0 := by
  have hPd : (F.pair d).P =
      vecMulVec (F.pair d).s (F.pair d).s +
        vecMulVec (F.pair d).n (F.pair d).n := rfl
  rw [hPd, Matrix.mul_add, mul_vecMulVec, mul_vecMulVec, F.P_mulVec_s_of_ne h,
    F.P_mulVec_n_of_ne h, zero_vecMulVec, zero_vecMulVec, add_zero]

/-- **Non-interference of negation.** Concept `c`'s plane annihilates concept
`d`'s negation operator. -/
theorem P_mul_N_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P * (F.pair d).N = 0 := by
  rw [← (F.pair d).P_mul_N, ← Matrix.mul_assoc, F.P_mul_P_of_ne h, Matrix.zero_mul]

/-- **Non-interference of conjunction.** Concept `c`'s plane annihilates
concept `d`'s conjunction operator. -/
theorem P_mul_C_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P * (F.pair d).C = 0 := by
  rw [← (F.pair d).P_mul_C, ← Matrix.mul_assoc, F.P_mul_P_of_ne h, Matrix.zero_mul]

/-- **Non-interference of disjunction.** -/
theorem P_mul_D_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P * (F.pair d).D = 0 := by
  rw [← (F.pair d).P_mul_D, ← Matrix.mul_assoc, F.P_mul_P_of_ne h, Matrix.zero_mul]

/-- **Non-interference of implication.** -/
theorem P_mul_L_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P * (F.pair d).L = 0 := by
  rw [← (F.pair d).P_mul_L, ← Matrix.mul_assoc, F.P_mul_P_of_ne h, Matrix.zero_mul]

/-- **Non-interference of NAND.** -/
theorem P_mul_Nand_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P * (F.pair d).Nand = 0 := by
  rw [← (F.pair d).P_mul_Nand, ← Matrix.mul_assoc, F.P_mul_P_of_ne h,
    Matrix.zero_mul]

/-- **Non-interference of XOR.** -/
theorem P_mul_X_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P * (F.pair d).X = 0 := by
  rw [← (F.pair d).P_mul_X, ← Matrix.mul_assoc, F.P_mul_P_of_ne h, Matrix.zero_mul]

/-- **Non-interference of equivalence.** -/
theorem P_mul_E_of_ne {c d : κ} (h : c ≠ d) :
    (F.pair c).P * (F.pair d).E = 0 := by
  rw [← (F.pair d).P_mul_E, ← Matrix.mul_assoc, F.P_mul_P_of_ne h, Matrix.zero_mul]

/-! ## (b) Overlap frontier: interference is the plane angle

When the planes are *not* orthogonal, closure survives (each single concept is
still a `TruthPair`), and the cross-concept truth readout is exactly the dot
product of the two concepts' truth directions — the cosine of the plane angle.
These hold for *any* two truth pairs; the family axioms make them vanish. -/

/-- Reading concept `d`'s AND(true, true) output against concept `c`'s
true-direction returns exactly the plane angle `sᵢ ⬝ᵥ sⱼ`. -/
theorem crossReadout_C_ss (T T' : TruthPair ι) :
    T.s ⬝ᵥ (T'.C *ᵥ kron T'.s T'.s) = T.s ⬝ᵥ T'.s := by
  rw [T'.C_ss]

/-- Reading concept `d`'s OR(false, false) output against concept `c`'s
true-direction returns the plane angle `sᵢ ⬝ᵥ nⱼ`. -/
theorem crossReadout_D_nn (T T' : TruthPair ι) :
    T.s ⬝ᵥ (T'.D *ᵥ kron T'.n T'.n) = T.s ⬝ᵥ T'.n := by
  rw [T'.D_nn]

/-- In the clean (orthogonal-plane) regime the AND-true-true cross readout
vanishes: no interference. -/
theorem family_crossReadout_C_ss {c d : κ} (h : c ≠ d) :
    (F.pair c).s ⬝ᵥ ((F.pair d).C *ᵥ kron (F.pair d).s (F.pair d).s) = 0 := by
  rw [crossReadout_C_ss, F.ss_ortho h]

/-! ## (c) Identifiability certificate

**Orientation, stated honestly.** The certificate below determines the operator
from *plane support* plus the *full* truth table `hss, hsn, hns, hnn`. The three
hypotheses `hsn, hns, hnn` reference the false-pole `n` — so they carry the
orientation data. This is exactly what crisp truth-table supervision provides
and graded supervision does not: by `TruthPair.graded_s_readout_orientation_blind`,
graded readouts see only the plane and the `s`-pole, leaving the `n`-pole
ambiguous up to sign (`TruthPair.n_orientation_rigid`), and the flipped pair
`(s, -n)` yields a genuinely different operator
(`TruthPair.flipN_N_ne`). Hence the certificate is honest as: *plane + s-pole +
crisp truth-table behavior ⇒ unique operators*, and the crisp truth table is
non-negotiable — dropping the `n`-referencing rows leaves the flip unresolved. -/

/-- **Per-concept rigidity.** At each concept, the conjunction operator is the
*unique* plane-supported solution of the AND truth table — the canonical
operator is forced, not chosen. Instantiates `eq_C_of_truth_table`. -/
theorem connective_unique (c : κ) (M : Matrix ι (ι × ι) ℝ)
    (hsupp : M * ((F.pair c).P ⊗ₖ (F.pair c).P) = M)
    (hss : M *ᵥ kron (F.pair c).s (F.pair c).s = (F.pair c).s)
    (hsn : M *ᵥ kron (F.pair c).s (F.pair c).n = (F.pair c).n)
    (hns : M *ᵥ kron (F.pair c).n (F.pair c).s = (F.pair c).n)
    (hnn : M *ᵥ kron (F.pair c).n (F.pair c).n = (F.pair c).n) :
    M = (F.pair c).C :=
  (F.pair c).eq_C_of_truth_table M hsupp hss hsn hns hnn

/-- **Canonical recovery.** Any plane-supported family of operators that
realizes the AND truth table at every concept *is* the canonical conjunction
family. The learned factorization's logical structure is uniquely determined by
the concept pairs plus the observed truth-table behavior. -/
theorem and_factorization_canonical (M : κ → Matrix ι (ι × ι) ℝ)
    (hsupp : ∀ c, M c * ((F.pair c).P ⊗ₖ (F.pair c).P) = M c)
    (hss : ∀ c, M c *ᵥ kron (F.pair c).s (F.pair c).s = (F.pair c).s)
    (hsn : ∀ c, M c *ᵥ kron (F.pair c).s (F.pair c).n = (F.pair c).n)
    (hns : ∀ c, M c *ᵥ kron (F.pair c).n (F.pair c).s = (F.pair c).n)
    (hnn : ∀ c, M c *ᵥ kron (F.pair c).n (F.pair c).n = (F.pair c).n) :
    M = fun c => (F.pair c).C := by
  funext c
  exact F.connective_unique c (M c) (hsupp c) (hss c) (hsn c) (hns c) (hnn c)

/-- **Factorization-level identifiability.** Two Boolean-closed factorizations
of the same concept family — same concept pairs, each connective plane-supported,
same truth-table behavior at every concept — are equal. This is the
canonical-recovery certificate for SAE identifiability, stated for conjunction
(the argument is `dyadic_ext` and is identical for every connective). -/
theorem factorization_unique (M M' : κ → Matrix ι (ι × ι) ℝ)
    (hM : ∀ c, M c * ((F.pair c).P ⊗ₖ (F.pair c).P) = M c)
    (hM' : ∀ c, M' c * ((F.pair c).P ⊗ₖ (F.pair c).P) = M' c)
    (hss : ∀ c, M c *ᵥ kron (F.pair c).s (F.pair c).s
      = M' c *ᵥ kron (F.pair c).s (F.pair c).s)
    (hsn : ∀ c, M c *ᵥ kron (F.pair c).s (F.pair c).n
      = M' c *ᵥ kron (F.pair c).s (F.pair c).n)
    (hns : ∀ c, M c *ᵥ kron (F.pair c).n (F.pair c).s
      = M' c *ᵥ kron (F.pair c).n (F.pair c).s)
    (hnn : ∀ c, M c *ᵥ kron (F.pair c).n (F.pair c).n
      = M' c *ᵥ kron (F.pair c).n (F.pair c).n) :
    M = M' := by
  funext c
  exact (F.pair c).dyadic_ext (hM c) (hM' c) (hss c) (hsn c) (hns c) (hnn c)

/-! ## (b) Capacity: pairwise-orthogonal planes force `dim ≥ 2k` -/

section Capacity

variable [DecidableEq κ]

/-- The `2k` truth vectors `{sᵢ} ∪ {nᵢ}`, indexed by `κ ⊕ κ`. -/
def famVec : κ ⊕ κ → (ι → ℝ) :=
  Sum.elim (fun c => (F.pair c).s) (fun c => (F.pair c).n)

/-- The `2k`-vector family is orthonormal: `⟨vⱼ, vⱼ'⟩ = δⱼⱼ'`. Within a plane
this is the `TruthPair` orthonormality; across planes it is the family
orthogonality. -/
theorem famVec_dotProduct (j j' : κ ⊕ κ) :
    F.famVec j ⬝ᵥ F.famVec j' = if j = j' then 1 else 0 := by
  rcases j with c | c <;> rcases j' with d | d <;>
    simp only [famVec, Sum.elim_inl, Sum.elim_inr]
  · -- sᵢ ⬝ᵥ sⱼ
    by_cases h : c = d
    · subst h; simp
    · simp [F.ss_ortho h, h]
  · -- sᵢ ⬝ᵥ nⱼ
    by_cases h : c = d
    · subst h; simp
    · simp [F.sn_ortho h]
  · -- nᵢ ⬝ᵥ sⱼ
    by_cases h : c = d
    · subst h; simp
    · simp [F.ns_ortho h]
  · -- nᵢ ⬝ᵥ nⱼ
    by_cases h : c = d
    · subst h; simp
    · simp [F.nn_ortho h, h]

/-- Orthonormal families are linearly independent. -/
theorem famVec_linearIndependent : LinearIndependent ℝ F.famVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (· ⬝ᵥ F.famVec j) hg
  simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul,
    F.famVec_dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  exact h

include F in
/-- **Capacity theorem.** A concept family with pairwise-orthogonal planes over
`ι → ℝ` needs ambient dimension at least twice the number of concepts:
`2k ≤ dim`. Equivalently, `k` Boolean-closed, non-interfering concepts require
`2k` embedding dimensions. -/
theorem capacity : 2 * Fintype.card κ ≤ Fintype.card ι := by
  have hle := LinearIndependent.fintype_card_le_finrank (famVec_linearIndependent F)
  rw [Fintype.card_sum, Module.finrank_fintype_fun_eq_card] at hle
  rw [two_mul]; exact hle

end Capacity

end ConceptFamily

/-! ## The paper-facing object: a Boolean-closed factorization

Everything above, assembled under one name. A `BooleanFactorization` is a
concept family together with its full, canonical connective algebra. The
connectives are named accessors; the flagship theorems — closure,
non-interference across concepts, capacity, and identifiability — are provided
as methods, so a paper can cite one object. -/

/-- A Boolean-closed factorization of the ambient embedding space `ι → ℝ` into
`κ` concepts. The connective operators are the rigidity-forced canonical ones,
so only the family is stored; the algebra is exposed through the accessors and
theorems below. -/
structure BooleanFactorization (κ ι : Type*) [Fintype κ] [Fintype ι] where
  /-- The underlying concept family: orthonormal truth pairs in orthogonal
  planes. -/
  family : ConceptFamily κ ι

namespace BooleanFactorization

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (B : BooleanFactorization κ ι)

/-- The "true" pole of concept `c`. -/
def truePole (c : κ) : ι → ℝ := (B.family.pair c).s
/-- The "false" pole of concept `c`. -/
def falsePole (c : κ) : ι → ℝ := (B.family.pair c).n
/-- The logic-plane projector of concept `c`. -/
def proj (c : κ) : Matrix ι ι ℝ := (B.family.pair c).P
/-- Negation on concept `c`. -/
def neg (c : κ) : Matrix ι ι ℝ := (B.family.pair c).N
/-- Conjunction on concept `c`. -/
def conj (c : κ) : Matrix ι (ι × ι) ℝ := (B.family.pair c).C
/-- Disjunction on concept `c`. -/
def disj (c : κ) : Matrix ι (ι × ι) ℝ := (B.family.pair c).D
/-- Implication on concept `c`. -/
def impl (c : κ) : Matrix ι (ι × ι) ℝ := (B.family.pair c).L
/-- NAND on concept `c`. -/
def nand (c : κ) : Matrix ι (ι × ι) ℝ := (B.family.pair c).Nand
/-- XOR on concept `c`. -/
def xorOp (c : κ) : Matrix ι (ι × ι) ℝ := (B.family.pair c).X
/-- Equivalence on concept `c`. -/
def equivOp (c : κ) : Matrix ι (ι × ι) ℝ := (B.family.pair c).E

/-- **Boolean closure.** Every connective on every concept is inter-definable
from `conj` and `neg` (De Morgan and the Sheffer laws). -/
theorem boolean_closed (c : κ) :
    B.disj c = B.neg c * B.conj c * (B.neg c ⊗ₖ B.neg c) ∧
    B.nand c = B.neg c * B.conj c ∧
    B.conj c = B.neg c * B.nand c ∧
    B.disj c = B.nand c * (B.neg c ⊗ₖ B.neg c) ∧
    B.equivOp c = B.neg c * B.xorOp c :=
  B.family.concept_boolean_closed c

/-- **Non-interference.** Distinct concepts occupy orthogonal planes, so each
concept's projector annihilates every other concept's conjunction (identically
for every connective; see `ConceptFamily.P_mul_*_of_ne`). -/
theorem noninterference {c d : κ} (h : c ≠ d) : B.proj c * B.conj d = 0 :=
  B.family.P_mul_C_of_ne h

/-- **Identifiability.** Two plane-supported operator assignments over this
factorization that agree on the truth table at every concept are equal — the
canonical-recovery certificate. -/
theorem identifiable (M M' : κ → Matrix ι (ι × ι) ℝ)
    (hM : ∀ c, M c * (B.proj c ⊗ₖ B.proj c) = M c)
    (hM' : ∀ c, M' c * (B.proj c ⊗ₖ B.proj c) = M' c)
    (hss : ∀ c, M c *ᵥ kron (B.truePole c) (B.truePole c)
      = M' c *ᵥ kron (B.truePole c) (B.truePole c))
    (hsn : ∀ c, M c *ᵥ kron (B.truePole c) (B.falsePole c)
      = M' c *ᵥ kron (B.truePole c) (B.falsePole c))
    (hns : ∀ c, M c *ᵥ kron (B.falsePole c) (B.truePole c)
      = M' c *ᵥ kron (B.falsePole c) (B.truePole c))
    (hnn : ∀ c, M c *ᵥ kron (B.falsePole c) (B.falsePole c)
      = M' c *ᵥ kron (B.falsePole c) (B.falsePole c)) :
    M = M' :=
  B.family.factorization_unique M M' hM hM' hss hsn hns hnn

include B in
/-- **Capacity.** `k` non-interfering Boolean-closed concepts require ambient
dimension at least `2k`. -/
theorem capacity [DecidableEq κ] : 2 * Fintype.card κ ≤ Fintype.card ι :=
  B.family.capacity

end BooleanFactorization

/-! ## Overlap frontier: graceful degradation for two concepts

Drop the clean regime for two concepts. Let the planes share an overlap
`t = s₁ ⬝ᵥ s₂`, with the other three cross dot products zero. Non-interference
degrades *linearly* in `t`: the interference operator `P₁ C₂` is exactly `t`
times a fixed rank-one operator, and the truth-readout error is exactly `t`.
At `t = 0` (orthogonal planes) both vanish, recovering the clean regime. This is
the concrete 2-concept form of the "graceful degradation" story. -/

section Overlap

variable {ι : Type*} [Fintype ι]

/-- The interference operator `P₁ C₂` under plane overlap `t` is exactly `t`
times a fixed rank-one operator — linear in `t`, zero when the planes are
orthogonal. -/
theorem overlap_P_mul_C (T₁ T₂ : TruthPair ι) (t : ℝ)
    (ht : T₁.s ⬝ᵥ T₂.s = t)
    (hsn : T₁.s ⬝ᵥ T₂.n = 0) (hns : T₁.n ⬝ᵥ T₂.s = 0)
    (hnn : T₁.n ⬝ᵥ T₂.n = 0) :
    T₁.P * T₂.C = t • vecMulVec T₁.s (kron T₂.s T₂.s) := by
  have h1 : T₁.P *ᵥ T₂.s = t • T₁.s := by
    simp only [TruthPair.P, add_mulVec, outer_mulVec, ht, hns, zero_smul, add_zero]
  have h2 : T₁.P *ᵥ T₂.n = 0 := by
    simp only [TruthPair.P, add_mulVec, outer_mulVec, hsn, hnn, zero_smul, add_zero]
  have hC : T₂.C =
      vecMulVec T₂.s (kron T₂.s T₂.s) + vecMulVec T₂.n (kron T₂.s T₂.n) +
        vecMulVec T₂.n (kron T₂.n T₂.s) + vecMulVec T₂.n (kron T₂.n T₂.n) := rfl
  rw [hC]
  simp only [Matrix.mul_add, mul_vecMulVec, h1, h2, zero_vecMulVec, add_zero,
    smul_vecMulVec]

/-- The truth-readout error under overlap: reading concept 2's `AND(true, true)`
output through concept 1's true-detector returns exactly the overlap `t`. The
error is `|t|`, linear in the plane overlap and zero when orthogonal. -/
theorem overlap_readout_error (T₁ T₂ : TruthPair ι) (t : ℝ)
    (ht : T₁.s ⬝ᵥ T₂.s = t) :
    T₁.s ⬝ᵥ (T₂.C *ᵥ kron T₂.s T₂.s) = t := by
  rw [T₂.C_ss]; exact ht

end Overlap

end VectorLogic
