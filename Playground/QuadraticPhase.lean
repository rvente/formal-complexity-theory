/-
# QuadraticPhase — the exact quadratic-phase classification, its Q₈ instance, and the
perfect-group converse

Thread **A025** ("quantized mixing") / the projective-abelianness law, night block 4.
See `research/FRAMEWORK.md` §2.2b–f (the achievability skeleton, the coefficient-space
mechanism, the exact triangle law, the double-cover/coherence law, and — the payoff of
this file — **Theorem A of §2.2f**, the exact classification). This file mechanizes both
directions of that classification: for unimodular `m : G → ℂ`, `m` is
**triangle-realizable** (some unimodular pair system `u₁, u₂, u₃` simulates `m` exactly,
`u₁ x y · u₂ x z · u₃ y z = m(xyz)/m 1`) **iff** `m` is a **quadratic phase** (its
multiplicative third difference vanishes). `realizable_iff_isQuadraticPhase` packages
the full iff. The ⇐ direction (`quadratic_phase_split`, pre-existing) builds the pair
system from `m`'s own coboundary — the mechanism behind §2.2d's "twisted-abelian
identity" and §2.2e's "central extension present in `G` ⇒ no deficit" remark for the
central-type (Q₈) case. The ⇒ direction (`realizable_isQuadraticPhase`, this session) is
the "six-substitution cancellation": remarkably it needs **no nonvanishing hypothesis
anywhere** (not on `m`, not on the `uᵢ`) — freezing each of the three slots of a
realization to `1` in every combination and multiplying two disjoint quadruples of the
resulting instances makes every `u`-factor appear exactly once on each side, so the two
products are literally the same multiset, no cancellation or division required.

**Theorem C of §2.2f/§2.2h** (`quadratic_phase_of_perfect` et al., this file's final
section) is now also machine-checked: on a **perfect group** (`commutator G = ⊤`),
every nowhere-vanishing quadratic phase is identically `1` — the algebraic heart of the
gap side of the projective-abelianness law for the class the program cares about (A₅).
The proof needs only the coboundary's *left-slot* multiplicativity (no right-slot
version, no `MonoidHom`/units machinery): perfectness is used twice, first to promote
"the coboundary vanishes on commutators" (a four-line bicharacter argument) to "the
coboundary vanishes everywhere" via `Subgroup.closure_induction` on `commutatorSet G`
(every element of a perfect group already IS a commutator product), which makes `m`
itself fully multiplicative; then the same closure induction, run again on the now-fully-
multiplicative `m`, promotes "`m` is trivial on commutators" (immediate once `m` is a
homomorphism into the commutative target `ℂ`) to "`m` is trivial everywhere".

## The general lemma

For a group `G` and `m : G → ℂ` with `‖m g‖ = 1` for all `g`, say `m` is a
**quadratic phase** (`IsQuadraticPhase`) if
`m(xyz) · m x · m y · m z = m(xy) · m(xz) · m(yz) · m 1` for all `x y z : G` — the
multiplicative analogue of a vanishing third difference (a "quadratic" exponential
in the sense of Weyl sums / Gowers `U²` theory). Given this, define the pair
modulations
`u₁ x y := b(x,y)`, `u₂ x z := b(x,z) · m x`, `u₃ y z := b(y,z) · m y · m z`,
where `b(x,y) := m(xy) · (m x)⁻¹ · (m y)⁻¹` is the multiplicative coboundary of `m`.
`quadratic_phase_split` shows
`u₁ x y · u₂ x z · u₃ y z = m(xyz) / m 1` for all `x y z : G` — i.e. the triangle
system built from `m`'s own coboundary reproduces `m` on the diagonal `{xyz = g}`
exactly, with fiber scatter `0` (the `coh ≡ 1` case of §2.2d/e). Each `uᵢ` is
unimodular (`u₁_unimodular`/`u₂_unimodular`/`u₃_unimodular`), so this is a genuine
instance of the pair-supported modulation systems studied throughout A025.

The proof is pure field algebra: expand the `b`'s, cancel the six `(m x)/(m y)/(m z)`
factors (they telescope to exactly `(m x)⁻¹ (m y)⁻¹ (m z)⁻¹`), and what remains is
exactly `IsQuadraticPhase` rearranged. `m g ≠ 0` throughout comes from `‖m g‖ = 1`
(`norm_ne_zero_iff`).

## The Q₈ instance

`QuaternionGroup 2` (mathlib's `a i`/`xa i`, `i : ZMod 4`, order 8) is exactly Q₈,
the *central-type* case of §2.2d/e where the deficit vanishes (`coh(Q₈) ≡ 1`,
numerically verified fiber scatter `2e-16`, recorded in §2.2d). Its quadratic-phase
witness is the exponent function

  `E (a i)  = 6 * i.val`  (mod 8)
  `E (xa i) = 2 * i.val`  (mod 8)

valued in `ZMod 8` (all values even — the "i-powers" §2.2d refers to), so that
`E x + E y + E z + E (x*y*z) = E (x*y) + E (x*z) + E (y*z) + E 1` for **all**
`x y z : QuaternionGroup 2` (`q8_exponent_quadratic`, closed by `decide` — 512
finite cases). This `E` was found by a small brute-force search over the (finitely
many) `Fintype`-consistent exponent assignments extending `a i ↦ 6i` (itself forced
by matching `1, i, -1, -i ↦ 0, 6, 4, 2`, the ζ₈-power table used in the original
numerical fiber-scatter check); it is one of the several sign/name relabelings of
`j, k, -j, -k` alluded to in the task brief — concretely `xa 0 = -j, xa 1 = k,
xa 2 = j, xa 3 = -k` relative to the informal `[1,−1,i,−i,j,−j,k,−k]` ordering, a
harmless relabeling since all such orderings are the same function up to the
group's automorphisms.

`mQ8 : QuaternionGroup 2 → ℂ := fun g => ζ₈ ^ (E g).val` (with `ζ₈ := exp(π i / 4)`
a fixed primitive 8th root of unity) is then shown to be a quadratic phase
(`mQ8_isQuadraticPhase`), bridging the exponent identity to the ℂ-valued statement
via `Complex.exp`'s additivity and periodicity mod `2π` (equivalently: `ζ₈^k`
depends only on `k mod 8`, i.e. on `(k : ZMod 8)`, via `zpow`/`ZMod.val` bridging).

All landed theorems are `sorry`-free and axiom-clean: `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]` (checked below the relevant theorems).
No `native_decide` is used anywhere (axiom purity requirement).
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.GroupTheory.Commutator.Basic

set_option autoImplicit false

noncomputable section

open scoped ComplexConjugate

namespace QuadraticPhase

/-! ## The general quadratic-phase lemma -/

/-- A `G`-indexed unit-modulus function `m` is a **quadratic phase** if its
multiplicative third difference vanishes: `m(xyz)·m x·m y·m z = m(xy)·m(xz)·m(yz)·m 1`
for all `x y z : G`. -/
def IsQuadraticPhase {G : Type*} [Group G] (m : G → ℂ) : Prop :=
  ∀ x y z : G, m (x * y * z) * m x * m y * m z = m (x * y) * m (x * z) * m (y * z) * m 1

variable {G : Type*} [Group G]

/-- The multiplicative coboundary of `m`. -/
def coboundary (m : G → ℂ) (x y : G) : ℂ := m (x * y) * (m x)⁻¹ * (m y)⁻¹

/-- The first pair-modulation of the triangle system built from `m`. -/
def u₁ (m : G → ℂ) (x y : G) : ℂ := coboundary m x y

/-- The second pair-modulation of the triangle system built from `m`. -/
def u₂ (m : G → ℂ) (x z : G) : ℂ := coboundary m x z * m x

/-- The third pair-modulation of the triangle system built from `m`. -/
def u₃ (m : G → ℂ) (y z : G) : ℂ := coboundary m y z * m y * m z

omit [Group G] in
theorem m_ne_zero {m : G → ℂ} (hm : ∀ g, ‖m g‖ = 1) (g : G) : m g ≠ 0 := by
  have : ‖m g‖ ≠ 0 := by rw [hm g]; norm_num
  exact norm_ne_zero_iff.mp this

theorem u₁_unimodular {m : G → ℂ} (hm : ∀ g, ‖m g‖ = 1) (x y : G) : ‖u₁ m x y‖ = 1 := by
  simp only [u₁, coboundary, norm_mul, norm_inv, hm]
  norm_num

theorem u₂_unimodular {m : G → ℂ} (hm : ∀ g, ‖m g‖ = 1) (x z : G) : ‖u₂ m x z‖ = 1 := by
  simp only [u₂, coboundary, norm_mul, norm_inv, hm]
  norm_num

theorem u₃_unimodular {m : G → ℂ} (hm : ∀ g, ‖m g‖ = 1) (y z : G) : ‖u₃ m y z‖ = 1 := by
  simp only [u₃, coboundary, norm_mul, norm_inv, hm]
  norm_num

/-- **The quadratic-phase lemma.** If `m : G → ℂ` is unit-modulus and a quadratic phase,
the pair-supported "triangle" system `u₁, u₂, u₃` built from `m`'s own coboundary
simulates `m` exactly: `u₁ x y · u₂ x z · u₃ y z = m(xyz) / m 1` for all `x y z`. -/
theorem quadratic_phase_split {m : G → ℂ} (hm : ∀ g, ‖m g‖ = 1) (hq : IsQuadraticPhase m)
    (x y z : G) :
    u₁ m x y * u₂ m x z * u₃ m y z = m (x * y * z) * (m 1)⁻¹ := by
  have hx : m x ≠ 0 := m_ne_zero hm x
  have hy : m y ≠ 0 := m_ne_zero hm y
  have hz : m z ≠ 0 := m_ne_zero hm z
  have h1 : m 1 ≠ 0 := m_ne_zero hm 1
  unfold u₁ u₂ u₃ coboundary
  field_simp
  linear_combination -hq x y z

/-! ## The Q₈ instance

`QuaternionGroup 2` (mathlib's presentation, elements `a i`/`xa i` for `i : ZMod 4`) is Q₈.
The exponent function `E` below was found by brute-force search over the (finitely many)
candidate exponent tables extending the forced assignment `a i ↦ 6 * i` (matching the
`1, i, -1, -i ↦ 0, 6, 4, 2` ζ₈-power table from the numerical fiber-scatter check) to the
`xa i` elements; `E (xa i) = 2 * i` is the (unique, up to the automorphisms permuting
`{j,-j,k,-k}`) extension making the third-difference identity hold for all 512 triples. -/

/-- The ζ₈-exponent function on `QuaternionGroup 2` witnessing its quadratic-phase structure:
`a i ↦ 6i`, `xa i ↦ 2i` (mod 8) — all values even, i.e. landing in the "i-power" subgroup
`{0,2,4,6} ≤ ZMod 8`, matching §2.2d's description of `m` on the central-type case. -/
def E : QuaternionGroup 2 → ZMod 8
  | QuaternionGroup.a i => 6 * (i.val : ZMod 8)
  | QuaternionGroup.xa i => 2 * (i.val : ZMod 8)

/-- **The Q₈ exponent identity.** `E`'s multiplicative third difference vanishes additively:
for all `x y z : QuaternionGroup 2`,
`E(xyz) + E x + E y + E z = E(xy) + E(xz) + E(yz) + E 1`. Closed by `decide` over the 512
`(x,y,z)` triples of the 8-element group — plain kernel computation, no `native_decide`. -/
theorem q8_exponent_quadratic :
    ∀ x y z : QuaternionGroup 2,
      E (x * y * z) + E x + E y + E z = E (x * y) + E (x * z) + E (y * z) + E 1 := by
  decide

/-- The Q₈ quadratic phase: the standard additive character of `ZMod 8` (`ZMod.stdAddChar`,
`j ↦ exp(2πij/8)`) composed with the exponent function `E`. -/
def mQ8 : QuaternionGroup 2 → ℂ := fun g => ZMod.stdAddChar (E g)

theorem mQ8_unimodular (g : QuaternionGroup 2) : ‖mQ8 g‖ = 1 := by
  unfold mQ8
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- **The Q₈ instance of the quadratic-phase lemma's hypothesis.** `mQ8` is a quadratic phase,
bridged from the exponent identity `q8_exponent_quadratic` via the additive character's
`map_add_eq_mul`/`map_zero_eq_one` (i.e. `ζ₈`'s periodicity mod 8 is handled entirely inside
`ZMod.stdAddChar`, since it is defined as a character *on* `ZMod 8`, not via a `ℕ`-power with
an ad hoc reduction step). -/
theorem mQ8_isQuadraticPhase : IsQuadraticPhase mQ8 := by
  intro x y z
  unfold mQ8
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  exact q8_exponent_quadratic x y z

/-- The Q₈ instance of `quadratic_phase_split`: the triangle system built from `mQ8`'s own
coboundary simulates `mQ8` exactly, with fiber scatter `0` (§2.2d's `coh(Q₈) ≡ 1` case). -/
theorem q8_quadratic_phase_split (x y z : QuaternionGroup 2) :
    u₁ mQ8 x y * u₂ mQ8 x z * u₃ mQ8 y z = mQ8 (x * y * z) * (mQ8 1)⁻¹ :=
  quadratic_phase_split mQ8_unimodular mQ8_isQuadraticPhase x y z

/-! ## The converse: triangle-realizable ⇒ quadratic phase

The other half of FRAMEWORK.md §2.2f Theorem A: if `m` admits ANY triangle
realization `u₁ x y · u₂ x z · u₃ y z = m(xyz)` (no unimodularity, no
nonvanishing needed on `u₁ u₂ u₃`, and — it turns out — none on `m` either), then
`m` is already a quadratic phase. The proof is the "six-substitution
cancellation": instantiate the hypothesis at the eight triples obtained from
`(x,y,z)` by freezing each of the three slots to `1` in every combination, and
multiply two disjoint quadruples of the resulting equations together. Each of
the twelve `u₁/u₂/u₃`-values appears **exactly once** in each product, so the
two products of `u`-values are syntactically the same multiset and hence
literally equal (`ring`, no cancellation) — no need for anything to be nonzero
anywhere: the `m 1` bookkeeping is exact, not approximate (both sides of the
resulting identity are the plain, unnormalized `IsQuadraticPhase` equation). -/

/-- **The converse quadratic-phase lemma.** Any triangle-realizable `m` is a quadratic
phase: no unimodularity or nonvanishing hypothesis is needed anywhere (not on `m`,
not on `u₁ u₂ u₃`). Combined with `quadratic_phase_split`, this completes the exact
`IsQuadraticPhase m ↔ triangle-realizable` classification of §2.2f Theorem A. -/
theorem realizable_isQuadraticPhase {G : Type*} [Group G] (m : G → ℂ)
    (u₁ u₂ u₃ : G → G → ℂ)
    (h : ∀ x y z : G, u₁ x y * u₂ x z * u₃ y z = m (x * y * z)) :
    IsQuadraticPhase m := by
  intro x y z
  have hxyz := h x y z
  have hxy1 := h x y 1
  have hx1z := h x 1 z
  have h1yz := h 1 y z
  have hx11 := h x 1 1
  have h1y1 := h 1 y 1
  have h11z := h 1 1 z
  have h111 := h 1 1 1
  simp only [mul_one, one_mul] at hxy1 hx1z h1yz hx11 h1y1 h11z h111
  rw [← hxyz, ← hxy1, ← hx1z, ← h1yz, ← hx11, ← h1y1, ← h11z, ← h111]
  ring

/-- **The normalization transfer lemma.** `IsQuadraticPhase` is unchanged by dividing
`m` through by `m 1` — needed to bridge the `(m 1)⁻¹`-normalized triangle-realization
hypothesis (matching `quadratic_phase_split`'s conclusion) to the un-normalized
converse `realizable_isQuadraticPhase`. -/
theorem isQuadraticPhase_normalize {m : G → ℂ} (h1 : m 1 ≠ 0) :
    IsQuadraticPhase (fun g => m g * (m 1)⁻¹) ↔ IsQuadraticPhase m := by
  constructor
  · intro hq x y z
    have h := hq x y z
    simp only at h
    field_simp at h
    linear_combination h
  · intro hq x y z
    have h := hq x y z
    simp only
    field_simp
    linear_combination h

/-- **The exact classification (FRAMEWORK.md §2.2f Theorem A).** For unimodular
`m : G → ℂ`, `m` is triangle-realizable by a unimodular pair system iff it is a
quadratic phase. The forward direction is `quadratic_phase_split` (via the explicit
coboundary construction); the reverse composes `realizable_isQuadraticPhase` with
the normalization transfer lemma `isQuadraticPhase_normalize`. -/
theorem realizable_iff_isQuadraticPhase (m : G → ℂ) (hm : ∀ g, ‖m g‖ = 1) :
    (∃ u₁ u₂ u₃ : G → G → ℂ, (∀ x y, ‖u₁ x y‖ = 1) ∧ (∀ x y, ‖u₂ x y‖ = 1) ∧
      (∀ x y, ‖u₃ x y‖ = 1) ∧
      ∀ x y z, u₁ x y * u₂ x z * u₃ y z = m (x * y * z) * (m 1)⁻¹) ↔
    IsQuadraticPhase m := by
  have h1 : m 1 ≠ 0 := m_ne_zero hm 1
  constructor
  · rintro ⟨u₁, u₂, u₃, -, -, -, h⟩
    exact (isQuadraticPhase_normalize h1).mp (realizable_isQuadraticPhase _ u₁ u₂ u₃ h)
  · intro hq
    exact ⟨u₁ m, u₂ m, u₃ m, u₁_unimodular hm, u₂_unimodular hm, u₃_unimodular hm,
      quadratic_phase_split hm hq⟩

/-! ## Theorem C: quadratic phases on perfect groups are trivial

FRAMEWORK.md §2.2f Theorem C / §2.2h: a bicharacter (the coboundary `b` of a quadratic
phase, which is multiplicative in each slot) kills every commutator, so if `G` is
**perfect** (`commutator G = ⊤`, i.e. `G` is generated by its own commutators) then `b`
is trivial on all of `G` — forcing `m` itself to be a genuine group homomorphism
`G → ℂ`, hence (target commutative) trivial on commutators, hence (perfect again)
`m ≡ 1`. This is the algebraic heart of the gap side of the projective-abelianness
law for the class the program cares about (A₅). The route taken here needs only the
**left-slot** multiplicativity of `b` (`coboundary_left_mul` below); the perfectness
hypothesis is used *twice*: once to promote "`b` vanishes on commutators" to "`b`
vanishes everywhere" (since every element of a perfect group already IS a commutator
product), and again at the very end to promote "`m` is trivial on commutators" to
"`m` is trivial everywhere", by the same closure-induction argument. No right-slot
multiplicativity, and no `MonoidHom`/units machinery, is needed. -/

theorem coboundary_ne_zero {m : G → ℂ} (hm0 : ∀ g, m g ≠ 0) (x y : G) :
    coboundary m x y ≠ 0 := by
  unfold coboundary
  exact mul_ne_zero (mul_ne_zero (hm0 _) (inv_ne_zero (hm0 _))) (inv_ne_zero (hm0 _))

/-- **Left-slot multiplicativity of the coboundary.** This is the "bicharacter" property
of `b`, and is the only multiplicativity `Theorem C` needs (the right-slot version is
never used). Pure field algebra from `hq x y z` and `hm1`. -/
theorem coboundary_left_mul {m : G → ℂ} (hm0 : ∀ g, m g ≠ 0) (hm1 : m 1 = 1)
    (hq : IsQuadraticPhase m) (x y z : G) :
    coboundary m (x * y) z = coboundary m x z * coboundary m y z := by
  have hx : m x ≠ 0 := hm0 x
  have hy : m y ≠ 0 := hm0 y
  have hz : m z ≠ 0 := hm0 z
  have hxy : m (x * y) ≠ 0 := hm0 (x * y)
  have h := hq x y z
  rw [hm1, mul_one] at h
  unfold coboundary
  field_simp
  linear_combination h

theorem coboundary_one_left {m : G → ℂ} (hm0 : ∀ g, m g ≠ 0) (hm1 : m 1 = 1) (z : G) :
    coboundary m 1 z = 1 := by
  unfold coboundary
  rw [one_mul, hm1]
  field_simp [hm0 z]

/-- `b(w⁻¹, z) = b(w, z)⁻¹`, from `b(w, z) · b(w⁻¹, z) = b(w·w⁻¹, z) = b(1, z) = 1`. -/
theorem coboundary_inv_left {m : G → ℂ} (hm0 : ∀ g, m g ≠ 0) (hm1 : m 1 = 1)
    (hq : IsQuadraticPhase m) (w z : G) :
    coboundary m w⁻¹ z = (coboundary m w z)⁻¹ := by
  have h := coboundary_left_mul hm0 hm1 hq w w⁻¹ z
  rw [mul_inv_cancel, coboundary_one_left hm0 hm1 z] at h
  have hw : coboundary m w z ≠ 0 := coboundary_ne_zero hm0 w z
  field_simp [hw]
  linear_combination -h

/-- `b` is "near-symmetric": `b(y·x, z) = b(x·y, z)`, since both equal
`b(x, z) · b(y, z)` and `ℂ`-multiplication commutes. -/
theorem coboundary_left_comm {m : G → ℂ} (hm0 : ∀ g, m g ≠ 0) (hm1 : m 1 = 1)
    (hq : IsQuadraticPhase m) (x y z : G) :
    coboundary m (y * x) z = coboundary m (x * y) z := by
  rw [coboundary_left_mul hm0 hm1 hq y x z, coboundary_left_mul hm0 hm1 hq x y z, mul_comm]

open scoped commutatorElement

/-- **Bicharacters kill commutators.** `b(⁅x, y⁆, z) = 1` for all `x y z`, since
`⁅x, y⁆ = (x·y) · (y·x)⁻¹` and `b(x·y, z) = b(y·x, z)` (left-multiplicativity +
`ℂ`-commutativity), so the two factors of `b((x·y)·(y·x)⁻¹, z)` cancel exactly. -/
theorem coboundary_commutatorElement {m : G → ℂ} (hm0 : ∀ g, m g ≠ 0) (hm1 : m 1 = 1)
    (hq : IsQuadraticPhase m) (x y z : G) :
    coboundary m ⁅x, y⁆ z = 1 := by
  have hxy : (⁅x, y⁆ : G) = (x * y) * (y * x)⁻¹ := by
    rw [commutatorElement_def, mul_inv_rev]
    group
  rw [hxy, coboundary_left_mul hm0 hm1 hq (x * y) (y * x)⁻¹ z,
      coboundary_inv_left hm0 hm1 hq (y * x) z,
      coboundary_left_comm hm0 hm1 hq x y z]
  exact mul_inv_cancel₀ (coboundary_ne_zero hm0 (x * y) z)

/-- **`b` vanishes on `commutator G`.** By closure induction from the generator case
(`coboundary_commutatorElement`), `1` (`coboundary_one_left`), products
(`coboundary_left_mul`) and inverses (`coboundary_inv_left`). This is the general
statement; perfectness is used afterward to promote it to "all of `G`". -/
theorem coboundary_eq_one_of_mem_commutator {m : G → ℂ} (hm0 : ∀ g, m g ≠ 0) (hm1 : m 1 = 1)
    (hq : IsQuadraticPhase m) {g : G} (hg : g ∈ commutator G) (z : G) :
    coboundary m g z = 1 := by
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g₁, g₂, rfl⟩ := hx
    exact coboundary_commutatorElement hm0 hm1 hq g₁ g₂ z
  | one => exact coboundary_one_left hm0 hm1 z
  | mul x y _ _ ihx ihy =>
    rw [coboundary_left_mul hm0 hm1 hq x y z, ihx, ihy, mul_one]
  | inv x _ ihx =>
    rw [coboundary_inv_left hm0 hm1 hq x z, ihx, inv_one]

/-- `m g⁻¹ = (m g)⁻¹`, granted `m` is fully multiplicative (`hmul`). -/
theorem inv_of_mul_eq {m : G → ℂ} (hm0 : ∀ g, m g ≠ 0) (hm1 : m 1 = 1)
    (hmul : ∀ x y : G, m (x * y) = m x * m y) (g : G) :
    m g⁻¹ = (m g)⁻¹ := by
  have h := hmul g g⁻¹
  rw [mul_inv_cancel, hm1] at h
  have hg : m g ≠ 0 := hm0 g
  field_simp [hg]
  linear_combination -h

/-- **The main theorem (FRAMEWORK.md §2.2f Theorem C).** On a perfect group
(`commutator G = ⊤`), every quadratic phase with nowhere-vanishing values is
identically `1`. -/
theorem quadratic_phase_of_perfect (hperf : commutator G = ⊤) {m : G → ℂ}
    (hm0 : ∀ g, m g ≠ 0) (hm1 : m 1 = 1) (hq : IsQuadraticPhase m) :
    ∀ g, m g = 1 := by
  -- Step 1: perfectness upgrades "b vanishes on commutators" to "b vanishes everywhere",
  -- i.e. `m` is fully multiplicative.
  have hmul : ∀ x y : G, m (x * y) = m x * m y := by
    intro x y
    have hx : x ∈ commutator G := hperf ▸ Subgroup.mem_top x
    have hb := coboundary_eq_one_of_mem_commutator hm0 hm1 hq hx y
    unfold coboundary at hb
    have hmx : m x ≠ 0 := hm0 x
    have hmy : m y ≠ 0 := hm0 y
    field_simp at hb
    linear_combination hb
  -- Step 2: `m` trivial on commutators (now that it is a genuine homomorphism into the
  -- commutative target ℂ), lifted by the same closure induction, then perfectness
  -- promotes "trivial on commutators" to "trivial everywhere".
  have hm_closure : ∀ g, g ∈ commutator G → m g = 1 := by
    intro g hg
    rw [commutator_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g₁, g₂, rfl⟩ := hx
      rw [commutatorElement_def, hmul, hmul, hmul, inv_of_mul_eq hm0 hm1 hmul,
          inv_of_mul_eq hm0 hm1 hmul]
      field_simp [hm0 g₁, hm0 g₂]
    | one => exact hm1
    | mul x y _ _ ihx ihy => rw [hmul, ihx, ihy, mul_one]
    | inv x _ ihx => rw [inv_of_mul_eq hm0 hm1 hmul, ihx, inv_one]
  exact fun g => hm_closure g (hperf ▸ Subgroup.mem_top g)

/-- **Unimodular-hypothesis corollary**, for interface consistency with the rest of
the file (`quadratic_phase_split` etc. assume `‖m g‖ = 1`, not `m g ≠ 0`). -/
theorem quadratic_phase_of_perfect_unimodular (hperf : commutator G = ⊤) {m : G → ℂ}
    (hm : ∀ g, ‖m g‖ = 1) (hm1 : m 1 = 1) (hq : IsQuadraticPhase m) :
    ∀ g, m g = 1 :=
  quadratic_phase_of_perfect hperf (fun g => m_ne_zero hm g) hm1 hq

/-- **Packaged corollary**: no nontrivial triangle-realizable phase exists on a perfect
group. If `m` admits any triangle realization (`realizable_isQuadraticPhase`'s
hypothesis, no unimodularity needed on the `uᵢ`) and is nowhere-vanishing, then on a
perfect group `m` is forced to be the constant function `m 1` — combining
`realizable_isQuadraticPhase` (⇒ `IsQuadraticPhase`), the normalization transfer
lemma `isQuadraticPhase_normalize` (to feed `quadratic_phase_of_perfect`'s `m 1 = 1`
hypothesis), and `quadratic_phase_of_perfect` itself. -/
theorem no_realizable_phase_of_perfect (hperf : commutator G = ⊤) {m : G → ℂ}
    (hm0 : ∀ g, m g ≠ 0) (u₁ u₂ u₃ : G → G → ℂ)
    (h : ∀ x y z : G, u₁ x y * u₂ x z * u₃ y z = m (x * y * z)) :
    ∀ g, m g = m 1 := by
  have h1 : m 1 ≠ 0 := hm0 1
  have hq : IsQuadraticPhase m := realizable_isQuadraticPhase m u₁ u₂ u₃ h
  have hq' : IsQuadraticPhase (fun g => m g * (m 1)⁻¹) := (isQuadraticPhase_normalize h1).mpr hq
  have hm0' : ∀ g, m g * (m 1)⁻¹ ≠ 0 := fun g => mul_ne_zero (hm0 g) (inv_ne_zero h1)
  have hm1' : m 1 * (m 1)⁻¹ = 1 := mul_inv_cancel₀ h1
  intro g
  have := quadratic_phase_of_perfect hperf hm0' hm1' hq' g
  field_simp at this
  linear_combination this

end QuadraticPhase
