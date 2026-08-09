/-
# HeisenbergFamily — the full Heisenberg family `n^{1+2}` over `ZMod n`, for all `n`

Thread A025 / the projective-abelianness law. `HeisenbergPhase.lean` certified the
attainment engine's `d = 3` instance, `3^{1+2}` over `𝔽₃`, closing the exponent identity by
`decide` over its `27^3 = 19683` triples — feasible because `n = 3` is small and fixed.
This file generalizes that construction from `ZMod 3` to `ZMod n` for ARBITRARY `n`, i.e. the
full Heisenberg family `n^{1+2}` (§2.2m's Schrödinger-model attainment engine, `d = n` case):
the exponent identity is not a finite fact about one 27-element group but a POLYNOMIAL
identity over the commutative ring `ZMod n`, so it is proved by `ring` for every `n` at once,
replacing `decide` (which cannot even be stated once `n` is a variable). `HeisenbergPhase.lean`
(`n = 3`) is kept as-is, as the concrete sibling instance from which this file was
parametrized; both certify the same construction, this one for the whole family.

## The group

`H n`, for `n : ℕ` with `[NeZero n]`, is a structure of three `ZMod n` fields `(a, b, c)` (a
fresh type, not a type synonym for `ZMod n × ZMod n × ZMod n`, so its `Group` instance below
does not collide with the ring-multiplication `Mul` instance the product type would inherit
from `ZMod n` being a `CommRing` — mirroring `HeisenbergPhase.lean`'s `H3` exactly), with the
twisted product

  `(a,b,c) * (a',b',c') = (a+a', b+b', c+c' − a·b')`

The identity is `(0,0,0)` and the inverse of `(a,b,c)` is `(−a, −b, −c−a·b)`; the group axioms
reduce to the SAME polynomial identities as `H3`'s (e.g. associativity's `c`-component
identity `a₁b₂+a₁b₃+a₂b₃ = a₁(b₂+b₃)+a₂b₃`), closed by `ring` — the `[NeZero n]` hypothesis
only supplies `DecidableEq`/typeclass plumbing on `ZMod n`, the identity itself does not
depend on `n` at all.

## The quadratic phase

The exponent of the conjugate phase of the flat Schrödinger pair's coefficient is
`E(a,b,c) := −c − a·b` valued in `ZMod n`, exactly as in the `d = 3` case.
`hFamily_exponent_quadratic` certifies that `E`'s multiplicative third difference vanishes
additively, for every `n` — the director-verified symbolic fact that the `Δ₃`-residual of
`E(x*y*z) + E x + E y + E z − E(x*y) − E(x*z) − E(y*z) − E 1` is identically `0` as a
polynomial over `ℤ`, so it specializes to `0` in `ZMod n` for every `n` (this is the fact
`ring` closes directly, with no case split on `n`). `mH n := ZMod.stdAddChar ∘ E` bridges this
to an honest quadratic phase `H n → ℂ` (`IsQuadraticPhase` from `QuadraticPhase.lean`),
unimodular with values in `μₙ`; `mH_nontrivial` (under `1 < n`) confirms it genuinely ranges
over more than `{1}`, via the witness `(0,0,1)` (`E = −1 ≠ 0` in `ZMod n` once `n ≠ 1`).
`hFamily_realizable` packages this through `QuadraticPhase.quadratic_phase_split`: the
triangle system built from `mH n`'s own coboundary simulates `mH n` exactly, for every `n` —
the Lean-certified engine underneath the attainment gate for the WHOLE cyclic-Heisenberg
family, not just the `n = 3` witness.

`isQuadraticPhase_prod` is a small bonus: `IsQuadraticPhase` is closed under products of
groups (`m (g,h) := m₁ g · m₂ h`), so `mH n` and `mH m` combine into a quadratic phase on
`H n × H m` for free — extending the certified family to all products of cyclic Heisenbergs.

Honest scope note (identical to `HeisenbergPhase.lean`'s): this file certifies the
QUADRATIC-PHASE + exact-simulation side of the attainment construction (the engine,
algebraically exact) for the whole family; the numerical attainment values `s = 1/√n`
themselves are the numerical gate's job and are not re-derived here.
-/
import Playground.QuadraticPhase

set_option autoImplicit false

noncomputable section

namespace HeisenbergFamily

/-! ## The Heisenberg group `n^{1+2}` over `ZMod n`, for arbitrary `n` -/

/-- The Heisenberg group `n^{1+2}` over `ZMod n`, as a triple `(a, b, c) : ZMod n × ZMod n ×
ZMod n` packaged as a fresh structure (so its `Group` instance below does not collide with the
ring-multiplication `Mul` instance the literal product type would inherit from `ZMod n` being a
`CommRing`). -/
@[ext]
structure H (n : ℕ) [NeZero n] where
  a : ZMod n
  b : ZMod n
  c : ZMod n
  deriving DecidableEq

namespace H

variable (n : ℕ) [NeZero n]

/-- The twisted product `(a,b,c)*(a',b',c') = (a+a', b+b', c+c'-ab')`. -/
def mul (g h : H n) : H n := ⟨g.a + h.a, g.b + h.b, g.c + h.c - g.a * h.b⟩

/-- The identity `(0,0,0)`. -/
def one : H n := ⟨0, 0, 0⟩

/-- The inverse `(a,b,c)⁻¹ = (-a,-b,-c-ab)`. -/
def inv (g : H n) : H n := ⟨-g.a, -g.b, -g.c - g.a * g.b⟩

end H

/-- **The `H n` group structure**, for every `n` with `[NeZero n]`. All axioms reduce to
POLYNOMIAL identities over `ZMod n` — the same identities as `HeisenbergPhase.lean`'s `H3`
case, now closed for arbitrary `n` since `ring` works uniformly on any commutative ring,
replacing the fixed-`n` `decide` route (there `27^3` was small enough to enumerate; here `n`
is a variable so `decide` cannot even be stated, and is not needed). -/
instance (n : ℕ) [NeZero n] : Group (H n) where
  mul := H.mul n
  mul_assoc := by
    intro x y z
    show H.mul n (H.mul n x y) z = H.mul n x (H.mul n y z)
    apply H.ext <;> simp only [H.mul] <;> ring
  one := H.one n
  one_mul := by
    intro x
    show H.mul n (H.one n) x = x
    apply H.ext <;> simp [H.mul, H.one]
  mul_one := by
    intro x
    show H.mul n x (H.one n) = x
    apply H.ext <;> simp [H.mul, H.one]
  inv := H.inv n
  inv_mul_cancel := by
    intro x
    show H.mul n (H.inv n x) x = H.one n
    apply H.ext <;> simp only [H.mul, H.inv, H.one] <;> ring

namespace H

/-! Component-projection simp lemmas for the now-available `*`/`1` group notation, used to
unfold products/identity into `ZMod n` arithmetic without re-exposing `H.mul`/`H.one`. -/

@[simp] theorem mul_a (n : ℕ) [NeZero n] (g h : H n) : (g * h).a = g.a + h.a := rfl
@[simp] theorem mul_b (n : ℕ) [NeZero n] (g h : H n) : (g * h).b = g.b + h.b := rfl
@[simp] theorem mul_c (n : ℕ) [NeZero n] (g h : H n) : (g * h).c = g.c + h.c - g.a * h.b := rfl
@[simp] theorem one_a (n : ℕ) [NeZero n] : (1 : H n).a = 0 := rfl
@[simp] theorem one_b (n : ℕ) [NeZero n] : (1 : H n).b = 0 := rfl
@[simp] theorem one_c (n : ℕ) [NeZero n] : (1 : H n).c = 0 := rfl

end H

/-! ## The quadratic phase witness -/

/-- The exponent function witnessing `H n`'s quadratic-phase structure: the conjugate phase of
the flat Schrödinger pair's coefficient `⟨v, ρ(a,b,c)δ₀⟩ = ω^{c+ab}/√n`, i.e.
`E(a,b,c) = -(c + a·b) = -c - a·b`. -/
def E (n : ℕ) [NeZero n] (g : H n) : ZMod n := -g.c - g.a * g.b

theorem E_one (n : ℕ) [NeZero n] : E n (1 : H n) = 0 := by simp [E]

/-- **The `H n` exponent identity, for ALL `n`.** `E`'s multiplicative third difference
vanishes additively: for all `x y z : H n`,
`E(xyz) + E x + E y + E z = E(xy) + E(xz) + E(yz) + E 1`. Closed by `ring` after unfolding to
the `ZMod n` components (`H.mul_a/mul_b/mul_c`, `H.one_a/one_b/one_c`) — a POLYNOMIAL identity
over `ZMod n`, valid for every `n` simultaneously (director-verified symbolically over `ℤ`
before this formalization: the `Δ₃`-residual of `E` under the twisted product is identically
`0`). This is the `d = n` analogue of `QuadraticPhase.q8_exponent_quadratic` and
`HeisenbergPhase.h3_exponent_quadratic`, generalized off the fixed-`n` `decide` route. -/
theorem hFamily_exponent_quadratic (n : ℕ) [NeZero n] (x y z : H n) :
    E n (x * y * z) + E n x + E n y + E n z =
      E n (x * y) + E n (x * z) + E n (y * z) + E n (1 : H n) := by
  simp only [E, H.mul_a, H.mul_b, H.mul_c, H.one_a, H.one_b, H.one_c]
  ring

/-- The `H n` quadratic phase: the standard additive character of `ZMod n`
(`ZMod.stdAddChar`, `j ↦ exp(2πij/n)`, values in `μₙ`) composed with the exponent function
`E`. `ZMod.stdAddChar` works for any `n` with `[NeZero n]`, so this bridge is uniform across
the whole family. -/
def mH (n : ℕ) [NeZero n] : H n → ℂ := fun g => ZMod.stdAddChar (E n g)

theorem mH_unimodular (n : ℕ) [NeZero n] (g : H n) : ‖mH n g‖ = 1 := by
  unfold mH
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- **The `H n` instance of the quadratic-phase lemma's hypothesis**, for every `n`. Bridged
from `hFamily_exponent_quadratic` via the additive character's `map_add_eq_mul` (`ζₙ`'s
periodicity mod `n` is handled entirely inside `ZMod.stdAddChar`, as a character *on*
`ZMod n`). -/
theorem mH_isQuadraticPhase (n : ℕ) [NeZero n] : QuadraticPhase.IsQuadraticPhase (mH n) := by
  intro x y z
  unfold mH
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  exact hFamily_exponent_quadratic n x y z

theorem mH_one (n : ℕ) [NeZero n] : mH n (1 : H n) = 1 := by
  unfold mH
  rw [E_one, AddChar.map_zero_eq_one]

/-- `mH n` is nontrivial once `n > 1` (values genuinely range over `μₙ`, not just `{1}`): the
witness element `(0,0,1)` has `E (0,0,1) = -1 ≠ 0 = E 1` in `ZMod n` (since `1 < n` makes
`ZMod n` nontrivial), so `mH n (0,0,1) ≠ mH n 1 = 1` by injectivity of the standard additive
character. -/
theorem mH_nontrivial (n : ℕ) [NeZero n] (hn : 1 < n) : mH n ≠ fun _ => 1 := by
  intro h
  have h1 : mH n (⟨0, 0, 1⟩ : H n) = 1 := congrFun h _
  have h0 : mH n (1 : H n) = 1 := mH_one n
  have heq : E n (⟨0, 0, 1⟩ : H n) = E n (1 : H n) :=
    ZMod.injective_stdAddChar (h1.trans h0.symm)
  have hE1 : E n (⟨0, 0, 1⟩ : H n) = -1 := by simp [E]
  rw [hE1, E_one] at heq
  haveI : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  exact one_ne_zero (neg_eq_zero.mp heq)

/-- **The `H n` instance of `quadratic_phase_split`** (FRAMEWORK.md §2.2m's attainment engine,
`d = n` case, for every `n`): the triangle system built from `mH n`'s own coboundary
simulates `mH n` exactly. -/
theorem hFamily_realizable (n : ℕ) [NeZero n] (x y z : H n) :
    QuadraticPhase.u₁ (mH n) x y * QuadraticPhase.u₂ (mH n) x z * QuadraticPhase.u₃ (mH n) y z =
      mH n (x * y * z) * (mH n 1)⁻¹ :=
  QuadraticPhase.quadratic_phase_split (mH_unimodular n) (mH_isQuadraticPhase n) x y z

/-! ## Bonus: products of the family

`IsQuadraticPhase` is closed under products of groups: if `m₁ : G₁ → ℂ` and `m₂ : G₂ → ℂ` are
each quadratic phases, so is `(g,h) ↦ m₁ g · m₂ h` on `G₁ × G₂`, by simply multiplying the two
third-difference identities together. Applied to `mH n` and `mH m`, this extends the certified
family to all products `H n × H m` of cyclic Heisenbergs, for free. -/

/-- **Products of quadratic phases are quadratic phases.** If `m₁` and `m₂` are quadratic
phases on `G₁` and `G₂`, then `(g,h) ↦ m₁ g · m₂ h` is a quadratic phase on `G₁ × G₂`: the
third-difference identity factors as the product of `m₁`'s and `m₂`'s. -/
theorem isQuadraticPhase_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {m₁ : G₁ → ℂ} {m₂ : G₂ → ℂ} (h₁ : QuadraticPhase.IsQuadraticPhase m₁)
    (h₂ : QuadraticPhase.IsQuadraticPhase m₂) :
    QuadraticPhase.IsQuadraticPhase (fun g : G₁ × G₂ => m₁ g.1 * m₂ g.2) := by
  intro x y z
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one]
  have e1 := h₁ x.1 y.1 z.1
  have e2 := h₂ x.2 y.2 z.2
  calc
    m₁ (x.1 * y.1 * z.1) * m₂ (x.2 * y.2 * z.2) * (m₁ x.1 * m₂ x.2) * (m₁ y.1 * m₂ y.2) *
        (m₁ z.1 * m₂ z.2)
        = (m₁ (x.1 * y.1 * z.1) * m₁ x.1 * m₁ y.1 * m₁ z.1) *
            (m₂ (x.2 * y.2 * z.2) * m₂ x.2 * m₂ y.2 * m₂ z.2) := by ring
    _ = (m₁ (x.1 * y.1) * m₁ (x.1 * z.1) * m₁ (y.1 * z.1) * m₁ 1) *
          (m₂ (x.2 * y.2) * m₂ (x.2 * z.2) * m₂ (y.2 * z.2) * m₂ 1) := by rw [e1, e2]
    _ = m₁ (x.1 * y.1) * m₂ (x.2 * y.2) * (m₁ (x.1 * z.1) * m₂ (x.2 * z.2)) *
          (m₁ (y.1 * z.1) * m₂ (y.2 * z.2)) * (m₁ 1 * m₂ 1) := by ring

/-- **The `H n × H m` instance**: the product of two family members' quadratic phases is a
quadratic phase on the product group, for any `n m` with `[NeZero n] [NeZero m]`. -/
theorem mH_prod_isQuadraticPhase (n m : ℕ) [NeZero n] [NeZero m] :
    QuadraticPhase.IsQuadraticPhase (fun g : H n × H m => mH n g.1 * mH m g.2) :=
  isQuadraticPhase_prod (mH_isQuadraticPhase n) (mH_isQuadraticPhase m)

end HeisenbergFamily

end

/-
Verification (run manually, not part of the build):

lake env lean Playground/HeisenbergFamily.lean

#print axioms HeisenbergFamily.hFamily_exponent_quadratic
#print axioms HeisenbergFamily.mH_unimodular
#print axioms HeisenbergFamily.mH_isQuadraticPhase
#print axioms HeisenbergFamily.mH_one
#print axioms HeisenbergFamily.mH_nontrivial
#print axioms HeisenbergFamily.hFamily_realizable
#print axioms HeisenbergFamily.isQuadraticPhase_prod
#print axioms HeisenbergFamily.mH_prod_isQuadraticPhase
-- expected: 'X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
