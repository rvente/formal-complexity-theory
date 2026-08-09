/-
# HeisenbergPhase — the d = 3 attainment-engine instance: 3^{1+2} over 𝔽₃

Thread A025 / the projective-abelianness law. See `research/FRAMEWORK.md` §2.2m (the
general attainment theorem: every projectively-abelian irrep has `s = 1/√d`, attained by
a flat pair whose conjugate phase is a quadratic phase) and §2.2n's "Gate HEISENBERG"
paragraph (the numerical pre-registered confirmation: `s = Q = t_tri = 1/√3` exactly, the
zoo's first attaining `d = 3` representation, with `Q₈` as the `d = 2` sibling of the same
construction). This file certifies the QUADRATIC-PHASE + exact-simulation side of that
gate — the attainment *engine* — the way `QuadraticPhase.lean`'s Q₈ section certifies it
for the central-type `d = 2` case; it does not re-derive the numerical constant `1/√3`
(that is the gate script's job, already run and recorded).

## The group

The Heisenberg group `3^{1+2}` is modelled as `H3`, a structure of three `ZMod 3` fields
`(a, b, c)` (a fresh type, not a type synonym for `ZMod 3 × ZMod 3 × ZMod 3`, so that its
`Group` instance below does not collide with the ring-multiplication `Mul` instance the
product type inherits from `ZMod 3` being a `CommRing`), with the twisted product

  `(a,b,c) * (a',b',c') = (a+a', b+b', c+c' − a·b')`

matching the convention in `research/missing-lemma/gates/gate_heisenberg.py`
(`rho(a,b,c) = w^c · M_b · S_a` on `ℂ[𝔽₃]`, with `S_a M_b' = w^{-a·b'} M_b' S_a`, so this is
the group law under which `rho` is an honest representation). The identity is `(0,0,0)`
and the inverse of `(a,b,c)` is `(−a, −b, −c−a·b)`; the group axioms are proved by
`ring`-closed polynomial identities over `ZMod 3` (associativity reduces to
`a₁b₂+a₁b₃+a₂b₃ = a₁(b₂+b₃)+a₂b₃`, as worked out in the task brief) rather than by
`decide`, since the polynomial route is short and robust.

## The quadratic phase

The model coefficient is `⟨v, ρ(a,b,c)δ₀⟩` for the flat Schrödinger pair `w = δ₀`,
`v = ` all-ones`/√3` (§2.2m's construction): `S_a δ₀ = δ_a`, `M_b δ_a = ω^{ab} δ_a`, so
`⟨v, ρ(a,b,c)δ₀⟩ = ω^{c+ab}/√3`. The exponent of its CONJUGATE phase (the `m` of §2.2m,
`n̄`) is therefore `E(a,b,c) := −c − a·b` valued in `ZMod 3`. `h3_exponent_quadratic`
certifies that `E`'s multiplicative third difference vanishes additively — the exact
`d = 3` analogue of `QuadraticPhase.q8_exponent_quadratic` — and `mH3 := ZMod.stdAddChar ∘
E` bridges this to an honest quadratic phase `H3 → ℂ` (`IsQuadraticPhase` from
`QuadraticPhase.lean`), unimodular with values in `μ₃`, matching gate HEISENBERG's P2
(`Δ₃` defect, `μ₃`-membership) as a certified statement rather than only a numerical one.
`h3_realizable` packages this through the pre-existing `quadratic_phase_split` machinery:
the triangle system built from `mH3`'s own coboundary simulates `mH3` exactly, with fiber
scatter `0` — the Lean-certified engine underneath gate HEISENBERG's P4/P5
(`t_tri = s = 1/√3`, attained).

Honest scope note: this file certifies the QUADRATIC-PHASE + exact-simulation side of the
attainment construction (the engine, algebraically exact); the numerical value
`s = 1/√3` itself, and the optimizer's confirmation that `t_tri` attains it, are the
numerical gate's job (`gates/gate_heisenberg.py`, already run, `FRAMEWORK.md` §2.2m/§2.2n)
and are not re-derived here.
-/
import Playground.QuadraticPhase
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

noncomputable section

namespace HeisenbergPhase

/-! ## The Heisenberg group `3^{1+2}` over `𝔽₃` -/

/-- The Heisenberg group `3^{1+2}` over `𝔽₃`, as a triple `(a, b, c) : ZMod 3 × ZMod 3 × ZMod
3` packaged as a fresh structure (so its `Group` instance below does not collide with the
ring-multiplication `Mul` instance the literal product type would inherit). -/
@[ext]
structure H3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

namespace H3

/-- The twisted product `(a,b,c)*(a',b',c') = (a+a', b+b', c+c'-ab')`, matching the
`S_a M_b'` commutation convention of `gate_heisenberg.py`. -/
def mul (g h : H3) : H3 := ⟨g.a + h.a, g.b + h.b, g.c + h.c - g.a * h.b⟩

/-- The identity `(0,0,0)`. -/
def one : H3 := ⟨0, 0, 0⟩

/-- The inverse `(a,b,c)⁻¹ = (-a,-b,-c-ab)`. -/
def inv (g : H3) : H3 := ⟨-g.a, -g.b, -g.c - g.a * g.b⟩

end H3

/-- **The `H3` group structure.** All axioms reduce to polynomial identities over `ZMod 3`,
closed by `ring` after unfolding to the three `ZMod 3` components (`H3.ext`); e.g.
associativity's `c`-component identity is
`a₁b₂+a₁b₃+a₂b₃ = a₁(b₂+b₃)+a₂b₃`. -/
instance : Group H3 where
  mul := H3.mul
  mul_assoc := by
    intro x y z
    show H3.mul (H3.mul x y) z = H3.mul x (H3.mul y z)
    apply H3.ext <;> simp only [H3.mul] <;> ring
  one := H3.one
  one_mul := by
    intro x
    show H3.mul H3.one x = x
    apply H3.ext <;> simp [H3.mul, H3.one]
  mul_one := by
    intro x
    show H3.mul x H3.one = x
    apply H3.ext <;> simp [H3.mul, H3.one]
  inv := H3.inv
  inv_mul_cancel := by
    intro x
    show H3.mul (H3.inv x) x = H3.one
    apply H3.ext <;> simp only [H3.mul, H3.inv, H3.one] <;> ring

/-! ## The quadratic phase witness -/

/-- The exponent function witnessing `H3`'s quadratic-phase structure: the conjugate phase
of the flat Schrödinger pair's coefficient `⟨v, ρ(a,b,c)δ₀⟩ = ω^{c+ab}/√3`
(`v` = all-ones`/√3`, `w = δ₀`), i.e. `E(a,b,c) = -(c + a·b) = -c - a·b`. -/
def E (g : H3) : ZMod 3 := -g.c - g.a * g.b

set_option maxHeartbeats 4000000 in
/-- **The `H3` exponent identity.** `E`'s multiplicative third difference vanishes
additively: for all `x y z : H3`,
`E(xyz) + E x + E y + E z = E(xy) + E(xz) + E(yz) + E 1`. Closed by `decide` over the
`27^3 = 19683` triples of the 27-element group — plain kernel computation, no
`native_decide`. This is the `d = 3` analogue of `QuadraticPhase.q8_exponent_quadratic`. -/
theorem h3_exponent_quadratic :
    ∀ x y z : H3, E (x * y * z) + E x + E y + E z = E (x * y) + E (x * z) + E (y * z) + E 1 := by
  decide

/-- The `H3` quadratic phase: the standard additive character of `ZMod 3` (`ZMod.stdAddChar`,
`j ↦ exp(2πij/3)`, values in `μ₃`) composed with the exponent function `E`. -/
def mH3 : H3 → ℂ := fun g => ZMod.stdAddChar (E g)

theorem mH3_unimodular (g : H3) : ‖mH3 g‖ = 1 := by
  unfold mH3
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- **The `H3` instance of the quadratic-phase lemma's hypothesis.** `mH3` is a quadratic
phase, bridged from the exponent identity `h3_exponent_quadratic` via the additive
character's `map_add_eq_mul` (`ζ₃`'s periodicity mod 3 is handled entirely inside
`ZMod.stdAddChar`, as a character *on* `ZMod 3`). -/
theorem mH3_isQuadraticPhase : QuadraticPhase.IsQuadraticPhase mH3 := by
  intro x y z
  unfold mH3
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  exact h3_exponent_quadratic x y z

theorem mH3_one : mH3 1 = 1 := by
  have hE : E (1 : H3) = 0 := by decide
  unfold mH3
  rw [hE, AddChar.map_zero_eq_one]

/-- `mH3` is nontrivial (values genuinely range over `μ₃`, not just `{1}`): the witness
element `(0,0,1)` has `E (0,0,1) = -1 = 2 ≠ 0 = E 1`, so `mH3 (0,0,1) ≠ mH3 1 = 1` by
injectivity of the standard additive character. -/
theorem mH3_nontrivial : mH3 ≠ fun _ => 1 := by
  intro h
  have h1 : mH3 (⟨0, 0, 1⟩ : H3) = 1 := congrFun h _
  have h0 : mH3 (1 : H3) = 1 := mH3_one
  have heq : E (⟨0, 0, 1⟩ : H3) = E (1 : H3) := by
    unfold mH3 at h1 h0
    exact ZMod.injective_stdAddChar (h1.trans h0.symm)
  revert heq
  decide

/-- **The `H3` instance of `quadratic_phase_split`** (FRAMEWORK.md §2.2m's attainment
engine, `d = 3` case): the triangle system built from `mH3`'s own coboundary simulates
`mH3` exactly, with fiber scatter `0` — the Lean-certified counterpart of gate
HEISENBERG's P2/P4/P5 (`Δ₃` defect `0`, `μ₃`-valued, `t_tri = s`, attained). -/
theorem h3_realizable (x y z : H3) :
    QuadraticPhase.u₁ mH3 x y * QuadraticPhase.u₂ mH3 x z * QuadraticPhase.u₃ mH3 y z =
      mH3 (x * y * z) * (mH3 1)⁻¹ :=
  QuadraticPhase.quadratic_phase_split mH3_unimodular mH3_isQuadraticPhase x y z

end HeisenbergPhase

end
