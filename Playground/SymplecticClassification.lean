/-
# SymplecticClassification — the Lagrangian decomposition of a finite alternating bicharacter

`research/FRAMEWORK.md` §2.2m thread T1: the last un-Leaned step of the general
**attainment** theorem for the projective-abelianness law (`t_tri = s ⟺ projectively
abelian`, `s = 1/√d` when attained). The §2.2m construction builds the attaining flat
pair from a **Schrödinger model over `B × B̂`**, where `B` is one half of a symplectic
splitting of the finite abelian group `A` carrying the representation's central
character's commutator pairing. This file supplies exactly that splitting step, in
**"Lagrangian pair" form**: no dual group `B̂` is ever constructed (the downstream file
builds `B̂` itself, from `B` alone, by a different route), only the two complementary
isotropic subgroups `B, C ≤ A` that pair perfectly against each other under the given
alternating bicharacter. This is the finite-abelian analogue of choosing a Lagrangian
splitting `V = L ⊕ L'` for a symplectic vector space — hence the file's name — done here
multiplicatively, for a group-valued (not field-valued) symplectic form.

## The statement

`IsAltBichar β` packages the three defining properties of an alternating `ℂˣ`-valued
bicharacter on a commutative group `A`: bi-additivity (`left_mul`/`right_mul`) and
`β x x = 1` for every `x` (`alt`, the alternating condition — the multiplicative
analogue of a symplectic form's `ω(x,x) = 0`). `Nondegenerate β` is the usual
"only `1` pairs trivially against everything" condition. `lagrangian_decomposition`
is the payoff: for any *finite* commutative group `A` with a nondegenerate alternating
bicharacter, `A` splits as a direct product `B × C` of complementary subgroups
(`Subgroup.IsComplement' B C`) that are each **isotropic** (`β` vanishes identically
on `B × B` and on `C × C` — the "Lagrangian" condition) and pair **perfectly** with
each other (`β`'s restriction to `B × C` is nondegenerate in each slot separately).

## Proof architecture

The proof is a strong induction on `Nat.card A` (`aux`, private; `lagrangian_decomposition`
is the `Fintype`-facing wrapper feeding `aux` the trivial bound `Nat.card A ≤ Nat.card A`).
Two auxiliary lemmas do the heavy lifting before the induction starts:

* **`partner`**: if `orderOf a = Monoid.exponent A` (`a` realizes the group's exponent —
  always possible in a finite commutative group, `Monoid.exists_orderOf_eq_exponent`),
  nondegeneracy produces a **partner** `b` with `orderOf (β a b) = orderOf a` exactly —
  not merely nonzero. The proof compares `n := orderOf a` against `e := Monoid.exponent`
  of the (finite, commutative) subgroup `S := range (β a ·) ≤ ℂˣ`: `n ∣ e` because
  nondegeneracy forces `a ^ e = 1` (every value `(β a x)^e` is trivial since `S`'s
  exponent kills it), and `e ∣ n` because every value `β a x` already satisfies
  `(β a x)^n = β a (x^n) = 1`. Equality `e = n` then lets `Monoid.exists_orderOf_eq_exponent`
  produce an element of `S` — i.e. some `β a b` — of order exactly `n`.
* **`torsion`**: the elementary fact that in `ℂˣ`, any `n`-torsion element is a power of
  a fixed order-`n` element `ζ`. Bridged from `IsPrimitiveRoot.eq_pow_of_pow_eq_one` via
  the injective coercion `ℂˣ ↪ ℂ` (`orderOf_units`, `Units.val_pow_eq_pow_val`).

The induction's successor case, given `Nat.card A ≥ 2` (the `= 1` case is the trivial
`⊥, ⊤` split): pick `a` realizing the exponent, its partner `b` (`ζ := β a b`, of order
`= Monoid.exponent A ≥ 2`, hence `≠ 1`), and `K := ker (x ↦ (β a x, β b x))`. Three facts
about `K` drive the recursion:

1. **Decomposition**: every `z : A` factors as `a ^ i * b ^ j * k` with `k ∈ K` — solve
   for `i, j` (via `torsion`, matching `β a z` and `β b z` against powers of `ζ`) so that
   dividing them back out of `z` lands in `K` by construction.
2. **Restricted nondegeneracy**: `β` restricted to `K` is still nondegenerate — any
   `x ∈ K` with `β x k = 1` for all `k ∈ K` also has `β x a = β x b = 1` (antisymmetry +
   `x ∈ K`), so by the decomposition `β x z = 1` for *every* `z : A`, forcing `x = 1` by
   the ambient nondegeneracy.
3. **Strict shrinkage**: `a ∉ K` (its "b-component" is `β b a = ζ⁻¹ ≠ 1`), so
   `Nat.card K < Nat.card A` — the induction applies to `K` with its restricted
   bicharacter, producing a Lagrangian pair `B', C' ≤ K`.

The final assembly lifts `B', C'` back to `A`: `B := ⟨a⟩ ⊔ (B' ↪ K ↪ A)`,
`C := ⟨b⟩ ⊔ (C' ↪ K ↪ A)`. Isotropy of `B` (resp. `C`) is a four-term bicharacter
expansion where three terms vanish for structural reasons (`β a a = 1`, `K`-membership,
antisymmetry) and the fourth is exactly `B'`'s (resp. `C'`'s) isotropy pulled back
through the recursive hypothesis. Perfect pairing tests an element `a ^ i * m ∈ B`
against the single witness `b ∈ C`: `β (a^i * m) b = ζ ^ i` (the `m`-part dies via
`K`-membership), so the hypothesis "`β x c = 1` for all `c ∈ C`" forces `ζ ^ i = 1`,
hence (since `orderOf ζ = Monoid.exponent A` and every element's order divides the
exponent) `a ^ i = 1` too — collapsing `x` to the `K`-part `m`, whose vanishing is then
exactly `B'`'s perfect pairing against `C'` (testing against images of `C'` inside `C`).
`IsComplement'` itself is `Subgroup.isComplement'_of_disjoint_and_mul_eq_univ`:
disjointness follows from perfect pairing plus isotropy (`x ∈ B ∩ C` pairs trivially
against all of `C`, including itself, so `x = 1`); surjectivity of the product map
follows from the decomposition lemma composed with `B', C'`'s own completeness
(`IsComplement'`'s bijectivity, used only for its surjective half) inside `K`.

Green, zero `sorry`, no `native_decide`, no new axioms — see the `#print axioms` lines
in the comment at the bottom of this file.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Complement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Group.Pointwise.Set.Basic

set_option autoImplicit false

open scoped Pointwise

namespace SymplecticClassification

universe u

/-- An alternating bicharacter on a commutative group, valued in `ℂˣ`. -/
structure IsAltBichar {A : Type u} [CommGroup A] (β : A → A → ℂˣ) : Prop where
  left_mul : ∀ x y z : A, β (x * y) z = β x z * β y z
  right_mul : ∀ x y z : A, β x (y * z) = β x y * β x z
  alt : ∀ x : A, β x x = 1

/-- Nondegeneracy of a bicharacter. -/
def Nondegenerate {A : Type u} [CommGroup A] (β : A → A → ℂˣ) : Prop :=
  ∀ x : A, (∀ y : A, β x y = 1) → x = 1

variable {A : Type u} [CommGroup A] {β : A → A → ℂˣ}

/-- Fixing the left slot `x`, `β x ·` is a homomorphism `A →* ℂˣ`. -/
def rightHom (hβ : IsAltBichar β) (x : A) : A →* ℂˣ where
  toFun := β x
  map_one' := by
    have h : β x 1 = β x 1 * β x 1 := by
      conv_lhs => rw [← one_mul (1 : A)]
      rw [hβ.right_mul]
    have h2 : β x 1 * 1 = β x 1 * β x 1 := by rw [mul_one]; exact h
    exact (mul_left_cancel h2).symm
  map_mul' := hβ.right_mul x

/-- Fixing the right slot `y`, `β · y` is a homomorphism `A →* ℂˣ`. -/
def leftHom (hβ : IsAltBichar β) (y : A) : A →* ℂˣ where
  toFun := fun x => β x y
  map_one' := by
    have h : β 1 y = β 1 y * β 1 y := by
      conv_lhs => rw [← one_mul (1 : A)]
      rw [hβ.left_mul]
    have h2 : β 1 y * 1 = β 1 y * β 1 y := by rw [mul_one]; exact h
    exact (mul_left_cancel h2).symm
  map_mul' := fun a b => hβ.left_mul a b y

/-- **Antisymmetry.** `β x y · β y x = 1`, from expanding `β (x*y) (x*y) = 1` (the
alternating condition) via bi-additivity and cancelling the two `alt`-terms. -/
theorem antisymm (hβ : IsAltBichar β) (x y : A) : β x y * β y x = 1 := by
  have h1 : β (x * y) (x * y) = 1 := hβ.alt _
  rw [hβ.left_mul, hβ.right_mul, hβ.right_mul] at h1
  have hxx : β x x = 1 := hβ.alt x
  have hyy : β y y = 1 := hβ.alt y
  rw [hxx, hyy, one_mul, mul_one] at h1
  exact h1

variable [Finite A]

/-- **Key lemma 1 (the partner).** If `a` realizes the group's exponent, nondegeneracy
produces `b` with `orderOf (β a b) = orderOf a` exactly (not merely nonzero): compare
`orderOf a` against the exponent `e` of the finite subgroup `S := range (rightHom hβ a) ≤
ℂˣ`, show the two divide each other, then extract an order-`e` element of `S`. -/
theorem partner (hβ : IsAltBichar β) (hnd : Nondegenerate β) (a : A)
    (ha : orderOf a = Monoid.exponent A) :
    ∃ b : A, orderOf (β a b) = orderOf a := by
  set n := Monoid.exponent A with hn
  set S := (rightHom hβ a).range with hS
  haveI hfS : Finite S := by
    have h : Finite (Set.range (rightHom hβ a)) := (Set.finite_range _).to_subtype
    exact Finite.of_equiv (Set.range (rightHom hβ a))
      (Equiv.setCongr (MonoidHom.coe_range (rightHom hβ a)).symm)
  set e := Monoid.exponent S with he
  -- n ∣ e
  have hdvd1 : n ∣ e := by
    have step1 : ∀ x : A, (β a x) ^ e = 1 :=
      fun x => Subgroup.pow_exponent_eq_one (MonoidHom.mem_range.mpr ⟨x, rfl⟩)
    have step2 : ∀ x : A, β (a ^ e) x = 1 := by
      intro x
      have := map_pow (leftHom hβ x) a e
      simp only [leftHom, MonoidHom.coe_mk, OneHom.coe_mk] at this
      rw [this]
      exact step1 x
    have hae : a ^ e = 1 := hnd (a ^ e) step2
    exact ha ▸ orderOf_dvd_of_pow_eq_one hae
  -- e ∣ n
  have hdvd2 : e ∣ n := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro s
    obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp s.2
    have hxn : x ^ n = 1 := hn ▸ Monoid.pow_exponent_eq_one x
    have hpow : (rightHom hβ a) (x ^ n) = 1 := by rw [hxn]; exact map_one _
    rw [map_pow, hx] at hpow
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    simpa using hpow
  have heqn : e = n := Nat.dvd_antisymm hdvd2 hdvd1
  haveI hexS : Monoid.ExponentExists S := Monoid.ExponentExists.of_finite
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (G := S) hexS
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp g.2
  refine ⟨b, ?_⟩
  have hcoe : orderOf (g : ℂˣ) = orderOf g := orderOf_injective S.subtype Subtype.coe_injective g
  have hbeta : β a b = (g : ℂˣ) := hb
  rw [ha, ← heqn, he, ← hg, ← hcoe, hbeta]

/-- **Key lemma 2 (torsion).** Any `n`-torsion element of `ℂˣ` is a power of a fixed
order-`n` element `ζ` — bridged from `IsPrimitiveRoot.eq_pow_of_pow_eq_one` via the
injective coercion `ℂˣ ↪ ℂ`. -/
theorem torsion (ζ ξ : ℂˣ) (n : ℕ) (hζ : orderOf ζ = n) (hn : 0 < n) (hξ : ξ ^ n = 1) :
    ∃ s : ℕ, ξ = ζ ^ s := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hordC : orderOf ((ζ : ℂˣ) : ℂ) = n := by
    rw [orderOf_units]
    exact hζ
  have hprim : IsPrimitiveRoot ((ζ : ℂˣ) : ℂ) n := hordC ▸ IsPrimitiveRoot.orderOf ((ζ : ℂˣ) : ℂ)
  have hξC : ((ξ : ℂˣ) : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, hξ, Units.val_one]
  obtain ⟨i, _hi, hipow⟩ := hprim.eq_pow_of_pow_eq_one hξC
  refine ⟨i, ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, hipow]

/-- **The inductive engine.** Strong induction on `Nat.card A`, bounded by `N`. The
`Nat.card A = 1` case is the trivial `⊥, ⊤` split; the main case builds `K` (§ above),
recurses on it (strictly smaller by construction), and reassembles the Lagrangian pair
for `A` from the one obtained for `K`. See the file docstring for the full narrative. -/
private theorem aux (N : ℕ) : ∀ (A : Type u) [CommGroup A] [Finite A] (β : A → A → ℂˣ),
    IsAltBichar β → Nondegenerate β → Nat.card A ≤ N →
    ∃ B C : Subgroup A, Subgroup.IsComplement' B C
      ∧ (∀ b ∈ B, ∀ b' ∈ B, β b b' = 1)
      ∧ (∀ c ∈ C, ∀ c' ∈ C, β c c' = 1)
      ∧ (∀ b ∈ B, (∀ c ∈ C, β b c = 1) → b = 1)
      ∧ (∀ c ∈ C, (∀ b ∈ B, β b c = 1) → c = 1) := by
  induction N with
  | zero =>
    intro A _ _ β hβ hnd hcard
    exfalso
    haveI : Nonempty A := ⟨1⟩
    have := Nat.card_pos (α := A)
    omega
  | succ N ih =>
    intro A _ _ β hβ hnd hcard
    by_cases hone : Nat.card A = 1
    · -- Trivial case: A is subsingleton.
      haveI hsub : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hone).1
      refine ⟨⊥, ⊤, Subgroup.isComplement'_bot_top, ?_, ?_, ?_, ?_⟩
      · intro b hb b' hb'
        have hb1 : b = 1 := Subgroup.mem_bot.mp hb
        have hb'1 : b' = 1 := Subgroup.mem_bot.mp hb'
        rw [hb1, hb'1, hβ.alt]
      · intro c _ c' _
        have : c = c' := Subsingleton.elim c c'
        rw [this, hβ.alt]
      · intro b hb _
        exact Subgroup.mem_bot.mp hb
      · intro c _ _
        exact Subsingleton.elim c 1
    · -- Main case: Nat.card A ≥ 2.
      have hn0 : Monoid.exponent A ≠ 0 := Monoid.exponent_ne_zero_of_finite
      have hn1 : Monoid.exponent A ≠ 1 := by
        intro h
        have hsub : Subsingleton A := Monoid.exp_eq_one_iff.mp h
        haveI : Nonempty A := ⟨1⟩
        exact hone (Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩)
      obtain ⟨a, ha⟩ := Monoid.exists_orderOf_eq_exponent (G := A) Monoid.ExponentExists.of_finite
      obtain ⟨b, hb⟩ := partner hβ hnd a ha
      set ζ := β a b with hζdef
      have hζorder : orderOf ζ = Monoid.exponent A := by rw [hζdef]; rw [hb, ha]
      have hζne1 : ζ ≠ 1 := by
        intro hc
        rw [hc, orderOf_one] at hζorder
        exact hn1 hζorder.symm
      set ψ : A →* ℂˣ × ℂˣ := (rightHom hβ a).prod (rightHom hβ b) with hψdef
      set K : Subgroup A := ψ.ker with hKdef
      have hKmem : ∀ x : A, x ∈ K ↔ β a x = 1 ∧ β b x = 1 := by
        intro x
        rw [hKdef, MonoidHom.mem_ker, hψdef, MonoidHom.prod_apply, Prod.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩
      -- (3a) decomposition: every z factors as a^i * b^j * k with k ∈ K.
      have hzpow : ∀ x : A, x ^ Monoid.exponent A = 1 := fun x => Monoid.pow_exponent_eq_one x
      have hnpos : 0 < Monoid.exponent A := Nat.pos_of_ne_zero hn0
      have decomp : ∀ z : A, ∃ (i j : ℤ) (k : A), k ∈ K ∧ z = a ^ i * b ^ j * k := by
        intro z
        have hξa : (β a z) ^ Monoid.exponent A = 1 := by
          have heq := map_pow (rightHom hβ a) z (Monoid.exponent A)
          simp only [rightHom, MonoidHom.coe_mk, OneHom.coe_mk] at heq
          rw [← heq, hzpow z]
          exact (rightHom hβ a).map_one
        have hξb : (β b z) ^ Monoid.exponent A = 1 := by
          have heq := map_pow (rightHom hβ b) z (Monoid.exponent A)
          simp only [rightHom, MonoidHom.coe_mk, OneHom.coe_mk] at heq
          rw [← heq, hzpow z]
          exact (rightHom hβ b).map_one
        obtain ⟨s, hs⟩ := torsion ζ (β a z) (Monoid.exponent A) hζorder hnpos hξa
        obtain ⟨t, ht⟩ := torsion ζ (β b z) (Monoid.exponent A) hζorder hnpos hξb
        set h : A := a ^ (-(t : ℤ)) * b ^ (s : ℤ) with hhdef
        refine ⟨-(t : ℤ), (s : ℤ), h⁻¹ * z, ?_, by rw [hhdef]; group⟩
        rw [hKmem]
        have hba : β b a = ζ⁻¹ := by
          have hsum := antisymm hβ a b
          rw [← hζdef] at hsum
          exact eq_inv_of_mul_eq_one_right hsum
        have eah : β a h = ζ ^ (s : ℤ) := by
          have e1 : β a (a ^ (-(t : ℤ))) = (β a a) ^ (-(t : ℤ)) := by
            have := map_zpow (rightHom hβ a) a (-(t : ℤ)); simpa [rightHom] using this
          have e2 : β a (b ^ (s : ℤ)) = (β a b) ^ (s : ℤ) := by
            have := map_zpow (rightHom hβ a) b (s : ℤ); simpa [rightHom] using this
          rw [hhdef, hβ.right_mul, e1, e2, hβ.alt, one_zpow, one_mul, ← hζdef]
        have ebh : β b h = ζ ^ (t : ℤ) := by
          have e1 : β b (a ^ (-(t : ℤ))) = (β b a) ^ (-(t : ℤ)) := by
            have := map_zpow (rightHom hβ b) a (-(t : ℤ)); simpa [rightHom] using this
          have e2 : β b (b ^ (s : ℤ)) = (β b b) ^ (s : ℤ) := by
            have := map_zpow (rightHom hβ b) b (s : ℤ); simpa [rightHom] using this
          rw [hhdef, hβ.right_mul, e1, e2, hβ.alt, one_zpow, mul_one, hba, inv_zpow, ← zpow_neg,
            neg_neg]
        constructor
        · have e3 : β a h⁻¹ = (β a h)⁻¹ := by
            have := map_inv (rightHom hβ a) h; simpa [rightHom] using this
          have e4 : β a (h⁻¹ * z) = β a h⁻¹ * β a z := hβ.right_mul a h⁻¹ z
          rw [e4, e3, eah, hs, ← zpow_natCast ζ s, ← zpow_neg, ← zpow_add]
          norm_num
        · have e3 : β b h⁻¹ = (β b h)⁻¹ := by
            have := map_inv (rightHom hβ b) h; simpa [rightHom] using this
          have e4 : β b (h⁻¹ * z) = β b h⁻¹ * β b z := hβ.right_mul b h⁻¹ z
          rw [e4, e3, ebh, ht, ← zpow_natCast ζ t, ← zpow_neg, ← zpow_add]
          norm_num
      -- (3b) restricted nondegeneracy on K.
      have restrict_nd : ∀ x : A, x ∈ K → (∀ k ∈ K, β x k = 1) → x = 1 := by
        intro x hxK hx
        apply hnd
        intro z
        obtain ⟨i, j, k, hkK, hzeq⟩ := decomp z
        have hxa : β x a = 1 := by
          have hsum := antisymm hβ a x
          have hax1 : β a x = 1 := ((hKmem x).mp hxK).1
          rw [hax1, one_mul] at hsum
          exact hsum
        have hxb : β x b = 1 := by
          have hsum := antisymm hβ b x
          have hbx1 : β b x = 1 := ((hKmem x).mp hxK).2
          rw [hbx1, one_mul] at hsum
          exact hsum
        have hxk : β x k = 1 := hx k hkK
        have e1 : β x (a ^ i) = (β x a) ^ i := by
          have := map_zpow (rightHom hβ x) a i; simpa [rightHom] using this
        have e2 : β x (b ^ j) = (β x b) ^ j := by
          have := map_zpow (rightHom hβ x) b j; simpa [rightHom] using this
        have e3 : β x (a ^ i * b ^ j * k) = β x (a ^ i) * β x (b ^ j) * β x k := by
          have h1 := hβ.right_mul x (a ^ i * b ^ j) k
          have h2 := hβ.right_mul x (a ^ i) (b ^ j)
          rw [h1, h2]
        rw [hzeq, e3, e1, e2, hxa, hxb, hxk]
        simp
      -- (3c) strict card drop: a ∉ K, so ↥K is strictly smaller than A.
      have haK : a ∉ K := by
        intro hcontra
        have hba1 : β b a = 1 := ((hKmem a).mp hcontra).2
        have hba : β b a = ζ⁻¹ := by
          have hsum := antisymm hβ a b
          rw [← hζdef] at hsum
          exact eq_inv_of_mul_eq_one_right hsum
        rw [hba] at hba1
        exact hζne1 (inv_eq_one.mp hba1)
      have hKlt : Nat.card K < Nat.card A := Finite.card_subtype_lt (p := fun x => x ∈ K) haK
      -- recurse on K
      set β' : K → K → ℂˣ := fun x y => β (x : A) (y : A) with hβ'def
      have hβ' : IsAltBichar β' := by
        constructor
        · intro x y z
          show β ((x : A) * (y : A)) (z : A) = β (x : A) (z : A) * β (y : A) (z : A)
          rw [← Subgroup.coe_mul]; exact hβ.left_mul _ _ _
        · intro x y z
          show β (x : A) ((y : A) * (z : A)) = β (x : A) (y : A) * β (x : A) (z : A)
          rw [← Subgroup.coe_mul]; exact hβ.right_mul _ _ _
        · intro x
          show β (x : A) (x : A) = 1
          exact hβ.alt _
      have hnd' : Nondegenerate β' := by
        intro x hx
        have hxK : (x : A) ∈ K := x.2
        have hxall : ∀ k ∈ K, β (x : A) k = 1 := by
          intro k hk
          exact hx ⟨k, hk⟩
        exact OneMemClass.coe_eq_one.mp (restrict_nd (x : A) hxK hxall)
      have hcardK : Nat.card K ≤ N := by omega
      obtain ⟨B', C', hcomp', hisoB', hisoC', hperfB', hperfC'⟩ := ih K β' hβ' hnd' hcardK
      -- assemble B, C
      set B : Subgroup A := Subgroup.zpowers a ⊔ Subgroup.map K.subtype B' with hBdef
      set C : Subgroup A := Subgroup.zpowers b ⊔ Subgroup.map K.subtype C' with hCdef
      have B_mem : ∀ x : A, x ∈ B ↔ ∃ (i : ℤ) (m : A), m ∈ Subgroup.map K.subtype B' ∧
          x = a ^ i * m := by
        intro x
        rw [hBdef]
        constructor
        · intro hx
          obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hx
          obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hy
          exact ⟨i, z, hz, by rw [← hyz, hi]⟩
        · rintro ⟨i, m, hm, rfl⟩
          exact Subgroup.mem_sup.mpr ⟨a ^ i, Subgroup.mem_zpowers_iff.mpr ⟨i, rfl⟩, m, hm, rfl⟩
      have C_mem : ∀ x : A, x ∈ C ↔ ∃ (j : ℤ) (m : A), m ∈ Subgroup.map K.subtype C' ∧
          x = b ^ j * m := by
        intro x
        rw [hCdef]
        constructor
        · intro hx
          obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hx
          obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hy
          exact ⟨j, z, hz, by rw [← hyz, hj]⟩
        · rintro ⟨j, m, hm, rfl⟩
          exact Subgroup.mem_sup.mpr ⟨b ^ j, Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩, m, hm, rfl⟩
      have map_mem_K_B : ∀ m : A, m ∈ Subgroup.map K.subtype B' → m ∈ K := by
        intro m hm
        obtain ⟨mt, _, hmt⟩ := Subgroup.mem_map.mp hm
        exact hmt ▸ mt.2
      have map_mem_K_C : ∀ m : A, m ∈ Subgroup.map K.subtype C' → m ∈ K := by
        intro m hm
        obtain ⟨mt, _, hmt⟩ := Subgroup.mem_map.mp hm
        exact hmt ▸ mt.2
      have expand : ∀ u v w z : A, β (u * v) (w * z) = β u w * β u z * β v w * β v z := by
        intro u v w z
        rw [hβ.left_mul, hβ.right_mul, hβ.right_mul]
        group
      have pow_exponent_dvd : ∀ (x : A) (i : ℤ), (Monoid.exponent A : ℤ) ∣ i → x ^ i = 1 := by
        intro x i hi
        have h1 : (orderOf x : ℤ) ∣ (Monoid.exponent A : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Monoid.order_dvd_exponent x)
        exact orderOf_dvd_iff_zpow_eq_one.mp (h1.trans hi)
      have zpow_left : ∀ (x y : A) (k : ℤ), β (x ^ k) y = (β x y) ^ k := by
        intro x y k
        have := map_zpow (leftHom hβ y) x k
        simpa [leftHom] using this
      have zpow_right : ∀ (x y : A) (k : ℤ), β x (y ^ k) = (β x y) ^ k := by
        intro x y k
        have := map_zpow (rightHom hβ x) y k
        simpa [rightHom] using this
      have K_beta_a : ∀ m : A, m ∈ K → β a m = 1 := fun m hm => ((hKmem m).mp hm).1
      have K_beta_b : ∀ m : A, m ∈ K → β b m = 1 := fun m hm => ((hKmem m).mp hm).2
      have K_beta_a' : ∀ m : A, m ∈ K → β m a = 1 := by
        intro m hm
        have h := antisymm hβ a m
        rw [K_beta_a m hm, one_mul] at h
        exact h
      have K_beta_b' : ∀ m : A, m ∈ K → β m b = 1 := by
        intro m hm
        have h := antisymm hβ b m
        rw [K_beta_b m hm, one_mul] at h
        exact h
      have hba : β b a = ζ⁻¹ := by
        have hsum := antisymm hβ a b
        rw [← hζdef] at hsum
        exact eq_inv_of_mul_eq_one_right hsum
      -- isotropy of B
      have isoB : ∀ x ∈ B, ∀ y ∈ B, β x y = 1 := by
        intro x hx y hy
        obtain ⟨i, m1, hm1, rfl⟩ := (B_mem x).mp hx
        obtain ⟨i', m2, hm2, rfl⟩ := (B_mem y).mp hy
        have hm1K := map_mem_K_B m1 hm1
        have hm2K := map_mem_K_B m2 hm2
        rw [expand]
        have e1 : β (a ^ i) (a ^ i') = 1 := by
          rw [zpow_left, zpow_right, hβ.alt]; simp
        have e2 : β (a ^ i) m2 = 1 := by rw [zpow_left, K_beta_a m2 hm2K]; simp
        have e3 : β m1 (a ^ i') = 1 := by rw [zpow_right, K_beta_a' m1 hm1K]; simp
        have e4 : β m1 m2 = 1 := by
          obtain ⟨mt1, hmt1, heq1⟩ := Subgroup.mem_map.mp hm1
          obtain ⟨mt2, hmt2, heq2⟩ := Subgroup.mem_map.mp hm2
          rw [← heq1, ← heq2]
          exact hisoB' mt1 hmt1 mt2 hmt2
        rw [e1, e2, e3, e4]; simp
      -- isotropy of C
      have isoC : ∀ x ∈ C, ∀ y ∈ C, β x y = 1 := by
        intro x hx y hy
        obtain ⟨j, m1, hm1, rfl⟩ := (C_mem x).mp hx
        obtain ⟨j', m2, hm2, rfl⟩ := (C_mem y).mp hy
        have hm1K := map_mem_K_C m1 hm1
        have hm2K := map_mem_K_C m2 hm2
        rw [expand]
        have e1 : β (b ^ j) (b ^ j') = 1 := by
          rw [zpow_left, zpow_right, hβ.alt]; simp
        have e2 : β (b ^ j) m2 = 1 := by rw [zpow_left, K_beta_b m2 hm2K]; simp
        have e3 : β m1 (b ^ j') = 1 := by rw [zpow_right, K_beta_b' m1 hm1K]; simp
        have e4 : β m1 m2 = 1 := by
          obtain ⟨mt1, hmt1, heq1⟩ := Subgroup.mem_map.mp hm1
          obtain ⟨mt2, hmt2, heq2⟩ := Subgroup.mem_map.mp hm2
          rw [← heq1, ← heq2]
          exact hisoC' mt1 hmt1 mt2 hmt2
        rw [e1, e2, e3, e4]; simp
      have hbC : b ∈ C := (C_mem b).mpr
        ⟨1, 1, Subgroup.mem_map.mpr ⟨1, Subgroup.one_mem C', by simp⟩, by simp⟩
      have haB : a ∈ B := (B_mem a).mpr
        ⟨1, 1, Subgroup.mem_map.mpr ⟨1, Subgroup.one_mem B', by simp⟩, by simp⟩
      -- perfect pairing, B side
      have perfB : ∀ x ∈ B, (∀ c ∈ C, β x c = 1) → x = 1 := by
        intro x hxB hx
        obtain ⟨i, m, hmB, rfl⟩ := (B_mem x).mp hxB
        have hmK := map_mem_K_B m hmB
        have hxb : β (a ^ i * m) b = 1 := hx b hbC
        have e1 : β (a ^ i * m) b = ζ ^ i := by
          rw [hβ.left_mul, zpow_left, ← hζdef, K_beta_b' m hmK, mul_one]
        rw [e1] at hxb
        have hdvd : (Monoid.exponent A : ℤ) ∣ i := by
          rw [← hζorder]; exact orderOf_dvd_iff_zpow_eq_one.mpr hxb
        have hai : a ^ i = 1 := pow_exponent_dvd a i hdvd
        rw [hai, one_mul]
        obtain ⟨mt, hmtB', hmteq⟩ := Subgroup.mem_map.mp hmB
        have hmt1 : mt = 1 := by
          apply hperfB' mt hmtB'
          intro c' hc'
          have hcC : (c' : A) ∈ C := (C_mem (c' : A)).mpr
            ⟨0, (c' : A), Subgroup.mem_map.mpr ⟨c', hc', rfl⟩, by simp⟩
          have := hx (c' : A) hcC
          rw [hai, one_mul] at this
          rw [← hmteq] at this
          exact this
        rw [← hmteq, hmt1]
        rfl
      -- perfect pairing, C side
      have perfC : ∀ x ∈ C, (∀ b' ∈ B, β b' x = 1) → x = 1 := by
        intro x hxC hx
        obtain ⟨j, m, hmC, rfl⟩ := (C_mem x).mp hxC
        have hmK := map_mem_K_C m hmC
        have hxa : β a (b ^ j * m) = 1 := hx a haB
        have e1 : β a (b ^ j * m) = ζ ^ j := by
          rw [hβ.right_mul, zpow_right, ← hζdef, K_beta_a m hmK, mul_one]
        rw [e1] at hxa
        have hdvd : (Monoid.exponent A : ℤ) ∣ j := by
          rw [← hζorder]; exact orderOf_dvd_iff_zpow_eq_one.mpr hxa
        have hbj : b ^ j = 1 := pow_exponent_dvd b j hdvd
        rw [hbj, one_mul]
        obtain ⟨mt, hmtC', hmteq⟩ := Subgroup.mem_map.mp hmC
        have hmt1 : mt = 1 := by
          apply hperfC' mt hmtC'
          intro b' hb'
          have hbB : (b' : A) ∈ B := (B_mem (b' : A)).mpr
            ⟨0, (b' : A), Subgroup.mem_map.mpr ⟨b', hb', rfl⟩, by simp⟩
          have := hx (b' : A) hbB
          rw [hbj, one_mul] at this
          rw [← hmteq] at this
          exact this
        rw [← hmteq, hmt1]
        rfl
      -- disjointness
      have hdisj : Disjoint B C := by
        rw [Subgroup.disjoint_def]
        intro x hxB hxC
        exact perfB x hxB (fun c hc => isoC x hxC c hc)
      -- surjectivity: ↑B * ↑C = univ
      have hmuleq : (↑B : Set A) * (↑C : Set A) = Set.univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro z
        obtain ⟨i, j, k, hkK, hzeq⟩ := decomp z
        obtain ⟨⟨bt, ct⟩, hp⟩ := hcomp'.2 (⟨k, hkK⟩ : K)
        have hp' : (↑(↑bt : K) : A) * (↑(↑ct : K) : A) = k := by
          have := congrArg (fun y : K => (y : A)) hp
          simpa using this
        have hpB : a ^ i * (↑(↑bt : K) : A) ∈ B :=
          (B_mem _).mpr ⟨i, _, Subgroup.mem_map.mpr ⟨(bt : K), bt.2, rfl⟩, rfl⟩
        have hpC : b ^ j * (↑(↑ct : K) : A) ∈ C :=
          (C_mem _).mpr ⟨j, _, Subgroup.mem_map.mpr ⟨(ct : K), ct.2, rfl⟩, rfl⟩
        rw [Set.mem_mul]
        refine ⟨_, hpB, _, hpC, ?_⟩
        rw [hzeq, ← hp']
        ac_rfl
      exact ⟨B, C, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj hmuleq,
        isoB, isoC, perfB, perfC⟩

/-- **The Lagrangian decomposition** (symplectic classification, Lagrangian-pair form):
a finite abelian group with a nondegenerate alternating `ℂˣ`-valued bicharacter splits as a
complementary pair of isotropic subgroups pairing perfectly with each other. -/
theorem lagrangian_decomposition (A : Type u) [CommGroup A] [Fintype A]
    (β : A → A → ℂˣ) (hβ : IsAltBichar β) (hnd : Nondegenerate β) :
    ∃ B C : Subgroup A, Subgroup.IsComplement' B C
      ∧ (∀ b ∈ B, ∀ b' ∈ B, β b b' = 1)
      ∧ (∀ c ∈ C, ∀ c' ∈ C, β c c' = 1)
      ∧ (∀ b ∈ B, (∀ c ∈ C, β b c = 1) → b = 1)
      ∧ (∀ c ∈ C, (∀ b ∈ B, β b c = 1) → c = 1) :=
  aux (Nat.card A) A β hβ hnd le_rfl

end SymplecticClassification

/-
Verification (run manually, not part of the build):

lake env lean Playground/SymplecticClassification.lean

#print axioms SymplecticClassification.antisymm
#print axioms SymplecticClassification.partner
#print axioms SymplecticClassification.torsion
#print axioms SymplecticClassification.lagrangian_decomposition
-- expected: 'X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
