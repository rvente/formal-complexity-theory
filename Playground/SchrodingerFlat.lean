/-
# SchrodingerFlat — the Schrödinger representation of `H n` and its flat pair

`research/FRAMEWORK.md` §2.2m (the general **attainment** theorem: every projectively-abelian
irrep has `s = 1/√d`, attained by a flat pair whose conjugate phase is a quadratic phase) and
`research/missing-lemma/gates/gate_heisenberg.py`'s header (the `d = 3` numerical instance) both
build the same explicit model: `V = ℂ[B]` (here `B = ZMod n`), with `W(a,b,c)` acting by
"modulate-by-`b` then shift-by-`a`, times a central phase `c`". `HeisenbergFamily.lean` already
certifies the *algebraic engine* (the exponent function `E` is a quadratic phase, the triangle
system built from its coboundary simulates it exactly) for `H n`, the Heisenberg group `n^{1+2}`
over `ZMod n`; this file supplies the missing **analytic** half — the representation itself,
its unitarity, its flat pair, and (the hard piece) its irreducibility — completing the Lean
certification of the attainment side for the whole cyclic-Heisenberg family, matching what
`HeisenbergPhase.lean` did only numerically-adjacently for the `n = 3` case.

## The representation

`schrodingerRep n : Representation ℂ (H n) (EuclideanSpace ℂ (ZMod n))` is built from
`(ρ g f)(x) := ω(g.c + g.b·x) · f(x − g.a)`, `ω := ZMod.stdAddChar` (the same bridge
`HeisenbergFamily`/`HeisenbergPhase` use). Multiplicativity is the polynomial computation
worked out in the task brief: for `g = (a,b,c)`, `g' = (a',b',c')`,

  `(ρ g (ρ g' f))(x) = ω(c+bx)·ω(c'+b'(x−a))·f(x−a−a') = ω(c+c'−ab' + (b+b')x)·f(x−(a+a'))`

which is exactly `(ρ (g*g') f)(x)` under `H n`'s twisted product `(a,b,c)*(a',b',c') = (a+a',
b+b', c+c'−ab')` — `ab' = b'a` commutes since `ZMod n` is a commutative ring, so no sign or
convention adjustment was needed against the task brief's worked check.

`schrodinger_unitary` is great orthogonality's unitarity half: `ω`'s unimodularity
(`conj(ω t)·ω t = 1`, from `RCLike.mul_conj` + `Circle.norm_coe`) cancels the phase, leaving a
sum reindexed by the shift bijection `Equiv.subRight g.a` of `ZMod n`.

## The flat pair

`w := δ₀ = EuclideanSpace.single 0 1`, `v := ` the normalized all-ones vector `(1/√n)·𝟙`. Since
`(ρ g w)(x) = ω(g.c+g.b·x)·[x = g.a]`, i.e. `ρ g w = EuclideanSpace.single g.a (ω(g.c+g.a·g.b))`,
the model coefficient `⟪v, ρ g w⟫ = ω(g.c+g.a·g.b)·(1/√n)` has modulus **exactly** `1/√n` for
*every* `g` — no case analysis, the flat pair is flat by direct computation
(`flat_pair_coefficient`). `flat_pair_l1` is then the immediate constant-sum corollary.

## Irreducibility

The hard piece (task brief's "submodule route", avoiding commutant/Schur-lemma machinery
entirely): for a nonzero invariant submodule `S` containing some `f ≠ 0` (so `f x ≠ 0` for some
`x`), the **averaging operator** built from the pure "multiply by character" part of the action,
`(1/n)·∑_b ω(−b·x)·(ρ(0,b,0) f)`, lands in `S` (submodule closure under the representation +
linear combinations) and — by the character orthogonality relation
`∑_b ω(b·(y−x)) = n·[y=x]` (`AddChar.sum_mulShift`, `ZMod.stdAddChar` being *primitive*,
`ZMod.isPrimitive_stdAddChar`) — equals `EuclideanSpace.single x (f x)` exactly. Scaling by
`(f x)⁻¹` isolates `single x 1 ∈ S`; then the pure shifts `ρ(a,0,0)` move `single x 1` to
`single y 1` for every `y` (closed form, no averaging needed), so `S` contains a full basis and
hence is everything. This is `schrodingerRep_irreducible`, landing **unconditionally** (no
`sorry`, no hypothesis-form escape hatch).

## The attainment corollary

`schrodinger_finrank` records `d = n` exactly (`Module.finrank ℂ (EuclideanSpace ℂ (ZMod n)) =
Fintype.card (ZMod n) = n`). `schrodinger_ceiling_attained` composes `flat_pair_coefficient` with
`SchurCeiling.flat_iff_l1_eq`'s `(⇐)` direction (fed `schrodinger_unitary` and
`schrodingerRep_irreducible`): the L¹ mass of the model coefficients hits the Schur ceiling
`|H n|/√n` **exactly** — `s(H n, Schrödinger) = 1/√n`, machine-checked, the analytic sibling of
`HeisenbergFamily.hFamily_realizable`'s algebraic engine.

Green, zero `sorry`, no new axioms — see the `#print axioms` lines at the bottom of this file.
-/
import Playground.HeisenbergFamily
import Playground.SchurCeiling
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate BigOperators
open Finset HeisenbergFamily

noncomputable section

namespace SchrodingerFlat

variable (n : ℕ) [NeZero n]

/-! ## `H n` is finite -/

/-- `H n` is (obviously) finite: it is in bijection with `ZMod n × ZMod n × ZMod n`. Not
`deriving`d on `HeisenbergFamily.H` itself (that file is about the algebraic engine, not the
analytic side), so supplied here. -/
instance : Fintype (H n) :=
  Fintype.ofEquiv (ZMod n × ZMod n × ZMod n)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun g => (g.a, g.b, g.c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ## The Schrödinger representation -/

/-- The Schrödinger operator's raw (unbundled) action: `(ρ g f)(x) = ω(g.c + g.b·x)·f(x − g.a)`,
`ω := ZMod.stdAddChar`. -/
def rhoToFun (g : H n) (f : EuclideanSpace ℂ (ZMod n)) : EuclideanSpace ℂ (ZMod n) :=
  WithLp.toLp 2 (fun x : ZMod n => ZMod.stdAddChar (g.c + g.b * x) * f (x - g.a))

@[simp] theorem rhoToFun_apply (g : H n) (f : EuclideanSpace ℂ (ZMod n)) (x : ZMod n) :
    rhoToFun n g f x = ZMod.stdAddChar (g.c + g.b * x) * f (x - g.a) :=
  PiLp.toLp_apply 2 _ _ x

/-- `rhoToFun n g` bundled as a `ℂ`-linear map. -/
def rhoLin (g : H n) : EuclideanSpace ℂ (ZMod n) →ₗ[ℂ] EuclideanSpace ℂ (ZMod n) where
  toFun := rhoToFun n g
  map_add' f f' := by
    apply PiLp.ext
    intro x
    simp only [rhoToFun_apply, PiLp.add_apply, mul_add]
  map_smul' t f := by
    apply PiLp.ext
    intro x
    simp only [rhoToFun_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem rhoLin_apply (g : H n) (f : EuclideanSpace ℂ (ZMod n)) (x : ZMod n) :
    rhoLin n g f x = ZMod.stdAddChar (g.c + g.b * x) * f (x - g.a) :=
  rhoToFun_apply n g f x

/-- **The Schrödinger representation of `H n`.** `ρ(a,b,c) f (x) = ω(c+bx)·f(x−a)`. -/
def schrodingerRep : Representation ℂ (H n) (EuclideanSpace ℂ (ZMod n)) where
  toFun := rhoLin n
  map_one' := by
    ext f x
    simp only [rhoLin_apply, Module.End.one_apply, H.one_a, H.one_b, H.one_c, zero_mul, add_zero,
      sub_zero, AddChar.map_zero_eq_one, one_mul]
  map_mul' g h := by
    ext f x
    rw [Module.End.mul_apply]
    show rhoToFun n (g * h) f x = rhoToFun n g (rhoLin n h f) x
    simp only [rhoToFun_apply, rhoLin_apply, H.mul_a, H.mul_b, H.mul_c]
    rw [show x - (g.a + h.a) = x - g.a - h.a by ring,
      show g.c + h.c - g.a * h.b + (g.b + h.b) * x
        = (g.c + g.b * x) + (h.c + h.b * (x - g.a)) by ring,
      AddChar.map_add_eq_mul, mul_assoc]

@[simp] theorem schrodingerRep_apply (g : H n) (f : EuclideanSpace ℂ (ZMod n)) (x : ZMod n) :
    schrodingerRep n g f x = ZMod.stdAddChar (g.c + g.b * x) * f (x - g.a) :=
  rhoLin_apply n g f x

/-! ## Character unimodularity -/

theorem stdAddChar_unimodular (t : ZMod n) : ‖ZMod.stdAddChar t‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem stdAddChar_conj_mul_self (t : ZMod n) :
    (starRingEnd ℂ) (ZMod.stdAddChar t) * ZMod.stdAddChar t = 1 := by
  rw [mul_comm, RCLike.mul_conj, stdAddChar_unimodular]
  norm_num

/-! ## Unitarity -/

/-- **`schrodingerRep n` is unitary.** The phase `ω(g.c+g.bx)` cancels against its own
conjugate, and the remaining sum reindexes along the shift bijection `Equiv.subRight g.a` of
`ZMod n`. -/
theorem schrodinger_unitary (g : H n) (x y : EuclideanSpace ℂ (ZMod n)) :
    ⟪schrodingerRep n g x, schrodingerRep n g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, schrodingerRep_apply]
  have hterm : ∀ z : ZMod n,
      (⟪ZMod.stdAddChar (g.c + g.b * z) * x (z - g.a),
        ZMod.stdAddChar (g.c + g.b * z) * y (z - g.a)⟫_ℂ : ℂ)
      = ⟪x (z - g.a), y (z - g.a)⟫_ℂ := by
    intro z
    rw [RCLike.inner_apply, RCLike.inner_apply, map_mul]
    have hc := stdAddChar_conj_mul_self n (g.c + g.b * z)
    calc ZMod.stdAddChar (g.c + g.b * z) * y (z - g.a) *
          ((starRingEnd ℂ) (ZMod.stdAddChar (g.c + g.b * z)) * (starRingEnd ℂ) (x (z - g.a)))
        = ((starRingEnd ℂ) (ZMod.stdAddChar (g.c + g.b * z)) * ZMod.stdAddChar (g.c + g.b * z)) *
          (y (z - g.a) * (starRingEnd ℂ) (x (z - g.a))) := by ring
      _ = y (z - g.a) * (starRingEnd ℂ) (x (z - g.a)) := by rw [hc, one_mul]
  rw [Finset.sum_congr rfl (fun z _ => hterm z)]
  exact Fintype.sum_equiv (Equiv.subRight g.a)
    (fun z => (⟪x (z - g.a), y (z - g.a)⟫_ℂ : ℂ)) (fun w => ⟪x w, y w⟫_ℂ)
    (fun z => by rw [Equiv.subRight_apply])

/-! ## The flat pair -/

/-- The flat pair's first vector: `δ₀`. -/
def w : EuclideanSpace ℂ (ZMod n) := EuclideanSpace.single (0 : ZMod n) (1 : ℂ)

/-- The flat pair's second vector: the normalized all-ones vector. -/
def v : EuclideanSpace ℂ (ZMod n) :=
  WithLp.toLp 2 (fun _ : ZMod n => ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ))

@[simp] theorem v_apply (x : ZMod n) : v n x = ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) :=
  PiLp.toLp_apply 2 _ _ x

theorem npos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n

theorem w_norm : ‖w n‖ = 1 := by
  unfold w
  rw [EuclideanSpace.norm_single]
  norm_num

theorem v_norm : ‖v n‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hn := npos n
  have hterm : ∀ i : ZMod n, ‖(v n).ofLp i‖ ^ 2 = 1 / (n : ℝ) := by
    intro i
    show ‖v n i‖ ^ 2 = 1 / (n : ℝ)
    rw [v_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow,
      one_pow, Real.sq_sqrt hn.le]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one_div, div_self hn.ne', Real.sqrt_one]

/-- `ρ g` sends `δ₀` to `single g.a (ω(g.c + g.a·g.b))`. -/
theorem rho_w (g : H n) :
    schrodingerRep n g (w n) = EuclideanSpace.single g.a (ZMod.stdAddChar (g.c + g.a * g.b)) := by
  apply PiLp.ext
  intro x
  simp only [schrodingerRep_apply, w, EuclideanSpace.single_apply]
  rcases eq_or_ne x g.a with hx | hx
  · subst hx
    simp [mul_comm]
  · simp [hx, sub_ne_zero.mpr hx]

/-- **The flat pair.** `‖⟪v, ρ g w⟫‖ = 1/√n` for every `g : H n` — no case analysis. -/
theorem flat_pair_coefficient (g : H n) :
    ‖⟪v n, schrodingerRep n g (w n)⟫_ℂ‖ = 1 / Real.sqrt n := by
  rw [rho_w n, EuclideanSpace.inner_single_right]
  show ‖ZMod.stdAddChar (g.c + g.a * g.b) * (starRingEnd ℂ) (v n g.a)‖ = 1 / Real.sqrt n
  rw [v_apply, Complex.conj_ofReal, norm_mul, stdAddChar_unimodular, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]

/-- The L¹ mass of the flat pair's coefficients: `|H n|/√n`. -/
theorem flat_pair_l1 :
    ∑ g : H n, ‖⟪v n, schrodingerRep n g (w n)⟫_ℂ‖ = (Fintype.card (H n) : ℝ) / Real.sqrt n := by
  rw [Finset.sum_congr rfl (fun g _ => flat_pair_coefficient n g), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-! ## Irreducibility -/

/-- Pointwise evaluation of a finite sum of vectors in `EuclideanSpace ℂ (ZMod n)`. -/
theorem sum_apply {ι' : Type*} (s : Finset ι') (F : ι' → EuclideanSpace ℂ (ZMod n)) (z : ZMod n) :
    (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := by
  have := map_sum (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : ZMod n => ℂ) z) F s
  simpa [PiLp.projₗ_apply] using this

theorem sum_smul_single_apply (s : Finset (ZMod n)) (c : ZMod n → ℂ) (z : ZMod n) :
    (∑ y ∈ s, c y • EuclideanSpace.single y (1 : ℂ)) z = if z ∈ s then c z else 0 := by
  rw [sum_apply n s (fun y : ZMod n => (c y • EuclideanSpace.single y (1 : ℂ) :
    EuclideanSpace ℂ (ZMod n))) z]
  simp only [PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  exact Finset.sum_ite_eq s z c

/-- Every vector decomposes into the standard `δ`-basis. -/
theorem eq_sum_smul_single (g : EuclideanSpace ℂ (ZMod n)) :
    g = ∑ y : ZMod n, g y • EuclideanSpace.single y (1 : ℂ) := by
  apply PiLp.ext
  intro z
  rw [sum_smul_single_apply n Finset.univ (fun y => g y) z, if_pos (Finset.mem_univ z)]

/-- **Character orthogonality.** `∑ b, ω(b·t) = n·[t = 0]`, from `ZMod.stdAddChar`'s
primitivity. -/
theorem char_orthogonality (t : ZMod n) :
    ∑ b : ZMod n, ZMod.stdAddChar (b * t) = if t = 0 then (n : ℂ) else 0 := by
  rw [AddChar.sum_mulShift (R' := ℂ) t (ZMod.isPrimitive_stdAddChar n)]
  split_ifs with h
  · rw [ZMod.card]
  · simp

instance nontrivial_subrepresentation : Nontrivial (Subrepresentation (schrodingerRep n)) := by
  refine ⟨⊥, ⊤, fun h => ?_⟩
  have h2 : (⊥ : Submodule ℂ (EuclideanSpace ℂ (ZMod n))) = ⊤ :=
    congrArg Subrepresentation.toSubmodule h
  exact bot_ne_top h2

/-- **`schrodingerRep n` is irreducible.** Submodule route: any nonzero invariant submodule
contains a nonzero vector `f`, hence (via averaging against the pure-modulation part of the
action + character orthogonality) `EuclideanSpace.single x 1` for some `x`; the pure shifts then
produce `EuclideanSpace.single y 1` for every `y`, spanning the whole space. -/
instance schrodingerRep_irreducible : Representation.IsIrreducible (schrodingerRep n) := by
  classical
  refine ⟨fun σ => ?_⟩
  by_cases hσ : σ = ⊥
  · exact Or.inl hσ
  · refine Or.inr ?_
    have hbot_eq : (⊥ : Subrepresentation (schrodingerRep n)).toSubmodule = ⊥ := rfl
    have htop_eq : (⊤ : Subrepresentation (schrodingerRep n)).toSubmodule = ⊤ := rfl
    have hne : σ.toSubmodule ≠ ⊥ := by
      intro h
      exact hσ (Subrepresentation.toSubmodule_injective (h.trans hbot_eq.symm))
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.ne_bot_iff _ |>.mp hne
    have hx : ∃ x : ZMod n, f x ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hf_ne (PiLp.ext hc)
    obtain ⟨x, hx0⟩ := hx
    -- Step 1: the averaged element lands in `σ` and equals `single x (f x)`.
    have hmem_b : ∀ b : ZMod n,
        schrodingerRep n (⟨0, b, 0⟩ : H n) f ∈ σ.toSubmodule := fun b =>
      σ.apply_mem_toSubmodule ⟨0, b, 0⟩ hf_mem
    have havg_mem : ((n : ℂ)⁻¹) • ∑ b : ZMod n,
        (ZMod.stdAddChar (-(b * x))) • schrodingerRep n (⟨0, b, 0⟩ : H n) f ∈ σ.toSubmodule :=
      Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (hmem_b b)))
    have havg_eq : ((n : ℂ)⁻¹) • ∑ b : ZMod n,
        (ZMod.stdAddChar (-(b * x))) • schrodingerRep n (⟨0, b, 0⟩ : H n) f
        = EuclideanSpace.single x (f x) := by
      apply PiLp.ext
      intro y
      rw [PiLp.smul_apply, smul_eq_mul,
        sum_apply n Finset.univ
          (fun b => ZMod.stdAddChar (-(b * x)) • schrodingerRep n (⟨0, b, 0⟩ : H n) f) y]
      have hterm : ∀ b : ZMod n,
          (ZMod.stdAddChar (-(b * x)) • schrodingerRep n (⟨0, b, 0⟩ : H n) f) y
          = f y * ZMod.stdAddChar (b * (y - x)) := by
        intro b
        rw [PiLp.smul_apply, smul_eq_mul, schrodingerRep_apply]
        show ZMod.stdAddChar (-(b * x)) *
            (ZMod.stdAddChar ((0 : ZMod n) + b * y) * f (y - 0)) = _
        rw [zero_add, sub_zero, ← mul_assoc, ← AddChar.map_add_eq_mul,
          show -(b * x) + b * y = b * (y - x) by ring, mul_comm]
      rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.mul_sum, char_orthogonality n]
      rw [EuclideanSpace.single_apply]
      by_cases hy : y = x
      · rw [hy, sub_self, if_pos rfl, if_pos rfl]
        have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
        field_simp
      · rw [if_neg hy, if_neg (sub_ne_zero.mpr hy), mul_zero, mul_zero]
    rw [havg_eq] at havg_mem
    -- Step 2: scale to isolate `single x 1`.
    have hsingle_x : EuclideanSpace.single x (1 : ℂ) ∈ σ.toSubmodule := by
      have hscaled := Submodule.smul_mem σ.toSubmodule (f x)⁻¹ havg_mem
      have heq : (f x)⁻¹ • EuclideanSpace.single x (f x) = EuclideanSpace.single x (1 : ℂ) := by
        apply PiLp.ext
        intro z
        rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply, EuclideanSpace.single_apply]
        by_cases hz : z = x
        · rw [if_pos hz, if_pos hz, inv_mul_cancel₀ hx0]
        · rw [if_neg hz, if_neg hz, mul_zero]
      rwa [heq] at hscaled
    -- Step 3: pure shifts move `single x 1` to `single y 1`, for every `y`.
    have hsingle_all : ∀ y : ZMod n, EuclideanSpace.single y (1 : ℂ) ∈ σ.toSubmodule := by
      intro y
      have hmem := σ.apply_mem_toSubmodule (⟨y - x, 0, 0⟩ : H n) hsingle_x
      have heq : schrodingerRep n (⟨y - x, 0, 0⟩ : H n) (EuclideanSpace.single x (1 : ℂ))
          = EuclideanSpace.single y (1 : ℂ) := by
        apply PiLp.ext
        intro z
        rw [schrodingerRep_apply]
        show ZMod.stdAddChar ((0 : ZMod n) + 0 * z) * EuclideanSpace.single x (1 : ℂ)
              (z - (y - x)) = EuclideanSpace.single y (1 : ℂ) z
        rw [zero_add, zero_mul, AddChar.map_zero_eq_one, one_mul, EuclideanSpace.single_apply,
          EuclideanSpace.single_apply]
        by_cases hz : z = y
        · have hcond : z - (y - x) = x := by rw [hz]; ring
          rw [if_pos hcond, if_pos hz]
        · have hcond : z - (y - x) ≠ x := by
            intro hcontra
            exact hz (by linear_combination hcontra)
          rw [if_neg hcond, if_neg hz]
      rwa [heq] at hmem
    -- Step 4: the `δ`-basis spans, so `σ = ⊤`.
    have htop : σ.toSubmodule = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro g
      rw [eq_sum_smul_single n g]
      exact Submodule.sum_mem _ (fun y _ => Submodule.smul_mem _ _ (hsingle_all y))
    exact Subrepresentation.toSubmodule_injective (htop.trans htop_eq.symm)

/-! ## The attainment corollary -/

/-- `d = n` exactly. -/
theorem schrodinger_finrank : Module.finrank ℂ (EuclideanSpace ℂ (ZMod n)) = n := by
  rw [finrank_euclideanSpace, ZMod.card]

/-- **The Schrödinger attainment corollary.** The L¹ mass of the flat pair's coefficients hits
the Schur ceiling `|H n|/√n` exactly: `s(H n, Schrödinger) = 1/√n`, composing the flat pair
(`flat_pair_coefficient`) with the flatness dichotomy (`SchurCeiling.flat_iff_l1_eq`), fed
unitarity (`schrodinger_unitary`) and irreducibility (`schrodingerRep_irreducible`). -/
theorem schrodinger_ceiling_attained :
    ∑ g : H n, ‖⟪v n, schrodingerRep n g (w n)⟫_ℂ‖
      = (Fintype.card (H n) : ℝ) / Real.sqrt (Module.finrank ℂ (EuclideanSpace ℂ (ZMod n))) := by
  rw [SchurCeiling.flat_iff_l1_eq (schrodingerRep n) (schrodinger_unitary n) (v n) (w n)
    (v_norm n) (w_norm n)]
  intro g
  rw [schrodinger_finrank]
  exact flat_pair_coefficient n g

end SchrodingerFlat

end

/-
Verification (run manually, not part of the build):

lake env lean Playground/SchrodingerFlat.lean

#print axioms SchrodingerFlat.schrodingerRep
#print axioms SchrodingerFlat.schrodinger_unitary
#print axioms SchrodingerFlat.flat_pair_coefficient
#print axioms SchrodingerFlat.flat_pair_l1
#print axioms SchrodingerFlat.schrodingerRep_irreducible
#print axioms SchrodingerFlat.schrodinger_finrank
#print axioms SchrodingerFlat.schrodinger_ceiling_attained
-- expected: 'X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
