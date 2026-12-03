/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.Mathematics.Variational.LionsVanishing
public import PhyslibAlpha.Mathematics.Variational.ConcentrationCompactness
public import PhyslibAlpha.Mathematics.Variational.ConcentrationFunction

/-!
# Lions' alternative and ground states for the 1D attractive Gross–Pitaevskii functional

The energy `E(u) = ∫ |u'|² - λ ∫ u⁴` on `H¹(ℝ)` satisfies Lions' alternative
`ConcentrationCompactness.LionsAlternative` at every mass `m`: along a subsequence, a minimizing
sequence converges in `L²` up to translations, or vanishes with nonnegative limit energy, or
splits with limit energy at least `I(α) + I(m - α)`. For `λ > 0` and `m > 0` the infimum
`I(m)` is attained (the bright soliton).

## i. Overview

`H¹(ℝ)` is modelled as the set of `L²` classes with a weak derivative, with the `L²`
topology, and translations act by `(y • u)(x) = u (x + y)`. Weak derivatives are unique, so
the kinetic energy is well defined.

On the line the Fourier bound of `LionsVanishing` with the weight `1 + s² ξ²` gives
`‖u‖²_∞ ≤ K (‖u‖₂² / s + s ‖u'‖₂²)` up to a cutoff error, hence the Gagliardo–Nirenberg type
bound `∫ u⁴ ≤ K ‖u‖₂² (‖u‖₂² / s + s ‖u'‖₂²)`. Choosing `s` small makes the energy coercive at
fixed mass, `T ≤ 2E + C`, so minimizing sequences are bounded in `H¹`.

Lions' concentration lemma of `ConcentrationFunction` applied to the densities `u_k² dx`
gives three cases. In the vanishing case the vanishing lemma of `LionsVanishing` makes
`∫ u_k⁴ → 0`. In the compact case the translated sequence is tight, so it converges in `L²`
by `H1Compactness`, and the limit lies in `H¹` by the closedness of the weak gradient. In the
dichotomy case the sequence is cut by `χ(x - y_k)` and `1 - χ(x - y_k)`. The kinetic energy
splits up to `O(1/R)`, the quartic term up to the mass of an annulus, which the concentration
profile makes small, and a rescaling by `√(α / β)` moves the masses of the pieces to `α` and
`m - α`.

For `λ > 0` a wide cutoff rescaled to mass `μ` has negative energy, so `I(μ) < 0`, and the
scaling `u ↦ √θ u` gives strict subadditivity. Lions' alternative then makes minimizing
sequences converge in `L²` up to translations. Along such a sequence `∫ u⁴` converges, being
Lipschitz in `L²` under the uniform `L^∞` bound, and the closedness of the weak gradient bounds
the kinetic energy of the limit, so the limit is a minimizer.

## ii. Key results

- `HasWeakGrad.ae_eq` : weak derivatives are unique.
- `HasWeakGrad.integral_pow_four_le_line` : the Gagliardo–Nirenberg type bound on the line.
- `exists_kinetic_le_energy` : coercivity at fixed mass.
- `groundEnergy_add_le_of_dichotomy` : the energy bound in the dichotomy case.
- `lionsAlternative_gpEnergy` : Lions' alternative for the attractive GP functional.
- `strictSubadditiveAt_gpEnergy` : strict subadditivity of the ground-state energy.
- `exists_minimizer_gpEnergy` : existence of a ground state.

## iii. Table of contents

- A. Uniqueness, a.e. changes and translations of weak gradients
- B. The `L^∞` bound and the Gagliardo–Nirenberg inequality on the line
- C. The space `H¹(ℝ)` and the Gross–Pitaevskii energy
- D. Coercivity
- E. Mass densities, vanishing and compactness
- F. Changing the mass by scaling
- G. Splitting a state with a cutoff
- H. The dichotomy case
- I. Lions' alternative
- J. Existence of a minimizer

## iv. References

- P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The
  locally compact case. Part I*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984), 109–145.
- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Ch. 11.
-/

@[expose] public noncomputable section

namespace ConcentrationCompactness

open MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

/-! ## A. Uniqueness, a.e. changes and translations of weak gradients -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u u' : E → ℝ} {g g' : E → E}

/-- Weak gradients are unique almost everywhere. -/
lemma HasWeakGrad.ae_eq (h : HasWeakGrad u g) (h' : HasWeakGrad u g') : g =ᵐ[volume] g' := by
  refine ae_eq_of_integral_contDiff_smul_eq (h.memLp_grad.locallyIntegrable (by norm_num))
    (h'.memLp_grad.locallyIntegrable (by norm_num)) fun φ hφ hφc => ?_
  have hi : ∀ {G : E → E}, MemLp G 2 → Integrable fun x => φ x • G x := fun hG =>
    (hG.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc
  refine ext_inner_right ℝ fun v => ?_
  have e1 := integral_inner (𝕜 := ℝ) (hi h.memLp_grad) v
  have e2 := integral_inner (𝕜 := ℝ) (hi h'.memLp_grad) v
  rw [real_inner_comm v, ← e1, real_inner_comm v, ← e2]
  have e := (h.integral_eq φ hφ hφc v).symm.trans (h'.integral_eq φ hφ hφc v)
  simp_rw [real_inner_smul_right, mul_comm (φ _), real_inner_comm _ v]
  exact neg_inj.1 e

/-- A weak gradient of `u` is a weak gradient of any `u'` equal to `u` almost everywhere. -/
lemma HasWeakGrad.congr_ae (h : HasWeakGrad u g) (hu : u =ᵐ[volume] u') : HasWeakGrad u' g :=
  ⟨h.memLp.ae_eq hu, h.memLp_grad, fun φ hφ hφc v => by
    rw [← h.integral_eq φ hφ hφc v]
    exact integral_congr_ae (hu.mono fun x hx => by simp only [hx])⟩

/-- Translating a function translates its weak gradient. -/
lemma HasWeakGrad.comp_add_right (h : HasWeakGrad u g) (y : E) :
    HasWeakGrad (fun x => u (x + y)) (fun x => g (x + y)) := by
  have hmp : MeasurePreserving (fun x : E => x + y) volume volume :=
    measurePreserving_add_right volume y
  refine ⟨h.memLp.comp_measurePreserving hmp, h.memLp_grad.comp_measurePreserving hmp,
    fun φ hφ hφc v => ?_⟩
  have hψ : ContDiff ℝ ∞ (fun x => φ (x - y)) := hφ.comp (contDiff_id.sub contDiff_const)
  have hψc : HasCompactSupport (fun x => φ (x - y)) := hφc.comp_homeomorph (Homeomorph.subRight y)
  have key := h.integral_eq _ hψ hψc v
  simp only [fderiv_comp_sub] at key
  rw [← integral_add_right_eq_self (fun x => u x * fderiv ℝ φ (x - y) v) y,
    ← integral_add_right_eq_self (fun x => ⟪g x, v⟫ * φ (x - y)) y] at key
  simpa only [add_sub_cancel_right] using key

/-- Multiplying by a constant multiplies the weak gradient. -/
lemma HasWeakGrad.const_mul (h : HasWeakGrad u g) (c : ℝ) :
    HasWeakGrad (fun x => c * u x) (fun x => c • g x) :=
  ⟨h.memLp.const_mul c, h.memLp_grad.const_smul c, fun φ hφ hφc v => by
    simp_rw [mul_assoc, integral_const_mul, h.integral_eq φ hφ hφc v, real_inner_smul_left,
      mul_assoc, integral_const_mul, mul_neg]⟩

/-- The `L^∞` bound with the scaled weight `1 + s² ‖ξ‖²`, for `u ∈ H¹` vanishing outside a
ball. -/
lemma HasWeakGrad.ae_sq_le_weight (h : HasWeakGrad u g) {R : ℝ}
    (hu : ∀ x, R < ‖x‖ → u x = 0) (hg : ∀ x, R < ‖x‖ → g x = 0) {s : ℝ}
    (hK : Integrable fun ξ : E => (1 + s ^ 2 * ‖ξ‖ ^ 2)⁻¹) :
    ∀ᵐ x, u x ^ 2 ≤ (∫ ξ : E, (1 + s ^ 2 * ‖ξ‖ ^ 2)⁻¹) *
      ((∫ x, u x ^ 2) + s ^ 2 * ∫ x, ‖g x‖ ^ 2) := by
  set f : E → ℂ := fun x => (u x : ℂ)
  have hfu : ∀ x, ‖f x‖ ^ 2 = u x ^ 2 := fun x => by simp [f, Complex.norm_real, sq_abs]
  have h2 : MemLp f 2 := h.memLp.ofReal
  have h1 : Integrable f := integrable_of_memLp_two_of_vanishing (R := R) h2
    fun x hx => by simp [f, hu x hx]
  obtain ⟨hint, heq⟩ := h.integral_norm_sq_mul_fourier hu hg
  have hF2 := integrable_norm_sq_fourier h1 h2
  have hc : Continuous (FourierTransform.fourier f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ (E := E)).continuous₂ h1
  have hA : Integrable fun ξ => (1 + s ^ 2 * ‖ξ‖ ^ 2) * ‖FourierTransform.fourier f ξ‖ ^ 2 := by
    refine (hF2.add (hint.const_mul (s ^ 2))).congr (Eventually.of_forall fun ξ => ?_)
    show ‖FourierTransform.fourier f ξ‖ ^ 2 + s ^ 2 * (‖ξ‖ ^ 2 *
      ‖FourierTransform.fourier f ξ‖ ^ 2) = _
    ring
  obtain ⟨hFi, hCS⟩ := integrable_and_sq_integral_le
    (a := fun ξ => ‖FourierTransform.fourier f ξ‖) (W := fun ξ => 1 + s ^ 2 * ‖ξ‖ ^ 2)
    (fun _ => norm_nonneg _) (fun _ => by positivity) hc.norm.aestronglyMeasurable hA hK
  have hAeq : ∫ ξ, (1 + s ^ 2 * ‖ξ‖ ^ 2) * ‖FourierTransform.fourier f ξ‖ ^ 2 =
      (∫ x, u x ^ 2) + s ^ 2 * ((∫ x, ‖g x‖ ^ 2) / (2 * Real.pi) ^ 2) := by
    have : ∀ ξ : E, (1 + s ^ 2 * ‖ξ‖ ^ 2) * ‖FourierTransform.fourier f ξ‖ ^ 2 =
        ‖FourierTransform.fourier f ξ‖ ^ 2 +
          s ^ 2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier f ξ‖ ^ 2) := fun ξ => by ring
    simp_rw [this]
    rw [integral_add hF2 (hint.const_mul _), integral_const_mul, heq,
      integral_norm_sq_fourier h1 h2]
    simp_rw [hfu]
  have hg0 : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hK0 : 0 ≤ ∫ ξ : E, (1 + s ^ 2 * ‖ξ‖ ^ 2)⁻¹ := integral_nonneg fun _ => by positivity
  have hpi : (∫ x, ‖g x‖ ^ 2) / (2 * Real.pi) ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 :=
    div_le_self hg0 (by nlinarith [Real.two_le_pi])
  filter_upwards [ae_norm_le_integral_norm_fourier h1 h2
    ((integrable_norm_iff hc.aestronglyMeasurable).1 hFi)] with x hx
  calc u x ^ 2 = ‖f x‖ ^ 2 := (hfu x).symm
    _ ≤ (∫ ξ, ‖FourierTransform.fourier f ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ ≤ _ := hCS
    _ ≤ _ := by
      rw [hAeq, mul_comm]
      gcongr

end General

/-! ## B. The `L^∞` bound and the Gagliardo–Nirenberg inequality on the line -/

section Line

variable {u : ℝ → ℝ} {g : ℝ → ℝ}

/-- `∫ (1 + ξ²)⁻¹ dξ` on the line. -/
def lineConst : ℝ := ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹

lemma lineConst_nonneg : 0 ≤ lineConst := integral_nonneg fun _ => by positivity

lemma integral_inv_one_add_sq_mul {s : ℝ} (hs : 0 < s) :
    Integrable (fun ξ : ℝ => (1 + s ^ 2 * ‖ξ‖ ^ 2)⁻¹) ∧
      ∫ ξ : ℝ, (1 + s ^ 2 * ‖ξ‖ ^ 2)⁻¹ = lineConst / s := by
  have e : ∀ ξ : ℝ, (1 + s ^ 2 * ‖ξ‖ ^ 2)⁻¹ = (fun t : ℝ => (1 + t ^ 2)⁻¹) (s * ξ) :=
    fun ξ => by simp [Real.norm_eq_abs, sq_abs, mul_pow]
  simp_rw [e]
  refine ⟨integrable_inv_one_add_sq.comp_mul_left' hs.ne', ?_⟩
  have := Measure.integral_comp_mul_left (fun t : ℝ => (1 + t ^ 2)⁻¹) s
  rw [this, abs_inv, abs_of_pos hs, smul_eq_mul, lineConst,
    inv_mul_eq_div]

/-- The global `L^∞` bound on the line: for every `s > 0`,
`u² ≤ K ((1/s + 2 L² s) ‖u‖₂² + 2 s ‖u'‖₂²)` almost everywhere, with `K = ∫ (1 + ξ²)⁻¹` and
`L` the gradient bound of the unit cutoff. -/
lemma HasWeakGrad.ae_sq_le_line (h : HasWeakGrad u g) {L : ℝ}
    (hL : ∀ R, 0 < R → ∀ x : ℝ, ‖∇ (ConcentrationCompactness.cutoff R) x‖ ≤ L / R)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ x, u x ^ 2 ≤ lineConst * ((1 / s + 2 * L ^ 2 * s) * (∫ x, u x ^ 2) +
      2 * s * ∫ x, ‖g x‖ ^ 2) := by
  obtain ⟨hKi, hKe⟩ := integral_inv_one_add_sq_mul hs
  have hn : ∀ n : ℕ, ∀ᵐ x, ‖x‖ ≤ (n : ℝ) + 1 → u x ^ 2 ≤ lineConst *
      ((1 / s + 2 * L ^ 2 * s) * (∫ x, u x ^ 2) + 2 * s * ∫ x, ‖g x‖ ^ 2) := fun n => by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hR1 : 1 ≤ R := by simp [R]
    have hc := h.cutoff hR
    have hfar : ∀ x : ℝ, 2 * R < ‖x‖ → 2 * R ≤ ‖x‖ := fun _ hx => hx.le
    have hb := hc.ae_sq_le_weight (R := 2 * R)
      (fun x hx => by simp [cutoff_eq_zero hR (hfar x hx)])
      (fun x hx => by simp [cutoff_eq_zero hR (hfar x hx), gradient_cutoff_eq_zero hR hx]) hKi
    have h1 := integral_sq_cutoff_mul_le h R
    have h2 := integral_norm_sq_grad_cutoff_le h hR (hL R hR)
    have hLR : (L / R) ^ 2 ≤ L ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
    have hu0 : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hK0 := lineConst_nonneg
    filter_upwards [hb] with x hx hxR
    rw [cutoff_eq_one hR hxR, one_mul, hKe] at hx
    refine hx.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    have : (∫ x, (ConcentrationCompactness.cutoff R x * u x) ^ 2) + s ^ 2 *
        ∫ x, ‖ConcentrationCompactness.cutoff R x • g x +
          u x • ∇ (ConcentrationCompactness.cutoff R) x‖ ^ 2
        ≤ (∫ x, u x ^ 2) + s ^ 2 * (2 * (∫ x, ‖g x‖ ^ 2) + 2 * L ^ 2 * ∫ x, u x ^ 2) := by
      gcongr
      exact h2.trans (by gcongr)
    calc lineConst * ((∫ x, (ConcentrationCompactness.cutoff R x * u x) ^ 2) +
          s ^ 2 * ∫ x, ‖ConcentrationCompactness.cutoff R x • g x +
            u x • ∇ (ConcentrationCompactness.cutoff R) x‖ ^ 2)
        ≤ lineConst * ((∫ x, u x ^ 2) +
          s ^ 2 * (2 * (∫ x, ‖g x‖ ^ 2) + 2 * L ^ 2 * ∫ x, u x ^ 2)) := by gcongr
      _ = _ := by field_simp; ring
  rw [← ae_all_iff] at hn
  filter_upwards [hn] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact hx n (by linarith)

/-- The Gagliardo–Nirenberg type bound on the line:
`∫ u⁴ ≤ K ‖u‖₂² ((1/s + 2 L² s) ‖u‖₂² + 2 s ‖u'‖₂²)` for every `s > 0`. -/
lemma HasWeakGrad.integral_pow_four_le_line (h : HasWeakGrad u g) {L : ℝ}
    (hL : ∀ R, 0 < R → ∀ x : ℝ, ‖∇ (ConcentrationCompactness.cutoff R) x‖ ≤ L / R)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => u x ^ 4) ∧ ∫ x, u x ^ 4 ≤ lineConst *
      ((1 / s + 2 * L ^ 2 * s) * (∫ x, u x ^ 2) + 2 * s * ∫ x, ‖g x‖ ^ 2) *
        ∫ x, u x ^ 2 := by
  set B := lineConst * ((1 / s + 2 * L ^ 2 * s) * (∫ x, u x ^ 2) + 2 * s * ∫ x, ‖g x‖ ^ 2)
  have hb := h.ae_sq_le_line hL hs
  have hpt : ∀ᵐ x, u x ^ 4 ≤ B * u x ^ 2 := hb.mono fun x hx => by
    calc u x ^ 4 = u x ^ 2 * u x ^ 2 := by ring
      _ ≤ B * u x ^ 2 := by gcongr
  have hint : Integrable fun x => u x ^ 4 :=
    (h.memLp.integrable_sq.const_mul B).mono' (h.memLp.aestronglyMeasurable.pow 4)
      (hpt.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hx)
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hint (h.memLp.integrable_sq.const_mul B) hpt

end Line

/-! ## C. The space `H¹(ℝ)` and the Gross–Pitaevskii energy -/

/-- `H¹(ℝ)` as a subset of `L²(ℝ)`, carrying the `L²` topology. -/
def H1Line : Type :=
  {u : Lp ℝ 2 (volume : Measure ℝ) // ∃ g : ℝ → ℝ, HasWeakGrad (u : ℝ → ℝ) g}

instance : TopologicalSpace H1Line :=
  inferInstanceAs (TopologicalSpace
    {u : Lp ℝ 2 (volume : Measure ℝ) // ∃ g : ℝ → ℝ, HasWeakGrad (u : ℝ → ℝ) g})

namespace H1Line

/-- The underlying `L²` class. -/
def val (u : H1Line) : Lp ℝ 2 (volume : Measure ℝ) := Subtype.val u

/-- A representative function. -/
def toFun (u : H1Line) : ℝ → ℝ := (u.val : ℝ → ℝ)

/-- The weak derivative, chosen. -/
def grad (u : H1Line) : ℝ → ℝ := Classical.choose (Subtype.property u)

lemma hasWeakGrad (u : H1Line) : HasWeakGrad u.toFun u.grad :=
  Classical.choose_spec (Subtype.property u)

/-- The element of `H¹(ℝ)` given by a function with a weak derivative. -/
def ofFun (f g : ℝ → ℝ) (h : HasWeakGrad f g) : H1Line :=
  ⟨h.memLp.toLp f, ⟨g, h.congr_ae h.memLp.coeFn_toLp.symm⟩⟩

lemma toFun_ofFun (f g : ℝ → ℝ) (h : HasWeakGrad f g) :
    (ofFun f g h).toFun =ᵐ[volume] f := h.memLp.coeFn_toLp

lemma ofFun_toFun (u : H1Line) : ofFun u.toFun u.grad u.hasWeakGrad = u :=
  Subtype.ext (Lp.toLp_coeFn u.val (Lp.memLp _))

/-- The mass `∫ u²`. -/
def mass (u : H1Line) : ℝ := ∫ x, u.toFun x ^ 2

/-- The kinetic energy `∫ |u'|²`. -/
def kinetic (u : H1Line) : ℝ := ∫ x, ‖u.grad x‖ ^ 2

/-- The quartic interaction `∫ u⁴`. -/
def quartic (u : H1Line) : ℝ := ∫ x, u.toFun x ^ 4

lemma mass_ofFun (f g : ℝ → ℝ) (h : HasWeakGrad f g) :
    (ofFun f g h).mass = ∫ x, f x ^ 2 :=
  integral_congr_ae ((toFun_ofFun f g h).mono fun x hx => by simp only [hx])

lemma quartic_ofFun (f g : ℝ → ℝ) (h : HasWeakGrad f g) :
    (ofFun f g h).quartic = ∫ x, f x ^ 4 :=
  integral_congr_ae ((toFun_ofFun f g h).mono fun x hx => by simp only [hx])

lemma kinetic_ofFun (f g : ℝ → ℝ) (h : HasWeakGrad f g) :
    (ofFun f g h).kinetic = ∫ x, ‖g x‖ ^ 2 := by
  have h' : HasWeakGrad (ofFun f g h).toFun g := h.congr_ae (toFun_ofFun f g h).symm
  exact integral_congr_ae (((ofFun f g h).hasWeakGrad.ae_eq h').mono fun x hx => by
    simp only [hx])

lemma mass_nonneg (u : H1Line) : 0 ≤ u.mass := integral_nonneg fun _ => sq_nonneg _

lemma kinetic_nonneg (u : H1Line) : 0 ≤ u.kinetic := integral_nonneg fun _ => sq_nonneg _

lemma quartic_nonneg (u : H1Line) : 0 ≤ u.quartic := integral_nonneg fun _ => by positivity

/-- Translations act on `H¹(ℝ)` by `(y • u)(x) = u (x + y)`. -/
instance : SMul ℝ H1Line where
  smul y u := ofFun (fun x => u.toFun (x + y)) (fun x => u.grad (x + y))
    (u.hasWeakGrad.comp_add_right y)

lemma smul_def (y : ℝ) (u : H1Line) : y • u = ofFun (fun x => u.toFun (x + y))
    (fun x => u.grad (x + y)) (u.hasWeakGrad.comp_add_right y) := rfl

end H1Line

/-- The one-dimensional Gross–Pitaevskii energy with attractive coupling `λ`:
`E(u) = ∫ |u'|² - λ ∫ u⁴`. -/
def gpEnergy (lam : ℝ) (u : H1Line) : ℝ := u.kinetic - lam * u.quartic

/-! ## D. Coercivity -/

/-- The gradient bound of the scaled cutoffs on the line. -/
lemma exists_cutoff_bound_line : ∃ L, 0 ≤ L ∧ ∀ R, 0 < R → ∀ x : ℝ,
    ‖∇ (ConcentrationCompactness.cutoff R) x‖ ≤ L / R :=
  exists_norm_gradient_cutoff_le

/-- At fixed mass the kinetic energy is controlled by the energy:
`T(u) ≤ 2 E(u) + C`. -/
lemma exists_kinetic_le_energy {lam : ℝ} (hlam : 0 ≤ lam) (m : ℝ) :
    ∃ C : ℝ, ∀ u : H1Line, u.mass = m → u.kinetic ≤ 2 * gpEnergy lam u + C := by
  obtain ⟨L, hL0, hL⟩ := exists_cutoff_bound_line
  set K := lineConst
  have hK := lineConst_nonneg
  refine ⟨2 * (lam * K * |m| * ((4 * lam * K * |m| + 1) + 2 * L ^ 2) * |m|), fun u hu => ?_⟩
  have hm0 : 0 ≤ m := hu ▸ u.mass_nonneg
  rw [abs_of_nonneg hm0]
  set s : ℝ := 1 / (4 * lam * K * m + 1)
  have hs : 0 < s := by positivity
  obtain ⟨-, hQ⟩ := u.hasWeakGrad.integral_pow_four_le_line hL hs
  change u.quartic ≤ K * ((1 / s + 2 * L ^ 2 * s) * u.mass + 2 * s * u.kinetic) * u.mass at hQ
  rw [hu] at hQ
  have hs1 : s ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [mul_nonneg (mul_nonneg hlam hK) hm0]
  have h2 : 2 * lam * K * m * s ≤ 1 / 2 := by
    rw [show 2 * lam * K * m * s = 2 * lam * K * m / (4 * lam * K * m + 1) by
      simp only [s]; ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hT := u.kinetic_nonneg
  have hlKm : 0 ≤ lam * K * m := by positivity
  unfold gpEnergy
  have hq : lam * u.quartic ≤ lam * K * m * (1 / s + 2 * L ^ 2 * s) * m +
      2 * lam * K * m * s * u.kinetic := by
    calc lam * u.quartic ≤ lam * (K * ((1 / s + 2 * L ^ 2 * s) * m + 2 * s * u.kinetic) * m) :=
          mul_le_mul_of_nonneg_left hQ hlam
      _ = _ := by ring
  have h1s : 1 / s = 4 * lam * K * m + 1 := by simp only [s]; rw [one_div_one_div]
  have hLs : 2 * L ^ 2 * s ≤ 2 * L ^ 2 := by
    calc 2 * L ^ 2 * s ≤ 2 * L ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have : lam * K * m * (1 / s + 2 * L ^ 2 * s) * m ≤
      lam * K * m * ((4 * lam * K * m + 1) + 2 * L ^ 2) * m := by
    rw [h1s]; gcongr
  nlinarith [mul_le_mul_of_nonneg_right h2 hT]

/-- The ground-state energy is bounded below: the energy at mass `m` is at least `-C/2`. -/
lemma bddBelow_gpEnergy {lam : ℝ} (hlam : 0 ≤ lam) (m : ℝ) :
    BddBelow (gpEnergy lam '' (H1Line.mass ⁻¹' {m})) := by
  obtain ⟨C, hC⟩ := exists_kinetic_le_energy hlam m
  refine ⟨-C / 2, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have := hC u hu
  have := u.kinetic_nonneg
  linarith

/-! ## E. Mass densities, vanishing and compactness -/

namespace H1Line

/-- The mass density `u² dx` as a measure. -/
def density (u : H1Line) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (u.toFun x ^ 2)

lemma density_apply (u : H1Line) (S : Set ℝ) :
    u.density S = ENNReal.ofReal (∫ x in S, u.toFun x ^ 2) := by
  rw [density, withDensity_apply', ofReal_integral_eq_lintegral_ofReal
    u.hasWeakGrad.memLp.integrable_sq.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)]

lemma density_univ (u : H1Line) : u.density Set.univ = ENNReal.ofReal u.mass := by
  rw [density_apply, Measure.restrict_univ]; rfl

lemma toFun_smul (y : ℝ) (u : H1Line) :
    (y • u).toFun =ᵐ[volume] fun x => u.toFun (x + y) := toFun_ofFun _ _ _

lemma mass_smul (y : ℝ) (u : H1Line) : (y • u).mass = u.mass := by
  rw [smul_def, mass_ofFun]
  exact integral_add_right_eq_self (fun x => u.toFun x ^ 2) y

lemma kinetic_smul (y : ℝ) (u : H1Line) : (y • u).kinetic = u.kinetic := by
  rw [smul_def, kinetic_ofFun]
  exact integral_add_right_eq_self (fun x => ‖u.grad x‖ ^ 2) y

/-- The mass of a translate outside a ball centred at the origin is the mass outside the
translated ball. -/
lemma integral_tail_smul (y : ℝ) (u : H1Line) (R : ℝ) :
    ∫ x in {x : ℝ | R < ‖x‖}, (y • u).toFun x ^ 2 =
      ∫ x in (closedBall y R)ᶜ, u.toFun x ^ 2 := by
  have hm : MeasurableSet {x : ℝ | R < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  rw [← integral_indicator hm, ← integral_indicator measurableSet_closedBall.compl,
    ← integral_add_right_eq_self (fun x => (closedBall y R)ᶜ.indicator
      (fun x => u.toFun x ^ 2) x) y]
  refine integral_congr_ae ((toFun_smul y u).mono fun x hx => ?_)
  have : x + y ∈ (closedBall y R)ᶜ ↔ x ∈ {x : ℝ | R < ‖x‖} := by
    simp [mem_closedBall, dist_eq_norm]
  dsimp only
  by_cases hx' : x ∈ {x : ℝ | R < ‖x‖}
  · rw [Set.indicator_of_mem hx', Set.indicator_of_mem (this.2 hx'), hx]
  · rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem (mt this.1 hx')]

end H1Line

/-- The tail of an integrable function on the line is small. -/
lemma exists_integral_tail_le {F : ℝ → ℝ} (hF : Integrable F) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∫ x in {x : ℝ | R < ‖x‖}, F x ≤ ε := by
  have hm : ∀ n : ℕ, MeasurableSet {x : ℝ | (n : ℝ) < ‖x‖} := fun n =>
    measurableSet_lt measurable_const measurable_norm
  have ht : Tendsto (fun n : ℕ => ∫ x, {x : ℝ | (n : ℝ) < ‖x‖}.indicator F x) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (F := fun (n : ℕ) x => {x : ℝ | (n : ℝ) < ‖x‖}.indicator F x)
      (f := fun _ => (0 : ℝ)) (fun n => (hF.indicator (hm n)).aestronglyMeasurable) hF.norm
      (fun n => Eventually.of_forall fun x => by
        rw [norm_indicator_eq_indicator_norm]
        exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) x)
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' <|
        (eventually_ge_atTop ⌈‖x‖⌉₊).mono fun n hn => by
          dsimp only
          rw [Set.indicator_of_notMem]
          simp only [Set.mem_ofPred_eq, not_lt]
          exact (Nat.le_ceil _).trans (by exact_mod_cast hn))
    simpa using this
  obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  exact ⟨n, by rw [← integral_indicator (hm n)]; exact hn.le⟩

/-- Vanishing: if the mass in unit balls tends to zero uniformly along an `H¹`-bounded
sequence, the quartic term tends to zero. -/
lemma tendsto_quartic_of_vanishing {u : ℕ → H1Line} {B : ℝ}
    (hB : ∀ k, (u k).mass + (u k).kinetic ≤ B)
    (hvan : Tendsto (fun k => concentration (u k).density 1) atTop (𝓝 0)) :
    Tendsto (fun k => (u k).quartic) atTop (𝓝 0) := by
  have hK : Integrable fun ξ : ℝ => (1 + ‖ξ‖ ^ 2)⁻¹ := by
    simpa [Real.norm_eq_abs, sq_abs] using integrable_inv_one_add_sq
  refine tendsto_integral_pow_four_of_vanishing hK (fun k => (u k).hasWeakGrad) hB
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvan) fun k y => ?_
  have hle := measure_closedBall_le_concentration (u k).density y 1
  have hfin : concentration (u k).density 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [H1Line.density_univ]; exact ENNReal.ofReal_ne_top)
      (concentration_le_measure_univ _ _)
  rw [H1Line.density_apply] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle

/-- Compactness up to translation: if, after translating by `y k`, all the mass stays in
balls of fixed radius, an `H¹`-bounded sequence has translates converging in `H¹(ℝ)` with the
`L²` topology. -/
lemma exists_tendsto_smul_of_tight {u : ℕ → H1Line} {m B : ℝ} (hM : ∀ k, (u k).mass = m)
    (hT : ∀ k, (u k).kinetic ≤ B) {y : ℕ → ℝ}
    (hy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ,
      ∀ᶠ k in atTop, ENNReal.ofReal m < (u k).density (closedBall (y k) R) + ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a : H1Line,
      Tendsto (fun k => y (ψ k) • u (ψ k)) atTop (𝓝 a) := by
  set v : ℕ → H1Line := fun k => y k • u k
  have hB0 : 0 ≤ B := (u 0).kinetic_nonneg.trans (hT 0)
  have hm0 : 0 ≤ m := hM 0 ▸ (u 0).mass_nonneg
  have hvM : ∀ k, (v k).mass = m := fun k => (H1Line.mass_smul _ _).trans (hM k)
  have hvT : ∀ k, (v k).kinetic ≤ B := fun k => (H1Line.kinetic_smul _ _).trans_le (hT k)
  have hint : ∀ k, Integrable fun x => (v k).toFun x ^ 2 := fun k =>
    (v k).hasWeakGrad.memLp.integrable_sq
  have hmono : ∀ k {R R' : ℝ}, R ≤ R' → ∫ x in {x : ℝ | R' < ‖x‖}, (v k).toFun x ^ 2 ≤
      ∫ x in {x : ℝ | R < ‖x‖}, (v k).toFun x ^ 2 := fun k R R' hRR' =>
    setIntegral_mono_set (hint k).integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun x (hx : R' < ‖x‖) => (show R < ‖x‖ from by linarith))
  have htight : ∀ ε > 0, ∃ R, ∀ k, ∫ x in {x : ℝ | R < ‖x‖}, (v k).toFun x ^ 2 ≤ ε := by
    intro ε hε
    obtain ⟨R₁, hR₁⟩ := hy (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hR₁
    choose Rk hRk using fun k => exists_integral_tail_le (hint k) hε
    refine ⟨|R₁| + ∑ k ∈ Finset.range N, |Rk k|, fun k => ?_⟩
    have hR₁ := le_abs_self R₁
    have hR₁' := abs_nonneg R₁
    have hsum : 0 ≤ ∑ k ∈ Finset.range N, |Rk k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_cases hk : N ≤ k
    · refine (hmono k (by linarith : R₁ ≤ _)).trans ?_
      rw [H1Line.integral_tail_smul]
      have h1 := hN k hk
      have hsplit := measure_add_measure_compl (μ := (u k).density)
        (measurableSet_closedBall (x := y k) (ε := R₁))
      rw [H1Line.density_univ, hM k] at hsplit
      rw [← hsplit] at h1
      have hc := (ENNReal.add_lt_add_iff_left (measure_ne_top_of_subset (Set.subset_univ _)
        (by rw [H1Line.density_univ]; exact ENNReal.ofReal_ne_top))).1 h1
      rw [H1Line.density_apply, ENNReal.ofReal_lt_ofReal_iff hε] at hc
      exact hc.le
    · refine (hmono k ?_).trans (hRk k)
      have : |Rk k| ≤ ∑ j ∈ Finset.range N, |Rk j| :=
        Finset.single_le_sum (f := fun j => |Rk j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (not_le.1 hk))
      have := le_abs_self (Rk k)
      linarith
  obtain ⟨ψ, hψ, w, hw⟩ := exists_subseq_tendsto_of_tight (fun k => (v k).hasWeakGrad)
    (C := m + B) (fun k => (hvM k).le.trans (by linarith))
    (fun k => (hvT k).trans (by linarith)) htight
  obtain ⟨G, hG, -⟩ := HasWeakGrad.of_tendsto (fun k => (v (ψ k)).hasWeakGrad) hw
    (B := B) (C := B) (fun k => hvT _) (Eventually.of_forall fun k => hvT _)
  refine ⟨ψ, hψ, ⟨w, G, hG⟩, tendsto_subtype_rng.2 ?_⟩
  refine hw.congr fun k => ?_
  exact Lp.toLp_coeFn _ _

/-! ## F. Changing the mass by scaling -/

namespace H1Line

/-- `c u`. -/
def constMul (c : ℝ) (u : H1Line) : H1Line :=
  ofFun (fun x => c * u.toFun x) (fun x => c • u.grad x) (u.hasWeakGrad.const_mul c)

lemma mass_constMul (c : ℝ) (u : H1Line) : (constMul c u).mass = c ^ 2 * u.mass := by
  rw [constMul, mass_ofFun, mass, ← integral_const_mul]; simp_rw [mul_pow]

lemma kinetic_constMul (c : ℝ) (u : H1Line) : (constMul c u).kinetic = c ^ 2 * u.kinetic := by
  rw [constMul, kinetic_ofFun, kinetic, ← integral_const_mul]
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma quartic_constMul (c : ℝ) (u : H1Line) : (constMul c u).quartic = c ^ 4 * u.quartic := by
  rw [constMul, quartic_ofFun, quartic, ← integral_const_mul]; simp_rw [mul_pow]

end H1Line

/-- A state of mass within `ε ≤ α / 2` of `α` bounds the ground-state energy at mass `α`, up
to an error linear in `ε`. -/
lemma groundEnergy_le_of_mass_near {lam : ℝ} (hlam : 0 ≤ lam) {v : H1Line} {α ε : ℝ}
    (hα : 0 < α) (hεα : ε ≤ α / 2) (hv : |v.mass - α| ≤ ε) :
    groundEnergy (gpEnergy lam) H1Line.mass α ≤
      gpEnergy lam v + 2 * ε / α * (v.kinetic + 3 * lam * v.quartic) := by
  set β := v.mass
  have hβ : α / 2 ≤ β := by have := neg_abs_le (β - α); linarith
  have hβ0 : 0 < β := by linarith
  set θ := α / β
  have hθ0 : 0 ≤ θ := by positivity
  have hθ2 : θ ≤ 2 := by
    rw [div_le_iff₀ hβ0]; linarith
  have hθ1 : |θ - 1| ≤ 2 * ε / α := by
    have : θ - 1 = (α - β) / β := by simp only [θ]; field_simp
    rw [this, abs_div, abs_of_pos hβ0, abs_sub_comm, div_le_div_iff₀ hβ0 hα]
    nlinarith [abs_nonneg (β - α)]
  have hθ21 : |θ ^ 2 - 1| ≤ 3 * (2 * ε / α) := by
    rw [show θ ^ 2 - 1 = (θ - 1) * (θ + 1) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ θ + 1)]
    calc |θ - 1| * (θ + 1) ≤ 2 * ε / α * 3 := by
          gcongr
          · exact (abs_nonneg _).trans hθ1
          · linarith
      _ = _ := by ring
  set w := H1Line.constMul (Real.sqrt θ) v
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ0
  have hw : w.mass = α := by
    rw [H1Line.mass_constMul, hsq]; show α / β * β = α; field_simp
  have hEw : gpEnergy lam w = θ * v.kinetic - lam * θ ^ 2 * v.quartic := by
    rw [gpEnergy, H1Line.kinetic_constMul, H1Line.quartic_constMul, hsq,
      show Real.sqrt θ ^ 4 = (Real.sqrt θ ^ 2) ^ 2 by ring, hsq]; ring
  have hle : groundEnergy (gpEnergy lam) H1Line.mass α ≤ gpEnergy lam w :=
    csInf_le (bddBelow_gpEnergy hlam α) ⟨w, hw, rfl⟩
  have hT := v.kinetic_nonneg
  have hQ := v.quartic_nonneg
  have e1 : (θ - 1) * v.kinetic ≤ 2 * ε / α * v.kinetic :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hT).trans (mul_le_mul_of_nonneg_right hθ1 hT)
  have e2 : -(θ ^ 2 - 1) * (lam * v.quartic) ≤ 3 * (2 * ε / α) * (lam * v.quartic) :=
    (mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hθ21 (by positivity))
  rw [hEw] at hle
  rw [show gpEnergy lam v = v.kinetic - lam * v.quartic from rfl]
  linear_combination hle + e1 + e2

/-! ## G. Splitting a state with a cutoff -/

section Split

variable (y : ℝ) {R : ℝ}

lemma gradient_cutoff_sub (R : ℝ) (x : ℝ) :
    ∇ (fun x : ℝ => ConcentrationCompactness.cutoff R (x - y)) x =
      ∇ (ConcentrationCompactness.cutoff R) (x - y) := by
  simp only [gradient]; rw [fderiv_comp_sub]

lemma gradient_one_sub_cutoff_sub (R : ℝ) (x : ℝ) :
    ∇ (fun x : ℝ => 1 - ConcentrationCompactness.cutoff R (x - y)) x =
      -∇ (ConcentrationCompactness.cutoff R) (x - y) := by
  simp only [gradient]
  rw [fderiv_const_sub, fderiv_comp_sub, map_neg]

lemma exists_abs_gradient_cutoff_le (hR : 0 < R) :
    ∃ ℓ, 0 ≤ ℓ ∧ ∀ x : ℝ, |∇ (ConcentrationCompactness.cutoff R) x| ≤ ℓ := by
  obtain ⟨L, hL0, hL⟩ := exists_cutoff_bound_line
  exact ⟨L / R, by positivity, fun x => by rw [← Real.norm_eq_abs]; exact hL R hR x⟩

namespace H1Line

lemma hasWeakGrad_splitIn (u : H1Line) (hR : 0 < R) :
    HasWeakGrad (fun x => ConcentrationCompactness.cutoff R (x - y) * u.toFun x)
      (fun x => ConcentrationCompactness.cutoff R (x - y) • u.grad x +
        u.toFun x • ∇ (fun x : ℝ => ConcentrationCompactness.cutoff R (x - y)) x) := by
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_abs_gradient_cutoff_le hR
  refine u.hasWeakGrad.mul_left ((contDiff_cutoff R).comp (contDiff_id.sub contDiff_const))
    (C := max 1 ℓ) (fun x => ?_) (fun x => ?_)
  · rw [abs_of_nonneg (cutoff_nonneg _ _)]
    exact (cutoff_le_one _ _).trans (le_max_left _ _)
  · rw [gradient_cutoff_sub, Real.norm_eq_abs]; exact (hℓ _).trans (le_max_right _ _)

lemma hasWeakGrad_splitOut (u : H1Line) (hR : 0 < R) :
    HasWeakGrad (fun x => (1 - ConcentrationCompactness.cutoff R (x - y)) * u.toFun x)
      (fun x => (1 - ConcentrationCompactness.cutoff R (x - y)) • u.grad x +
        u.toFun x • ∇ (fun x : ℝ => 1 - ConcentrationCompactness.cutoff R (x - y)) x) := by
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_abs_gradient_cutoff_le hR
  refine u.hasWeakGrad.mul_left
    (contDiff_const.sub ((contDiff_cutoff R).comp (contDiff_id.sub contDiff_const)))
    (C := max 1 ℓ) (fun x => ?_) (fun x => ?_)
  · rw [abs_of_nonneg (by linarith [cutoff_le_one (E := ℝ) R (x - y)])]
    linarith [cutoff_nonneg (E := ℝ) R (x - y), le_max_left 1 ℓ]
  · rw [gradient_one_sub_cutoff_sub, norm_neg, Real.norm_eq_abs]
    exact (hℓ _).trans (le_max_right _ _)

/-- The part of `u` inside the ball of radius about `R` around `y`. -/
def splitIn (u : H1Line) (hR : 0 < R) : H1Line := ofFun _ _ (u.hasWeakGrad_splitIn y hR)

/-- The part of `u` outside the ball of radius about `2R` around `y`. -/
def splitOut (u : H1Line) (hR : 0 < R) : H1Line := ofFun _ _ (u.hasWeakGrad_splitOut y hR)

variable {y}

lemma cutoff_sub_eq_one (hR : 0 < R) {x : ℝ} (hx : x ∈ closedBall y R) :
    ConcentrationCompactness.cutoff R (x - y) = 1 :=
  cutoff_eq_one hR (by rwa [mem_closedBall, dist_eq_norm] at hx)

lemma cutoff_sub_eq_zero (hR : 0 < R) {x : ℝ} (hx : x ∉ closedBall y (2 * R)) :
    ConcentrationCompactness.cutoff R (x - y) = 0 :=
  cutoff_eq_zero hR (by rw [mem_closedBall, dist_eq_norm, not_le] at hx; exact hx.le)

lemma kinetic_split_le (u : H1Line) (hR : 0 < R) {ℓ : ℝ}
    (hℓ : ∀ x : ℝ, |∇ (ConcentrationCompactness.cutoff R) x| ≤ ℓ) :
    (u.splitIn y hR).kinetic + (u.splitOut y hR).kinetic ≤
      u.kinetic + ℓ * (2 * ℓ * u.mass + u.kinetic + u.mass) := by
  have hℓ0 : 0 ≤ ℓ := (abs_nonneg _).trans (hℓ 0)
  rw [splitIn, splitOut, kinetic_ofFun, kinetic_ofFun]
  have hi1 := (memLp_two_iff_integrable_sq_norm
    (u.hasWeakGrad_splitIn y hR).memLp_grad.aestronglyMeasurable).1
    (u.hasWeakGrad_splitIn y hR).memLp_grad
  have hi2 := (memLp_two_iff_integrable_sq_norm
    (u.hasWeakGrad_splitOut y hR).memLp_grad.aestronglyMeasurable).1
    (u.hasWeakGrad_splitOut y hR).memLp_grad
  have hga := (memLp_two_iff_integrable_sq_norm
    u.hasWeakGrad.memLp_grad.aestronglyMeasurable).1 u.hasWeakGrad.memLp_grad
  have hub := u.hasWeakGrad.memLp.integrable_sq
  rw [← integral_add hi1 hi2]
  have hrhs : u.kinetic + ℓ * (2 * ℓ * u.mass + u.kinetic + u.mass) =
      ∫ x, (‖u.grad x‖ ^ 2 + ℓ * (2 * ℓ * u.toFun x ^ 2 + ‖u.grad x‖ ^ 2 + u.toFun x ^ 2)) := by
    rw [integral_add hga, integral_const_mul, integral_add, integral_add, integral_const_mul]
    · rfl
    · exact hub.const_mul _
    · exact hga
    · exact (hub.const_mul _).add hga
    · exact hub
    · exact (((hub.const_mul _).add hga).add hub).const_mul _
  rw [hrhs]
  refine integral_mono (hi1.add hi2) (hga.add ((((hub.const_mul _).add hga).add hub).const_mul _))
    fun x => ?_
  simp only [gradient_cutoff_sub, gradient_one_sub_cutoff_sub, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  set c := ConcentrationCompactness.cutoff R (x - y)
  set d := ∇ (ConcentrationCompactness.cutoff R) (x - y)
  set a := u.grad x
  set b := u.toFun x
  have hc0 : 0 ≤ c := cutoff_nonneg _ _
  have hc1 : c ≤ 1 := cutoff_le_one _ _
  have hd : |d| ≤ ℓ := hℓ _
  have hd2 : d ^ 2 ≤ ℓ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have e : (c * a + b * d) ^ 2 + ((1 - c) * a + b * -d) ^ 2 =
      (c ^ 2 + (1 - c) ^ 2) * a ^ 2 + 2 * b ^ 2 * d ^ 2 + 2 * (2 * c - 1) * a * b * d := by ring
  have h1 : (c ^ 2 + (1 - c) ^ 2) * a ^ 2 ≤ a ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg a) (by nlinarith)
  have h2 : 2 * b ^ 2 * d ^ 2 ≤ 2 * b ^ 2 * ℓ ^ 2 := by gcongr
  have h3 : 2 * (2 * c - 1) * a * b * d ≤ ℓ * (a ^ 2 + b ^ 2) := by
    have hcc : |2 * c - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc 2 * (2 * c - 1) * a * b * d ≤ |2 * (2 * c - 1) * a * b * d| := le_abs_self _
      _ = 2 * |2 * c - 1| * (|a| * |b|) * |d| := by
          simp only [abs_mul, abs_two]; ring
      _ ≤ 2 * 1 * (|a| * |b|) * ℓ := by gcongr
      _ ≤ ℓ * (a ^ 2 + b ^ 2) := by
          nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  rw [e]
  nlinarith

lemma mass_splitIn_mem (u : H1Line) (hR : 0 < R) :
    ∫ x in closedBall y R, u.toFun x ^ 2 ≤ (u.splitIn y hR).mass ∧
      (u.splitIn y hR).mass ≤ ∫ x in closedBall y (2 * R), u.toFun x ^ 2 := by
  have hub := u.hasWeakGrad.memLp.integrable_sq
  have hin : Integrable fun x => (ConcentrationCompactness.cutoff R (x - y) * u.toFun x) ^ 2 :=
    (u.hasWeakGrad_splitIn y hR).memLp.integrable_sq
  rw [splitIn, mass_ofFun, ← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall]
  constructor
  · refine integral_mono (hub.indicator measurableSet_closedBall) hin fun x => ?_
    by_cases hx : x ∈ closedBall y R
    · rw [Set.indicator_of_mem hx, cutoff_sub_eq_one hR hx, one_mul]
    · rw [Set.indicator_of_notMem hx]; positivity
  · refine integral_mono hin (hub.indicator measurableSet_closedBall) fun x => ?_
    by_cases hx : x ∈ closedBall y (2 * R)
    · rw [Set.indicator_of_mem hx, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (cutoff_nonneg _ _) (cutoff_le_one _ _))
    · rw [Set.indicator_of_notMem hx, cutoff_sub_eq_zero hR hx]; simp

lemma mass_splitOut_mem (u : H1Line) (hR : 0 < R) :
    u.mass - ∫ x in closedBall y (2 * R), u.toFun x ^ 2 ≤ (u.splitOut y hR).mass ∧
      (u.splitOut y hR).mass ≤ u.mass - ∫ x in closedBall y R, u.toFun x ^ 2 := by
  have hub := u.hasWeakGrad.memLp.integrable_sq
  have hout : Integrable fun x =>
      ((1 - ConcentrationCompactness.cutoff R (x - y)) * u.toFun x) ^ 2 :=
    (u.hasWeakGrad_splitOut y hR).memLp.integrable_sq
  have hc : ∀ S : Set ℝ, MeasurableSet S →
      u.mass - ∫ x in S, u.toFun x ^ 2 = ∫ x, Sᶜ.indicator (fun x => u.toFun x ^ 2) x :=
    fun S hS => by
      rw [integral_indicator hS.compl, mass, ← integral_add_compl hS hub]; ring
  rw [splitOut, mass_ofFun, hc _ measurableSet_closedBall, hc _ measurableSet_closedBall]
  constructor
  · refine integral_mono (hub.indicator measurableSet_closedBall.compl) hout fun x => ?_
    by_cases hx : x ∈ closedBall y (2 * R)
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]; positivity
    · rw [Set.indicator_of_mem (Set.mem_compl hx), cutoff_sub_eq_zero hR hx]; simp
  · refine integral_mono hout (hub.indicator measurableSet_closedBall.compl) fun x => ?_
    by_cases hx : x ∈ closedBall y R
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), cutoff_sub_eq_one hR hx]; simp
    · rw [Set.indicator_of_mem (Set.mem_compl hx), mul_pow]
      have h0 := cutoff_nonneg (E := ℝ) R (x - y)
      have h1 := cutoff_le_one (E := ℝ) R (x - y)
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))

lemma _root_.ConcentrationCompactness.HasWeakGrad.integrable_pow_four {f g : ℝ → ℝ}
    (h : HasWeakGrad f g) : Integrable fun x => f x ^ 4 := by
  obtain ⟨L, -, hL⟩ := exists_cutoff_bound_line
  exact (h.integral_pow_four_le_line hL one_pos).1

lemma integrable_pow_four (u : H1Line) : Integrable fun x => u.toFun x ^ 4 :=
  u.hasWeakGrad.integrable_pow_four

lemma quartic_splitIn_le (u : H1Line) (hR : 0 < R) : (u.splitIn y hR).quartic ≤ u.quartic := by
  rw [splitIn, quartic_ofFun]
  refine integral_mono (u.hasWeakGrad_splitIn y hR).integrable_pow_four u.integrable_pow_four
    fun x => ?_
  rw [mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (cutoff_nonneg _ _) (cutoff_le_one _ _))

lemma quartic_splitOut_le (u : H1Line) (hR : 0 < R) :
    (u.splitOut y hR).quartic ≤ u.quartic := by
  rw [splitOut, quartic_ofFun]
  refine integral_mono (u.hasWeakGrad_splitOut y hR).integrable_pow_four u.integrable_pow_four
    fun x => ?_
  rw [mul_pow]
  have h0 := cutoff_nonneg (E := ℝ) R (x - y)
  have h1 := cutoff_le_one (E := ℝ) R (x - y)
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by linarith) (by linarith))

lemma quartic_le_split (u : H1Line) (hR : 0 < R) {B : ℝ} (hb : ∀ᵐ x, u.toFun x ^ 2 ≤ B) :
    u.quartic ≤ (u.splitIn y hR).quartic + (u.splitOut y hR).quartic +
      B * ((∫ x in closedBall y (2 * R), u.toFun x ^ 2) -
        ∫ x in closedBall y R, u.toFun x ^ 2) := by
  have hub := u.hasWeakGrad.memLp.integrable_sq
  have hi1 := (u.hasWeakGrad_splitIn y hR).integrable_pow_four
  have hi2 := (u.hasWeakGrad_splitOut y hR).integrable_pow_four
  have hind : Integrable fun x => (closedBall y (2 * R)).indicator (fun x => u.toFun x ^ 2) x -
      (closedBall y R).indicator (fun x => u.toFun x ^ 2) x :=
    (hub.indicator measurableSet_closedBall).sub (hub.indicator measurableSet_closedBall)
  rw [splitIn, splitOut, quartic_ofFun, quartic_ofFun,
    ← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
    ← integral_sub (hub.indicator measurableSet_closedBall)
      (hub.indicator measurableSet_closedBall), ← integral_const_mul, ← integral_add hi1 hi2,
    ← integral_add (f := fun a => (ConcentrationCompactness.cutoff R (a - y) * u.toFun a) ^ 4 +
      ((1 - ConcentrationCompactness.cutoff R (a - y)) * u.toFun a) ^ 4)
      (hi1.add hi2) (hind.const_mul B)]
  refine integral_mono_ae u.integrable_pow_four ((hi1.add hi2).add (hind.const_mul B))
    (hb.mono fun x hx => ?_)
  dsimp only
  by_cases h1 : x ∈ closedBall y R
  · have h2 : x ∈ closedBall y (2 * R) :=
      closedBall_subset_closedBall (by linarith) h1
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, cutoff_sub_eq_one hR h1]; simp
  by_cases h2 : x ∈ closedBall y (2 * R)
  · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1, sub_zero]
    have : u.toFun x ^ 4 ≤ B * u.toFun x ^ 2 := by
      calc u.toFun x ^ 4 = u.toFun x ^ 2 * u.toFun x ^ 2 := by ring
        _ ≤ B * u.toFun x ^ 2 := by gcongr
    have : 0 ≤ (ConcentrationCompactness.cutoff R (x - y) * u.toFun x) ^ 4 +
        ((1 - ConcentrationCompactness.cutoff R (x - y)) * u.toFun x) ^ 4 := by positivity
    linarith
  · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h1, cutoff_sub_eq_zero hR h2]; simp

end H1Line

end Split

/-! ## H. The dichotomy case -/

/-- The essential bound on `u²` along an `H¹`-bounded sequence of fixed mass. -/
lemma exists_ae_sq_le_of_bounded {m B : ℝ} :
    ∃ Binf, 0 ≤ Binf ∧ ∀ v : H1Line, v.mass = m → v.kinetic ≤ B →
      (∀ᵐ x, v.toFun x ^ 2 ≤ Binf) ∧ v.quartic ≤ Binf * m := by
  obtain ⟨L, hL0, hL⟩ := exists_cutoff_bound_line
  refine ⟨lineConst * ((1 + 2 * L ^ 2) * |m| + 2 * |B|), by
    have := lineConst_nonneg; positivity, fun v hm hB => ?_⟩
  set Bf := lineConst * ((1 + 2 * L ^ 2) * |m| + 2 * |B|)
  have hb := v.hasWeakGrad.ae_sq_le_line hL one_pos
  have hb' : ∀ᵐ x, v.toFun x ^ 2 ≤ Bf :=
    hb.mono fun x hx => hx.trans (by
      change lineConst * ((1 / 1 + 2 * L ^ 2 * 1) * v.mass + 2 * 1 * v.kinetic) ≤ _
      refine mul_le_mul_of_nonneg_left ?_ lineConst_nonneg
      rw [hm, div_one, mul_one, mul_one]
      have h1 : (1 + 2 * L ^ 2) * m ≤ (1 + 2 * L ^ 2) * |m| :=
        mul_le_mul_of_nonneg_left (le_abs_self m) (by positivity)
      linarith [le_abs_self B])
  refine ⟨hb', ?_⟩
  rw [← hm, H1Line.mass, ← integral_const_mul]
  refine integral_mono_ae v.integrable_pow_four
    (v.hasWeakGrad.memLp.integrable_sq.const_mul _) (hb'.mono fun x hx => ?_)
  calc v.toFun x ^ 4 = v.toFun x ^ 2 * v.toFun x ^ 2 := by ring
    _ ≤ _ := by show _ ≤ Bf * v.toFun x ^ 2; gcongr

/-- In the dichotomy case of Lions' lemma, the limit energy of an `H¹`-bounded sequence of
mass `m` is at least `I(α) + I(m - α)`. -/
lemma groundEnergy_add_le_of_dichotomy {lam : ℝ} (hlam : 0 ≤ lam) {u : ℕ → H1Line} {m B : ℝ}
    (hM : ∀ k, (u k).mass = m) (hT : ∀ k, (u k).kinetic ≤ B) {α : ℝ} (hα : 0 < α)
    (hαm : α < m) {r : ℕ → ℝ}
    (hP : IsConcentrationProfile (fun k => (u k).density) (ENNReal.ofReal α) r) {I : ℝ}
    (hI : Tendsto (fun k => gpEnergy lam (u k)) atTop (𝓝 I)) :
    groundEnergy (gpEnergy lam) H1Line.mass α +
      groundEnergy (gpEnergy lam) H1Line.mass (m - α) ≤ I := by
  obtain ⟨L, hL0, hL⟩ := exists_cutoff_bound_line
  obtain ⟨Binf, hBinf0, hBinf⟩ := exists_ae_sq_le_of_bounded (m := m) (B := B)
  have hB0 : 0 ≤ B := (u 0).kinetic_nonneg.trans (hT 0)
  have hm0 : 0 ≤ m := by linarith
  set C1 := B + 1 + 3 * lam * (Binf * m)
  have hC1 : 0 ≤ C1 := by positivity
  set Ctot := (2 / α + 2 / (m - α)) * C1 + 1 + 2 * lam * Binf
  have hmα : 0 < m - α := by linarith
  have hCtot : 0 ≤ Ctot := by positivity
  set G := groundEnergy (gpEnergy lam) H1Line.mass
  -- the estimate for a fixed small `ε`
  have key : ∀ ε, 0 < ε → ε ≤ 1 → ε ≤ α / 2 → ε ≤ (m - α) / 2 →
      G α + G (m - α) ≤ I + ε * Ctot := by
    intro ε hε hε1 hεα hεm
    obtain ⟨R₀, y, hy⟩ := hP.dichotomy (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    set X := 2 * L * m + B + m
    have hX : 0 ≤ X := by positivity
    set R := max (max R₀ 1) (L * X / ε)
    have hR1 : 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hR : 0 < R := by linarith
    have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hℓ : L / R * X ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      have : L * X / ε ≤ R := le_max_right _ _
      rw [div_le_iff₀ hε] at this; linarith
    have hℓL : L / R ≤ L := div_le_self hL0 hR1
    have hev : ∀ᶠ k in atTop, G α + G (m - α) ≤ gpEnergy lam (u k) + ε * Ctot := by
      filter_upwards [hy, hP.tendsto_radius.eventually_ge_atTop (2 * R)] with k hk hk2
      obtain ⟨-, hin, hout, -⟩ := hk
      set v := u k
      have hvM := hM k
      have hvT := hT k
      obtain ⟨hvb, hvQ⟩ := hBinf v hvM hvT
      set a := ∫ x in closedBall (y k) R, v.toFun x ^ 2
      set b := ∫ x in closedBall (y k) (2 * R), v.toFun x ^ 2
      have ha : α < a + ε := by
        have h1 : v.density (closedBall (y k) R₀) ≤ v.density (closedBall (y k) R) :=
          measure_mono (closedBall_subset_closedBall hRR₀)
        have h2 := hin.trans_le (add_le_add h1 le_rfl)
        rw [H1Line.density_apply, ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
          hε.le, ENNReal.ofReal_lt_ofReal_iff'] at h2
        exact h2.1
      have hb : b < α + ε := by
        have h1 : v.density (closedBall (y k) (2 * R)) ≤ v.density (closedBall (y k) (r k)) :=
          measure_mono (closedBall_subset_closedBall hk2)
        have h2 := h1.trans_lt hout
        rw [H1Line.density_apply, ← ENNReal.ofReal_add hα.le hε.le,
          ENNReal.ofReal_lt_ofReal_iff (by linarith)] at h2
        exact h2
      obtain ⟨hin1, hin2⟩ := v.mass_splitIn_mem (y := y k) hR
      obtain ⟨hout1, hout2⟩ := v.mass_splitOut_mem (y := y k) hR
      rw [hvM] at hout1 hout2
      set A := v.splitIn (y k) hR
      set C := v.splitOut (y k) hR
      have hkin := v.kinetic_split_le (y := y k) hR (ℓ := L / R)
        (fun x => by rw [← Real.norm_eq_abs]; exact hL R hR x)
      rw [hvM] at hkin
      have herrT : L / R * (2 * (L / R) * m + v.kinetic + m) ≤ ε := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hℓ
        have h2 : 2 * (L / R) * m ≤ 2 * L * m := by gcongr
        simp only [X]; linarith
      have hQs := v.quartic_le_split (y := y k) hR hvb
      have hQA := v.quartic_splitIn_le (y := y k) hR
      have hQC := v.quartic_splitOut_le (y := y k) hR
      have hA := groundEnergy_le_of_mass_near hlam (v := A) hα hεα
        (abs_le.2 ⟨by linarith, by linarith⟩)
      have hC := groundEnergy_le_of_mass_near hlam (v := C) hmα hεm
        (abs_le.2 ⟨by linarith, by linarith⟩)
      have hTA : A.kinetic + 3 * lam * A.quartic ≤ C1 := by
        have := C.kinetic_nonneg
        have : lam * A.quartic ≤ lam * (Binf * m) := by gcongr; linarith
        linarith
      have hTC : C.kinetic + 3 * lam * C.quartic ≤ C1 := by
        have := A.kinetic_nonneg
        have : lam * C.quartic ≤ lam * (Binf * m) := by gcongr; linarith
        linarith
      have e1 : 2 * ε / α * (A.kinetic + 3 * lam * A.quartic) ≤ ε * (2 / α * C1) := by
        rw [show ε * (2 / α * C1) = 2 * ε / α * C1 by ring]; gcongr
      have e2 : 2 * ε / (m - α) * (C.kinetic + 3 * lam * C.quartic) ≤
          ε * (2 / (m - α) * C1) := by
        rw [show ε * (2 / (m - α) * C1) = 2 * ε / (m - α) * C1 by ring]; gcongr
      have hab : b - a ≤ 2 * ε := by linarith
      have e3 : lam * (Binf * (b - a)) ≤ lam * (Binf * (2 * ε)) := by gcongr
      simp only [gpEnergy] at hA hC ⊢
      rw [show ε * Ctot = ε * (2 / α * C1) + ε * (2 / (m - α) * C1) + ε +
        2 * lam * Binf * ε by simp only [Ctot]; ring]
      nlinarith
    exact ge_of_tendsto (hI.add_const _) hev
  -- letting `ε → 0`
  by_contra hcon
  push Not at hcon
  set D := G α + G (m - α) - I
  have hD : 0 < D := by simp only [D]; linarith
  set ε := min (min 1 (α / 2)) (min ((m - α) / 2) (D / (2 * (Ctot + 1))))
  have hε : 0 < ε := by positivity
  have h := key ε hε ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))
  have hεD : ε ≤ D / (2 * (Ctot + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hεD
  nlinarith

/-! ## I. Lions' alternative -/

/-- **Lions' alternative for the one-dimensional attractive Gross–Pitaevskii functional**
`E(u) = ∫ |u'|² - λ ∫ u⁴` on `H¹(ℝ)` with the `L²` topology, translations as symmetry. -/
theorem lionsAlternative_gpEnergy {lam : ℝ} (hlam : 0 ≤ lam) (m : ℝ) :
    LionsAlternative (gpEnergy lam) H1Line.mass ℝ m := by
  intro u hu
  set I := groundEnergy (gpEnergy lam) H1Line.mass m
  obtain ⟨C, hC⟩ := exists_kinetic_le_energy hlam m
  obtain ⟨Emax, hEmax⟩ := hu.2.bddAbove_range
  have hT : ∀ k, (u k).kinetic ≤ 2 * Emax + C := fun k =>
    (hC _ (hu.1 k)).trans (by linarith [hEmax ⟨k, rfl⟩])
  obtain ⟨φ, hφ, α, hαm, r, hprof⟩ := exists_subseq_isConcentrationProfile
    (fun k => (u k).density) ENNReal.ofReal_ne_top (m := ENNReal.ofReal m)
    fun k => by rw [H1Line.density_univ, hu.1 k]
  have hlimE : Tendsto (fun k => gpEnergy lam (u (φ k))) atTop (𝓝 I) :=
    hu.2.comp hφ.tendsto_atTop
  have hliminf : liminf (fun k => gpEnergy lam (u (φ k))) atTop = I := hlimE.liminf_eq
  have hM : ∀ k, (u (φ k)).mass = m := fun k => hu.1 _
  have hTφ : ∀ k, (u (φ k)).kinetic ≤ 2 * Emax + C := fun k => hT _
  by_cases hα0 : α = 0
  · -- vanishing
    subst hα0
    refine ⟨φ, hφ, Or.inr (Or.inl ?_)⟩
    rw [hliminf]
    have hQ := tendsto_quartic_of_vanishing (u := fun k => u (φ k)) (B := m + (2 * Emax + C))
      (fun k => by rw [hM k]; linarith [hTφ k]) (hprof.vanishing 1)
    refine le_of_tendsto_of_tendsto' (by simpa using hQ.const_mul (-lam)) hlimE fun k => ?_
    have := (u (φ k)).kinetic_nonneg
    simp only [gpEnergy]; linarith
  by_cases hαm' : α = ENNReal.ofReal m
  · -- compactness up to translations
    subst hαm'
    obtain ⟨y, hy⟩ := hprof.tight (fun k => by rw [H1Line.density_univ, hM k])
    obtain ⟨ψ, hψ, a, ha⟩ := exists_tendsto_smul_of_tight (u := fun k => u (φ k)) hM hTφ hy
    exact ⟨φ ∘ ψ, hφ.comp hψ, Or.inl ⟨(fun k => y (ψ k)), a, ha⟩⟩
  · -- dichotomy
    have hαtop : α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hαm
    have hpos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
    have hlt : α.toReal < m :=
      (ENNReal.lt_ofReal_iff_toReal_lt hαtop).1 (lt_of_le_of_ne hαm hαm')
    refine ⟨φ, hφ, Or.inr (Or.inr ⟨α.toReal, hpos, hlt, ?_⟩)⟩
    rw [hliminf]
    exact groundEnergy_add_le_of_dichotomy hlam hM hTφ hpos hlt
      (by rwa [ENNReal.ofReal_toReal hαtop]) hlimE

/-! ## J. Existence of a minimizer -/

section Minimizer

/-- A smooth compactly supported function has its gradient as weak gradient. -/
lemma hasWeakGrad_of_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : HasWeakGrad ψ (∇ ψ) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hgc : Continuous (∇ ψ) := continuous_gradient hψ1
  have hgs : HasCompactSupport (∇ ψ) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (by simp)
  refine ⟨hψ.continuous.memLp_of_hasCompactSupport hc,
    hgc.memLp_of_hasCompactSupport hgs, fun φ hφ hφc v => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdψ : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ψ)
    (g := φ) (v := v)
    ((hdψ.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    ((hψ.continuous.mul hdφ).integrable_of_hasCompactSupport hc.mul_right)
    ((hψ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hψ1.differentiable one_ne_zero x) (fun x _ => hφ1.differentiable one_ne_zero x)
  rw [key]; simp only [inner_gradient_eq_fderiv]

lemma hasCompactSupport_cutoff_line {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (ConcentrationCompactness.cutoff (E := ℝ) R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * R)) fun x hx =>
    cutoff_eq_zero hR (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)

lemma hasWeakGrad_cutoff_line {R : ℝ} (hR : 0 < R) :
    HasWeakGrad (ConcentrationCompactness.cutoff (E := ℝ) R)
      (∇ (ConcentrationCompactness.cutoff (E := ℝ) R)) :=
  hasWeakGrad_of_contDiff (contDiff_cutoff R) (hasCompactSupport_cutoff_line hR)

/-- The powers of the cutoff at scale `R` have integral at least `2R`. -/
lemma two_mul_le_integral_cutoff_pow {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : n ≠ 0) :
    2 * R ≤ ∫ x : ℝ, ConcentrationCompactness.cutoff R x ^ n := by
  have hint : Integrable fun x : ℝ => ConcentrationCompactness.cutoff R x ^ n :=
    ((contDiff_cutoff (E := ℝ) R).continuous.pow n).integrable_of_hasCompactSupport
      ((hasCompactSupport_cutoff_line hR).comp_left (g := fun t : ℝ => t ^ n)
        (zero_pow hn))
  calc 2 * R = ∫ x in closedBall (0 : ℝ) R, (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_closedBall hR.le]
    _ = ∫ x in closedBall (0 : ℝ) R, ConcentrationCompactness.cutoff R x ^ n :=
        setIntegral_congr_fun measurableSet_closedBall fun x hx => by
          rw [cutoff_eq_one hR (by simpa using hx), one_pow]
    _ ≤ _ := setIntegral_le_integral hint
        (Eventually.of_forall fun x => pow_nonneg (cutoff_nonneg R x) n)

/-- A function below `c` on `closedBall 0 (2R)` and below `0` outside has integral at most
`4 R c`. -/
lemma integral_le_of_le_indicator {f : ℝ → ℝ} {R c : ℝ} (hR : 0 < R) (hf : Integrable f)
    (hle : ∀ x, f x ≤ (closedBall (0 : ℝ) (2 * R)).indicator (fun _ => c) x) :
    ∫ x, f x ≤ 4 * R * c := by
  have hs : MeasurableSet (closedBall (0 : ℝ) (2 * R)) := measurableSet_closedBall
  have hi : Integrable ((closedBall (0 : ℝ) (2 * R)).indicator fun _ => c) :=
    (integrable_indicator_iff hs).2 (integrableOn_const measure_closedBall_lt_top.ne)
  refine (integral_mono hf hi hle).trans_eq ?_
  rw [integral_indicator_const _ hs, Real.volume_real_closedBall (by positivity), smul_eq_mul]
  ring

namespace H1Line

/-- The cutoff at scale `R` as a state. -/
def bump {R : ℝ} (hR : 0 < R) : H1Line := ofFun _ _ (hasWeakGrad_cutoff_line hR)

lemma two_mul_le_mass_bump {R : ℝ} (hR : 0 < R) : 2 * R ≤ (bump hR).mass := by
  rw [bump, mass_ofFun]; exact two_mul_le_integral_cutoff_pow hR two_ne_zero

lemma two_mul_le_quartic_bump {R : ℝ} (hR : 0 < R) : 2 * R ≤ (bump hR).quartic := by
  rw [bump, quartic_ofFun]; exact two_mul_le_integral_cutoff_pow hR four_ne_zero

lemma mass_bump_le {R : ℝ} (hR : 0 < R) : (bump hR).mass ≤ 4 * R := by
  rw [bump, mass_ofFun]
  have := integral_le_of_le_indicator (c := 1) hR
    (hasWeakGrad_cutoff_line hR).memLp.integrable_sq fun x => by
      by_cases hx : x ∈ closedBall (0 : ℝ) (2 * R)
      · rw [Set.indicator_of_mem hx]
        exact pow_le_one₀ (cutoff_nonneg R x) (cutoff_le_one R x)
      · rw [Set.indicator_of_notMem hx, cutoff_eq_zero hR (by
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)]
        simp
  simpa using this

lemma kinetic_bump_le {R L : ℝ} (hR : 0 < R)
    (hL : ∀ x : ℝ, ‖∇ (ConcentrationCompactness.cutoff R) x‖ ≤ L / R) :
    (bump hR).kinetic ≤ 4 * R * (L / R) ^ 2 := by
  rw [bump, kinetic_ofFun]
  refine integral_le_of_le_indicator hR
    (hasWeakGrad_cutoff_line hR).memLp_grad.norm.integrable_sq fun x => ?_
  by_cases hx : x ∈ closedBall (0 : ℝ) (2 * R)
  · rw [Set.indicator_of_mem hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL x) 2
  · rw [Set.indicator_of_notMem hx, gradient_cutoff_eq_zero hR (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx)]
    simp

end H1Line

/-- For `λ > 0` every positive mass carries a state of negative energy: a wide cutoff,
rescaled to the mass. -/
lemma exists_mass_eq_gpEnergy_neg {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    ∃ w : H1Line, w.mass = μ ∧ gpEnergy lam w < 0 := by
  obtain ⟨L, hL0, hL⟩ := exists_cutoff_bound_line
  set R := 32 * L ^ 2 / (lam * μ) + 1
  have hR : 0 < R := by positivity
  set b := H1Line.bump hR
  have hM2 := H1Line.two_mul_le_mass_bump hR
  have hM4 := H1Line.mass_bump_le hR
  have hQ := H1Line.two_mul_le_quartic_bump hR
  have hT := H1Line.kinetic_bump_le hR (hL R hR)
  have hM : 0 < b.mass := by linarith
  set t := μ / b.mass
  have ht : 0 < t := by positivity
  refine ⟨H1Line.constMul (Real.sqrt t) b, ?_, ?_⟩
  · rw [H1Line.mass_constMul, Real.sq_sqrt ht.le]; simp only [t]; field_simp
  · rw [gpEnergy, H1Line.kinetic_constMul, H1Line.quartic_constMul,
      show Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 by ring, Real.sq_sqrt ht.le]
    have hMT : b.mass * b.kinetic ≤ 16 * L ^ 2 :=
      calc b.mass * b.kinetic ≤ 4 * R * b.kinetic :=
            mul_le_mul_of_nonneg_right hM4 b.kinetic_nonneg
        _ ≤ 4 * R * (4 * R * (L / R) ^ 2) := by gcongr
        _ = 16 * L ^ 2 := by field_simp; ring
    have hRl : lam * μ * R = 32 * L ^ 2 + lam * μ := by simp only [R]; field_simp
    have hQl : lam * μ * (2 * R) ≤ lam * μ * b.quartic :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    have he : t * b.kinetic - lam * (t ^ 2 * b.quartic) =
        t / b.mass * (b.mass * b.kinetic - lam * μ * b.quartic) := by
      simp only [t]; field_simp
    rw [he]
    exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)

lemma groundEnergy_gpEnergy_neg {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    groundEnergy (gpEnergy lam) H1Line.mass μ < 0 := by
  obtain ⟨w, hw, hE⟩ := exists_mass_eq_gpEnergy_neg hlam hμ
  exact (csInf_le (bddBelow_gpEnergy hlam.le μ) ⟨w, hw, rfl⟩).trans_lt hE

/-- Strict subadditivity of the ground-state energy, from the scaling `u ↦ √θ u`. -/
lemma strictSubadditiveAt_gpEnergy {lam : ℝ} (hlam : 0 < lam) (m : ℝ) :
    StrictSubadditiveAt (groundEnergy (gpEnergy lam) H1Line.mass) m := by
  refine strictSubadditiveAt_of_scaling fun μ θ hμ hθ _ => ?_
  obtain ⟨w, hw, -⟩ := exists_mass_eq_gpEnergy_neg hlam hμ
  have hfun : (fun u : H1Line => u.kinetic + -(lam * u.quartic)) = gpEnergy lam :=
    funext fun u => (sub_eq_add_neg _ _).symm
  have key := scaling_lt_of_quadratic_quartic (T := H1Line.kinetic)
    (V := fun v => -(lam * v.quartic)) (M := H1Line.mass)
    (fun θ u => H1Line.constMul (Real.sqrt θ) u) H1Line.kinetic_nonneg
    (fun θ hθ u => by rw [H1Line.mass_constMul, Real.sq_sqrt hθ.le])
    (fun θ hθ u => by
      simp only [H1Line.kinetic_constMul, H1Line.quartic_constMul]
      rw [show Real.sqrt θ ^ 4 = (Real.sqrt θ ^ 2) ^ 2 by ring, Real.sq_sqrt hθ.le]; ring)
    hθ ⟨w, hw⟩ (by rw [hfun]; exact bddBelow_gpEnergy hlam.le (θ * μ))
    (by rw [hfun]; exact groundEnergy_gpEnergy_neg hlam hμ)
  rw [hfun] at key
  exact key

namespace H1Line

lemma quartic_smul (y : ℝ) (u : H1Line) : (y • u).quartic = u.quartic := by
  rw [smul_def, quartic_ofFun]
  exact integral_add_right_eq_self (fun x => u.toFun x ^ 4) y

lemma mass_eq_norm_sq (u : H1Line) : u.mass = ‖u.val‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral_vec]
  simp only [Real.norm_eq_abs, sq_abs]; rfl

lemma continuous_val : Continuous val := continuous_subtype_val

/-- The quartic term is Lipschitz in `L²` on states with `u² ≤ B`:
`|∫ u⁴ - ∫ v⁴| ≤ ‖u - v‖₂ · 2B (‖u‖₂ + ‖v‖₂)`. -/
lemma abs_quartic_sub_le {u v : H1Line} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ᵐ x, u.toFun x ^ 2 ≤ B) (hv : ∀ᵐ x, v.toFun x ^ 2 ≤ B) :
    |u.quartic - v.quartic| ≤ ‖u.val - v.val‖ * (2 * B * (‖u.val‖ + ‖v.val‖)) := by
  have hs := u.hasWeakGrad.memLp
  have ht := v.hasWeakGrad.memLp
  set h : ℝ → ℝ := fun x => (u.toFun x + v.toFun x) * (u.toFun x ^ 2 + v.toFun x ^ 2)
  have hbd : ∀ᵐ x, ‖h x‖ ≤ ‖(2 * B) * (u.toFun x + v.toFun x)‖ :=
    (hu.and hv).mono fun x hx => by
      simp only [h, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ u.toFun x ^ 2 + v.toFun x ^ 2)]
      rw [abs_two, abs_of_nonneg hB, mul_comm (2 * B)]; gcongr; linarith [hx.1, hx.2]
  have hh : MemLp h 2 := ((hs.add ht).const_mul (2 * B)).of_le
    ((hs.aestronglyMeasurable.add ht.aestronglyMeasurable).mul
      ((hs.aestronglyMeasurable.pow 2).add (ht.aestronglyMeasurable.pow 2))) hbd
  have hH : ‖hh.toLp h‖ ≤ 2 * B * (‖u.val‖ + ‖v.val‖) := by
    calc ‖hh.toLp h‖ ≤ ‖(2 * B) • (u.val + v.val)‖ := by
          refine Lp.norm_le_norm_of_ae_le ?_
          filter_upwards [hh.coeFn_toLp, Lp.coeFn_smul (2 * B) (u.val + v.val),
            Lp.coeFn_add u.val v.val, hbd] with x h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, smul_eq_mul]; exact h4
      _ ≤ 2 * B * (‖u.val‖ + ‖v.val‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          gcongr; exact norm_add_le _ _
  have hin : u.quartic - v.quartic = ⟪u.val - v.val, hh.toLp h⟫ := by
    rw [quartic, quartic, ← integral_sub u.integrable_pow_four v.integrable_pow_four,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, Lp.coeFn_sub u.val v.val] with x h1 h2
    rw [h1, h2]
    simp only [Pi.sub_apply, h, toFun]
    simp
    ring
  rw [hin]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hH (norm_nonneg _))

end H1Line

/-- **Existence of a ground state for the one-dimensional attractive Gross–Pitaevskii
functional.** For `λ > 0` and `m > 0` the energy `∫ |u'|² - λ ∫ u⁴` attains its infimum on
the states of mass `m` (the bright soliton). -/
theorem exists_minimizer_gpEnergy {lam : ℝ} (hlam : 0 < lam) {m : ℝ} (hm : 0 < m) :
    ∃ a : H1Line, a.mass = m ∧ gpEnergy lam a = groundEnergy (gpEnergy lam) H1Line.mass m := by
  set I := groundEnergy (gpEnergy lam) H1Line.mass m
  obtain ⟨w, hw, -⟩ := exists_mass_eq_gpEnergy_neg hlam hm
  have hbdd := bddBelow_gpEnergy hlam.le m
  obtain ⟨u, hu⟩ := exists_isMinimizingSeq ⟨w, hw⟩ hbdd
  obtain ⟨φ, hφ, g, a, ha⟩ := (lionsAlternative_gpEnergy hlam.le m).exists_subseq_tendsto
    (groundEnergy_gpEnergy_neg hlam hm) (strictSubadditiveAt_gpEnergy hlam m) hu
  set v : ℕ → H1Line := fun k => g k • u (φ k)
  have hvM : ∀ k, (v k).mass = m := fun k => by simp only [v]; rw [H1Line.mass_smul, hu.1]
  have hvE : Tendsto (fun k => gpEnergy lam (v k)) atTop (𝓝 I) := by
    have : ∀ k, gpEnergy lam (v k) = gpEnergy lam (u (φ k)) := fun k => by
      simp only [v, gpEnergy, H1Line.kinetic_smul, H1Line.quartic_smul]
    simp only [this]; exact hu.2.comp hφ.tendsto_atTop
  obtain ⟨C, hC⟩ := exists_kinetic_le_energy hlam.le m
  obtain ⟨Emax, hEmax⟩ := hvE.bddAbove_range
  set B := 2 * Emax + C
  have hvT : ∀ k, (v k).kinetic ≤ B := fun k =>
    (hC _ (hvM k)).trans (by linarith [hEmax ⟨k, rfl⟩])
  have hva : Tendsto (fun k => (v k).val) atTop (𝓝 a.val) :=
    (H1Line.continuous_val.tendsto a).comp ha
  have hma : a.mass = m := by
    rw [H1Line.mass_eq_norm_sq]
    refine tendsto_nhds_unique (hva.norm.pow 2) ?_
    simp only [← H1Line.mass_eq_norm_sq, hvM]; exact tendsto_const_nhds
  -- the kinetic energy of the limit is at most any eventual bound along the sequence
  have hkin : ∀ D, (∀ᶠ k in atTop, (v k).kinetic ≤ D) → a.kinetic ≤ D := by
    intro D hD
    have hw' : Tendsto (fun k => (v k).hasWeakGrad.memLp.toLp (v k).toFun) atTop
        (𝓝 a.val) := by
      have : (fun k => (v k).hasWeakGrad.memLp.toLp (v k).toFun) = fun k => (v k).val :=
        funext fun k => Lp.toLp_coeFn _ _
      rw [this]; exact hva
    obtain ⟨G, hG, hGD⟩ := HasWeakGrad.of_tendsto (fun k => (v k).hasWeakGrad) hw' hvT hD
    have : a.kinetic = ∫ x, ‖G x‖ ^ 2 :=
      integral_congr_ae ((a.hasWeakGrad.ae_eq hG).mono fun x hx => by simp only [hx])
    rw [this]; exact hGD
  have haT : a.kinetic ≤ B := hkin B (Eventually.of_forall hvT)
  obtain ⟨Binf, hBinf0, hBinf⟩ := exists_ae_sq_le_of_bounded (m := m) (B := B)
  -- the quartic term converges
  have hQ : Tendsto (fun k => (v k).quartic) atTop (𝓝 a.quartic) := by
    have h0 : Tendsto (fun k => ‖(v k).val - a.val‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hva
    have hR : Tendsto (fun k => ‖(v k).val - a.val‖ * (2 * Binf * (‖(v k).val‖ + ‖a.val‖)))
        atTop (𝓝 0) := by
      simpa using h0.mul ((hva.norm.add tendsto_const_nhds).const_mul (2 * Binf))
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hR)
    rw [Real.norm_eq_abs]
    exact H1Line.abs_quartic_sub_le hBinf0 (hBinf _ (hvM k) (hvT k)).1 (hBinf a hma haT).1
  have hTlim : Tendsto (fun k => (v k).kinetic) atTop (𝓝 (I + lam * a.quartic)) := by
    convert hvE.add (hQ.const_mul lam) using 1
    funext k; simp only [gpEnergy]; ring
  have haT' : a.kinetic ≤ I + lam * a.quartic :=
    le_of_forall_pos_le_add fun δ hδ =>
      hkin _ (hTlim.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hδ)))
  refine ⟨a, hma, le_antisymm ?_ (csInf_le hbdd ⟨a, hma, rfl⟩)⟩
  show a.kinetic - lam * a.quartic ≤ I
  linarith

end Minimizer

end ConcentrationCompactness
