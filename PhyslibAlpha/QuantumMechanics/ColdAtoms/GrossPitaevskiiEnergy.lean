/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.GrossPitaevskiiSobolev
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conservation of energy for the dipolar Gross–Pitaevskii equation

The Gross–Pitaevskii energy `E(u) = ‖∇u‖² + ½ ∫ (V * |u|²) |u|²` is conserved along `Hˢ`
solutions with enough regularity.

## i. Overview

In Fourier variables, with `f = û` and `k = (|u|²)^`, the energy reads
`E = ∫ 4π² |ξ|² |f|² dξ + ½ ∫ m |k|² dη`, where `m = V̂` is the bounded, even and real Fourier
transform of the interaction (contact and dipolar). We define it on `Hᵗ` profiles with `t ≥ 1`
and `2t > d`, where it is a differentiable function. A solution in `Hˢ` with `s ≥ t + 2`
is differentiable in time as a curve in `Hᵗ`, with derivative `-i (4π² |ξ|² f + (m k) ⋆ f)`.

The derivative of the energy in the direction `δ` is `2 Re ∫ conj(4π² |ξ|² f + (m k) ⋆ f) δ`.
The kinetic part is immediate, and the interaction part follows from Fubini's theorem and the
symmetry `k(-η) = conj k(η)` together with the evenness of `m`. In the direction of the flow
`δ = -i (4π² |ξ|² f + (m k) ⋆ f)` this vanishes, and the abstract conservation law
`SemilinearEvolution.IsMildOn.energy_eq` gives `E(u(t)) = E(u(0))`.

## ii. Key results

- `ColdAtoms.GrossPitaevskiiEnergy.hasFDerivAt_energy` : the energy is differentiable on `Hᵗ`.
- `ColdAtoms.GrossPitaevskiiEnergy.energy_eq` : conservation of energy.

## iii. Table of contents

- A. The energy on `Hᵗ` profiles
- B. The time derivative of a solution in `Hᵗ`
- C. The Hamiltonian identity
- D. Conservation of energy

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003),
  Theorem 4.10.1 and Section 6.1.
-/

@[expose] public noncomputable section

namespace ColdAtoms.GrossPitaevskiiEnergy

open MeasureTheory Set Metric Sobolev GrossPitaevskiiSobolev
open scoped NNReal ENNReal

variable {d : ℕ}

/-! ## A. The energy on `Hᵗ` profiles -/

/-- An energy index: a Sobolev exponent `t ≥ 1` with `2t > d`. -/
structure EnergyIndex (d : ℕ) extends Index d where
  /-- The kinetic energy is finite. -/
  one_le : 1 ≤ s

variable (τ : EnergyIndex d) (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d)))

lemma dispersion_le (ξ : EuclideanSpace ℝ (Fin d)) :
    dispersion ξ ≤ (2 * Real.pi) ^ 2 * weight τ.s ξ ^ 2 := by
  have h₁ : ‖ξ‖ ≤ weight τ.s ξ :=
    (le_add_of_nonneg_left zero_le_one).trans
      (Real.self_le_rpow_of_one_le (by linarith [norm_nonneg ξ]) τ.one_le)
  unfold dispersion
  gcongr

/-- The kinetic weight `4π² |ξ|² / w(ξ)²` on profiles. -/
def kineticWeight (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((dispersion ξ / weight τ.s ξ ^ 2 : ℝ) : ℂ)

lemma memLp_kineticWeight : MemLp (kineticWeight τ) ⊤ volume := by
  refine memLp_top_of_bound ?_ ((2 * Real.pi) ^ 2) (ae_of_all _ fun ξ => ?_)
  · exact (Complex.measurable_ofReal.comp ((measurable_dispersion).div
      ((measurable_weight τ.s).pow_const 2))).aestronglyMeasurable
  · have hw := weight_pos τ.s ξ
    rw [kineticWeight, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (by unfold dispersion; positivity) (by positivity)), div_le_iff₀ (by positivity)]
    exact dispersion_le τ ξ

/-- The kinetic operator on profiles. -/
def kinetic : Profile d →L[ℝ] Profile d :=
  (L2.scalarMultiplier (memLp_kineticWeight τ)).restrictScalars ℝ

/-- The real-bilinear profile product. -/
def productR : Profile d →L[ℝ] Profile d →L[ℝ] Profile d :=
  (productCLM τ.toIndex).bilinearRestrictScalars ℝ

/-- The Fourier transform `k` of the density `|u|²` of a profile. -/
def densityMap (G : Profile d) : Profile d :=
  unweight τ.toIndex (productLp τ.toIndex G (reflect d G))

/-- The derivative of the density map. -/
def densityDeriv (G : Profile d) : Profile d →L[ℝ] Profile d :=
  ((unweight τ.toIndex).restrictScalars ℝ).comp
    ((productR τ).precompR (Profile d) G (reflect d) +
      (productR τ).precompL (Profile d) (ContinuousLinearMap.id ℝ (Profile d)) (reflect d G))

lemma hasFDerivAt_densityMap (G : Profile d) :
    HasFDerivAt (densityMap τ) (densityDeriv τ G) G :=
  ((unweight τ.toIndex).restrictScalars ℝ).hasFDerivAt.comp G
    ((productR τ).hasFDerivAt_of_bilinear (hasFDerivAt_id G) (reflect d).hasFDerivAt)

/-- The interaction operator on Fourier transforms of densities. -/
def interaction : Profile d →L[ℝ] Profile d := (multiplier m).restrictScalars ℝ

/-- The Gross–Pitaevskii energy `∫ 4π²|ξ|²|f|² + ½ ∫ m |k|²` of an `Hᵗ` profile. -/
def energy (G : Profile d) : ℝ :=
  inner ℝ G (kinetic τ G) + 1 / 2 * inner ℝ (densityMap τ G) (interaction m (densityMap τ G))

/-- The derivative of the energy. -/
def energyDeriv (G : Profile d) : Profile d →L[ℝ] ℝ :=
  (fderivInnerCLM ℝ (G, kinetic τ G)).comp ((ContinuousLinearMap.id ℝ _).prod (kinetic τ)) +
    (1 / 2 : ℝ) • (fderivInnerCLM ℝ (densityMap τ G, interaction m (densityMap τ G))).comp
      ((densityDeriv τ G).prod ((interaction m).comp (densityDeriv τ G)))

/-- The energy is differentiable on `Hᵗ` profiles. -/
lemma hasFDerivAt_energy (G : Profile d) :
    HasFDerivAt (energy τ m) (energyDeriv τ m G) G :=
  ((hasFDerivAt_id G).inner ℝ (kinetic τ).hasFDerivAt).add
    (((hasFDerivAt_densityMap τ G).inner ℝ
      ((interaction m).hasFDerivAt.comp G (hasFDerivAt_densityMap τ G))).const_mul (1 / 2))

lemma energyDeriv_apply (G h : Profile d) :
    energyDeriv τ m G h = inner ℝ G (kinetic τ h) + inner ℝ h (kinetic τ G) +
      1 / 2 * (inner ℝ (densityMap τ G) (interaction m (densityDeriv τ G h)) +
        inner ℝ (densityDeriv τ G h) (interaction m (densityMap τ G))) := by
  simp [energyDeriv]

/-! ## B. The time derivative of a solution in `Hᵗ` -/

variable (σ : Index d)

/-- The ratio `wₜ / wₛ` of weights, which embeds `Hˢ` profiles into `Hᵗ` profiles. -/
def ratio (ξ : EuclideanSpace ℝ (Fin d)) : ℂ := ((weight τ.s ξ / weight σ.s ξ : ℝ) : ℂ)

variable {τ σ}

private lemma weight_mul_le (gap : τ.s + 2 ≤ σ.s) (ξ : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖ξ‖) ^ 2 * weight τ.s ξ ≤ weight σ.s ξ := by
  have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  rw [weight, weight, ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)

private lemma ratio_le (gap : τ.s + 2 ≤ σ.s) (ξ : EuclideanSpace ℝ (Fin d)) :
    weight τ.s ξ / weight σ.s ξ ≤ 1 := by
  rw [div_le_one (weight_pos σ.s ξ)]
  refine le_trans ?_ (weight_mul_le gap ξ)
  exact le_mul_of_one_le_left (weight_pos τ.s ξ).le
    (one_le_pow₀ (by linarith [norm_nonneg ξ]))

private lemma dispersion_mul_ratio_le (gap : τ.s + 2 ≤ σ.s) (ξ : EuclideanSpace ℝ (Fin d)) :
    dispersion ξ * (weight τ.s ξ / weight σ.s ξ) ≤ (2 * Real.pi) ^ 2 := by
  have hd : dispersion ξ ≤ (2 * Real.pi) ^ 2 * (1 + ‖ξ‖) ^ 2 := by
    unfold dispersion
    gcongr
    linarith
  rw [mul_div_assoc', div_le_iff₀ (weight_pos σ.s ξ)]
  calc dispersion ξ * weight τ.s ξ ≤ (2 * Real.pi) ^ 2 * (1 + ‖ξ‖) ^ 2 * weight τ.s ξ :=
        mul_le_mul_of_nonneg_right hd (weight_pos τ.s ξ).le
    _ ≤ (2 * Real.pi) ^ 2 * weight σ.s ξ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (weight_mul_le gap ξ) (by positivity)

private lemma measurable_ratio : Measurable (ratio τ σ) :=
  Complex.measurable_ofReal.comp ((measurable_weight τ.s).div (measurable_weight σ.s))

lemma memLp_ratio (gap : τ.s + 2 ≤ σ.s) : MemLp (ratio τ σ) ⊤ volume :=
  memLp_top_of_bound measurable_ratio.aestronglyMeasurable 1 (ae_of_all _ fun ξ => by
    rw [ratio, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (weight_pos τ.s ξ).le (weight_pos σ.s ξ).le)]
    exact ratio_le gap ξ)

lemma memLp_flowRatio (gap : τ.s + 2 ≤ σ.s) :
    MemLp (fun ξ => -Complex.I * dispersion ξ * ratio τ σ ξ) ⊤ volume :=
  memLp_top_of_bound ((measurable_const.mul (Complex.measurable_ofReal.comp
    measurable_dispersion)).mul measurable_ratio).aestronglyMeasurable ((2 * Real.pi) ^ 2)
    (ae_of_all _ fun ξ => by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, ratio, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by unfold dispersion; positivity),
        Real.norm_of_nonneg (div_nonneg (weight_pos τ.s ξ).le (weight_pos σ.s ξ).le)]
      exact dispersion_mul_ratio_le gap ξ)

/-- The embedding of `Hˢ` profiles into `Hᵗ` profiles. -/
def embed (gap : τ.s + 2 ≤ σ.s) : Profile d →L[ℝ] Profile d :=
  (L2.scalarMultiplier (memLp_ratio gap)).restrictScalars ℝ

/-- The generator of the free flow from `Hˢ` profiles to `Hᵗ` profiles. -/
def flow (gap : τ.s + 2 ≤ σ.s) : Profile d →L[ℝ] Profile d :=
  (L2.scalarMultiplier (memLp_flowRatio gap)).restrictScalars ℝ

/-- **The free flow of an `Hˢ` profile is differentiable in `Hᵗ`.** -/
lemma hasDerivAt_embed_free (gap : τ.s + 2 ≤ σ.s) (t : ℝ) (F : Profile d) :
    HasDerivAt (fun r => embed gap ((equation σ m).free r F))
      (flow gap ((equation σ m).free t F)) t :=
  L2.hasDerivAt_scalarMultiplier_phaseMul measurable_dispersion (memLp_ratio gap)
    (memLp_flowRatio gap) (fun _ => rfl) (C := (2 * Real.pi) ^ 2) (fun ξ => by
      rw [ratio, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (by unfold dispersion; positivity)
          (div_nonneg (weight_pos τ.s ξ).le (weight_pos σ.s ξ).le))]
      exact dispersion_mul_ratio_le gap ξ) F t

/-! ## C. The Hamiltonian identity -/

/-- The mean-field term `Γ = (m k) ⋆ f` of the Fourier-side equation. -/
def meanField (σ : Index d) (F : Profile d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ η, (m.toFun η * densityAmplitude σ F η) * amplitude σ F (ξ - η)

/-- The Fourier-side velocity `-i (4π² |ξ|² f + Γ)` of the equation. -/
def velocity (σ : Index d) (F : Profile d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -Complex.I * (dispersion ξ * amplitude σ F ξ + meanField m σ F ξ)

lemma amplitude_embed_ae (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    (fun ξ => amplitude τ.toIndex (embed gap F) ξ) =ᵐ[volume] amplitude σ F := by
  filter_upwards [L2.scalarMultiplier_apply_ae (memLp_ratio gap) F] with ξ h
  have hτ : (weight τ.s ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos τ.s ξ).ne'
  have hσ : (weight σ.s ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos σ.s ξ).ne'
  change ((weight τ.s ξ : ℂ))⁻¹ * (L2.scalarMultiplier (memLp_ratio gap) F) ξ = _
  rw [h, amplitude, smul_eq_mul, ratio, Complex.ofReal_div]
  field_simp

lemma amplitude_velocity_ae (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    (fun ξ => amplitude τ.toIndex (flow gap F + embed gap ((equation σ m).nonlinearity F)) ξ)
      =ᵐ[volume] velocity m σ F := by
  filter_upwards [Lp.coeFn_add (flow gap F) (embed gap ((equation σ m).nonlinearity F)),
    L2.scalarMultiplier_apply_ae (memLp_flowRatio gap) F,
    amplitude_embed_ae gap ((equation σ m).nonlinearity F),
    unweight_apply_ae σ ((equation σ m).nonlinearity F),
    unweight_nonlinearity_ae σ m F] with ξ h₁ h₂ h₃ h₄ h₅
  have hτ : (weight τ.s ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos τ.s ξ).ne'
  have hσ : (weight σ.s ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos σ.s ξ).ne'
  have hN : amplitude σ ((equation σ m).nonlinearity F) ξ = -Complex.I * meanField m σ F ξ := by
    rw [amplitude, ← smul_eq_mul, ← h₄]
    exact h₅
  have h₃' : ((weight τ.s ξ : ℂ))⁻¹ * (embed gap ((equation σ m).nonlinearity F)) ξ =
      amplitude σ ((equation σ m).nonlinearity F) ξ := h₃
  rw [amplitude, h₁, Pi.add_apply, mul_add, h₃', hN]
  change _ * (L2.scalarMultiplier (memLp_flowRatio gap) F) ξ + _ = _
  rw [h₂, smul_eq_mul, velocity, ratio, amplitude, Complex.ofReal_div]
  field_simp
  ring

/-- The real inner product of profiles as an integral. -/
lemma inner_eq_integral (A C : Profile d) :
    inner ℝ A C = ∫ ξ, ((starRingEnd ℂ) (A ξ) * C ξ).re := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  change inner ℝ (A ξ) (C ξ) = _
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  rfl

lemma inner_kinetic_eq (A C : Profile d) :
    inner ℝ A (kinetic τ C) = ∫ ξ, ((starRingEnd ℂ) (amplitude τ.toIndex A ξ) *
      dispersion ξ * amplitude τ.toIndex C ξ).re := by
  rw [inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [L2.scalarMultiplier_apply_ae (memLp_kineticWeight τ) C] with ξ h
  have hw : (weight τ.s ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos τ.s ξ).ne'
  change ((starRingEnd ℂ) (A ξ) * (L2.scalarMultiplier (memLp_kineticWeight τ) C) ξ).re = _
  rw [h, smul_eq_mul, amplitude, amplitude, map_mul, map_inv₀, Complex.conj_ofReal, kineticWeight,
    Complex.ofReal_div, Complex.ofReal_pow]
  congr 1
  field_simp

lemma inner_interaction_eq (P Q : Profile d) :
    inner ℝ P (interaction m Q) = ∫ η, ((starRingEnd ℂ) (P η) * m.toFun η * Q η).re := by
  rw [inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [L2.scalarMultiplier_apply_ae _ Q] with η h
  change ((starRingEnd ℂ) (P η) * (multiplier m Q) η).re = _
  rw [show (multiplier m Q) η = _ from h, smul_eq_mul, mul_assoc]

lemma densityMap_embed_ae (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    ⇑(densityMap τ (embed gap F)) =ᵐ[volume] densityAmplitude σ F := by
  filter_upwards [unweight_product_reflect_ae τ.toIndex (embed gap F) (embed gap F)] with η h
  rw [densityMap, h, densityAmplitude]
  refine integral_congr_ae ?_
  filter_upwards [amplitude_embed_ae gap F,
    (measurePreserving_sub_right volume η).quasiMeasurePreserving.ae
      (amplitude_embed_ae gap F)] with ζ h₁ h₂
  rw [h₁, h₂]

/-- The derivative of the density in amplitudes:
`Dk(δ)(η) = ∫ f conj δ(· - η) + δ conj f(· - η)`. -/
lemma densityDeriv_embed_ae (gap : τ.s + 2 ≤ σ.s) (F h : Profile d)
    {δ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hδ : (fun ξ => amplitude τ.toIndex h ξ) =ᵐ[volume] δ) :
    ⇑(densityDeriv τ (embed gap F) h) =ᵐ[volume] fun η =>
      (∫ ζ, amplitude σ F ζ * (starRingEnd ℂ) (δ (ζ - η))) +
        ∫ ζ, δ ζ * (starRingEnd ℂ) (amplitude σ F (ζ - η)) := by
  have hsplit : densityDeriv τ (embed gap F) h =
      unweight τ.toIndex (productLp τ.toIndex (embed gap F) (reflect d h)) +
        unweight τ.toIndex (productLp τ.toIndex h (reflect d (embed gap F))) := by
    simp [densityDeriv, productR]
  rw [hsplit]
  filter_upwards [Lp.coeFn_add (unweight τ.toIndex (productLp τ.toIndex (embed gap F)
      (reflect d h))) (unweight τ.toIndex (productLp τ.toIndex h (reflect d (embed gap F)))),
    unweight_product_reflect_ae τ.toIndex (embed gap F) h,
    unweight_product_reflect_ae τ.toIndex h (embed gap F)] with η h₀ h₁ h₂
  rw [h₀, Pi.add_apply, h₁, h₂]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [amplitude_embed_ae gap F,
      (measurePreserving_sub_right volume η).quasiMeasurePreserving.ae hδ] with ζ h₃ h₄
    rw [h₃, h₄]
  · refine integral_congr_ae ?_
    filter_upwards [hδ, (measurePreserving_sub_right volume η).quasiMeasurePreserving.ae
      (amplitude_embed_ae gap F)] with ζ h₃ h₄
    rw [h₃, h₄]

/-! ### C.1. Integrability for Fubini's theorem -/

private lemma lintegral_mul_le_l2 {c g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hc : Measurable c)
    (hg : Measurable g) : ∫⁻ η, c η * g η ≤ l2 c * l2 g := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hc.aemeasurable hg.aemeasurable
  simpa only [Pi.mul_apply, ENNReal.rpow_two, l2] using h

private lemma l2_neg (a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) : l2 (fun y => a (-y)) = l2 a := by
  simp only [l2]
  rw [lintegral_neg_eq_self (fun y => a y ^ 2)]

private lemma lintegral_neg' (a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ y, a (-y) = ∫⁻ y, a y :=
  lintegral_neg_eq_self a

/-- `∫ c(η) ∫ b(ζ) a(ζ - η)` is finite for `c, b ∈ L²` and `a ∈ L¹`. -/
private lemma lintegral_mul_conv_lt_top {a b c : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (ha1 : ∫⁻ y, a y < ⊤)
    (hb2 : l2 b < ⊤) (hc2 : l2 c < ⊤) :
    ∫⁻ η, c η * ∫⁻ ζ, b ζ * a (ζ - η) < ⊤ := by
  have han : Measurable fun y => a (-y) := ha.comp measurable_neg
  have heq : ∀ η, ∫⁻ ζ, b ζ * a (ζ - η) = ∫⁻ ζ, b ζ * (fun y => a (-y)) (η - ζ) := fun η => by
    simp only [neg_sub]
  have hg : Measurable fun η => ∫⁻ ζ, b ζ * a (ζ - η) := by
    simp only [heq]
    exact (ENNReal.measurable_convolution_integrand hb han).lintegral_prod_right'
  refine (lintegral_mul_le_l2 hc hg).trans_lt (ENNReal.mul_lt_top hc2 ?_)
  have hconv := l2_convolution_le' han hb
  simp only [← heq, lintegral_neg' a] at hconv
  exact hconv.trans_lt (ENNReal.mul_lt_top ha1 hb2)

/-- `∫ c(η) ∫ a(ζ) b(ζ - η)` is finite for `c, b ∈ L²` and `a ∈ L¹`. -/
private lemma lintegral_mul_conv_lt_top' {a b c : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (ha1 : ∫⁻ y, a y < ⊤)
    (hb2 : l2 b < ⊤) (hc2 : l2 c < ⊤) :
    ∫⁻ η, c η * ∫⁻ ζ, a ζ * b (ζ - η) < ⊤ := by
  have hbn : Measurable fun y => b (-y) := hb.comp measurable_neg
  have heq : ∀ η, ∫⁻ ζ, a ζ * b (ζ - η) = ∫⁻ ζ, a ζ * (fun y => b (-y)) (η - ζ) := fun η => by
    simp only [neg_sub]
  have hg : Measurable fun η => ∫⁻ ζ, a ζ * b (ζ - η) := by
    simp only [heq]
    exact (ENNReal.measurable_convolution_integrand ha hbn).lintegral_prod_right'
  refine (lintegral_mul_le_l2 hc hg).trans_lt (ENNReal.mul_lt_top hc2 ?_)
  have hconv := l2_convolution_le ha hbn
  simp only [← heq, l2_neg b] at hconv
  exact hconv.trans_lt (ENNReal.mul_lt_top ha1 hb2)

variable {σ : Index d}

/-- The interaction kernel is bounded pointwise by its bound. -/
lemma enorm_kernel_le (η : EuclideanSpace ℝ (Fin d)) :
    ‖(m.toFun η : ℂ)‖ₑ ≤ (m.bound : ℝ≥0∞) := by
  rw [← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using m.abs_le η)

private lemma l2_autocorrelation_lt_top (F : Profile d) : l2 (autocorrelation σ F) < ⊤ := by
  rw [l2]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (lintegral_sq_autocorrelation_lt_top σ F).ne

private lemma stronglyMeasurable_mk (F : Profile d) :
    StronglyMeasurable fun η : EuclideanSpace ℝ (Fin d) =>
      (m.toFun η : ℂ) * (starRingEnd ℂ) (densityAmplitude σ F η) :=
  (Complex.measurable_ofReal.comp m.measurable).stronglyMeasurable.mul
    (Complex.continuous_conj.comp_stronglyMeasurable (stronglyMeasurable_densityAmplitude σ F))

private lemma enorm_mk_le (F : Profile d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖(m.toFun η : ℂ) * (starRingEnd ℂ) (densityAmplitude σ F η)‖ₑ ≤
      (m.bound : ℝ≥0∞) * autocorrelation σ F η := by
  rw [eNorm_mul, ← ofReal_norm ((starRingEnd ℂ) _), Complex.norm_conj, ofReal_norm]
  exact mul_le_mul (enorm_kernel_le m η) (enorm_densityAmplitude_le σ F η) zero_le zero_le

variable {δ : EuclideanSpace ℝ (Fin d) → ℂ}

private lemma integrable_first (F : Profile d) (hδ : StronglyMeasurable δ)
    (hδ2 : l2 (fun ξ => ‖δ ξ‖ₑ) < ⊤) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ((m.toFun z.1 : ℂ) * (starRingEnd ℂ) (densityAmplitude σ F z.1)) *
        (δ z.2 * (starRingEnd ℂ) (amplitude σ F (z.2 - z.1)))) (volume.prod volume) := by
  have hf := stronglyMeasurable_amplitude σ F
  refine ⟨((stronglyMeasurable_mk m F).comp_measurable measurable_fst).mul
    ((hδ.comp_measurable measurable_snd).mul (Complex.continuous_conj.comp_stronglyMeasurable
      (hf.comp_measurable (measurable_snd.sub measurable_fst)))) |>.aestronglyMeasurable, ?_⟩
  have ha := measurable_modulus σ F
  have hb : Measurable fun ξ => ‖δ ξ‖ₑ := hδ.measurable.eNorm
  have hκ := measurable_autocorrelation σ F
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖((m.toFun z.1 : ℂ) * (starRingEnd ℂ) (densityAmplitude σ F z.1)) *
        (δ z.2 * (starRingEnd ℂ) (amplitude σ F (z.2 - z.1)))‖ₑ ≤
      (m.bound : ℝ≥0∞) * autocorrelation σ F z.1 * (‖δ z.2‖ₑ * modulus σ F (z.2 - z.1)) :=
    fun z => by
      have hc : ‖(starRingEnd ℂ) (amplitude σ F (z.2 - z.1))‖ₑ = modulus σ F (z.2 - z.1) := by
        rw [modulus, ← ofReal_norm ((starRingEnd ℂ) _), Complex.norm_conj, ofReal_norm]
      have hk : ‖(starRingEnd ℂ) (densityAmplitude σ F z.1)‖ₑ ≤ autocorrelation σ F z.1 := by
        rw [← ofReal_norm ((starRingEnd ℂ) _), Complex.norm_conj, ofReal_norm]
        exact enorm_densityAmplitude_le σ F z.1
      rw [eNorm_mul, eNorm_mul, eNorm_mul, hc]
      exact mul_le_mul (mul_le_mul (enorm_kernel_le m z.1) hk zero_le zero_le) le_rfl
        zero_le zero_le
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_prod (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (m.bound : ℝ≥0∞) * autocorrelation σ F z.1 * (‖δ z.2‖ₑ * modulus σ F (z.2 - z.1)))
    ((measurable_const.mul (hκ.comp measurable_fst)).mul
      ((hb.comp measurable_snd).mul (ha.comp (measurable_snd.sub measurable_fst)))).aemeasurable]
  have hg : Measurable fun x => ∫⁻ y, ‖δ y‖ₑ * modulus σ F (y - x) :=
    ((hb.comp measurable_snd).mul
      (ha.comp (measurable_snd.sub measurable_fst))).lintegral_prod_right'
  have hin : ∀ x, ∫⁻ y, (m.bound : ℝ≥0∞) * autocorrelation σ F x *
      (‖δ y‖ₑ * modulus σ F (y - x)) = m.bound * (autocorrelation σ F x *
        ∫⁻ y, ‖δ y‖ₑ * modulus σ F (y - x)) := fun x => by
    rw [lintegral_const_mul _ (f := fun y => ‖δ y‖ₑ * modulus σ F (y - x))
      (hb.mul (ha.comp (measurable_id.sub_const x))), mul_assoc]
  simp only [hin]
  rw [lintegral_const_mul _ (f := fun x => autocorrelation σ F x *
    ∫⁻ y, ‖δ y‖ₑ * modulus σ F (y - x)) (hκ.mul hg)]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_mul_conv_lt_top ha hb hκ
    (lintegral_modulus_lt_top σ F) hδ2 (l2_autocorrelation_lt_top F))

private lemma integrable_second (F : Profile d) (hδ : StronglyMeasurable δ)
    (hδ2 : l2 (fun ξ => ‖δ ξ‖ₑ) < ⊤) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ((m.toFun z.1 : ℂ) * (starRingEnd ℂ) (densityAmplitude σ F z.1)) *
        (amplitude σ F z.2 * (starRingEnd ℂ) (δ (z.2 - z.1)))) (volume.prod volume) := by
  have hf := stronglyMeasurable_amplitude σ F
  refine ⟨((stronglyMeasurable_mk m F).comp_measurable measurable_fst).mul
    ((hf.comp_measurable measurable_snd).mul (Complex.continuous_conj.comp_stronglyMeasurable
      (hδ.comp_measurable (measurable_snd.sub measurable_fst)))) |>.aestronglyMeasurable, ?_⟩
  have ha := measurable_modulus σ F
  have hb : Measurable fun ξ => ‖δ ξ‖ₑ := hδ.measurable.eNorm
  have hκ := measurable_autocorrelation σ F
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖((m.toFun z.1 : ℂ) * (starRingEnd ℂ) (densityAmplitude σ F z.1)) *
        (amplitude σ F z.2 * (starRingEnd ℂ) (δ (z.2 - z.1)))‖ₑ ≤
      (m.bound : ℝ≥0∞) * autocorrelation σ F z.1 * (modulus σ F z.2 * ‖δ (z.2 - z.1)‖ₑ) :=
    fun z => by
      have hc : ‖(starRingEnd ℂ) (δ (z.2 - z.1))‖ₑ = ‖δ (z.2 - z.1)‖ₑ := by
        rw [← ofReal_norm ((starRingEnd ℂ) _), Complex.norm_conj, ofReal_norm]
      have hk : ‖(starRingEnd ℂ) (densityAmplitude σ F z.1)‖ₑ ≤ autocorrelation σ F z.1 := by
        rw [← ofReal_norm ((starRingEnd ℂ) _), Complex.norm_conj, ofReal_norm]
        exact enorm_densityAmplitude_le σ F z.1
      rw [eNorm_mul, eNorm_mul, eNorm_mul, hc]
      exact mul_le_mul (mul_le_mul (enorm_kernel_le m z.1) hk zero_le zero_le) le_rfl
        zero_le zero_le
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_prod (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (m.bound : ℝ≥0∞) * autocorrelation σ F z.1 * (modulus σ F z.2 * ‖δ (z.2 - z.1)‖ₑ))
    ((measurable_const.mul (hκ.comp measurable_fst)).mul
      ((ha.comp measurable_snd).mul (hb.comp (measurable_snd.sub measurable_fst)))).aemeasurable]
  have hg : Measurable fun x => ∫⁻ y, modulus σ F y * ‖δ (y - x)‖ₑ :=
    ((ha.comp measurable_snd).mul
      (hb.comp (measurable_snd.sub measurable_fst))).lintegral_prod_right'
  have hin : ∀ x, ∫⁻ y, (m.bound : ℝ≥0∞) * autocorrelation σ F x *
      (modulus σ F y * ‖δ (y - x)‖ₑ) = m.bound * (autocorrelation σ F x *
        ∫⁻ y, modulus σ F y * ‖δ (y - x)‖ₑ) := fun x => by
    rw [lintegral_const_mul _ (f := fun y => modulus σ F y * ‖δ (y - x)‖ₑ)
      (ha.mul (hb.comp (measurable_id.sub_const x))), mul_assoc]
  simp only [hin]
  rw [lintegral_const_mul _ (f := fun x => autocorrelation σ F x *
    ∫⁻ y, modulus σ F y * ‖δ (y - x)‖ₑ) (hκ.mul hg)]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_mul_conv_lt_top' ha hb hκ
    (lintegral_modulus_lt_top σ F) hδ2 (l2_autocorrelation_lt_top F))

/-! ### C.2. The Fubini identities -/

/-- `∫ m conj(k) ∫ δ conj f(· - η) = ∫ δ conj Γ`. -/
private lemma fubini_first (F : Profile d) (hδ : StronglyMeasurable δ)
    (hδ2 : l2 (fun ξ => ‖δ ξ‖ₑ) < ⊤) :
    ∫ η, ((m.toFun η : ℂ) * (starRingEnd ℂ) (densityAmplitude σ F η)) *
        ∫ ζ, δ ζ * (starRingEnd ℂ) (amplitude σ F (ζ - η)) =
      ∫ ζ, δ ζ * (starRingEnd ℂ) (meanField m σ F ζ) := by
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_first m F hδ hδ2)]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [meanField]
  rw [← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  ring

lemma densityAmplitude_neg (F : Profile d) (η : EuclideanSpace ℝ (Fin d)) :
    densityAmplitude σ F (-η) = (starRingEnd ℂ) (densityAmplitude σ F η) := by
  rw [densityAmplitude, densityAmplitude, ← integral_conj]
  rw [← integral_add_right_eq_self (fun ζ => (starRingEnd ℂ) (amplitude σ F ζ *
    (starRingEnd ℂ) (amplitude σ F (ζ - η)))) η]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [map_mul, Complex.conj_conj, add_sub_cancel_right, sub_neg_eq_add]
  ring

/-- The second Fubini integral is the conjugate of the first, by the symmetry
`k(-η) = conj k(η)` and the evenness of `m`. -/
private lemma second_eq_conj_first (hm : ∀ η, m.toFun (-η) = m.toFun η) (F : Profile d) :
    ∫ η, ((m.toFun η : ℂ) * (starRingEnd ℂ) (densityAmplitude σ F η)) *
        ∫ ζ, amplitude σ F ζ * (starRingEnd ℂ) (δ (ζ - η)) =
      (starRingEnd ℂ) (∫ η, ((m.toFun η : ℂ) * (starRingEnd ℂ) (densityAmplitude σ F η)) *
        ∫ ζ, δ ζ * (starRingEnd ℂ) (amplitude σ F (ζ - η))) := by
  rw [← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, hm, densityAmplitude_neg]
  congr 1
  rw [← integral_conj]
  conv_rhs => rw [← integral_add_right_eq_self _ η]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [map_mul, Complex.conj_conj, sub_neg_eq_add, add_sub_cancel_right]
  ring

/-! ### C.3. Assembling the Hamiltonian identity -/

private lemma integrable_norm_mul (p q : Profile d) :
    Integrable (fun ξ => ‖p ξ‖ * ‖q ξ‖) := by
  have h := ((Lp.memLp p).integrable_mul (Lp.memLp q)).norm
  exact h.congr (ae_of_all _ fun ξ => by simp)

private lemma stronglyMeasurable_meanField (F : Profile d) :
    StronglyMeasurable (meanField m σ F) := by
  have hf := stronglyMeasurable_amplitude σ F
  have hk := stronglyMeasurable_densityAmplitude σ F
  have h : StronglyMeasurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ((m.toFun z.2 : ℂ) * densityAmplitude σ F z.2) * amplitude σ F (z.1 - z.2) :=
    (((Complex.measurable_ofReal.comp m.measurable).stronglyMeasurable.comp_measurable
      measurable_snd).mul (hk.comp_measurable measurable_snd)).mul
      (hf.comp_measurable measurable_sub)
  exact h.integral_prod_right'

private lemma norm_amplitude_le (F : Profile d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖amplitude σ F ξ‖ ≤ ‖F ξ‖ := by
  rw [amplitude, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos σ.s ξ).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_weight σ.nonneg ξ))

private lemma norm_dispersion_amplitude_le (gap : τ.s + 2 ≤ σ.s) (F : Profile d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(dispersion ξ : ℂ) * amplitude σ F ξ‖ ≤ (2 * Real.pi) ^ 2 * ‖F ξ‖ := by
  have hd : 0 ≤ dispersion ξ := by unfold dispersion; positivity
  have h := dispersion_mul_ratio_le gap ξ
  have hτ := one_le_weight τ.nonneg ξ
  have hσ := weight_pos σ.s ξ
  have hle : dispersion ξ / weight σ.s ξ ≤ (2 * Real.pi) ^ 2 := by
    refine le_trans ?_ h
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hσ]
    exact le_mul_of_one_le_right hd hτ
  rw [norm_mul, amplitude, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hd, Real.norm_of_nonneg hσ.le, ← mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- **The Hamiltonian identity.** The energy does not change in the direction of the flow. -/
lemma energyDeriv_flow (hm : ∀ η, m.toFun (-η) = m.toFun η) (gap : τ.s + 2 ≤ σ.s)
    (F : Profile d) :
    energyDeriv τ m (embed gap F) (flow gap F + embed gap ((equation σ m).nonlinearity F)) = 0 := by
  set G := embed gap F
  set h := flow gap F + embed gap ((equation σ m).nonlinearity F)
  set δ : EuclideanSpace ℝ (Fin d) → ℂ := ⇑(unweight τ.toIndex h)
  set f := amplitude σ F
  set k := densityAmplitude σ F
  set Γ := meanField m σ F
  have hδm : StronglyMeasurable δ := Lp.stronglyMeasurable _
  have hδ2 : l2 (fun ξ => ‖δ ξ‖ₑ) < ⊤ := by
    rw [l2_eq_ofReal_norm]
    exact ENNReal.ofReal_lt_top
  have hamp : (fun ξ => amplitude τ.toIndex h ξ) =ᵐ[volume] δ := by
    filter_upwards [unweight_apply_ae τ.toIndex h] with ξ hξ
    show amplitude τ.toIndex h ξ = (unweight τ.toIndex h) ξ
    rw [hξ, amplitude, smul_eq_mul]
  have hvel : δ =ᵐ[volume] velocity m σ F := hamp.symm.trans (amplitude_velocity_ae m gap F)
  -- the four terms of the derivative in amplitudes
  have hT1 : inner ℝ G (kinetic τ h) =
      ∫ ξ, (δ ξ * (starRingEnd ℂ) ((dispersion ξ : ℂ) * f ξ)).re := by
    rw [inner_kinetic_eq]
    refine integral_congr_ae ?_
    filter_upwards [amplitude_embed_ae gap F, hamp] with ξ h₁ h₂
    rw [h₁, h₂, map_mul, Complex.conj_ofReal]
    congr 1
    ring
  have hT2 : inner ℝ h (kinetic τ G) =
      ∫ ξ, (δ ξ * (starRingEnd ℂ) ((dispersion ξ : ℂ) * f ξ)).re := by
    rw [inner_kinetic_eq]
    refine integral_congr_ae ?_
    filter_upwards [amplitude_embed_ae gap F, hamp] with ξ h₁ h₂
    rw [h₁, h₂, map_mul, Complex.conj_ofReal, ← Complex.conj_re]
    congr 1
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  set A₁ := fun η => ∫ ζ, δ ζ * (starRingEnd ℂ) (f (ζ - η))
  set A₂ := fun η => ∫ ζ, f ζ * (starRingEnd ℂ) (δ (ζ - η))
  have hDk := densityDeriv_embed_ae gap F h hamp
  have hT3 : inner ℝ (densityMap τ G) (interaction m (densityDeriv τ G h)) =
      ∫ η, (((m.toFun η : ℂ) * (starRingEnd ℂ) (k η)) * (A₂ η + A₁ η)).re := by
    rw [inner_interaction_eq]
    refine integral_congr_ae ?_
    filter_upwards [densityMap_embed_ae gap F, hDk] with η h₁ h₂
    rw [h₁, h₂]
    congr 1
    ring
  have hT4 : inner ℝ (densityDeriv τ G h) (interaction m (densityMap τ G)) =
      ∫ η, (((m.toFun η : ℂ) * (starRingEnd ℂ) (k η)) * (A₂ η + A₁ η)).re := by
    rw [inner_interaction_eq]
    refine integral_congr_ae ?_
    filter_upwards [densityMap_embed_ae gap F, hDk] with η h₁ h₂
    rw [h₁, h₂, ← Complex.conj_re]
    congr 1
    simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal]
    ring
  -- integrability
  have hI₁ : Integrable fun η => ((m.toFun η : ℂ) * (starRingEnd ℂ) (k η)) * A₁ η :=
    (integrable_first m (σ := σ) F hδm hδ2).integral_prod_left.congr
      (ae_of_all _ fun η => by dsimp only; exact integral_const_mul _ _)
  have hI₂ : Integrable fun η => ((m.toFun η : ℂ) * (starRingEnd ℂ) (k η)) * A₂ η :=
    (integrable_second m (σ := σ) F hδm hδ2).integral_prod_left.congr
      (ae_of_all _ fun η => by dsimp only; exact integral_const_mul _ _)
  have hΓ : ∀ᵐ ξ ∂volume, ‖Γ ξ‖ ≤ ‖((equation σ m).nonlinearity F) ξ‖ := by
    filter_upwards [unweight_apply_ae σ ((equation σ m).nonlinearity F),
      unweight_nonlinearity_ae σ m F] with ξ h₁ h₂
    have h₃ : amplitude σ ((equation σ m).nonlinearity F) ξ = -Complex.I * Γ ξ := by
      rw [amplitude, ← smul_eq_mul, ← h₁]
      exact h₂
    calc ‖Γ ξ‖ = ‖amplitude σ ((equation σ m).nonlinearity F) ξ‖ := by rw [h₃]; simp
      _ ≤ _ := norm_amplitude_le _ ξ
  have hIa : Integrable fun ξ => δ ξ * (starRingEnd ℂ) ((dispersion ξ : ℂ) * f ξ) := by
    refine ((integrable_norm_mul (unweight τ.toIndex h) F).const_mul ((2 * Real.pi) ^ 2)).mono'
      (hδm.mul (Complex.continuous_conj.comp_stronglyMeasurable
        ((Complex.measurable_ofReal.comp measurable_dispersion).stronglyMeasurable.mul
          (stronglyMeasurable_amplitude σ F)))).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (norm_dispersion_amplitude_le gap F ξ)
      (norm_nonneg _)).trans_eq (by ring)
  have hIb : Integrable fun ξ => δ ξ * (starRingEnd ℂ) (Γ ξ) := by
    refine (integrable_norm_mul (unweight τ.toIndex h) ((equation σ m).nonlinearity F)).mono'
      (hδm.mul (Complex.continuous_conj.comp_stronglyMeasurable
        (stronglyMeasurable_meanField m F))).aestronglyMeasurable ?_
    filter_upwards [hΓ] with ξ hξ
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
  -- the interaction term is twice the real part of `∫ δ conj Γ`
  have hInt : ∫ η, (((m.toFun η : ℂ) * (starRingEnd ℂ) (k η)) * (A₂ η + A₁ η)).re =
      2 * (∫ ξ, δ ξ * (starRingEnd ℂ) (Γ ξ)).re := by
    have h₁ : ∫ η, (((m.toFun η : ℂ) * (starRingEnd ℂ) (k η)) * (A₂ η + A₁ η)).re =
        (∫ η, (((m.toFun η : ℂ) * (starRingEnd ℂ) (k η)) * A₂ η +
          ((m.toFun η : ℂ) * (starRingEnd ℂ) (k η)) * A₁ η)).re := by
      have hre := integral_re (𝕜 := ℂ) (hI₂.add hI₁)
      simp only [RCLike.re_to_complex, Pi.add_apply] at hre
      rw [← hre]
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      simp only [mul_add]
    rw [h₁, integral_add hI₂ hI₁, second_eq_conj_first m hm F, fubini_first m F hδm hδ2,
      Complex.add_re, Complex.conj_re]
    ring
  have hKin : ∫ ξ, (δ ξ * (starRingEnd ℂ) ((dispersion ξ : ℂ) * f ξ)).re =
      (∫ ξ, δ ξ * (starRingEnd ℂ) ((dispersion ξ : ℂ) * f ξ)).re := by
    have hre := integral_re (𝕜 := ℂ) hIa
    simp only [RCLike.re_to_complex] at hre
    exact hre
  have hzero : (∫ ξ, δ ξ * (starRingEnd ℂ) ((dispersion ξ : ℂ) * f ξ) +
      δ ξ * (starRingEnd ℂ) (Γ ξ)).re = 0 := by
    have hre := integral_re (𝕜 := ℂ) (hIa.add hIb)
    simp only [RCLike.re_to_complex, Pi.add_apply] at hre
    rw [← hre]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hvel] with ξ hξ
    rw [hξ, velocity, ← mul_add, ← map_add, mul_assoc, Complex.mul_conj]
    simp
  have hz : (∫ ξ, δ ξ * (starRingEnd ℂ) ((dispersion ξ : ℂ) * f ξ)).re +
      (∫ ξ, δ ξ * (starRingEnd ℂ) (Γ ξ)).re = 0 := by
    rw [← Complex.add_re, ← integral_add hIa hIb]
    exact hzero
  rw [energyDeriv_apply, hT1, hT2, hT3, hT4, hInt, hKin]
  linarith

/-! ## D. Conservation of energy -/

/-- **Conservation of energy.** For an even interaction (contact plus dipolar), every `Hˢ`
solution of the Gross–Pitaevskii equation with `s ≥ t + 2` conserves the energy
`E = ‖∇u‖² + ½ ∫ (V * |u|²) |u|²`, computed in `Hᵗ`. -/
theorem energy_eq (hm : ∀ η, m.toFun (-η) = m.toFun η) (gap : τ.s + 2 ≤ σ.s)
    {F₀ : Profile d} {T : ℝ} {F : ℝ → Profile d}
    (hF : (equation σ m).IsMildOn F₀ (Icc 0 T) F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy τ m (embed gap (F t)) = energy τ m (embed gap F₀) :=
  hF.energy_eq (embed gap) (flow gap) (hasDerivAt_embed_free m gap) (energy τ m)
    (energyDeriv τ m) (hasFDerivAt_energy τ m) (energyDeriv_flow m hm gap) ht

end ColdAtoms.GrossPitaevskiiEnergy
