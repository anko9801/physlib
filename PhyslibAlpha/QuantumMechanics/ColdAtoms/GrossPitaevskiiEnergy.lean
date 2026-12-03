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

/-- The derivative of the density in amplitudes: `Dk(δ)(η) = ∫ f conj δ(· - η) + δ conj f(· - η)`. -/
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

end ColdAtoms.GrossPitaevskiiEnergy
