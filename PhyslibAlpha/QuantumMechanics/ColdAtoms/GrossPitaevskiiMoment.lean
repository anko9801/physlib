/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.GrossPitaevskiiGlobal

/-!
# Propagation of the second moment for the Gross–Pitaevskii equation

The weighted space `Σ = {u ∈ H¹ : x u ∈ L²}` is preserved by the Gross–Pitaevskii flow with an
even interaction multiplier, and the moment grows at most exponentially.

## i. Overview

On the Fourier side `x u ∈ L²` means that `û` has a square-integrable gradient, which is
equivalent to a uniform bound on the difference quotients
`Q_h(û) = ‖û(· + h) - û‖² / ‖h‖²`, `0 < ‖h‖ ≤ 1`. For each `h` the quotient is a bounded
quadratic form on `L²`, so it can be differentiated along an `Hˢ` solution (`s ≥ 2`) with the
abstract product rule `SemilinearEvolution.IsMildOn.hasDerivAt_map`.

1. Translation of `û` is the Fourier image of a modulation `e^{2πi h·x} u`, which commutes with the
   gauge-invariant nonlinearity. For an even multiplier `m`, the mean-field term therefore drops out
   of `d/dt Q_h`. On the Fourier side this is the identity
   `Im ∫ m k (conj k(· + h) + conj k(· - h)) = 0` for the density transform `k`, which follows from
   `k(-η) = conj k(η)`.
2. The dispersion contributes only through `4π²(|ξ + h|² - |ξ|²) û(ξ + h)`, which is bounded by
   `8π² ‖h‖ ‖u‖ₛ`. Hence `d/dt Q_h ≤ Q_h + (8π² ‖u‖ₛ)²`.
3. Gronwall's inequality gives `Q_h(t) ≤ (Q_h(0) + (8π² R)²) eᵗ` uniformly in `h`, where `R` bounds
   the `Hˢ` norm.

On the line with a nonnegative multiplier the solution is global, so the moment stays finite for
all times.

## ii. Key results

- `ColdAtoms.GrossPitaevskiiMoment.inner_diff_nonlinearity` : the mean-field term does not change
  the difference quotients.
- `ColdAtoms.GrossPitaevskiiMoment.quotient_le_exp` : exponential bound on the difference quotients
  along a solution.
- `ColdAtoms.GrossPitaevskiiMoment.quotient_bounded_global` : on the line the moment stays finite
  for all times.

## iii. Table of contents

- A. Translations in momentum
- B. The difference quotient
- C. The time derivative of the Fourier transform
- D. The dispersion term
- E. The mean-field term
- F. Propagation of the moment

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003),
  Lemma 6.5.2 and Proposition 6.5.1.
* J. Ginibre and G. Velo, *On a class of nonlinear Schrödinger equations. I. The Cauchy problem,
  general case*, J. Funct. Anal. 32 (1979), 1–32.
-/

@[expose] public noncomputable section

namespace ColdAtoms.GrossPitaevskiiMoment

open MeasureTheory Set Filter Topology Sobolev GrossPitaevskiiSobolev GrossPitaevskiiEnergy
open scoped NNReal ENNReal

variable {d : ℕ}

/-! ## A. Translations in momentum -/

/-- Translation `f ↦ f(· + h)` of a profile, the Fourier image of the modulation `e^{2πi h·x}`. -/
def shift (h : EuclideanSpace ℝ (Fin d)) : Profile d →ₗᵢ[ℝ] Profile d :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun ξ => ξ + h) (measurePreserving_add_right volume h)

lemma shift_apply_ae (h : EuclideanSpace ℝ (Fin d)) (f : Profile d) :
    ⇑(shift h f) =ᵐ[volume] fun ξ => f (ξ + h) :=
  Lp.coeFn_compMeasurePreserving f _

lemma shift_neg_shift (h : EuclideanSpace ℝ (Fin d)) (f : Profile d) :
    shift (-h) (shift h f) = f := by
  refine Lp.ext ?_
  filter_upwards [shift_apply_ae (-h) (shift h f),
    (measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae (shift_apply_ae h f)]
    with ξ h₁ h₂
  beta_reduce at h₂
  rw [h₁, h₂, neg_add_cancel_right]

lemma inner_shift_right (h : EuclideanSpace ℝ (Fin d)) (f g : Profile d) :
    inner ℝ f (shift h g) = inner ℝ (shift (-h) f) g := by
  rw [← (shift (-h)).inner_map_map f (shift h g), shift_neg_shift]

/-! ## B. The difference quotient -/

/-- The difference `f(· + h) - f`. -/
def diff (h : EuclideanSpace ℝ (Fin d)) : Profile d →L[ℝ] Profile d :=
  (shift h).toContinuousLinearMap - ContinuousLinearMap.id ℝ _

lemma diff_apply (h : EuclideanSpace ℝ (Fin d)) (f : Profile d) :
    diff h f = shift h f - f := rfl

/-- The difference quotient `Q_h(f) = ‖f(· + h) - f‖² / ‖h‖²`. -/
def quotient (h : EuclideanSpace ℝ (Fin d)) (f : Profile d) : ℝ :=
  (‖h‖ ^ 2)⁻¹ * inner ℝ (diff h f) (diff h f)

lemma quotient_eq (h : EuclideanSpace ℝ (Fin d)) (f : Profile d) :
    quotient h f = (‖h‖ ^ 2)⁻¹ * ‖shift h f - f‖ ^ 2 := by
  rw [quotient, real_inner_self_eq_norm_sq, diff_apply]

/-- The derivative of the difference quotient. -/
def quotientDeriv (h : EuclideanSpace ℝ (Fin d)) (f : Profile d) : Profile d →L[ℝ] ℝ :=
  (‖h‖ ^ 2)⁻¹ • (fderivInnerCLM ℝ (diff h f, diff h f)).comp ((diff h).prod (diff h))

lemma hasFDerivAt_quotient (h : EuclideanSpace ℝ (Fin d)) (f : Profile d) :
    HasFDerivAt (quotient h) (quotientDeriv h f) f :=
  ((diff h).hasFDerivAt.inner ℝ (diff h).hasFDerivAt).const_mul _

lemma quotientDeriv_apply (h : EuclideanSpace ℝ (Fin d)) (f g : Profile d) :
    quotientDeriv h f g = 2 * (‖h‖ ^ 2)⁻¹ * inner ℝ (diff h f) (diff h g) := by
  simp only [quotientDeriv, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    smul_eq_mul, real_inner_comm (diff h g)]
  ring

lemma continuous_quotient (h : EuclideanSpace ℝ (Fin d)) : Continuous (quotient h) :=
  continuous_iff_continuousAt.2 fun f => (hasFDerivAt_quotient h f).continuousAt

/-! ## C. The time derivative of the Fourier transform -/

variable {σ : Index d} (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d)))

lemma dispersion_nonneg (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ dispersion ξ := by
  unfold dispersion
  positivity

lemma dispersion_le_weight (hσ : 2 ≤ σ.s) (ξ : EuclideanSpace ℝ (Fin d)) :
    dispersion ξ ≤ (2 * Real.pi) ^ 2 * weight σ.s ξ := by
  have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h2 : ‖ξ‖ ^ 2 ≤ weight σ.s ξ :=
    calc ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by gcongr; linarith
      _ = (1 + ‖ξ‖) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ (1 + ‖ξ‖) ^ σ.s := Real.rpow_le_rpow_of_exponent_le h1 hσ
  unfold dispersion
  gcongr

lemma norm_dispersion_mul_inv_weight_le (hσ : 2 ≤ σ.s) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(dispersion ξ : ℂ) * ((weight σ.s ξ : ℂ))⁻¹‖ ≤ (2 * Real.pi) ^ 2 := by
  rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (dispersion_nonneg ξ), Real.norm_of_nonneg (weight_pos σ.s ξ).le,
    ← div_eq_mul_inv, div_le_iff₀ (weight_pos σ.s ξ)]
  exact dispersion_le_weight hσ ξ

/-- The coefficient `-i 4π²|ξ|² / w(ξ)` of the time derivative of `û`. -/
def rateWeight (σ : Index d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -Complex.I * dispersion ξ * ((weight σ.s ξ : ℂ))⁻¹

lemma memLp_rateWeight (hσ : 2 ≤ σ.s) : MemLp (rateWeight σ) ⊤ volume :=
  memLp_top_of_bound ((measurable_const.mul (Complex.measurable_ofReal.comp
    measurable_dispersion)).mul (Complex.measurable_ofReal.comp
      (measurable_weight σ.s)).inv).aestronglyMeasurable ((2 * Real.pi) ^ 2)
    (ae_of_all _ fun ξ => by
      rw [rateWeight, mul_assoc, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact norm_dispersion_mul_inv_weight_le hσ ξ)

/-- The Fourier transform as a real-linear map. -/
def fourier (σ : Index d) : Profile d →L[ℝ] Profile d := (unweight σ).restrictScalars ℝ

/-- The time derivative of the free evolution of `û`. -/
def rate (hσ : 2 ≤ σ.s) : Profile d →L[ℝ] Profile d :=
  (L2.scalarMultiplier (memLp_rateWeight hσ)).restrictScalars ℝ

lemma hasDerivAt_fourier_free (hσ : 2 ≤ σ.s) (t : ℝ) (F : Profile d) :
    HasDerivAt (fun r => fourier σ ((equation σ m).free r F))
      (rate hσ ((equation σ m).free t F)) t :=
  L2.hasDerivAt_scalarMultiplier_phaseMul measurable_dispersion (memLp_inv_weight σ)
    (memLp_rateWeight hσ) (fun _ => rfl) (C := (2 * Real.pi) ^ 2)
    (norm_dispersion_mul_inv_weight_le hσ) F t

/-! ## D. The dispersion term -/

/-- The difference `4π²|ξ + h|² - 4π²|ξ|²` grows at most linearly. -/
lemma abs_dispersion_sub_le_one_add {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    |dispersion (ξ + h) - dispersion ξ| ≤ 2 * (2 * Real.pi) ^ 2 * ‖h‖ * (1 + ‖ξ + h‖) := by
  have hab : |‖ξ + h‖ - ‖ξ‖| ≤ ‖h‖ := by
    simpa using abs_norm_sub_norm_le (ξ + h) ξ
  unfold dispersion
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 2)]
  set a := ‖ξ + h‖
  set b := ‖ξ‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h1 : |a ^ 2 - b ^ 2| ≤ ‖h‖ * (2 * (1 + a)) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ a + b)]
    have hb' : b ≤ a + 1 := by
      have := (abs_le.1 hab).1
      linarith
    exact mul_le_mul hab (by linarith) (by positivity) (norm_nonneg _)
  calc (2 * Real.pi) ^ 2 * |a ^ 2 - b ^ 2| ≤ (2 * Real.pi) ^ 2 * (‖h‖ * (2 * (1 + a))) := by
        gcongr
    _ = _ := by ring

private lemma abs_dispersion_sub_le (hσ : 1 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)}
    (hh : ‖h‖ ≤ 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    |dispersion (ξ + h) - dispersion ξ| ≤
      2 * (2 * Real.pi) ^ 2 * ‖h‖ * weight σ.s (ξ + h) := by
  have hw : 1 + ‖ξ + h‖ ≤ weight σ.s (ξ + h) :=
    Real.self_le_rpow_of_one_le (by linarith [norm_nonneg (ξ + h)]) hσ
  exact (abs_dispersion_sub_le_one_add hh ξ).trans (by gcongr)

/-- The coefficient `-i (4π²|ξ + h|² - 4π²|ξ|²) / w(ξ + h)` of the commutator of the dispersion
with the translation. -/
def commutatorWeight (σ : Index d) (h ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -Complex.I * ((dispersion (ξ + h) - dispersion ξ : ℝ) : ℂ) * ((weight σ.s (ξ + h) : ℂ))⁻¹

lemma norm_commutatorWeight_le (hσ : 1 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)}
    (hh : ‖h‖ ≤ 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖commutatorWeight σ h ξ‖ ≤ 2 * (2 * Real.pi) ^ 2 * ‖h‖ := by
  have hW := weight_pos σ.s (ξ + h)
  rw [commutatorWeight, mul_assoc, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul,
    norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hW.le, ← div_eq_mul_inv, div_le_iff₀ hW]
  exact abs_dispersion_sub_le hσ hh ξ

lemma memLp_commutatorWeight (hσ : 1 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)}
    (hh : ‖h‖ ≤ 1) : MemLp (commutatorWeight σ h) ⊤ volume :=
  memLp_top_of_bound ((measurable_const.mul (Complex.measurable_ofReal.comp
    ((measurable_dispersion.comp (measurable_add_const h)).sub measurable_dispersion))).mul
      (Complex.measurable_ofReal.comp ((measurable_weight σ.s).comp
        (measurable_add_const h))).inv).aestronglyMeasurable _
    (ae_of_all _ (norm_commutatorWeight_le hσ hh))

private lemma re_conj_mul_I_mul (r : ℝ) (a : ℂ) :
    ((starRingEnd ℂ) a * (-Complex.I * r * a)).re = 0 := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The commutator `f ↦ -i (4π²|ξ + h|² - 4π²|ξ|²) f(ξ + h) / w(ξ + h)` of the dispersion with the
translation, on profiles. -/
def commutator (hσ : 1 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1) :
    Profile d →L[ℝ] Profile d :=
  (L2.scalarMultiplier (memLp_commutatorWeight hσ hh)).restrictScalars ℝ ∘L
    (shift h).toContinuousLinearMap

lemma commutator_apply_ae (hσ : 1 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (F : Profile d) :
    ⇑(commutator hσ hh F) =ᵐ[volume] fun ξ => commutatorWeight σ h ξ • F (ξ + h) := by
  filter_upwards [L2.scalarMultiplier_apply_ae (memLp_commutatorWeight hσ hh) (shift h F),
    shift_apply_ae h F] with ξ h₁ h₂
  change (L2.scalarMultiplier (memLp_commutatorWeight hσ hh) (shift h F)) ξ = _
  rw [h₁, h₂]

lemma norm_commutator_le (hσ : 1 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (F : Profile d) : ‖commutator hσ hh F‖ ≤ 2 * (2 * Real.pi) ^ 2 * ‖h‖ * ‖F‖ := by
  rw [← (shift h).norm_map F]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [L2.scalarMultiplier_apply_ae (memLp_commutatorWeight hσ hh) (shift h F)]
    with ξ hξ
  change ‖(L2.scalarMultiplier (memLp_commutatorWeight hσ hh) (shift h F)) ξ‖ ≤ _
  rw [hξ, norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_commutatorWeight_le hσ hh ξ) (norm_nonneg _)

/-- **The dispersion term.** Translation commutes with the dispersion up to the commutator
`4π²(|ξ + h|² - |ξ|²) û(ξ + h)`. -/
lemma inner_diff_rate_eq (hσ : 2 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (F : Profile d) :
    inner ℝ (diff h (fourier σ F)) (diff h (rate hσ F)) =
      inner ℝ (diff h (fourier σ F)) (commutator (σ := σ) (by linarith) hh F) := by
  have hσ1 : 1 ≤ σ.s := by linarith
  rw [← sub_eq_zero, ← inner_sub_right, inner_eq_integral]
  refine integral_eq_zero_of_ae ?_
  have hmp := (measurePreserving_add_right volume h).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (shift h (fourier σ F)) (fourier σ F),
    Lp.coeFn_sub (diff h (rate hσ F)) (commutator hσ1 hh F),
    Lp.coeFn_sub (shift h (rate hσ F)) (rate hσ F),
    shift_apply_ae h (fourier σ F), shift_apply_ae h (rate hσ F),
    unweight_apply_ae σ F, hmp.ae (unweight_apply_ae σ F),
    L2.scalarMultiplier_apply_ae (memLp_rateWeight hσ) F,
    hmp.ae (L2.scalarMultiplier_apply_ae (memLp_rateWeight hσ) F),
    commutator_apply_ae hσ1 hh F]
    with ξ h₁ h₂ h₃ h₄ h₅ h₇ h₈ h₉ h₁₀ h₁₁
  beta_reduce at h₈ h₁₀
  have hd : (diff h (fourier σ F)) ξ = (shift h (fourier σ F) - fourier σ F) ξ := rfl
  have hr : (diff h (rate hσ F)) ξ = (shift h (rate hσ F) - rate hσ F) ξ := rfl
  change ((starRingEnd ℂ) ((diff h (fourier σ F)) ξ) *
    (diff h (rate hσ F) - commutator hσ1 hh F) ξ).re = 0
  rw [h₂, Pi.sub_apply, hd, hr, h₁, h₃, Pi.sub_apply, Pi.sub_apply, h₄, h₅, h₁₁]
  change ((starRingEnd ℂ) ((unweight σ F) (ξ + h) - (unweight σ F) ξ) *
    ((L2.scalarMultiplier (memLp_rateWeight hσ) F) (ξ + h) -
      (L2.scalarMultiplier (memLp_rateWeight hσ) F) ξ - _)).re = 0
  rw [h₇, h₈, h₉, h₁₀]
  have key : rateWeight σ (ξ + h) • F (ξ + h) - rateWeight σ ξ • F ξ -
      commutatorWeight σ h ξ • F (ξ + h) = -Complex.I * (dispersion ξ : ℂ) *
        (((weight σ.s (ξ + h) : ℂ))⁻¹ • F (ξ + h) - ((weight σ.s ξ : ℂ))⁻¹ • F ξ) := by
    simp only [rateWeight, commutatorWeight, smul_eq_mul, Complex.ofReal_sub]
    ring
  rw [key]
  exact re_conj_mul_I_mul _ _

/-- The dispersion term is of size `8π² ‖h‖ ‖u‖ₛ`. -/
lemma inner_diff_rate_le (hσ : 2 ≤ σ.s) {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ ≤ 1)
    (F : Profile d) :
    inner ℝ (diff h (fourier σ F)) (diff h (rate hσ F)) ≤
      ‖diff h (fourier σ F)‖ * (2 * (2 * Real.pi) ^ 2 * ‖h‖ * ‖F‖) := by
  rw [inner_diff_rate_eq hσ hh]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_commutator_le _ hh F) (norm_nonneg _))

/-! ## E. The mean-field term -/

/-- The triple product `|û(ξ + h)| κ(η) |û(ξ - η)|` has finite integral on `ℝᵈ × ℝᵈ`. -/
lemma lintegral_shiftPairing_lt_top (σ : Index d) (F : Profile d)
    (h : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      modulus σ F (z.1 + h) * autocorrelation σ F z.2 * modulus σ F (z.1 - z.2)
        ∂(volume.prod volume) < ⊤ := by
  have ha := measurable_modulus σ F
  have hκ := measurable_autocorrelation σ F
  rw [lintegral_prod_symm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      modulus σ F (z.1 + h) * autocorrelation σ F z.2 * modulus σ F (z.1 - z.2))
    (((ha.comp (measurable_fst.add_const h)).mul (hκ.comp measurable_snd)).mul
      (ha.comp measurable_sub)).aemeasurable]
  have hinner : ∀ η : EuclideanSpace ℝ (Fin d), ∫⁻ ξ, modulus σ F (ξ + h) *
      autocorrelation σ F η * modulus σ F (ξ - η) =
      autocorrelation σ F η * autocorrelation σ F (η + h) := fun η => by
    calc ∫⁻ ξ, modulus σ F (ξ + h) * autocorrelation σ F η * modulus σ F (ξ - η)
        = ∫⁻ ξ, autocorrelation σ F η * (modulus σ F (ξ + h) * modulus σ F (ξ - η)) :=
          lintegral_congr fun ξ => by ring
      _ = autocorrelation σ F η * ∫⁻ ξ, modulus σ F (ξ + h) * modulus σ F (ξ - η) :=
          lintegral_const_mul _ ((ha.comp (measurable_add_const h)).mul
            (ha.comp (measurable_sub_const η)))
      _ = _ := by
          congr 1
          rw [autocorrelation, ← lintegral_add_right_eq_self
            (fun ζ => modulus σ F ζ * modulus σ F (ζ - (η + h))) h]
          congr 1
          funext ξ
          rw [add_sub_add_right_eq_sub]
  simp only [hinner]
  have hsq : ∀ η, autocorrelation σ F η * autocorrelation σ F (η + h) ≤
      autocorrelation σ F η ^ 2 + autocorrelation σ F (η + h) ^ 2 := fun η => by
    rcases le_total (autocorrelation σ F η) (autocorrelation σ F (η + h)) with hle | hle
    · calc autocorrelation σ F η * autocorrelation σ F (η + h)
          ≤ autocorrelation σ F (η + h) * autocorrelation σ F (η + h) := by gcongr
        _ ≤ _ := by rw [← sq]; exact le_add_self
    · calc autocorrelation σ F η * autocorrelation σ F (η + h)
          ≤ autocorrelation σ F η * autocorrelation σ F η := by gcongr
        _ ≤ _ := by rw [← sq]; exact le_self_add
  refine (lintegral_mono hsq).trans_lt ?_
  rw [lintegral_add_left (hκ.pow_const 2),
    lintegral_add_right_eq_self (fun η => autocorrelation σ F η ^ 2) h]
  exact ENNReal.add_lt_top.2
    ⟨lintegral_sq_autocorrelation_lt_top σ F, lintegral_sq_autocorrelation_lt_top σ F⟩

/-- The integrand of `⟪û(· + h), F(N)⟫` is integrable on `ℝᵈ × ℝᵈ`. -/
private lemma integrable_shiftPairing (σ : Index d) (F : Profile d)
    (h : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (starRingEnd ℂ) (amplitude σ F (z.1 + h)) *
        ((m.toFun z.2 * densityAmplitude σ F z.2) * amplitude σ F (z.1 - z.2)))
      (volume.prod volume) := by
  have hf := stronglyMeasurable_amplitude σ F
  have hk := stronglyMeasurable_densityAmplitude σ F
  have hm : StronglyMeasurable fun η : EuclideanSpace ℝ (Fin d) => (m.toFun η : ℂ) :=
    (Complex.measurable_ofReal.comp m.measurable).stronglyMeasurable
  refine ⟨(((Complex.continuous_conj.comp_stronglyMeasurable
    (hf.comp_measurable (measurable_fst.add_const h))).mul
    (((hm.comp_measurable measurable_snd).mul (hk.comp_measurable measurable_snd)).mul
      (hf.comp_measurable measurable_sub)))).aestronglyMeasurable, ?_⟩
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖(starRingEnd ℂ) (amplitude σ F (z.1 + h)) *
        ((m.toFun z.2 * densityAmplitude σ F z.2) * amplitude σ F (z.1 - z.2))‖ₑ ≤
      modulus σ F (z.1 + h) * ((m.bound : ℝ≥0∞) * autocorrelation σ F z.2) *
        modulus σ F (z.1 - z.2) := fun z => by
    have hm : ‖(m.toFun z.2 : ℂ)‖ₑ ≤ (m.bound : ℝ≥0∞) := by
      rw [← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using m.abs_le z.2)
    have hc : ‖(starRingEnd ℂ) (amplitude σ F (z.1 + h))‖ₑ = modulus σ F (z.1 + h) := by
      rw [modulus, ← ofReal_norm ((starRingEnd ℂ) _), Complex.norm_conj, ofReal_norm]
    rw [eNorm_mul, eNorm_mul, eNorm_mul, hc]
    calc modulus σ F (z.1 + h) * (‖(m.toFun z.2 : ℂ)‖ₑ * ‖densityAmplitude σ F z.2‖ₑ *
          ‖amplitude σ F (z.1 - z.2)‖ₑ)
        = modulus σ F (z.1 + h) * (‖(m.toFun z.2 : ℂ)‖ₑ * ‖densityAmplitude σ F z.2‖ₑ) *
          modulus σ F (z.1 - z.2) := by simp only [modulus]; ring
      _ ≤ _ := by gcongr; exact enorm_densityAmplitude_le σ F z.2
  refine (lintegral_mono hbound).trans_lt ?_
  have heq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      modulus σ F (z.1 + h) * ((m.bound : ℝ≥0∞) * autocorrelation σ F z.2) *
        modulus σ F (z.1 - z.2)) = fun z => (m.bound : ℝ≥0∞) *
      (modulus σ F (z.1 + h) * autocorrelation σ F z.2 * modulus σ F (z.1 - z.2)) :=
    funext fun z => by ring
  rw [heq, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_shiftPairing_lt_top σ F h)

/-- The pairing `∫ m k conj k(· + h)` of the density transform with its translate. -/
def pairing (σ : Index d) (F : Profile d) (h : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ η, (m.toFun η * densityAmplitude σ F η) * (starRingEnd ℂ) (densityAmplitude σ F (η + h))

private lemma inner_shift_nonlinearity (F : Profile d) (h : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (shift h (fourier σ F)) (fourier σ (nonlinearity σ m F)) =
      (-Complex.I * pairing m σ F h).re := by
  have hmp := (measurePreserving_add_right volume h).quasiMeasurePreserving
  have hint : ∫ ξ, inner ℂ ((shift h (fourier σ F)) ξ) ((fourier σ (nonlinearity σ m F)) ξ) =
      -Complex.I * ∫ ξ, ∫ η, (starRingEnd ℂ) (amplitude σ F (ξ + h)) *
        ((m.toFun η * densityAmplitude σ F η) * amplitude σ F (ξ - η)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [shift_apply_ae h (fourier σ F), hmp.ae (unweight_apply_ae σ F),
      unweight_nonlinearity_ae σ m F] with ξ h₁ h₂ h₃
    beta_reduce at h₂
    change inner ℂ ((shift h (fourier σ F)) ξ) ((unweight σ (nonlinearity σ m F)) ξ) = _
    rw [h₁, h₃, RCLike.inner_apply', ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    change ∫ η, (starRingEnd ℂ) ((unweight σ F) (ξ + h)) * _ = _
    rw [h₂]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [amplitude, smul_eq_mul]
    ring
  have hpair : ∫ ξ, ∫ η, (starRingEnd ℂ) (amplitude σ F (ξ + h)) *
      ((m.toFun η * densityAmplitude σ F η) * amplitude σ F (ξ - η)) = pairing m σ F h := by
    rw [integral_integral_swap (integrable_shiftPairing m σ F h), pairing]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    have hfun : (fun ξ => (starRingEnd ℂ) (amplitude σ F (ξ + h)) *
        ((m.toFun η * densityAmplitude σ F η) * amplitude σ F (ξ - η))) =
        fun ξ => (m.toFun η * densityAmplitude σ F η) *
          (starRingEnd ℂ) (amplitude σ F (ξ + h) *
            (starRingEnd ℂ) (amplitude σ F (ξ + h - (η + h)))) := by
      funext ξ
      rw [map_mul, Complex.conj_conj, add_sub_add_right_eq_sub]
      ring
    beta_reduce
    rw [hfun, integral_const_mul, integral_conj, densityAmplitude,
      integral_add_right_eq_self (fun ζ => amplitude σ F ζ *
        (starRingEnd ℂ) (amplitude σ F (ζ - (η + h)))) h]
    rfl
  rw [L2.inner_def]
  simp_rw [real_inner_eq_re_inner ℂ]
  rw [integral_re (L2.integrable_inner (𝕜 := ℂ) _ _), hint, hpair]
  rfl

private lemma conj_pairing (hm : ∀ η, m.toFun (-η) = m.toFun η) (F : Profile d)
    (h : EuclideanSpace ℝ (Fin d)) :
    (starRingEnd ℂ) (pairing m σ F h) = pairing m σ F (-h) := by
  rw [pairing, ← integral_conj, pairing,
    ← integral_neg_eq_self (fun η => (starRingEnd ℂ) ((m.toFun η * densityAmplitude σ F η) *
      (starRingEnd ℂ) (densityAmplitude σ F (η + h))))]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have h₁ : -η + h = -(η + -h) := by abel
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, hm, densityAmplitude_neg, h₁]

/-- **The mean-field term does not change the difference quotients.** For an even multiplier,
`⟪û(· + h) - û, N̂(· + h) - N̂⟫ = 0`, because translating `û` is modulating `u`, and the mean-field
potential is real. -/
lemma inner_diff_nonlinearity (hm : ∀ η, m.toFun (-η) = m.toFun η) (F : Profile d)
    (h : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (diff h (fourier σ F)) (diff h (fourier σ (nonlinearity σ m F))) = 0 := by
  have h0 : inner ℝ (fourier σ F) (fourier σ (nonlinearity σ m F)) = 0 :=
    inner_unweight_nonlinearity σ m F
  have hshift := (shift h).inner_map_map (fourier σ F) (fourier σ (nonlinearity σ m F))
  rw [diff_apply, diff_apply, inner_sub_left, inner_sub_right, inner_sub_right, hshift,
    inner_shift_right, inner_shift_nonlinearity, inner_shift_nonlinearity, h0]
  have hreal : (pairing m σ F h + pairing m σ F (-h)).im = 0 := by
    have hc : (starRingEnd ℂ) (pairing m σ F h + pairing m σ F (-h)) =
        pairing m σ F h + pairing m σ F (-h) := by
      rw [map_add, conj_pairing m hm, conj_pairing m hm, neg_neg, add_comm]
    exact Complex.conj_eq_iff_im.1 hc
  have hre (z : ℂ) : (-Complex.I * z).re = z.im := by simp [Complex.mul_re]
  rw [hre, hre]
  rw [Complex.add_im] at hreal
  linarith

/-! ## F. Propagation of the moment -/

/-- **The difference quotients grow at most exponentially in time.** Let `F` be an `Hˢ` mild
solution (`s ≥ 2`) of the Gross–Pitaevskii equation with an even multiplier, with `‖F(t)‖ₛ ≤ R`
on `[0, T]`. Then for `0 < ‖h‖ ≤ 1`,
`Q_h(û(t)) ≤ (Q_h(û(0)) + (8π² R)²) eᵗ`. -/
theorem quotient_le_exp (hσ : 2 ≤ σ.s) (hm : ∀ η, m.toFun (-η) = m.toFun η)
    {F₀ : Profile d} {T : ℝ} {F : ℝ → Profile d} (hF : (equation σ m).IsMildOn F₀ (Icc 0 T) F)
    {R : ℝ} (hR : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ R) {h : EuclideanSpace ℝ (Fin d)} (hh0 : h ≠ 0)
    (hh : ‖h‖ ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    quotient h (fourier σ (F t)) ≤
      (quotient h (fourier σ F₀) + (2 * (2 * Real.pi) ^ 2 * R) ^ 2) * Real.exp t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 ⟨le_rfl, hT⟩)
  have hF0 : F 0 = F₀ := by
    simpa [(equation σ m).free_zero] using hF.2 0 ⟨le_rfl, hT⟩
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh0
  set c := 2 * (2 * Real.pi) ^ 2 * R
  set Q := fun s => quotient h (fourier σ (F s))
  set φ := fun s => Real.exp (-s) * (Q s + c ^ 2)
  have hderiv (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt Q
      (quotientDeriv h (fourier σ (F r)) (rate hσ (F r) +
        fourier σ ((equation σ m).nonlinearity (F r)))) r :=
    (hasFDerivAt_quotient h _).comp_hasDerivAt r
      (hF.hasDerivAt_map (fourier σ) (rate hσ) (hasDerivAt_fourier_free m hσ) hr)
  have hbound (r : ℝ) (hr : r ∈ Ioo 0 T) :
      quotientDeriv h (fourier σ (F r)) (rate hσ (F r) +
        fourier σ ((equation σ m).nonlinearity (F r))) ≤ Q r + c ^ 2 := by
    rw [quotientDeriv_apply, map_add, inner_add_right]
    change 2 * (‖h‖ ^ 2)⁻¹ * (_ + inner ℝ (diff h (fourier σ (F r)))
      (diff h (fourier σ (nonlinearity σ m (F r))))) ≤ _
    rw [inner_diff_nonlinearity m hm, add_zero]
    have h1 := inner_diff_rate_le hσ hh (F r)
    have hFr := hR r (Ioo_subset_Icc_self hr)
    set q := ‖diff h (fourier σ (F r))‖
    have hq : Q r = (q / ‖h‖) ^ 2 := by
      simp only [Q, quotient, real_inner_self_eq_norm_sq, q]
      field_simp
    have h2 : q * (2 * (2 * Real.pi) ^ 2 * ‖h‖ * ‖F r‖) ≤ q * (‖h‖ * c) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have : 0 ≤ 2 * (2 * Real.pi) ^ 2 * ‖h‖ := by positivity
      calc 2 * (2 * Real.pi) ^ 2 * ‖h‖ * ‖F r‖ ≤ 2 * (2 * Real.pi) ^ 2 * ‖h‖ * R :=
            mul_le_mul_of_nonneg_left hFr this
        _ = ‖h‖ * c := by ring
    have h3 : 2 * (‖h‖ ^ 2)⁻¹ * (q * (‖h‖ * c)) = 2 * (q / ‖h‖) * c := by
      field_simp
    have h4 := two_mul_le_add_sq (q / ‖h‖) c
    have h5 : (0 : ℝ) ≤ 2 * (‖h‖ ^ 2)⁻¹ := by positivity
    rw [hq]
    calc 2 * (‖h‖ ^ 2)⁻¹ * inner ℝ (diff h (fourier σ (F r))) (diff h (rate hσ (F r)))
        ≤ 2 * (‖h‖ ^ 2)⁻¹ * (q * (‖h‖ * c)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) h5
      _ ≤ _ := by rw [h3]; linarith
  have hQc : ContinuousOn Q (Icc 0 T) :=
    (continuous_quotient h).comp_continuousOn ((fourier σ).continuous.comp_continuousOn hF.1)
  have hφ : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (hQc.add continuousOn_const)) ?_ ?_
    · rw [interior_Icc]
      intro r hr
      exact (((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).mul
        ((hderiv r hr).add_const (c ^ 2))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      have hφd : HasDerivAt φ _ r := ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).mul
        ((hderiv r hr).add_const (c ^ 2))
      rw [hφd.deriv]
      have hb := hbound r hr
      have he := Real.exp_pos (-r)
      simp only [Function.comp_apply]
      nlinarith
  have hle := hφ ⟨le_rfl, hT⟩ ht ht.1
  simp only [φ, neg_zero, Real.exp_zero, one_mul] at hle
  have hexp := Real.exp_pos t
  have hmul : Q t + c ^ 2 ≤ (Q 0 + c ^ 2) * Real.exp t := by
    have := mul_le_mul_of_nonneg_left hle hexp.le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at this
  have : Q 0 = quotient h (fourier σ F₀) := by simp only [Q, hF0]
  rw [← this]
  nlinarith [sq_nonneg c]

/-- **The moment stays finite on the line.** For `t = 1` (so `d ≤ 1`), `s ≥ 3` and an even,
nonnegative multiplier, if the difference quotients of `û₀` are bounded by `M`, then at every time
`t ≥ 0` the difference quotients of the global solution are bounded, uniformly in `h`. -/
theorem quotient_bounded_global {τ : EnergyIndex d} (hτ1 : τ.s = 1) (gap : τ.s + 2 ≤ σ.s)
    (hm : ∀ η, m.toFun (-η) = m.toFun η) (hm0 : ∀ η, 0 ≤ m.toFun η) (F₀ : Profile d) {M : ℝ}
    (hM : ∀ h : EuclideanSpace ℝ (Fin d), h ≠ 0 → ‖h‖ ≤ 1 → quotient h (fourier σ F₀) ≤ M) :
    ∃ F, (equation σ m).IsMildOn F₀ (Ici 0) F ∧ ∀ t, 0 ≤ t → ∃ C, ∀ h : EuclideanSpace ℝ (Fin d),
      h ≠ 0 → ‖h‖ ≤ 1 → quotient h (fourier σ (F t)) ≤ C := by
  have hσ : 2 ≤ σ.s := by linarith [τ.one_le]
  obtain ⟨F, hF, -⟩ := GrossPitaevskiiGlobal.exists_unique_global m hτ1 gap hm hm0 F₀
  refine ⟨F, hF, fun t ht => ?_⟩
  have hFt : (equation σ m).IsMildOn F₀ (Icc 0 t) F :=
    ⟨hF.1.mono Icc_subset_Ici_self, fun s hs => hF.2 s hs.1⟩
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hFt.1
  exact ⟨(M + (2 * (2 * Real.pi) ^ 2 * R) ^ 2) * Real.exp t, fun h hh0 hh =>
    (quotient_le_exp m hσ hm hFt hR hh0 hh ⟨ht, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith [hM h hh0 hh]) (Real.exp_pos t).le)⟩

end ColdAtoms.GrossPitaevskiiMoment
