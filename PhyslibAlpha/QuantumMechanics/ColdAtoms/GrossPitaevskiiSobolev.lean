/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.SobolevProduct
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.HartreeWellPosedness
public import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Local well-posedness of the dipolar Gross–Pitaevskii equation in `Hˢ`, `s > d / 2`

The Gross–Pitaevskii equation with contact and dipolar (principal-value) interaction is locally
well-posed in `Hˢ(ℝᵈ)` for `2s > d`, and a solution extends as long as its `Hˢ` norm stays
bounded.

## i. Overview

In Fourier variables the equation `i ∂ₜ u = -Δ u + (V * |u|²) u` reads
`i ∂ₜ f = 4π² |ξ|² f + (m · (f ⋆ f̃)) ⋆ f`, where `f = û`, `f̃(ξ) = conj f(-ξ)` is the
transform of `ū` and `m = V̂` is the Fourier transform of the interaction. A contact interaction
`g δ` gives the constant `m = g`. The dipolar principal-value kernel gives the bounded function
`m(ξ) = (4π / 3) C_dd (3 cos² θ_ξ - 1)`, so the contact and dipolar interactions are both bounded
Fourier multipliers.

We use the `Hˢ` profile `F = (1 + |ξ|)ˢ f ∈ L²`. The free flow is the phase `e^{-4π² i t |ξ|²}`,
an isometric group on profiles. The nonlinearity is `N(F) = -i P(M P(F, R F), F)`, where `P` is
the profile product of `Sobolev.productLp`, `M` multiplies by `m`, and `R F (ξ) = conj F(-ξ)`.
The algebra estimate `‖P(F, G)‖ ≤ K ‖F‖ ‖G‖` for `2s > d` makes `N` Lipschitz on the ball of
radius `R` with constant `3 K² C R²`, where `C` bounds `|m|`. The abstract theory then gives
local existence, uniqueness, Lipschitz dependence and the blow-up alternative.

In three dimensions this covers `H²`, the classical setting of Kato. The energy space `H¹` and
the space `Σ` need Strichartz estimates and are not covered here.

## ii. Key results

- `ColdAtoms.GrossPitaevskiiSobolev.lipschitzOnWith_nonlinearity` : the nonlinearity is
  Lipschitz on balls of `Hˢ`.
- `ColdAtoms.GrossPitaevskiiSobolev.exists_unique_local_solution` : local well-posedness.
- `ColdAtoms.GrossPitaevskiiSobolev.exists_unique_global_of_bound` : the blow-up alternative.

## iii. Table of contents

- A. Reflection and multiplier on profiles
- B. The nonlinearity
- C. Well-posedness

## iv. References

* T. Kato, *On nonlinear Schrödinger equations*, Ann. Inst. H. Poincaré Phys. Théor. 46 (1987),
  113–129.
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003), Section 4.10.
-/

@[expose] public noncomputable section

namespace ColdAtoms.GrossPitaevskiiSobolev

open MeasureTheory Set Metric Sobolev
open scoped NNReal ENNReal

variable {d : ℕ}

/-! ## A. Reflection and multiplier on profiles -/

/-- The profile of the complex conjugate function: `R F (ξ) = conj F(-ξ)`. -/
def reflect (d : ℕ) : Profile d →L[ℝ] Profile d :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (fun ξ : EuclideanSpace ℝ (Fin d) => -ξ)
      (Measure.measurePreserving_neg volume)).toContinuousLinearMap

lemma norm_reflect_le (F : Profile d) : ‖reflect d F‖ ≤ ‖F‖ := by
  have h : ‖reflect d‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (ContinuousLinearMap.norm_compLpL_le _)
      (LinearIsometry.norm_toContinuousLinearMap_le _)
      (norm_nonneg _) (norm_nonneg _)).trans ?_
    rw [Complex.conjCLE_norm, one_mul]
  simpa using (reflect d).le_of_opNorm_le h F

/-- Multiplication by the Fourier transform `m` of the interaction. -/
def multiplier (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d))) :
    Profile d →L[ℂ] Profile d :=
  L2.scalarMultiplier (a := fun ξ => (m.toFun ξ : ℂ)) (memLp_top_of_bound
    (Complex.measurable_ofReal.comp m.measurable).aestronglyMeasurable m.bound
    (ae_of_all _ fun ξ => by simpa using m.abs_le ξ))

lemma norm_multiplier_le (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d)))
    (F : Profile d) : ‖multiplier m F‖ ≤ m.bound * ‖F‖ :=
  HartreeWellPosedness.norm_scalarMultiplier_le _ (fun ξ => by simpa using m.abs_le ξ) F

/-! ## B. The nonlinearity -/

variable (σ : Index d) (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d)))

/-- The profile of `|u|²`. -/
def density (F : Profile d) : Profile d := productLp σ F (reflect d F)

/-- The nonlinearity `-i (V * |u|²) u` on profiles. -/
def nonlinearity (F : Profile d) : Profile d :=
  (-Complex.I) • productLp σ (multiplier m (density σ F)) F

lemma norm_density_le (F : Profile d) : ‖density σ F‖ ≤ σ.const * ‖F‖ ^ 2 := by
  refine (norm_productLp_le σ _ _).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_reflect_le F) (by positivity [σ.const_nonneg])

lemma norm_density_sub_le {R : ℝ} {F G : Profile d} (hF : ‖F‖ ≤ R) (hG : ‖G‖ ≤ R) :
    ‖density σ F - density σ G‖ ≤ σ.const * (2 * R) * ‖F - G‖ := by
  refine (norm_productLp_sub_le σ _ _ _ _).trans ?_
  have hR : ‖reflect d F - reflect d G‖ ≤ ‖F - G‖ := by
    rw [← map_sub]
    exact norm_reflect_le _
  have h₁ : ‖F - G‖ * ‖reflect d F‖ ≤ ‖F - G‖ * R :=
    mul_le_mul_of_nonneg_left ((norm_reflect_le F).trans hF) (norm_nonneg _)
  have h₂ : ‖G‖ * ‖reflect d F - reflect d G‖ ≤ R * ‖F - G‖ :=
    mul_le_mul hG hR (norm_nonneg _) ((norm_nonneg G).trans hG)
  calc σ.const * (‖F - G‖ * ‖reflect d F‖ + ‖G‖ * ‖reflect d F - reflect d G‖)
      ≤ σ.const * (‖F - G‖ * R + R * ‖F - G‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) σ.const_nonneg
    _ = σ.const * (2 * R) * ‖F - G‖ := by ring

/-- The Lipschitz constant `3 K² C R²` of the nonlinearity on the ball of radius `R`. -/
def lipschitzBound (R : ℝ≥0) : ℝ≥0 :=
  3 * σ.const.toNNReal ^ 2 * m.bound * R ^ 2

/-- **The nonlinearity is Lipschitz on balls of `Hˢ`.** -/
lemma lipschitzOnWith_nonlinearity (R : ℝ≥0) :
    LipschitzOnWith (lipschitzBound σ m R) (nonlinearity σ m) (closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun F hF G hG => ?_
  rw [mem_closedBall_zero_iff] at hF hG
  have hK := σ.const_nonneg
  have hC := m.bound.2
  have hR : (0 : ℝ) ≤ R := R.2
  rw [dist_eq_norm, dist_eq_norm, nonlinearity, nonlinearity, ← smul_sub, norm_smul, norm_neg,
    Complex.norm_I, one_mul]
  have hD := norm_density_sub_le σ hF hG
  have hMd : ‖multiplier m (density σ F) - multiplier m (density σ G)‖ ≤
      m.bound * (σ.const * (2 * R) * ‖F - G‖) := by
    rw [← map_sub]
    exact (norm_multiplier_le m _).trans (mul_le_mul_of_nonneg_left hD hC)
  have hMG : ‖multiplier m (density σ G)‖ ≤ m.bound * (σ.const * R ^ 2) :=
    (norm_multiplier_le m _).trans (mul_le_mul_of_nonneg_left ((norm_density_le σ G).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg G) hG 2) hK)) hC)
  calc ‖productLp σ (multiplier m (density σ F)) F - productLp σ (multiplier m (density σ G)) G‖
      ≤ σ.const * (‖multiplier m (density σ F) - multiplier m (density σ G)‖ * ‖F‖ +
          ‖multiplier m (density σ G)‖ * ‖F - G‖) := norm_productLp_sub_le σ _ _ _ _
    _ ≤ σ.const * (m.bound * (σ.const * (2 * R) * ‖F - G‖) * R +
          m.bound * (σ.const * R ^ 2) * ‖F - G‖) := by
        gcongr
    _ = lipschitzBound σ m R * ‖F - G‖ := by
        simp only [lipschitzBound, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
          Real.coe_toNNReal _ hK]
        ring

/-! ## C. Well-posedness -/

/-- The dispersion `4π² |ξ|²` of `-Δ` in the Fourier convention of Mathlib. -/
def dispersion (ξ : EuclideanSpace ℝ (Fin d)) : ℝ := (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2

lemma measurable_dispersion : Measurable (dispersion (d := d)) := by
  unfold dispersion
  fun_prop

/-- The Gross–Pitaevskii equation on `Hˢ` profiles. -/
def equation : SemilinearEvolution (Profile d) where
  toIsometricGroup := L2.phaseGroup (LinearIsometryEquiv.refl ℂ (Profile d)) measurable_dispersion
  nonlinearity := nonlinearity σ m
  lipschitzBound := lipschitzBound σ m
  lipschitzOn := lipschitzOnWith_nonlinearity σ m

/-- **Local well-posedness in `Hˢ`, `2s > d`.** Every initial profile has a unique mild solution
on a time interval whose length depends only on a bound for its `Hˢ` norm. -/
theorem exists_unique_local_solution (F₀ : Profile d) :
    ∃ T > 0, ∃ F, (equation σ m).IsMildOn F₀ (Icc 0 T) F ∧
      ∀ G, (equation σ m).IsMildOn F₀ (Icc 0 T) G → EqOn F G (Icc 0 T) :=
  (equation σ m).exists_unique_local F₀

/-- **The blow-up alternative.** If every solution stays in a fixed ball of `Hˢ`, the solution
is global and unique. Equivalently, a solution that cannot be continued has unbounded norm. -/
lemma exists_unique_global_of_bound (F₀ : Profile d) {R : ℝ≥0}
    (hbound : ∀ τ ≥ 0, ∀ F, (equation σ m).IsMildOn F₀ (Icc 0 τ) F → ‖F τ‖ ≤ R) :
    ∃ F, (equation σ m).IsMildOn F₀ (Ici 0) F ∧
      ∀ G, (equation σ m).IsMildOn F₀ (Ici 0) G → EqOn F G (Ici 0) :=
  (equation σ m).exists_unique_forward_of_bound F₀ hbound

/-! ## D. Conservation of the particle number -/

lemma memLp_inv_weight (σ : Index d) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) => ((weight σ.s ξ : ℂ))⁻¹) ⊤ volume :=
  memLp_top_of_bound
    ((Complex.measurable_ofReal.comp (measurable_weight σ.s)).inv.aestronglyMeasurable) 1
    (ae_of_all _ fun ξ => by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (weight_pos σ.s ξ).le]
      exact inv_le_one_of_one_le₀ (one_le_weight σ.nonneg ξ))

/-- Division by the Sobolev weight, which maps an `Hˢ` profile to the Fourier transform `û`. -/
def unweight (σ : Index d) : Profile d →L[ℂ] Profile d :=
  L2.scalarMultiplier (memLp_inv_weight σ)

lemma unweight_apply_ae (σ : Index d) (F : Profile d) :
    ⇑(unweight σ F) =ᵐ[volume] fun ξ => ((weight σ.s ξ : ℂ))⁻¹ • F ξ :=
  L2.scalarMultiplier_apply_ae _ F

/-- The particle number `‖û‖² = ‖u‖²` of a profile. -/
def mass (σ : Index d) (F : Profile d) : ℝ := ‖unweight σ F‖ ^ 2

private lemma unweight_free (t : ℝ) (F : Profile d) :
    unweight σ ((equation σ m).free t F) = (equation σ m).free t (unweight σ F) := by
  change unweight σ (L2.phaseMul volume measurable_dispersion t F) =
    L2.phaseMul volume measurable_dispersion t (unweight σ F)
  refine Lp.ext ?_
  filter_upwards [unweight_apply_ae σ (L2.phaseMul volume measurable_dispersion t F),
    L2.phaseMul_apply_ae measurable_dispersion t F,
    L2.phaseMul_apply_ae measurable_dispersion t (unweight σ F),
    unweight_apply_ae σ F] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

private lemma inner_unweight_free (t : ℝ) (F G : Profile d) :
    inner ℝ (unweight σ ((equation σ m).free t F)) (unweight σ ((equation σ m).free t G)) =
      inner ℝ (unweight σ F) (unweight σ G) := by
  rw [unweight_free, unweight_free]
  exact (show Profile d →ₗᵢ[ℝ] Profile d from
    ⟨((equation σ m).free t).toLinearMap, (equation σ m).free_norm t⟩).inner_map_map _ _

/-- The Fourier transform `û = F / w` of the wave function with profile `F`. -/
def amplitude (σ : Index d) (F : Profile d) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((weight σ.s ξ : ℂ))⁻¹ * F ξ

/-- The Fourier transform of the density: `k(η) = ∫ û(ζ) conj û(ζ - η) dζ`. -/
def densityAmplitude (σ : Index d) (F : Profile d) (η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ζ, amplitude σ F ζ * (starRingEnd ℂ) (amplitude σ F (ζ - η))

lemma reflect_apply_ae (F : Profile d) :
    ⇑(reflect d F) =ᵐ[volume] fun ξ => (starRingEnd ℂ) (F (-ξ)) := by
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have h₁ := ContinuousLinearMap.coeFn_compLp' (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    (Lp.compMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin d) => -ξ) hmp F)
  have h₂ := Lp.coeFn_compMeasurePreserving F hmp
  filter_upwards [h₁, h₂] with ξ h₁ h₂
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp
    (Lp.compMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin d) => -ξ) hmp F) ξ = _
  rw [h₁, h₂]
  rfl

lemma weight_sub_comm (s : ℝ) (ξ η : EuclideanSpace ℝ (Fin d)) :
    weight s (ξ - η) = weight s (η - ξ) := by
  rw [weight, weight, norm_sub_rev]

/-- The profile product with a reflected profile, in amplitudes:
`w⁻¹ P(A, R C)(η) = ∫ a(ζ) conj c(ζ - η) dζ`. -/
lemma product_reflect_eq' (A C : Profile d) (η : EuclideanSpace ℝ (Fin d)) :
    ((weight σ.s η : ℂ))⁻¹ * product σ.s A (reflect d C) η =
      ∫ ζ, amplitude σ A ζ * (starRingEnd ℂ) (amplitude σ C (ζ - η)) := by
  have hw : (weight σ.s η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos σ.s η).ne'
  rw [product, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left volume η).quasiMeasurePreserving.ae
    (reflect_apply_ae C)] with ζ hζ
  rw [hζ, neg_sub, amplitude, amplitude, map_mul, map_inv₀, Complex.conj_ofReal,
    weight_sub_comm σ.s η ζ]
  ring

private lemma product_reflect_eq (F : Profile d) (η : EuclideanSpace ℝ (Fin d)) :
    ((weight σ.s η : ℂ))⁻¹ * product σ.s F (reflect d F) η = densityAmplitude σ F η :=
  product_reflect_eq' σ F F η

/-- The Fourier transform of a product with a reflected profile. -/
lemma unweight_product_reflect_ae (A C : Profile d) :
    ⇑(unweight σ (productLp σ A (reflect d C))) =ᵐ[volume]
      fun η => ∫ ζ, amplitude σ A ζ * (starRingEnd ℂ) (amplitude σ C (ζ - η)) := by
  filter_upwards [unweight_apply_ae σ (productLp σ A (reflect d C)),
    MemLp.coeFn_toLp (memLp_product σ A (reflect d C))] with η h₁ h₂
  rw [h₁, smul_eq_mul, productLp, h₂, product_reflect_eq']

/-- The Fourier transform of `-i (V * |u|²) u` in terms of `û`. -/
lemma unweight_nonlinearity_ae (F : Profile d) :
    ⇑(unweight σ (nonlinearity σ m F)) =ᵐ[volume] fun ξ => -Complex.I *
      ∫ η, (m.toFun η * densityAmplitude σ F η) * amplitude σ F (ξ - η) := by
  have hS := Lp.coeFn_smul (-Complex.I) (productLp σ (multiplier m (density σ F)) F)
  have hP := MemLp.coeFn_toLp (memLp_product σ (multiplier m (density σ F)) F)
  filter_upwards [unweight_apply_ae σ (nonlinearity σ m F), hS, hP] with ξ h₁ h₂ h₃
  have hw : (weight σ.s ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos σ.s ξ).ne'
  rw [h₁, nonlinearity, h₂, Pi.smul_apply, productLp, h₃, product, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_assoc, mul_comm _ (-Complex.I), mul_assoc (-Complex.I),
    inv_mul_cancel₀ hw, mul_one]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [L2.scalarMultiplier_apply_ae _ (density σ F),
    MemLp.coeFn_toLp (memLp_product σ F (reflect d F))] with η hA hD
  have hwη : (weight σ.s η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos σ.s η).ne'
  change (multiplier m (density σ F)) η / _ * _ = _
  rw [show (multiplier m (density σ F)) η = _ from hA, smul_eq_mul,
    show (density σ F) η = _ from hD, ← product_reflect_eq σ F η, amplitude]
  field_simp

lemma stronglyMeasurable_amplitude (F : Profile d) :
    StronglyMeasurable (amplitude σ F) :=
  ((Complex.measurable_ofReal.comp (measurable_weight σ.s)).inv.stronglyMeasurable).mul
    (Lp.stronglyMeasurable F)

lemma stronglyMeasurable_densityAmplitude (F : Profile d) :
    StronglyMeasurable (densityAmplitude σ F) := by
  have hf := stronglyMeasurable_amplitude σ F
  have h : StronglyMeasurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      amplitude σ F z.2 * (starRingEnd ℂ) (amplitude σ F (z.2 - z.1)) :=
    (hf.comp_measurable measurable_snd).mul
      (Complex.continuous_conj.comp_stronglyMeasurable
        (hf.comp_measurable (measurable_snd.sub measurable_fst)))
  exact h.integral_prod_right'

/-- The modulus of the amplitude. -/
def modulus (F : Profile d) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ‖amplitude σ F ξ‖ₑ

lemma measurable_modulus (F : Profile d) : Measurable (modulus σ F) :=
  (stronglyMeasurable_amplitude σ F).measurable.eNorm

lemma modulus_eq (F : Profile d) (ξ : EuclideanSpace ℝ (Fin d)) :
    modulus σ F ξ = ENNReal.ofReal (weight σ.s ξ)⁻¹ * ‖F ξ‖ₑ := by
  rw [modulus, amplitude, eNorm_mul, ← ofReal_norm, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos σ.s ξ).le]

lemma lintegral_modulus_lt_top (F : Profile d) : ∫⁻ ξ, modulus σ F ξ < ⊤ := by
  simp only [modulus_eq]
  refine (lintegral_inv_weight_mul_le σ.s (Lp.stronglyMeasurable F).measurable.eNorm).trans_lt ?_
  rw [l2_eq_ofReal_norm]
  exact ENNReal.mul_lt_top (l1Const_lt_top σ.half_dim_lt) ENNReal.ofReal_lt_top

lemma l2_modulus_lt_top (F : Profile d) : l2 (modulus σ F) < ⊤ := by
  refine (l2_mono fun ξ => ?_).trans_lt ((l2_eq_ofReal_norm F).trans_lt ENNReal.ofReal_lt_top)
  rw [modulus_eq]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_weight σ.nonneg ξ))

/-- The autocorrelation `κ(η) = ∫ |û(ζ)| |û(ζ - η)| dζ`, which bounds `|k(η)|`. -/
def autocorrelation (F : Profile d) (η : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ ζ, modulus σ F ζ * modulus σ F (ζ - η)

lemma measurable_autocorrelation (F : Profile d) :
    Measurable (autocorrelation σ F) := by
  have ha := measurable_modulus σ F
  exact ((ha.comp measurable_snd).mul
    (ha.comp (measurable_snd.sub measurable_fst))).lintegral_prod_right'

lemma enorm_densityAmplitude_le (F : Profile d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖densityAmplitude σ F η‖ₑ ≤ autocorrelation σ F η := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun ζ => ?_))
  rw [eNorm_mul, modulus, modulus, ← ofReal_norm ((starRingEnd ℂ) _), Complex.norm_conj,
    ofReal_norm]

lemma lintegral_sq_autocorrelation_lt_top (F : Profile d) :
    ∫⁻ η, autocorrelation σ F η ^ 2 < ⊤ := by
  have ha := measurable_modulus σ F
  have hreflect : ∀ η : EuclideanSpace ℝ (Fin d), autocorrelation σ F η =
      ∫⁻ ζ, modulus σ F ζ * (fun x => modulus σ F (-x)) (η - ζ) := fun η => by
    simp only [autocorrelation, neg_sub]
  have hl2 : l2 (autocorrelation σ F) < ⊤ := by
    have hneg : l2 (modulus σ F ∘ Neg.neg) = l2 (modulus σ F) := by
      simp only [l2, Function.comp_apply]
      rw [lintegral_neg_eq_self (fun x => modulus σ F x ^ 2)]
    rw [show autocorrelation σ F = fun η => ∫⁻ ζ, modulus σ F ζ *
        (fun x => modulus σ F (-x)) (η - ζ) from funext hreflect]
    refine (l2_convolution_le ha (ha.comp measurable_neg)).trans_lt ?_
    rw [hneg]
    exact ENNReal.mul_lt_top (lintegral_modulus_lt_top σ F) (l2_modulus_lt_top σ F)
  rw [l2, ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hl2
  exact hl2

/-- The integrand of `⟪û, F(N)⟫` is integrable on `ℝᵈ × ℝᵈ`. -/
private lemma integrable_pairing (F : Profile d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (starRingEnd ℂ) (amplitude σ F z.1) *
        ((m.toFun z.2 * densityAmplitude σ F z.2) * amplitude σ F (z.1 - z.2)))
      (volume.prod volume) := by
  have hf := stronglyMeasurable_amplitude σ F
  have hk := stronglyMeasurable_densityAmplitude σ F
  have hm : StronglyMeasurable fun η : EuclideanSpace ℝ (Fin d) => (m.toFun η : ℂ) :=
    (Complex.measurable_ofReal.comp m.measurable).stronglyMeasurable
  refine ⟨(((Complex.continuous_conj.comp_stronglyMeasurable
    (hf.comp_measurable measurable_fst)).mul
    (((hm.comp_measurable measurable_snd).mul (hk.comp_measurable measurable_snd)).mul
      (hf.comp_measurable measurable_sub)))).aestronglyMeasurable, ?_⟩
  have ha := measurable_modulus σ F
  have hκ := measurable_autocorrelation σ F
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖(starRingEnd ℂ) (amplitude σ F z.1) *
        ((m.toFun z.2 * densityAmplitude σ F z.2) * amplitude σ F (z.1 - z.2))‖ₑ ≤
      modulus σ F z.1 * ((m.bound : ℝ≥0∞) * autocorrelation σ F z.2) *
        modulus σ F (z.1 - z.2) := fun z => by
    have hm : ‖(m.toFun z.2 : ℂ)‖ₑ ≤ (m.bound : ℝ≥0∞) := by
      rw [← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using m.abs_le z.2)
    have hc : ‖(starRingEnd ℂ) (amplitude σ F z.1)‖ₑ = modulus σ F z.1 := by
      rw [modulus, ← ofReal_norm ((starRingEnd ℂ) _), Complex.norm_conj, ofReal_norm]
    rw [eNorm_mul, eNorm_mul, eNorm_mul, hc]
    calc modulus σ F z.1 * (‖(m.toFun z.2 : ℂ)‖ₑ * ‖densityAmplitude σ F z.2‖ₑ *
          ‖amplitude σ F (z.1 - z.2)‖ₑ)
        = modulus σ F z.1 * (‖(m.toFun z.2 : ℂ)‖ₑ * ‖densityAmplitude σ F z.2‖ₑ) *
          modulus σ F (z.1 - z.2) := by simp only [modulus]; ring
      _ ≤ _ := by gcongr; exact enorm_densityAmplitude_le σ F z.2
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_prod_symm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      modulus σ F z.1 * ((m.bound : ℝ≥0∞) * autocorrelation σ F z.2) * modulus σ F (z.1 - z.2))
    (((ha.comp measurable_fst).mul (measurable_const.mul
      (hκ.comp measurable_snd))).mul (ha.comp measurable_sub)).aemeasurable]
  have hinner : ∀ η : EuclideanSpace ℝ (Fin d), ∫⁻ ξ, modulus σ F ξ *
      ((m.bound : ℝ≥0∞) * autocorrelation σ F η) * modulus σ F (ξ - η) =
      (m.bound : ℝ≥0∞) * autocorrelation σ F η * autocorrelation σ F η := fun η => by
    calc ∫⁻ ξ, modulus σ F ξ * ((m.bound : ℝ≥0∞) * autocorrelation σ F η) * modulus σ F (ξ - η)
        = ∫⁻ ξ, ((m.bound : ℝ≥0∞) * autocorrelation σ F η) *
            (modulus σ F ξ * modulus σ F (ξ - η)) := lintegral_congr fun ξ => by ring
      _ = _ := lintegral_const_mul _ (ha.mul (ha.comp (measurable_id.sub_const η)))
  simp only [hinner]
  rw [show (fun η => (m.bound : ℝ≥0∞) * autocorrelation σ F η * autocorrelation σ F η) =
      fun η => (m.bound : ℝ≥0∞) * autocorrelation σ F η ^ 2 from funext fun η => by ring,
    lintegral_const_mul _ (hκ.pow_const 2)]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_sq_autocorrelation_lt_top σ F)

private lemma integral_pairing (F : Profile d) :
    ∫ ξ, ∫ η, (starRingEnd ℂ) (amplitude σ F ξ) *
        ((m.toFun η * densityAmplitude σ F η) * amplitude σ F (ξ - η)) =
      ((∫ η, m.toFun η * Complex.normSq (densityAmplitude σ F η) : ℝ) : ℂ) := by
  rw [integral_integral_swap (integrable_pairing σ m F)]
  refine (integral_congr_ae (ae_of_all _ fun η => ?_)).trans (integral_ofReal (𝕜 := ℂ))
  have h : (fun ξ => (starRingEnd ℂ) (amplitude σ F ξ) *
      ((m.toFun η * densityAmplitude σ F η) * amplitude σ F (ξ - η))) =
      fun ξ => (m.toFun η * densityAmplitude σ F η) *
        (starRingEnd ℂ) (amplitude σ F ξ * (starRingEnd ℂ) (amplitude σ F (ξ - η))) := by
    funext ξ
    rw [map_mul, Complex.conj_conj]
    ring
  rw [h, integral_const_mul, integral_conj, ← densityAmplitude, mul_assoc, Complex.mul_conj]
  push_cast
  rfl

/-- The nonlinearity is orthogonal to the wave function in `L²`, because the mean-field
potential is real. -/
lemma inner_unweight_nonlinearity (F : Profile d) :
    inner ℝ (unweight σ F) (unweight σ (nonlinearity σ m F)) = 0 := by
  have hint : ∫ ξ, inner ℂ (unweight σ F ξ) (unweight σ (nonlinearity σ m F) ξ) =
      -Complex.I * ∫ ξ, ∫ η, (starRingEnd ℂ) (amplitude σ F ξ) *
        ((m.toFun η * densityAmplitude σ F η) * amplitude σ F (ξ - η)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [unweight_apply_ae σ F, unweight_nonlinearity_ae σ m F] with ξ h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply', ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [amplitude, smul_eq_mul]
    ring
  rw [L2.inner_def]
  simp_rw [real_inner_eq_re_inner ℂ]
  rw [integral_re (L2.integrable_inner (𝕜 := ℂ) _ _), hint, integral_pairing]
  simp

/-- **Conservation of the particle number** `‖u(t)‖² = ‖û(t)‖²` for `Hˢ` solutions. -/
theorem mass_eq {F₀ : Profile d} {T : ℝ} {F : ℝ → Profile d}
    (hF : (equation σ m).IsMildOn F₀ (Icc 0 T) F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mass σ (F t) = mass σ F₀ := by
  have h := hF.norm_map_eq_of_skew ((unweight σ).restrictScalars ℝ) (inner_unweight_free σ m)
    (inner_unweight_nonlinearity σ m) ht
  exact congrArg (· ^ 2) h

end ColdAtoms.GrossPitaevskiiSobolev
