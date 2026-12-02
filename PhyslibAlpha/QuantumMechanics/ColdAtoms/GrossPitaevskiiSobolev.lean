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
open scoped NNReal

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
    refine (mul_le_mul (ContinuousLinearMap.norm_compLpL_le _) (LinearIsometry.norm_toContinuousLinearMap_le _)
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

end ColdAtoms.GrossPitaevskiiSobolev
