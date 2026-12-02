/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Analysis.SemilinearEvolution
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.MicroscopicHamiltonian
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global well-posedness of the Gross–Pitaevskii equation with a bounded kernel

The condensate equation with a bounded, measurable two-body kernel has a unique global
solution in `L²` for every initial wave function, and it conserves the particle number.

## i. Overview

The Gross–Pitaevskii (Hartree) equation with interaction kernel `W` reads
`i ∂ₜ ψ = -Δ ψ + (W * |ψ|²) ψ`. In Duhamel form, the free part is the Schrödinger group
`e^{itΔ}` and the nonlinearity is `N(ψ) = -i (W * |ψ|²) ψ`.

For a bounded measurable kernel `|W| ≤ C`, the mean-field potential obeys
`|W * |ψ|²| ≤ C ‖ψ‖²` and, by the Cauchy–Schwarz inequality,
`|W * |ψ|² - W * |φ|²| ≤ C ‖ψ - φ‖ (‖ψ‖ + ‖φ‖)`. Hence `N` is Lipschitz on the ball of radius
`R` in `L²` with constant `3 C R²`. The potential is real, so `N(ψ)` is orthogonal to `ψ` in the
real inner product and the particle number `‖ψ‖²` is conserved. The abstract theory of
`SemilinearEvolution` then gives global well-posedness.

The bound covers the dipole–dipole kernel `(1 - 3 cos² θ) / r³` with its singular core removed
at a real-space cutoff radius `δ > 0`, and any bounded regularization of a contact interaction.
The contact interaction `|ψ|² ψ` itself and the singular principal-value dipolar kernel are not
Lipschitz on `L²`; they need Strichartz estimates and are not covered here.

## ii. Key results

- `ColdAtoms.HartreeWellPosedness.abs_meanField_sub_le` : the mean-field potential is Lipschitz
  in the wave function.
- `ColdAtoms.HartreeWellPosedness.lipschitzOnWith_nonlinearity` : the nonlinearity is Lipschitz
  on balls.
- `ColdAtoms.HartreeWellPosedness.inner_nonlinearity` : the nonlinearity is orthogonal to the
  wave function.
- `ColdAtoms.HartreeWellPosedness.exists_unique_solution` : global existence, uniqueness and
  conservation of the particle number.
- `ColdAtoms.HartreeWellPosedness.dist_solution_le` : Lipschitz dependence on the initial wave
  function.

## iii. Table of contents

- A. Bounded kernels and the mean-field potential
- B. The nonlinearity
- C. Global well-posedness

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003),
  Corollary 4.3.3 and Section 6.1.
* J. Ginibre and G. Velo, *On a class of non linear Schrödinger equations with non local
  interaction*, Math. Z. 170 (1980), 109–136.
-/

@[expose] public noncomputable section

namespace ColdAtoms.HartreeWellPosedness

open MeasureTheory Set Metric
open scoped NNReal

/-! ## A. Bounded kernels and the mean-field potential -/

/-- A real, measurable and bounded two-body interaction kernel. -/
structure BoundedKernel (V : Type*) [MeasurableSpace V] where
  /-- The kernel as a function of the relative position. -/
  toFun : V → ℝ
  /-- The kernel is measurable. -/
  measurable : Measurable toFun
  /-- A uniform bound for the kernel. -/
  bound : ℝ≥0
  /-- The kernel is bounded by `bound`. -/
  abs_le : ∀ x, |toFun x| ≤ bound

variable {V : Type*} [MeasureSpace V]

/-- The particle density of a wave function is integrable. -/
lemma integrable_norm_sq (u : Lp ℂ 2 (volume : Measure V)) :
    Integrable (fun y => ‖u y‖ ^ 2) := by
  have h : MemLp (u : V → ℂ) (2 : ℕ) volume := by simpa using Lp.memLp u
  exact h.integrable_norm_pow (by decide)

/-- The particle number is the integral of the density. -/
lemma integral_norm_sq (u : Lp ℂ 2 (volume : Measure V)) : ∫ y, ‖u y‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h.symm

/-- The Cauchy–Schwarz inequality for the pointwise moduli of two wave functions. -/
lemma integral_norm_mul_norm_le (f g : Lp ℂ 2 (volume : Measure V)) :
    ∫ y, ‖f y‖ * ‖g y‖ ≤ ‖f‖ * ‖g‖ := by
  have hf : MemLp (f : V → ℂ) (ENNReal.ofReal 2) volume := by simpa using Lp.memLp f
  have hg : MemLp (g : V → ℂ) (ENNReal.ofReal 2) volume := by simpa using Lp.memLp g
  have hroot (h : Lp ℂ 2 (volume : Measure V)) :
      (∫ y, ‖h y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖h‖ := by
    simp only [Real.rpow_two, integral_norm_sq, one_div]
    rw [show (2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (norm_nonneg h) two_ne_zero
  simpa only [hroot] using integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg

/-- A multiplier bounded by `M` has operator norm at most `M`. -/
lemma norm_scalarMultiplier_le {a : V → ℂ} (ha : MemLp a ⊤ volume) {M : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) (f : Lp ℂ 2 (volume : Measure V)) :
    ‖L2.scalarMultiplier ha f‖ ≤ M * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [L2.scalarMultiplier_apply_ae ha f] with x hx
  rw [hx, norm_smul]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

variable [AddGroup V] [MeasurableSub₂ V] [SFinite (volume : Measure V)] (W : BoundedKernel V)

/-- The mean-field potential `(W * |u|²)(x)` of a wave function. -/
def meanField (u : Lp ℂ 2 (volume : Measure V)) (x : V) : ℝ :=
  ∫ y, W.toFun (x - y) * ‖u y‖ ^ 2

omit [MeasurableSub₂ V] [SFinite (volume : Measure V)] in
private lemma abs_kernel_le (x y : V) : ‖W.toFun (x - y)‖ ≤ W.bound := by
  simpa [Real.norm_eq_abs] using W.abs_le (x - y)

omit [SFinite (volume : Measure V)] in
private lemma integrable_kernel_mul {f : V → ℝ} (hf : Integrable f) (x : V) :
    Integrable (fun y => W.toFun (x - y) * f y) :=
  hf.bdd_mul (W.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => abs_kernel_le W x y)

lemma aestronglyMeasurable_meanField (u : Lp ℂ 2 (volume : Measure V)) :
    AEStronglyMeasurable (meanField W u) volume := by
  have hu : AEStronglyMeasurable (fun z : V × V => ‖u z.2‖ ^ 2) (volume.prod volume) :=
    ((Lp.aestronglyMeasurable u).norm.pow 2).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hW : AEStronglyMeasurable (fun z : V × V => W.toFun (z.1 - z.2)) (volume.prod volume) :=
    (W.measurable.comp measurable_sub).aestronglyMeasurable
  exact (hW.mul hu).integral_prod_right'

omit [MeasurableSub₂ V] [SFinite (volume : Measure V)] in
/-- The mean-field potential is bounded by the kernel bound times the particle number. -/
lemma abs_meanField_le (u : Lp ℂ 2 (volume : Measure V)) (x : V) :
    |meanField W u x| ≤ W.bound * ‖u‖ ^ 2 := by
  rw [← Real.norm_eq_abs, ← integral_norm_sq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_norm_sq u).const_mul _)
    (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖u y‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (abs_kernel_le W x y) (by positivity)

private lemma abs_norm_sq_sub_le (a b : ℂ) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * ‖a‖ + ‖a - b‖ * ‖b‖ := by
  have h : |‖a‖ ^ 2 - ‖b‖ ^ 2| = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
    rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a‖ + ‖b‖), ← abs_mul]
    ring_nf
  rw [h, ← mul_add]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)

omit [SFinite (volume : Measure V)] in
/-- The mean-field potential depends Lipschitz-continuously on the wave function. -/
lemma abs_meanField_sub_le (u w : Lp ℂ 2 (volume : Measure V)) (x : V) :
    |meanField W u x - meanField W w x| ≤ W.bound * (‖u - w‖ * (‖u‖ + ‖w‖)) := by
  have hsub : meanField W u x - meanField W w x =
      ∫ y, W.toFun (x - y) * (‖u y‖ ^ 2 - ‖w y‖ ^ 2) := by
    simp only [meanField, mul_sub]
    exact (integral_sub (integrable_kernel_mul W (integrable_norm_sq u) x)
      (integrable_kernel_mul W (integrable_norm_sq w) x)).symm
  have hdiff : (fun y => ‖(u - w) y‖) =ᵐ[volume] fun y => ‖u y - w y‖ := by
    filter_upwards [Lp.coeFn_sub u w] with y hy
    rw [hy, Pi.sub_apply]
  have hint (f g : Lp ℂ 2 (volume : Measure V)) : Integrable (fun y => ‖f y‖ * ‖g y‖) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g) |>.norm.congr
      (ae_of_all _ fun y => by simp)
  have hcs (g : Lp ℂ 2 (volume : Measure V)) :
      ∫ y, ‖u y - w y‖ * ‖g y‖ ≤ ‖u - w‖ * ‖g‖ := by
    refine (integral_congr_ae ?_).symm.trans_le (integral_norm_mul_norm_le (u - w) g)
    exact hdiff.mono fun y hy => by simp only at hy; simp only [hy]
  have hint' (g : Lp ℂ 2 (volume : Measure V)) :
      Integrable (fun y => ‖u y - w y‖ * ‖g y‖) :=
    (hint (u - w) g).congr (hdiff.mono fun y hy => by simp only at hy; simp only [hy])
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∫ y, W.toFun (x - y) * (‖u y‖ ^ 2 - ‖w y‖ ^ 2)‖
      ≤ ∫ y, W.bound * (‖u y - w y‖ * ‖u y‖ + ‖u y - w y‖ * ‖w y‖) := by
        refine norm_integral_le_of_norm_le (((hint' u).add (hint' w)).const_mul _)
          (ae_of_all _ fun y => ?_)
        rw [norm_mul, Real.norm_eq_abs (‖u y‖ ^ 2 - ‖w y‖ ^ 2)]
        exact mul_le_mul (abs_kernel_le W x y) (abs_norm_sq_sub_le _ _) (abs_nonneg _)
          W.bound.2
    _ = W.bound * ((∫ y, ‖u y - w y‖ * ‖u y‖) + ∫ y, ‖u y - w y‖ * ‖w y‖) := by
        rw [integral_const_mul, integral_add (hint' u) (hint' w)]
    _ ≤ W.bound * (‖u - w‖ * ‖u‖ + ‖u - w‖ * ‖w‖) := by
        gcongr
        · exact hcs u
        · exact hcs w
    _ = W.bound * (‖u - w‖ * (‖u‖ + ‖w‖)) := by ring

/-! ## B. The nonlinearity -/

/-- The mean-field multiplier `-i (W * |u|²)` of the Duhamel equation. -/
def multiplier (u : Lp ℂ 2 (volume : Measure V)) (x : V) : ℂ :=
  -Complex.I * (meanField W u x : ℂ)

omit [MeasurableSub₂ V] [SFinite (volume : Measure V)] in
private lemma norm_multiplier (u : Lp ℂ 2 (volume : Measure V)) (x : V) :
    ‖multiplier W u x‖ = |meanField W u x| := by
  simp [multiplier]

lemma memLp_multiplier (u : Lp ℂ 2 (volume : Measure V)) :
    MemLp (multiplier W u) ⊤ volume := by
  refine memLp_top_of_bound ?_ (W.bound * ‖u‖ ^ 2) (ae_of_all _ fun x => ?_)
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_meanField W u)).const_mul _
  · rw [norm_multiplier]
    exact abs_meanField_le W u x

/-- The nonlinearity `-i (W * |u|²) u` acting on wave functions. -/
def nonlinearity (u : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V) :=
  L2.scalarMultiplier (memLp_multiplier W u) u

private lemma norm_multiplier_sub_le (u w f : Lp ℂ 2 (volume : Measure V)) :
    ‖L2.scalarMultiplier (memLp_multiplier W u) f - L2.scalarMultiplier (memLp_multiplier W w) f‖
      ≤ W.bound * (‖u - w‖ * (‖u‖ + ‖w‖)) * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (L2.scalarMultiplier (memLp_multiplier W u) f)
      (L2.scalarMultiplier (memLp_multiplier W w) f),
    L2.scalarMultiplier_apply_ae (memLp_multiplier W u) f,
    L2.scalarMultiplier_apply_ae (memLp_multiplier W w) f] with x hx hu hw
  rw [hx, Pi.sub_apply, hu, hw, ← sub_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h : multiplier W u x - multiplier W w x =
      -Complex.I * ((meanField W u x - meanField W w x : ℝ) : ℂ) := by
    simp only [multiplier, Complex.ofReal_sub]
    ring
  rw [h, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_meanField_sub_le W u w x

/-- The Lipschitz constant `3 C R²` of the nonlinearity on the ball of radius `R`. -/
def lipschitzBound (R : ℝ≥0) : ℝ≥0 := 3 * W.bound * R ^ 2

/-- The nonlinearity is Lipschitz on every ball of wave functions. -/
lemma lipschitzOnWith_nonlinearity (R : ℝ≥0) :
    LipschitzOnWith (lipschitzBound W R) (nonlinearity W) (closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu w hw => ?_
  rw [mem_closedBall_zero_iff] at hu hw
  have hsplit : nonlinearity W u - nonlinearity W w =
      L2.scalarMultiplier (memLp_multiplier W u) (u - w) +
        (L2.scalarMultiplier (memLp_multiplier W u) w -
          L2.scalarMultiplier (memLp_multiplier W w) w) := by
    simp only [nonlinearity, map_sub]
    abel
  have h₁ := norm_scalarMultiplier_le (memLp_multiplier W u)
    (fun x => (norm_multiplier W u x).trans_le (abs_meanField_le W u x)) (u - w)
  have h₂ := norm_multiplier_sub_le W u w w
  have hC := W.bound.2
  have huR : ‖u‖ ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
  rw [dist_eq_norm, dist_eq_norm, hsplit]
  calc ‖_ + _‖ ≤ W.bound * ‖u‖ ^ 2 * ‖u - w‖ + W.bound * (‖u - w‖ * (‖u‖ + ‖w‖)) * ‖w‖ :=
        (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ ≤ W.bound * R ^ 2 * ‖u - w‖ + W.bound * (‖u - w‖ * (R + R)) * R := by
        gcongr
    _ = lipschitzBound W R * ‖u - w‖ := by
        simp only [lipschitzBound, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow]
        ring

/-- The nonlinearity is orthogonal to the wave function: the potential is real. -/
lemma inner_nonlinearity (u : Lp ℂ 2 (volume : Measure V)) :
    inner ℝ u (nonlinearity W u) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [L2.scalarMultiplier_apply_ae (memLp_multiplier W u) u] with x hx
  change inner ℝ (u x) (nonlinearity W u x) = 0
  rw [real_inner_eq_re_inner ℂ]
  change nonlinearity W u x = _ at hx
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((-Complex.I * (meanField W u x : ℂ)) * ((‖u x‖ : ℝ) : ℂ) ^ 2).re = 0
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ## C. Global well-posedness -/

open MicroscopicHamiltonian in
/-- The Gross–Pitaevskii equation `i ∂ₜ ψ = -Δ ψ + (W * |ψ|²) ψ` for one condensate in three
dimensions, in the units of `MicroscopicHamiltonian`. -/
def equation (W : BoundedKernel (Space 1)) : SemilinearEvolution (State 1) where
  toIsometricGroup := free 1
  nonlinearity := nonlinearity W
  lipschitzBound := lipschitzBound W
  lipschitzOn := lipschitzOnWith_nonlinearity W

open MicroscopicHamiltonian in
/-- **Global well-posedness of the Gross–Pitaevskii equation with a bounded kernel.** Every
square-integrable initial wave function has a unique mild solution for all nonnegative times,
and the solution conserves the particle number. -/
theorem exists_unique_solution (W : BoundedKernel (Space 1)) (ψ₀ : State 1) :
    ∃ ψ, (equation W).IsMildOn ψ₀ (Ici 0) ψ ∧ (∀ t ≥ 0, ‖ψ t‖ = ‖ψ₀‖) ∧
      ∀ φ, (equation W).IsMildOn ψ₀ (Ici 0) φ → EqOn ψ φ (Ici 0) :=
  (equation W).exists_unique_forward_of_skew (inner_nonlinearity W) ψ₀

open MicroscopicHamiltonian in
/-- **Continuous dependence.** Two solutions separate at most like
`exp(3 C R² t)`, where `R` bounds both initial norms. -/
lemma dist_solution_le (W : BoundedKernel (Space 1)) {ψ₀ φ₀ : State 1} {ψ φ : ℝ → State 1}
    (hψ : (equation W).IsMildOn ψ₀ (Ici 0) ψ) (hφ : (equation W).IsMildOn φ₀ (Ici 0) φ)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (ψ t) (φ t) ≤ dist ψ₀ φ₀ * Real.exp (lipschitzBound W (max ‖ψ₀‖₊ ‖φ₀‖₊) * t) :=
  SemilinearEvolution.IsMildOn.dist_le_of_skew (inner_nonlinearity W) hψ hφ ht

end ColdAtoms.HartreeWellPosedness
