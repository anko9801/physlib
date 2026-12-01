/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Threshold expansion of a finite-range pair kernel

The first variation of the Yukawa kernel between potential weights is separable.

## i. Overview

With kinetic operator `-Δ`, the kernel of the free resolvent at `-κ²` is
`exp (-κ r) / (4πr)`. Multiplication by two copies of the potential weight
gives the kernel used in the pair Birman–Schwinger operator. We estimate its difference
from the threshold kernel and the first-order term in the square integral on the full
three-dimensional product space.

## ii. Key results

- `memLp_kernel` includes the diagonal singularity of the threshold kernel in the L² estimate.
- `threshold_remainder` bounds the squared kernel error after the rank-one correction.

## iii. Table of contents

- A. Finite-range resolvent kernels

## iv. References

- A. V. Sobolev, *The Efimov effect. Discrete spectrum asymptotics*, Comm. Math.
  Phys. 156 (1993), 101–126. https://doi.org/10.1007/BF02096734
-/

@[expose] public noncomputable section

namespace ColdAtoms.EfimovPairKernel

open MeasureTheory Real Set Filter
open scoped Topology

/-- Relative position in a pair of three-dimensional particles. -/
abbrev Position := EuclideanSpace ℝ (Fin 3)

/-! ## A. Finite-range resolvent kernels -/

/-- Weighted three-dimensional Yukawa kernel multiplied by the fixed factor `4π`. -/
def kernel (v : Position → ℝ) (κ : ℝ) (p : Position × Position) : ℝ :=
  v p.1 * v p.2 * (exp (-(κ * dist p.1 p.2)) / dist p.1 p.2)

/-- Error in the threshold expansion, using the same normalization as `kernel`. -/
def remainder (v : Position → ℝ) (κ : ℝ) (p : Position × Position) : ℝ :=
  kernel v κ p - kernel v 0 p + κ * (v p.1 * v p.2)

private lemma measurable_factor (a : ℝ) : Measurable (fun p : Position × Position =>
    exp (-(a * dist p.1 p.2)) / dist p.1 p.2) :=
  (continuous_exp.comp ((continuous_const.mul (continuous_fst.dist continuous_snd)).neg)
    ).measurable.div (continuous_fst.dist continuous_snd).measurable

private lemma kernel_measurable {v : Position → ℝ} (hv : MemLp v 2 volume) (a : ℝ) :
    AEStronglyMeasurable (kernel v a) volume :=
  (hv.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd).mul
    (measurable_factor a).aestronglyMeasurable

private lemma integrable_truncated_inverse_square (r : ℝ) : Integrable
    ((Metric.ball (0 : Position) r).indicator (fun u => (‖u‖ ^ 2)⁻¹)) := by
  rw [integrable_indicator_iff measurableSet_ball]
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by norm_num)
  · filter_upwards with u
    simp [rpow_neg (norm_nonneg u)]
  · apply Measurable.aestronglyMeasurable
    fun_prop

/-- The two-body threshold kernel itself is square-integrable in three dimensions.
The singularity on the spatial diagonal is included. -/
lemma memLp_kernel {v : Position → ℝ} (hv : MemLp v 2 volume) {R M κ : ℝ}
    (hs : ∀ x, v x ≠ 0 → ‖x‖ ≤ R) (hb : ∀ x, |v x| ≤ M) (hk : 0 ≤ κ) :
    MemLp (kernel v κ) 2 volume := by
  let b := (Metric.ball (0 : Position) (2 * R + 1)).indicator (fun u => (‖u‖ ^ 2)⁻¹)
  have hmap := measurePreserving_prod_sub (volume : Measure Position) volume
  have hi := hmap.integrable_comp_of_integrable ((hv.integrable_sq.mul_prod
    (integrable_truncated_inverse_square (2 * R + 1))).const_mul (M ^ 2))
  apply (memLp_two_iff_integrable_sq_norm (kernel_measurable hv κ)).mpr
  refine hi.mono' ((kernel_measurable hv κ).norm.pow 2) (Eventually.of_forall fun p => ?_)
  change ‖‖kernel v κ p‖ ^ 2‖ ≤ M ^ 2 * (v p.1 ^ 2 * b (p.2 - p.1))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hz : v p.1 * v p.2 = 0
  · have hn : 0 ≤ b (p.2 - p.1) := indicator_nonneg (fun _ _ => by positivity) _
    simp only [kernel, hz, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hy := mul_ne_zero_iff.mp hz
  have hd : p.2 - p.1 ∈ Metric.ball (0 : Position) (2 * R + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_sub_le p.2 p.1, hs _ hy.1, hs _ hy.2]
  have he : exp (-(κ * dist p.1 p.2)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk dist_nonneg))
  have hM : v p.2 ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb p.2) 2
  change _ ≤ M ^ 2 * (v p.1 ^ 2 * (Metric.ball _ _).indicator _ _)
  rw [indicator_of_mem hd]
  simp only [kernel, Real.norm_eq_abs, sq_abs, mul_pow, div_pow]
  rw [dist_comm p.1 p.2, dist_eq_norm]
  rw [div_eq_mul_inv]
  calc
    _ ≤ v p.1 ^ 2 * M ^ 2 * (1 ^ 2 * (‖p.2 - p.1‖ ^ 2)⁻¹) := by
      gcongr
      simpa only [dist_comm p.1 p.2, dist_eq_norm] using he
    _ = _ := by ring

private lemma exp_remainder {t : ℝ} (ht : 0 ≤ t) :
    |exp (-t) - 1 + t| ≤ t ^ 2 := by
  rw [abs_of_nonneg (by linarith [add_one_le_exp (-t)])]
  have hu : exp (-t) * (1 + t) ≤ 1 := by
    rw [exp_neg, inv_mul_le_one₀ (exp_pos t)]
    linarith [add_one_le_exp t]
  have h := mul_nonneg ht (by linarith [add_one_le_exp (-t)] : 0 ≤ exp (-t) - 1 + t)
  nlinarith

private lemma off_diagonal : ∀ᵐ p : Position × Position, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2
  apply Eventually.of_forall
  intro x
  rw [ae_iff]
  simp

private lemma pointwise_bound {v : Position → ℝ} {κ R : ℝ} (hk : 0 ≤ κ)
    (hs : ∀ x, v x ≠ 0 → ‖x‖ ≤ R) {p : Position × Position} (hp : p.1 ≠ p.2) :
    |remainder v κ p| ≤ (κ ^ 2 * (2 * R)) * |v p.1 * v p.2| := by
  by_cases hz : v p.1 * v p.2 = 0
  · simp [remainder, kernel, hz]
  have hd := dist_pos.mpr hp
  have hR : dist p.1 p.2 ≤ 2 * R := by
    have h := mul_ne_zero_iff.mp hz
    linarith [dist_le_norm_add_norm p.1 p.2, hs _ h.1, hs _ h.2]
  have he : remainder v κ p = (exp (-(κ * dist p.1 p.2)) - 1 + κ * dist p.1 p.2) /
      dist p.1 p.2 * (v p.1 * v p.2) := by
    simp [remainder, kernel]
    field_simp
  rw [he, abs_mul, abs_div, abs_of_pos hd]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ hd]
  calc
    _ ≤ (κ * dist p.1 p.2) ^ 2 := exp_remainder (mul_nonneg hk hd.le)
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg κ) (mul_nonneg hd.le (sub_nonneg.mpr hR))]

/-- For a square-integrable potential weight supported in the radius-`R` ball, the squared
Hilbert–Schmidt kernel error is at most `(2Rκ²)² (∫ v²)²`. -/
lemma threshold_remainder {v : Position → ℝ} (hv : MemLp v 2 volume) {R κ : ℝ}
    (hs : ∀ x, v x ≠ 0 → ‖x‖ ≤ R) (hk : 0 ≤ κ) :
    Integrable (fun p => remainder v κ p ^ 2) ∧
      (∫ p, remainder v κ p ^ 2) ≤ (κ ^ 2 * (2 * R)) ^ 2 * (∫ x, v x ^ 2) ^ 2 := by
  let C := κ ^ 2 * (2 * R)
  have hw := (hv.integrable_sq.mul_prod hv.integrable_sq).const_mul (C ^ 2)
  have hb : ∀ᵐ p : Position × Position, remainder v κ p ^ 2 ≤
      C ^ 2 * (v p.1 ^ 2 * v p.2 ^ 2) := by
    filter_upwards [off_diagonal] with p hp
    have h := pointwise_bound hk hs hp
    calc
      _ = |remainder v κ p| ^ 2 := (sq_abs _).symm
      _ ≤ (C * |v p.1 * v p.2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by simp only [mul_pow, sq_abs]
  have hm : AEStronglyMeasurable (fun p : Position × Position => remainder v κ p ^ 2) volume := by
    unfold remainder kernel
    have hf := hv.aestronglyMeasurable.comp_fst (ν := (volume : Measure Position))
    have hg := hv.aestronglyMeasurable.comp_snd (μ := (volume : Measure Position))
    exact (((kernel_measurable hv κ).sub (kernel_measurable hv 0)).add
      ((hf.mul hg).const_mul κ)).pow 2
  have hi := hw.mono' hm (hb.mono fun p hp => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (remainder v κ p))] using hp)
  refine ⟨hi, (integral_mono_ae hi hw hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_prod_mul (fun x => v x ^ 2) (fun x => v x ^ 2)]
  simp only [C, sq]

end ColdAtoms.EfimovPairKernel
