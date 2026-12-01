/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of quadratic densities

## i. Overview

The energy density of a finite family of fields is stable in the integral norm under
perturbations small relative to the total energy. The values can lie in any normed additive
commutative group. Neither an inner product nor a finite underlying measure is needed.

## ii. Key results

- `integral_abs_sub_le` bounds the integral discrepancy with an arbitrary Young parameter.
- `tendsto_relative_discrepancy` transfers subleading perturbations to relative density error.

## iii. Table of contents

- A. Pointwise and integral estimates

## iv. References

None.
-/

@[expose] public noncomputable section

namespace MeasureTheory.SquareDensity

open Filter
open scoped Topology

/-! ## A. Pointwise and integral estimates -/

variable {ι α E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Half the sum of the squared component norms at a point. -/
def energy (f : ι → E) : ℝ := (∑ i, ‖f i‖ ^ 2) / 2

lemma energy_nonneg (f : ι → E) : 0 ≤ energy f := by unfold energy; positivity

private lemma component_bound (u v : E) {ε : ℝ} (hε : 0 < ε) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ ε * ‖u‖ ^ 2 + (1 + ε⁻¹) * ‖u - v‖ ^ 2 := by
  have h := abs_norm_sub_norm_le u v
  have hv := (abs_le.mp h).1
  have hm := mul_le_mul_of_nonneg_right h (add_nonneg (norm_nonneg u) (norm_nonneg v))
  have hy := sq_nonneg (ε * ‖u‖ - ‖u-v‖)
  rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply hm.trans
  apply (mul_le_mul_iff_of_pos_left hε).mp
  have he : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  nlinarith only [hy, mul_nonneg (mul_nonneg hε.le (norm_nonneg (u-v)))
    (show 0 ≤ ‖u-v‖ + ‖u‖ - ‖v‖ by linarith only [hv]), he,
    congrArg (· * ‖u-v‖ ^ 2) he]

lemma abs_energy_sub_le (f g : ι → E) {ε : ℝ} (hε : 0 < ε) :
    |energy f - energy g| ≤ ε * energy f + (1 + ε⁻¹) * energy (f - g) := by
  unfold energy
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => component_bound (f i) (g i) hε))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  change _ ≤ ε * _ + (1 + ε⁻¹) * ((∑ i, ‖f i - g i‖ ^ 2) / 2)
  linarith only [h]

/-- A contraction against a unit-ball vector of real coefficients cannot increase the
sum of squared component norms. -/
lemma norm_sum_smul_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : ι → ℝ) (v : ι → H) (ha : ∑ i, (a i) ^ 2 ≤ 1) :
    ‖∑ i, a i • v i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  have h := norm_sum_le Finset.univ (fun i => a i • v i)
  simp only [norm_smul, Real.norm_eq_abs] at h
  apply ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h).trans
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => ‖v i‖)
  simp only [sq_abs] at hc
  have hv : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact hc.trans (by simpa using mul_le_mul_of_nonneg_right ha hv)

lemma energy_le_two_mul_add (f g : ι → E) :
    energy f ≤ 2 * energy g + 2 * energy (f - g) := by
  have h := (abs_le.mp (abs_energy_sub_le g f zero_lt_one)).1
  have he : energy (g - f) = energy (f - g) := by
    simp only [energy, Pi.sub_apply, norm_sub_rev (g _) (f _)]
  rw [he] at h
  norm_num at h
  linarith

variable [MeasurableSpace α] {μ : Measure α}

/-- Integral stability on any measure space, including restrictions to a measurable detector. -/
lemma integral_abs_sub_le {f g : α → ι → E} {ε : ℝ} (hε : 0 < ε)
    (hf : Integrable (fun x => energy (f x)) μ) (hg : Integrable (fun x => energy (g x)) μ)
    (hd : Integrable (fun x => energy (f x - g x)) μ) :
    (∫ x, |energy (f x) - energy (g x)| ∂μ) ≤ ε * (∫ x, energy (f x) ∂μ) +
      (1 + ε⁻¹) * ∫ x, energy (f x - g x) ∂μ := by
  have h := integral_mono (hf.sub hg).abs ((hf.const_mul ε).add (hd.const_mul (1 + ε⁻¹)))
    (fun x => abs_energy_sub_le (f x) (g x) hε)
  simpa only [Pi.add_apply, Pi.sub_apply, integral_add (hf.const_mul ε) (hd.const_mul _),
    integral_const_mul] using h

/-- If the squared error is negligible relative to the energy, so is the integral norm
of the density discrepancy. This estimate also applies to nets and to varying measure spaces
through the scalar inequalities in its hypothesis. -/
lemma tendsto_relative_discrepancy {κ : Type*} {l : Filter κ} {K D err : κ → ℝ}
    (hK : ∀ᶠ j in l, 0 < K j) (hpos : ∀ᶠ j in l, 0 ≤ err j)
    (hd : Tendsto (fun j => D j / K j) l (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, err j ≤ ε * K j + (1 + ε⁻¹) * D j) :
    Tendsto (fun j => err j / K j) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ / 2
  have he : 0 < ε := half_pos hδ
  have hv := (hd.const_mul (1 + ε⁻¹)).eventually (gt_mem_nhds (show (1 + ε⁻¹) * 0 < ε by
    simpa using he))
  filter_upwards [hK, hpos, h ε he, hv] with j hk hp hb hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hp hk.le), div_lt_iff₀ hk]
  change (1 + ε⁻¹) * (D j / K j) < ε at hv
  rw [← mul_div_assoc, div_lt_iff₀ hk] at hv
  linarith only [hb, hv, show ε * K j + ε * K j = δ * K j by dsimp [ε]; ring]

end MeasureTheory.SquareDensity
