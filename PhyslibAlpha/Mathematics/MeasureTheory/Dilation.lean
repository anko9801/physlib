/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Normalized dilations on axial wave functions

Nonzero changes of scale act isometrically on complex L² wave functions.

## i. Overview

Pullback along multiplication by a real scalar changes Lebesgue measure by the absolute
inverse Jacobian. Multiplication by its inverse square root restores the L² norm.

## ii. Key results

- `MeasureTheory.L2.dilation` is the normalized change of scale.
- `MeasureTheory.L2.dilation_apply_ae` computes it almost everywhere.

## iii. Table of contents

- A. Normalized change of scale

## iv. References

None.
-/

public noncomputable section

namespace MeasureTheory.L2

open Measure
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## A. Normalized change of scale -/

omit [InnerProductSpace ℂ E] in
private lemma memLp_comp_mul {c : ℝ} (hc : c ≠ 0) (f : Lp E 2 (volume : Measure ℝ)) :
    MemLp (fun x => f (c * x)) 2 volume := by
  have hm := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (quasiMeasurePreserving_smul (volume : Measure ℝ) hc)
  exact (memLp_two_iff_integrable_sq_norm hm).2 ((Lp.memLp f).norm.integrable_sq.comp_mul_left' hc)

/-- The normalized pullback at the level of L² equivalence classes. -/
private def scaled {c : ℝ} (hc : c ≠ 0) (f : Lp E 2 (volume : Measure ℝ)) :
    Lp E 2 (volume : Measure ℝ) := (Real.sqrt |c| : ℂ) • (memLp_comp_mul hc f).toLp _

private lemma scaled_ae {c : ℝ} (hc : c ≠ 0) (f : Lp E 2 (volume : Measure ℝ)) :
    ⇑(scaled hc f) =ᵐ[volume] fun x => (Real.sqrt |c| : ℂ) • f (c * x) := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt |c| : ℂ) ((memLp_comp_mul hc f).toLp _),
    (memLp_comp_mul hc f).coeFn_toLp] with x h₁ h₂
  exact h₁.trans (congrArg ((Real.sqrt |c| : ℂ) • ·) h₂)

private lemma scaled_inner {c : ℝ} (hc : c ≠ 0) (f g : Lp E 2 (volume : Measure ℝ)) :
    inner ℂ (scaled hc f) (scaled hc g) = inner ℂ f g := by
  rw [inner_def, inner_def]
  have he : (fun x => inner ℂ (scaled hc f x) (scaled hc g x)) =ᵐ[volume]
      fun x => Complex.ofReal |c| * inner ℂ (f (c * x)) (g (c * x)) := by
    filter_upwards [scaled_ae hc f, scaled_ae hc g] with x hf hg
    rw [hf, hg, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg c)]
  rw [integral_congr_ae he, integral_const_mul, integral_comp_mul_left (fun x =>
    inner ℂ (f x) (g x)) c, Complex.real_smul, abs_inv, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hc)), one_mul]

/-- Dilation `x ↦ c x` with its square-root Jacobian, as a complex linear isometry. -/
def dilation {c : ℝ} (hc : c ≠ 0) :
    Lp E 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp E 2 (volume : Measure ℝ) where
  toFun := scaled hc
  map_add' f g := by
    apply Lp.ext
    filter_upwards [scaled_ae hc (f + g), scaled_ae hc f, scaled_ae hc g,
      (Lp.coeFn_add f g).comp_tendsto
        (quasiMeasurePreserving_smul (volume : Measure ℝ) hc).tendsto_ae,
      Lp.coeFn_add (scaled hc f) (scaled hc g)] with x h₁ h₂ h₃ h₄ h₅
    change (f + g) (c * x) = f (c * x) + g (c * x) at h₄
    simp only [Pi.add_apply, h₁, h₄, h₅, h₂, h₃, smul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [scaled_ae hc (z • f), scaled_ae hc f,
      (Lp.coeFn_smul z f).comp_tendsto
        (quasiMeasurePreserving_smul (volume : Measure ℝ) hc).tendsto_ae,
      Lp.coeFn_smul z (scaled hc f)] with x h₁ h₂ h₃ h₄
    change (z • f) (c * x) = z • f (c * x) at h₃
    simp only [RingHom.id_apply, h₁, h₃, h₄, Pi.smul_apply, h₂, smul_comm (Real.sqrt |c| : ℂ) z]
  norm_map' f := by
    change ‖scaled hc f‖ = ‖f‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), scaled_inner, ← norm_eq_sqrt_re_inner]

lemma dilation_apply_ae {c : ℝ} (hc : c ≠ 0) (f : Lp E 2 (volume : Measure ℝ)) :
    ⇑(dilation hc f) =ᵐ[volume] fun x => (Real.sqrt |c| : ℂ) • f (c * x) := scaled_ae hc f

end MeasureTheory.L2
