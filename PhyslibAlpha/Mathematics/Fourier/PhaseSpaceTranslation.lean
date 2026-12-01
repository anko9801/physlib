/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Phase-space translations on Schwartz functions

A translation of position combined with a linear phase shifts canonical position and momentum.

## i. Overview

The momentum parameter is a real continuous linear functional. This convention uses angular
wave numbers and does not require a choice of inner product or coordinates.

## ii. Key results

- `phaseSpaceTranslate_apply` is the pointwise translation and phase formula.
- `momentum_phaseSpaceTranslate` and `position_phaseSpaceTranslate` give the canonical shifts.

## iii. Table of contents

- A. Translation and modulation
- B. Canonical observables

## iv. References

None.
-/

public noncomputable section

namespace SchwartzMap

open MeasureTheory LineDeriv
open scoped SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## A. Translation and modulation -/

/-- Translate by `a` and multiply by a phase with angular wave covector `k`. -/
def phaseSpaceTranslate (a : V) (k : V →L[ℝ] ℝ) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  smulLeftCLM ℂ (fun x => Complex.exp ((k x : ℂ) * Complex.I)) ∘L compSubConstCLM ℂ a

lemma phaseSpaceTranslate_apply (a : V) (k : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) (x : V) :
    phaseSpaceTranslate a k f x = Complex.exp ((k x : ℂ) * Complex.I) * f (x - a) := by
  have h : (fun x => Complex.exp ((k x : ℂ) * Complex.I)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp k.hasTemperateGrowth
  rw [phaseSpaceTranslate, ContinuousLinearMap.comp_apply, smulLeftCLM_apply_apply h]
  rfl

lemma norm_phaseSpaceTranslate_apply (a : V) (k : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) (x : V) :
    ‖phaseSpaceTranslate a k f x‖ = ‖f (x - a)‖ := by
  simp [phaseSpaceTranslate_apply, Complex.norm_exp]

/-- Translation invariance of the measure and the unit-modulus phase preserve every Lᵖ norm. -/
lemma norm_toLp_phaseSpaceTranslate [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddRightInvariant] [μ.HasTemperateGrowth] (p : ENNReal) (a : V) (k : V →L[ℝ] ℝ)
    (f : 𝓢(V, ℂ)) : ‖(phaseSpaceTranslate a k f).toLp p μ‖ = ‖f.toLp p μ‖ := by
  have h := measurePreserving_add_right μ (-a)
  rw [norm_toLp, norm_toLp]
  apply congrArg ENNReal.toReal
  refine (eLpNorm_congr_norm_ae (phaseSpaceTranslate a k f).continuous.aestronglyMeasurable
    (f.continuous.aestronglyMeasurable.comp_measurePreserving h) ?_).trans
    (eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable h)
  exact ae_of_all _ fun x => by simp [norm_phaseSpaceTranslate_apply, sub_eq_add_neg]

/-! ## B. Canonical observables -/

/-- A linear position observable on a translated state picks up the center displacement. -/
lemma position_phaseSpaceTranslate (a : V) (k q : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) :
    smulLeftCLM ℂ q (phaseSpaceTranslate a k f) =
      phaseSpaceTranslate a k (smulLeftCLM ℂ q f + (q a : ℂ) • f) := by
  ext x
  simp only [smulLeftCLM_apply_apply q.hasTemperateGrowth, phaseSpaceTranslate_apply,
    add_apply, smul_apply, map_sub, Complex.real_smul, smul_eq_mul, Complex.ofReal_sub]
  ring

/-- The canonical momentum in direction `v` acquires the scalar shift `k v`. -/
lemma momentum_phaseSpaceTranslate (a v : V) (k : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) :
    (-Complex.I) • ∂_{v} (phaseSpaceTranslate a k f) =
      phaseSpaceTranslate a k ((-Complex.I) • ∂_{v} f + (k v : ℂ) • f) := by
  ext x
  have hpath (y : V) : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hline (g : 𝓢(V, ℂ)) (y : V) : HasDerivAt (fun t : ℝ => g (y + t • v)) (∂_{v} g y) 0 := by
    simpa [Function.comp_def, lineDerivOp_apply_eq_fderiv] using
      (g.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hpath y))
  have hk : HasDerivAt (fun t : ℝ => (k (x + t • v) : ℂ))
      (k v : ℂ) 0 := ((k.hasFDerivAt.comp_hasDerivAt 0 (hpath x))).ofReal_comp
  have he := ((hk.mul_const Complex.I).cexp).mul (hline f (x - a))
  have hv := hline (phaseSpaceTranslate a k f) x
  have heq : (fun t : ℝ => phaseSpaceTranslate a k f (x + t • v)) =
      (fun t : ℝ => Complex.exp ((k (x + t • v) : ℂ) * Complex.I) * f (x - a + t • v)) := by
    funext t
    rw [phaseSpaceTranslate_apply]
    abel_nf
  rw [heq] at hv
  have hd := hv.unique he
  simp only [zero_smul, add_zero] at hd
  simp only [smul_apply, phaseSpaceTranslate_apply, add_apply, smul_eq_mul, hd]
  linear_combination -Complex.exp ((k x : ℂ) * Complex.I) * (k v : ℂ) * f (x - a) * Complex.I_sq

end SchwartzMap
