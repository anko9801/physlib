/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiating a symmetric quadratic form on an operator domain

## i. Overview

Along a differentiable curve whose velocity belongs to the operator domain, a local
bound on the images under a symmetric operator suffices to differentiate its expectation.

## ii. Key results

- `hasDerivWithinAt_inner_symmetric` works for a domain represented by two linear maps.

## iii. Table of contents

- A. Differentiation of the expectation

## iv. References

None.
-/

public section

open Filter
open scoped Topology InnerProductSpace

/-! ## A. Differentiation of the expectation -/

/-- If `A` is symmetric relative to the domain map `e`, a local bound on `A (u s)`
and differentiability in the ambient norm give the derivative of its quadratic form. -/
lemma hasDerivWithinAt_inner_symmetric {D H : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e A : D →ₗ[ℝ] H)
    (hsym : ∀ x y, inner ℝ (A x) (e y) = inner ℝ (e x) (A y))
    {u : ℝ → D} {v : D} {s : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt (fun r => e (u r)) (e v) s t)
    (hb : ∃ C : ℝ, ∀ᶠ r in 𝓝[s] t, ‖A (u r)‖ ≤ C) :
    HasDerivWithinAt (fun r => inner ℝ (e (u r)) (A (u r)))
      (2 * inner ℝ (e v) (A (u t))) s t := by
  let l := 𝓝[s \ {t}] t
  let w r := (r-t)⁻¹ • (u r - u t)
  have hw : Tendsto (fun r => e (w r)) l (𝓝 (e v)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hd
    change Tendsto (fun r => slope (fun r => e (u r)) t r) _ _ at h
    simpa [w, l, slope, vsub_eq_sub] using h
  have hl : l ≤ 𝓝[s] t := nhdsWithin_mono _ Set.sdiff_subset
  have hc := hd.continuousWithinAt.tendsto.mono_left hl
  obtain ⟨C, hC⟩ := hb
  have hz : Tendsto (fun r => inner ℝ (e (w r) - e v) (A (u r))) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (g := fun r => ‖e (w r) - e v‖ * C)
    · filter_upwards [hC.filter_mono hl] with r hr
      exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw).mul_const C
  have ha := (tendsto_const_nhds (x := A v)).inner (𝕜 := ℝ) hc
  have he := hw.inner (𝕜 := ℝ) (tendsto_const_nhds (x := A (u t)))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h := (hz.add ha).add he
  simp only [hsym, zero_add, ← two_mul] at h
  apply h.congr fun r => ?_
  simp only [w, map_smul, map_sub, inner_sub_left, real_inner_smul_left, slope_def_field]
  rw [← hsym (u t) (u r), real_inner_comm (A (u t)) (e (u r))]
  ring
