/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Uniformly bounded, strongly convergent families of operators

Strong convergence and a uniform bound let one pass to the limit in `U i (z i)`.

## i. Overview

If `‖U i‖ ≤ C` and `U i z₀ → U₀ z₀`, then `U i (z i) → U₀ z₀` whenever `z i → z₀`, since
`‖U i (z i - z₀)‖ ≤ C ‖z i - z₀‖`. For a strongly continuous, uniformly bounded family `U` this
gives continuity of `r ↦ U r (z r)` along a continuous curve and the product rule
`d/dr U r (y r) = U s y' + d/dr U r (y s)`. These are the inputs of the Duhamel formula for
contraction groups and of the interaction picture of semilinear evolution equations.

## ii. Key results

- `ContinuousLinearMap.tendsto_apply_of_norm_le` : bounded operators converging strongly,
  applied to converging vectors, converge.
- `ContinuousLinearMap.continuous_apply_of_norm_le` : a bounded, strongly continuous family
  applied to a continuous curve is continuous.
- `ContinuousLinearMap.hasDerivAt_apply_of_norm_le` : the product rule.

## iii. Table of contents

- A. Strong convergence of bounded families

## iv. References

- K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer
  (2000), Lemma I.5.2.
-/

@[expose] public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-! ## A. Strong convergence of bounded families -/

/-- Uniformly bounded operators converging strongly, applied to converging vectors, converge. -/
lemma tendsto_apply_of_norm_le {ι : Type*} {l : Filter ι} {U : ι → E →L[𝕜] F} {U₀ : E →L[𝕜] F}
    {z : ι → E} {z₀ : E} {C : ℝ} (hU : ∀ i, ‖U i‖ ≤ C)
    (hUz : Tendsto (fun i => U i z₀) l (𝓝 (U₀ z₀))) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => U i (z i)) l (𝓝 (U₀ z₀)) := by
  have hC : Tendsto (fun i => C * ‖z i - z₀‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hz).const_mul C
  have h : Tendsto (fun i => U i (z i - z₀)) l (𝓝 0) :=
    squeeze_zero_norm (fun i => (U i).le_of_opNorm_le (hU i) _) hC
  simpa using h.add hUz

/-- A uniformly bounded, strongly continuous family applied to a continuous curve is
continuous. -/
lemma continuous_apply_of_norm_le {U : ℝ → E →L[𝕜] F} {z : ℝ → E} {C : ℝ} (hU : ∀ r, ‖U r‖ ≤ C)
    (hUc : ∀ v, Continuous fun r => U r v) (hz : Continuous z) :
    Continuous fun r => U r (z r) :=
  continuous_iff_continuousAt.mpr fun r =>
    tendsto_apply_of_norm_le hU ((hUc (z r)).tendsto r) (hz.tendsto r)

/-- **Product rule.** For a uniformly bounded, strongly continuous family `U` and a curve `y`
differentiable at `s`, if `r ↦ U r (y s)` has derivative `d` at `s`, then `r ↦ U r (y r)` has
derivative `U s y' + d` at `s`. -/
lemma hasDerivAt_apply_of_norm_le [NormedSpace ℝ E] [NormedSpace ℝ F]
    [LinearMap.CompatibleSMul E F ℝ 𝕜] {U : ℝ → E →L[𝕜] F} {y : ℝ → E} {y' : E} {d : F}
    {s C : ℝ} (hU : ∀ r, ‖U r‖ ≤ C) (hUc : ∀ v, Continuous fun r => U r v)
    (hy : HasDerivAt y y' s) (hd : HasDerivAt (fun r => U r (y s)) d s) :
    HasDerivAt (fun r => U r (y r)) (U s y' + d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hy hd ⊢
  have hs : Tendsto (fun t : ℝ => s + t) (𝓝[≠] 0) (𝓝 s) := by
    have h : Tendsto (fun t : ℝ => s + t) (𝓝 0) (𝓝 (s + 0)) := tendsto_const_nhds.add tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  have h1 := tendsto_apply_of_norm_le (fun t => hU (s + t)) ((hUc y').tendsto s |>.comp hs) hy
  refine (h1.add hd).congr fun t => ?_
  simp only [map_sub, smul_sub, ContinuousLinearMap.map_smul_of_tower]
  abel

end ContinuousLinearMap
