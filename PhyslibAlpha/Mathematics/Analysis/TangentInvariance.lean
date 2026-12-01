/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Tangency to a closed invariant set

Stable one-sided steps control the distance of a curve to a closed set.

## i. Overview

Each step preserves the set and agrees to first order with the curve at its base time.
A Grönwall estimate for the distance to the set then propagates membership.

## ii. Key results

- `Set.mem_of_dist_tangent_steps` propagates membership in an arbitrary pseudometric space.
- `Set.mem_of_tangent_steps` specializes this to right derivatives in a real normed space.

## iii. Table of contents

- A. Invariance by tangency

## iv. References

None.
-/

public section

open Filter Metric
open scoped Topology

namespace Set

/-! ## A. Invariance by tangency -/

private lemma infDist_image_le {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hne : K.Nonempty) {A : X → X} (hA : MapsTo A K K) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x y, dist (A x) (A y) ≤ c * dist x y) (x : X) :
    infDist (A x) K ≤ c * infDist x K := by
  rw [mul_comm, ← div_le_iff₀ hc, le_infDist hne]
  intro y hy
  rw [div_le_iff₀ hc, mul_comm]
  exact (infDist_le_dist_of_mem (hA hy)).trans (hl x y)

variable {X : Type*} [PseudoMetricSpace X]

/-- A closed set is invariant along a curve admitting set-preserving steps with metric error
of order `o(h)` and Lipschitz constant at most `1 + L * h` for small forward increments `h`. -/
lemma mem_of_dist_tangent_steps {K : Set X} (hK : IsClosed K) {a b L : ℝ} (hL : 0 ≤ L)
    {u : ℝ → X} (hu : ContinuousOn u (Icc a b)) (ha : u a ∈ K) (step : ℝ → ℝ → X → X)
    (htan : ∀ t ∈ Ico a b,
      Tendsto (fun s => dist (u s) (step t s (u t)) / (s - t)) (𝓝[>] t) (𝓝 0))
    (hstep : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, MapsTo (step t s) K K ∧
      ∀ x y, dist (step t s x) (step t s y) ≤ (1 + (s - t) * L) * dist x y)
    {t : ℝ} (ht : t ∈ Icc a b) : u t ∈ K := by
  let f := fun r => infDist (u r) K
  have hc : ContinuousOn f (Icc a b) := (continuous_infDist_pt K).comp_continuousOn' hu
  have hd (r : ℝ) (hr : r ∈ Ico a b) (q : ℝ) (hq : L * f r < q) :
      ∃ᶠ s in 𝓝[>] r, (s - r)⁻¹ * (f s - f r) < q := by
    have he := (htan r hr).eventually_lt_const (sub_pos.mpr hq)
    apply Filter.Eventually.frequently
    filter_upwards [he, hstep r hr, self_mem_nhdsWithin] with s he hstep hsr
    have hpos : 0 < s - r := sub_pos.mpr hsr
    have hfac : 0 < 1 + (s - r) * L := by positivity
    have hi := infDist_image_le ⟨u a, ha⟩ hstep.1 hfac hstep.2 (u r)
    have hj := infDist_le_infDist_add_dist (s := K) (x := u s) (y := step r s (u r))
    change dist (u s) (step r s (u r)) / (s - r) < q - L * f r at he
    rw [div_lt_iff₀ hpos] at he
    rw [← div_eq_inv_mul, div_lt_iff₀ hpos]
    dsimp only [f] at *
    nlinarith
  have h := le_gronwallBound_of_liminf_deriv_right_le hc hd
    (show f a ≤ 0 from (infDist_zero_of_mem ha).le)
    (fun r _ => (add_zero (L * f r)).ge) t ht
  rw [← hK.closure_eq, mem_closure_iff_infDist_zero ⟨u a, ha⟩]
  exact le_antisymm (by simpa [f, gronwallBound_ε0] using h) infDist_nonneg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A zero right derivative of the local defect implies the metric tangency criterion. -/
lemma mem_of_tangent_steps {K : Set E} (hK : IsClosed K) {a b L : ℝ} (hL : 0 ≤ L)
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) (ha : u a ∈ K)
    (step : ℝ → ℝ → E → E) (hzero : ∀ t ∈ Ico a b, step t t (u t) = u t)
    (htan : ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => u s - step t s (u t)) 0 (Ioi t) t)
    (hstep : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, MapsTo (step t s) K K ∧
      ∀ x y, dist (step t s x) (step t s y) ≤ (1 + (s - t) * L) * dist x y)
    {t : ℝ} (ht : t ∈ Icc a b) : u t ∈ K := by
  apply mem_of_dist_tangent_steps hK hL hu ha step _ hstep ht
  intro r hr
  have hs := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (htan r hr)).norm
  rw [norm_zero] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with s hsr
  have hp : 0 < s - r := sub_pos.mpr hsr
  simp only [slope_def_module, hzero r hr, sub_self, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), ← dist_eq_norm, div_eq_inv_mul]

end Set
