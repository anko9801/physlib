/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Singular sequences for bounded Fredholm operators

## i. Overview

A Fredholm operator cannot take a bounded uniformly separated sequence to zero in norm.
The domain and codomain may differ. The finite-dimensional error of a quasi-inverse
has relatively compact image on bounded sets.

## ii. Key results

- `not_isFredholm_of_separated` tests a bounded separated sequence with convergent image.
- `not_isFredholm_shift_of_cluster` preserves cluster eigenvalues under compact perturbations.

## iii. Table of contents

- A. Separated approximate kernels

## iv. References

- Mathlib, `ContinuousLinearMap.isFredholm_iff_exists_isQuasiInverse`.
-/

@[expose] public noncomputable section

namespace FredholmSequence

open Filter Metric
open scoped Topology

/-! ## A. Separated approximate kernels -/

/-- A Fredholm map cannot send a bounded separated sequence to a norm-convergent sequence. -/
lemma not_isFredholm_of_separated {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) (u : ℕ → E)
    {C δ : ℝ} (hb : ∀ n, ‖u n‖ ≤ C) (hδ : 0 < δ)
    (hs : ∀ n m, n ≠ m → δ ≤ dist (u n) (u m))
    {b : F} (hu : Tendsto (fun n => T (u n)) atTop (𝓝 b)) : ¬ T.IsFredholm := by
  intro hT
  obtain ⟨G, hG⟩ := hT.exists_isQuasiInverse
  let A := G.comp T - ContinuousLinearMap.id 𝕜 E
  have hfinite := (LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.mp
    hG.1.equiv).isNoetherian_range
  let : IsNoetherian 𝕜 A.range := hfinite
  let : ProperSpace A.range := FiniteDimensional.proper 𝕜 A.range
  let v (n : ℕ) : A.range := ⟨A (u n), u n, rfl⟩
  have hm (n : ℕ) : v n ∈ closedBall 0 (‖A‖ * C) := mem_closedBall_zero_iff.mpr
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)))
  obtain ⟨y, _, φ, hφ, hy⟩ := (isCompact_closedBall _ _).tendsto_subseq hm
  have hv := (continuous_subtype_val.tendsto y).comp hy
  have hg := (G.continuous.tendsto b).comp (hu.comp hφ.tendsto_atTop)
  have hc : Tendsto (fun n => u (φ n)) atTop (𝓝 (G b - (y : E))) := by
    simpa [Function.comp_def, v, A] using hg.sub hv
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq δ hδ
  exact (not_lt_of_ge (hs _ _ (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))))
    (hN N le_rfl (N + 1) (Nat.le_succ N))

/-- Cluster values of uniformly separated bounded eigenvectors at arbitrarily high levels
belong to the Fredholm essential spectrum after any compact perturbation. -/
lemma not_isFredholm_shift_of_cluster {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (D : E →L[𝕜] E) (u : ι → E) (value : ι → 𝕜) (height : ι → ℝ)
    {C δ : ℝ} (hb : ∀ i, ‖u i‖ ≤ C) (hδ : 0 < δ)
    (hs : ∀ i j, i ≠ j → δ ≤ dist (u i) (u j))
    (he : ∀ i, D (u i) = value i • u i) {z : 𝕜}
    (hz : MapClusterPt z (comap height atTop) value) (K : E →L[𝕜] E) (hK : IsCompactOperator K) :
    ¬ (algebraMap 𝕜 (E →L[𝕜] E) z - (D + K)).IsFredholm := by
  obtain ⟨k, hk, hheight⟩ := hz.exists_seq_tendsto
  obtain ⟨φ, hφ, hinc⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_comap_iff.mp hheight)
  let j := k ∘ φ
  have hj : Function.Injective j := by
    intro s t h
    exact hinc.injective (congrArg height h)
  have hphase : Tendsto (fun n => z - value (j n)) atTop (𝓝 0) := by
    simpa [j, Function.comp_def] using
      (tendsto_const_nhds (x := z)).sub (hk.comp hφ.tendsto_atTop)
  have hres : Tendsto (fun n => z • u (j n) - D (u (j n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hphase.norm.mul_const C)
    intro n
    rw [he, ← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  obtain ⟨S, hS, him⟩ := hK.image_closedBall_subset_compact (f := K.toLinearMap) C
  have hmem (n : ℕ) : K (u (j n)) ∈ S :=
    him ⟨u (j n), mem_closedBall_zero_iff.mpr (hb _), rfl⟩
  obtain ⟨b, _, ψ, hψ, hconv⟩ := hS.tendsto_subseq hmem
  apply not_isFredholm_of_separated _ (u ∘ j ∘ ψ) (fun n => hb _) hδ
    (fun n m h => hs _ _ ((hj.comp hψ.injective).ne h))
  simpa [Function.comp_def, sub_add_eq_sub_sub] using (hres.comp hψ.tendsto_atTop).sub hconv

end FredholmSequence
