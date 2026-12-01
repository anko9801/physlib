/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Topology.Baire.Lemmas

/-!
# Kernels of scalar-valued continuous linear functionals

## i. Overview

A detecting vector for a continuous linear functional determines the codimension and topology
of its kernel. Countably many functionals on a Baire space have a dense set of common
detecting vectors.

## ii. Key results

- `ContinuousLinearMap.ker_hyperplane_of_exists` describes a single kernel.
- `ContinuousLinearMap.dense_forall_apply_ne_zero` treats countable families.

## iii. Table of contents

- A. Detection by continuous linear functionals

## iv. References

None.
-/

@[expose] public section

namespace ContinuousLinearMap

open Set

/-! ## A. Detection by continuous linear functionals -/

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [TopologicalSpace E]
  [Module 𝕜 E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]

/-- A continuous scalar functional with a detecting vector has closed kernel of codimension
one and open dense nonvanishing locus. -/
lemma ker_hyperplane_of_exists (L : E →L[𝕜] 𝕜) (h : ∃ w, L w ≠ 0) :
    IsClosed (LinearMap.ker L.toLinearMap : Set E) ∧
      Module.finrank 𝕜 (E ⧸ LinearMap.ker L.toLinearMap) = 1 ∧
      IsOpen {w | L w ≠ 0} ∧ Dense {w | L w ≠ 0} := by
  obtain ⟨w, hw⟩ := h
  have hsur : Function.Surjective L := by
    intro y
    exact ⟨(y / L w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
  have hk := L.isClosed_ker
  refine ⟨hk, ?_, hk.isOpen_compl, ?_⟩
  · simpa using (L.toLinearMap.quotKerEquivOfSurjective hsur).finrank_eq
  · change Dense (LinearMap.ker L.toLinearMap : Set E)ᶜ
    apply interior_eq_empty_iff_dense_compl.mp
    apply Set.not_nonempty_iff_eq_empty.mp
    intro h
    have he := (LinearMap.ker L.toLinearMap).eq_top_of_nonempty_interior' h
    exact hw (show w ∈ LinearMap.ker L.toLinearMap by rw [he]; trivial)

/-- Simultaneous detection is dense for countably many nonzero functionals on a Baire space. -/
lemma dense_forall_apply_ne_zero {ι : Type*} [Countable ι] [BaireSpace E]
    (L : ι → E →L[𝕜] 𝕜) (h : ∀ i, ∃ w, L i w ≠ 0) : Dense {w | ∀ i, L i w ≠ 0} := by
  have hd i := ((L i).ker_hyperplane_of_exists (h i)).2.2
  simpa only [Set.iInter_ofPred] using
    dense_iInter_of_isOpen (fun i => (hd i).1) (fun i => (hd i).2)

end ContinuousLinearMap
