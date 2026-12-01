/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness
public import PhyslibAlpha.Mathematics.Analysis.TotalProduct
public import PhyslibAlpha.Mathematics.Fourier.Plancherel
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarHarmonicEssential
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Completeness of harmonic oscillator amplitudes

## i. Overview

One-dimensional oscillator completeness and product-measure totality give completeness
on any finite collection of real axes. The ordinary three-dimensional momentum amplitudes
therefore form a Hilbert basis.

## ii. Key results

- `total_orbitals` covers every finite dimension and arbitrary positive trap frequencies.
- `momentumBasis` packages the complete three-dimensional Hermite family.

## iii. Table of contents

- A. Product orbitals
- B. Momentum-space basis

## iv. References

- Physlib, `QuantumMechanics.OneDimension.HarmonicOscillator.eigenfunction_completeness`.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarHermiteCompleteness

open QuantumMechanics DipolarEuclidean DipolarKineticHeating DipolarHarmonicModes
open DipolarHarmonicEssential MeasureTheory Filter Set Submodule
open scoped FourierTransform Topology

local notation "Amp" => Wave →₂[(volume : Measure Wave)] ℂ

/-! ## A. Product orbitals -/

lemma total_one (Q : OneDimension.HarmonicOscillator) : L2Total.IsTotal volume Q.eigenfunction :=
  (L2Total.total_iff_span (fun n => Q.eigenfunction_memHS n)).mpr
    (Q.eigenfunction_completeness fun h h₂ => FourierPlancherel.integral_eLpNorm h h₂)

/-- The product oscillator family is total in every finite dimension. -/
lemma total_orbitals {d : ℕ} (Q : Fin d → OneDimension.HarmonicOscillator) :
    L2Total.IsTotal (volume : Measure (Fin d → ℝ))
      (fun (n : Fin d → ℕ) x => ∏ j, (Q j).eigenfunction (n j) (x j)) :=
  L2Total.IsTotal.fin_prod (fun _ => volume) _ (fun i => total_one (Q i))
    (fun i n => (Q i).eigenfunction_memHS n)

/-! ## B. Momentum-space basis -/

lemma span_packet (Q : HarmonicOscillator 3) :
    (span ℂ (range fun n => (packet Q n).toLp 2 volume)).topologicalClosure = ⊤ := by
  have h := (total_orbitals Q.oneDim).comp _
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  apply (L2Total.total_iff_span (fun n => (packet Q n).memLp 2 volume)).mp
  change L2Total.IsTotal volume (fun n x => packet Q n x)
  simp_rw [packet_apply]
  exact h

lemma span_amplitude (Q : HarmonicOscillator 3) :
    (span ℂ (range fun n => amplitude (packet Q n))).topologicalClosure = ⊤ := by
  let F := (Lp.fourierTransformₗᵢ Wave ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hd : DenseRange F := (Lp.fourierTransformₗᵢ Wave ℂ).surjective.denseRange
  have hh := hd.topologicalClosure_map_submodule (span_packet Q)
  rw [Submodule.map_span, ← range_comp] at hh
  change (span ℂ (range fun n => 𝓕 ((packet Q n).toLp 2 volume))).topologicalClosure = ⊤ at hh
  simpa only [amplitude, ← SchwartzMap.toLp_fourier_eq] using hh

/-- Orthonormal Hilbert basis of the full ordinary momentum amplitude space. -/
def momentumBasis (Q : HarmonicOscillator 3) : HilbertBasis (Fin 3 → ℕ) ℂ Amp :=
  HilbertBasis.mk (amplitude_orthonormal Q) (span_amplitude Q).ge

@[simp] lemma momentumBasis_apply (Q : HarmonicOscillator 3) (n : Fin 3 → ℕ) :
    momentumBasis Q n = amplitude (packet Q n) :=
  congrFun (HilbertBasis.coe_mk (amplitude_orthonormal Q) (span_amplitude Q).ge) n

end ColdAtoms.DipolarHermiteCompleteness
