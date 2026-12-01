/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarPolarModes
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# High-level Floquet phases of a harmonic trap

## i. Overview

A ladder in one trap direction accumulates on the full unit circle at an irrational rotation
number. At rational rotation number its high-level phases repeat a finite cycle. The statements
hold after any cutoff on the oscillator level.

## ii. Key results

- `dense_ladder` and `finite_ladder` classify the relative oscillator phases above any level.
- `unitCircle_subset_spectrum` applies irrational recurrence to longitudinal Bogoliubov modes.

## iii. Table of contents

- A. High harmonic levels
- B. Full return spectrum

## iv. References

- Mathlib, `AddCircle.denseRange_zsmul_coe_iff`.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarHarmonicPhases

open DipolarHarmonicTrap DipolarPolarFloquet DipolarPolarModes DipolarKineticHeating
open DipolarFloquetResolvent DipolarTensor DipolarZeemanFlow DipolarEuclidean Matrix Constants Set

/-! ## A. High harmonic levels -/

/-- A natural ladder starting at a fixed product eigenstate along one chosen Cartesian axis. -/
def level (n : Spin → ℕ) (a : Spin) (m : ℕ) : Spin → ℕ := n + Pi.single a m

/-- Turns of phase acquired per excitation, with the Schrödinger sign. -/
def turns (ω P : ℝ) := -P * ω / (2 * Real.pi)

/-- Unit-circle representative of a single ladder phase. -/
def ladderPhase (ω P : ℝ) (m : ℕ) : Circle :=
  AddCircle.toCircle (m • ((turns ω P : ℝ) : AddCircle (1 : ℝ)))

lemma ladderPhase_coe (ω P : ℝ) (m : ℕ) :
    (ladderPhase ω P m : ℂ) = phase ((m : ℝ) * ω) P := by
  rw [ladderPhase, ← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.toCircle_apply_mk]
  simp only [Circle.coe_exp, phase, turns, div_one, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Energy difference from the reference orbital, in angular-frequency units. -/
lemma energy_level (Q : Trap) (n : Spin → ℕ) (a : Spin) (m : ℕ) :
    (energy Q (level n a m) - energy Q n) / ℏ = (m : ℝ) * (Q a).ω := by
  classical
  unfold energy
  rw [← Finset.sum_sub_distrib]
  have h (j : Spin) :
      (Q j).eigenValue (level n a m j) - (Q j).eigenValue (n j) =
      ((Pi.single a (m : ℝ) : Spin → ℝ) j) * ℏ * (Q j).ω := by
    by_cases hj : j = a <;> simp [level, hj,
      QuantumMechanics.OneDimension.HarmonicOscillator.eigenValue]
    ring
  simp only [h]
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same]
    field_simp [ℏ_ne_zero]
  · intro j _ hj; simp [hj]
  · simp

lemma orbital_relative_phase (Q : Trap) (n : Spin → ℕ) (a : Spin) (m : ℕ) (P : ℝ) :
    orbitalPhase (energy Q (level n a m) - energy Q n) P = (ladderPhase (Q a).ω P m : ℂ) := by
  rw [ladderPhase_coe, ← energy_level Q n a m]
  rfl

/-- Above every cutoff the relative oscillator phases of an irrational ladder are dense. -/
lemma dense_ladder (ω P : ℝ) (h : Irrational (turns ω P)) (N : ℕ) :
    DenseRange (fun m : ℕ => ladderPhase ω P (N + m)) := by
  let a : AddCircle (1 : ℝ) := (turns ω P : ℝ)
  have hd : DenseRange (fun m : ℕ => m • a) := denseRange_zsmul_iff_nsmul.mp
    (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using h))
  let e := (Homeomorph.addLeft (N • a)).trans (AddCircle.homeomorphCircle one_ne_zero)
  have he := e.surjective.denseRange.comp hd e.continuous
  change DenseRange (fun m : ℕ => AddCircle.homeomorphCircle one_ne_zero (N • a + m • a)) at he
  simpa only [AddCircle.homeomorphCircle_apply, ladderPhase, add_nsmul, a] using he

/-- A common denominator gives the exact finite range after every cutoff; all listed
multipliers recur at arbitrarily high levels. -/
lemma finite_ladder (ω P : ℝ) {q : ℕ} (hq : 0 < q)
    (hr : q • ((turns ω P : ℝ) : AddCircle (1 : ℝ)) = 0) (N : ℕ) :
    range (fun m : ℕ => ladderPhase ω P (N + m)) =
      range (fun r : Fin q => ladderPhase ω P r) := by
  have hp : Function.Periodic (ladderPhase ω P) q := by
    intro m; simp [ladderPhase, add_nsmul, hr]
  have hm (m : ℕ) : ladderPhase ω P m = ladderPhase ω P (m % q) := by
    have h := hp.nsmul (m / q) (m % q)
    change ladderPhase ω P (m % q + (m / q) * q) = _ at h
    rwa [Nat.mul_comm (m / q), Nat.mod_add_div] at h
  ext z
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨⟨_, Nat.mod_lt _ hq⟩, (hm _).symm⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r.val + N * q - N, ?_⟩
    have hN : N ≤ r.val + N * q := by
      have := Nat.mul_le_mul_left N hq; omega
    change ladderPhase ω P (N + (r.val + N * q - N)) = _
    rw [Nat.add_sub_cancel' hN]
    exact hp.nsmul N (r : ℕ)

/-! ## B. Full return spectrum -/

/-- At an irrational orbital spacing the spectrum of every full bounded return through
the given polar background contains the entire unit circle, provided that the stated scalar
eigenorbitals exist. The transverse dynamics need not be stable. -/
lemma unitCircle_subset_spectrum {d : Drive} (h₀ : d.densityContact = 0)
    {μ ω P : ℝ} {φ : Wave → ℂ} {f : Profile} (hμ : IsStationary d μ φ f) (hf : f ≠ 0)
    (levels : ∀ n : ℕ, ∃ χ g, IsStationary d (μ + n * ω) χ g ∧ g ≠ 0)
    (hc : Continuous d.zeeman) {v : Cartesian} (hv : v ⬝ᵥ v = 1) (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P)
    (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P)
    {D : X →L[ℝ] X} (hD : IsReturn d (lifted d hc v μ φ) P (phase μ P) D)
    (hirr : Irrational (turns ω P)) (z : Circle) : (z : ℂ) ∈ spectrum ℂ (doubled D) := by
  have hclosed : IsClosed {w : Circle | (w : ℂ) ∈ spectrum ℂ (doubled D)} :=
    (spectrum.isClosed _).preimage continuous_subtype_val
  have hsub : range (fun n : ℕ => ladderPhase ω P (0 + n)) ⊆
      {w : Circle | (w : ℂ) ∈ spectrum ℂ (doubled D)} := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨χ, g, hχ, hg⟩ := levels n
    have hm := longitudinal_mode h₀ hμ hχ hf hg hc hv hP hp hr
    have hz := longitudinal_spectrum hc hD (subset_closure hm)
    simpa [ladderPhase_coe] using hz
  exact (closure_minimal hsub hclosed) (dense_ladder ω P hirr 0 z)

end ColdAtoms.DipolarHarmonicPhases
