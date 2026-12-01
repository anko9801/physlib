/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarFreeSpinSpectrum
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarHermiteCompleteness
public import PhyslibAlpha.Mathematics.Analysis.HilbertBlockSpectrum

/-!
# Full harmonic Floquet spectrum without interactions

## i. Overview

The three-dimensional Hermite basis exhausts the ordinary amplitude space. Its
finite spin blocks have a continuous matrix symbol on the compact trap phase group.
This supplies the resolvent away from the spin translates of that group.

## ii. Key results

- `return_eq_operator` determines the bounded return on all physical amplitudes.
- `full_spectrum` identifies its doubled spectrum with the spin translates of the trap phase group.
- `full_essential_iff` shows that all spectral points are Fredholm essential.
- `resonant_full_spectrum` gives the three possible multipliers at circular resonance.

## iii. Table of contents

- A. The physical return
- B. The doubled spectrum

## iv. References

- `HilbertBlockSpectrum.spectrum_subset`.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarFreeFullSpectrum

open DipolarEuclidean DipolarTensor DipolarKineticHeating DipolarFloquetResolvent
open DipolarPolarFloquet DipolarHarmonicModes DipolarHarmonicEssential DipolarZeemanFlow
open DipolarFreeSpinSpectrum DipolarLongitudinalSpectrum DipolarHermiteCompleteness
open Set Matrix MeasureTheory Filter SchwartzMap
open scoped ComplexConjugate FourierTransform Topology

local notation "S" => 𝓢(Wave, ℂ)
local notation "Amp" => Wave →₂[(volume : Measure Wave)] ℂ

/-! ## A. The physical return -/

private lemma compact_phases (d : Drive) (P : ℝ) : IsCompact (phaseSet d P) :=
  (AddSubgroup.isClosed_topologicalClosure _).isCompact.image
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := (1 : ℝ))))

instance (d : Drive) (P : ℝ) : CompactSpace (phaseSet d P) :=
  isCompact_iff_compactSpace.mp (compact_phases d P)

/-- Relative orbital phase as a member of the compact parameter space. -/
def orbitalPhase (d : Drive) (h : ∀ j, 0 < d.trap j) (P : ℝ) (n m : Spin → ℕ) : phaseSet d P :=
  ⟨phase (frequency d h m - frequency d h n) P, by
    rw [← closure_relative_phases d h P n]
    exact subset_closure (mem_range_self m)⟩

/-- The continuous spin matrix symbol parametrized by the trap phase. -/
def symbol (d : Drive) (hc : Continuous d.zeeman) (P : ℝ) :
    C(phaseSet d P, Matrix Spin Spin ℂ) := ⟨fun a => a.val • monodromy d.zeeman hc P, by fun_prop⟩

private def axis (j : Spin) : Amp →L[ℂ] X :=
  ContinuousLinearMap.single ℂ (fun _ : Spin => Amp) j

private lemma axis_eq (j : Spin) (x : Amp) :
    axis j x = spinAmp (Pi.single j (1 : ℝ)) x := by
  funext i
  by_cases h : i = j
  · subst i; simp [axis, spinAmp]
  · simp [axis, spinAmp, h]

private lemma relative (ν μ P : ℝ) : conj (phase μ P) * phase ν P = phase (ν - μ) P := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I,
    neg_neg, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

/-- The full physical return is the complex-linear matrix multiplier, with equality on
arbitrary L² amplitudes at every spatially Schwartz background. -/
lemma return_eq_operator {d : Drive} (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (hs : d.spinContact = 0) (hg : d.dipole = 0)
    (u : ℝ → Spin → S) (n : Spin → ℕ) {P : ℝ} {D : X →L[ℝ] X}
    (hD : IsReturn d (fun s x i => u s i x) P (phase (frequency d h n) P) D)
    (hc : Continuous d.zeeman) :
    D = (HilbertBlockSpectrum.operator (momentumBasis (oscillator d h))
      (orbitalPhase d h P n) (symbol d hc P)).restrictScalars ℝ := by
  let b := momentumBasis (oscillator d h)
  let T := HilbertBlockSpectrum.operator b (orbitalPhase d h P n) (symbol d hc P)
  have hg₁ (j : Spin) (m : Spin → ℕ) (c : ℂ) :
      D (axis j (c • b m)) = T (axis j (c • b m)) := by
    let v : Cartesian := Pi.single j 1
    have ha : axis j (c • b m) = c • spinAmp v (b m) := by rw [map_smul, axis_eq]
    have hb : axis j (c • b m) = fun i => ((v i : ℂ) * c) • b m := by
      rw [ha]
      funext i
      change c • ((v i : ℂ) • b m) = _
      rw [smul_smul, mul_comm]
    have hr := return_orbital h₀ hs hg u hD (stationary_packet d h h₀ m) hc v c
    rw [relative, ← momentumBasis_apply] at hr
    have hU : monodromy d.zeeman hc P *ᵥ (fun i => (v i : ℂ)) =
        fun i => (transport d.zeeman hc P v i : ℂ) := by
      funext i
      rw [← frame_action]
      simp [monodromy, mulVec, dotProduct]
    have hw : (fun i => (v i : ℂ) * c) = c • (fun i => (v i : ℂ)) := by
      funext i; exact mul_comm ..
    rw [ha, hr, ← ha, hb, show T = _ from rfl, HilbertBlockSpectrum.operator_basis, hw]
    change _ = fun i => (((orbitalPhase d h P n m).val • monodromy _ hc P) *ᵥ _) i • b m
    rw [smul_mulVec, mulVec_smul, hU]
    funext i
    change (_ * c) • ((transport d.zeeman hc P v i : ℂ) • b m) =
      ((orbitalPhase d h P n m).val * (c * (transport d.zeeman hc P v i : ℂ))) • b m
    rw [smul_smul, mul_assoc]
    rfl
  have hall (j : Spin) (x : Amp) : D (axis j x) = T (axis j x) := by
    have h₁ := ((b.hasSum_repr x).mapL (axis j)).mapL D
    have h₂ := ((b.hasSum_repr x).mapL (axis j)).mapL T
    exact (h₁.congr_fun (fun m => (hg₁ j m _).symm)).unique h₂
  ext1 x
  have hx : ∑ j, axis j (x j) = x := by
    funext i
    simp [axis, Finset.sum_apply, Pi.single_apply]
  change D x = T x
  rw [← hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => hall j _

/-! ## B. The doubled spectrum -/

private lemma pencil_factor (T : X →L[ℂ] X) (z : ℂ) :
    pencil (T.restrictScalars ℝ) z =
      ((algebraMap ℂ (X →L[ℂ] X) z - T) * (algebraMap ℂ _ (conj z) - T)).restrictScalars ℝ := by
  ext1 x
  change z.re • (z.re • x - T x) - T (z.re • x - T x) + z.im ^ 2 • x =
    z • (conj z • x - T x) - T (conj z • x - T x)
  have ha : (z.re : ℂ) + z.re = z + conj z := by apply Complex.ext <;> simp
  have hm : (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 = z * conj z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two]
    ring
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_pow, map_sub, map_smul]
  calc
    _ = ((z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2) • x - ((z.re : ℂ) + z.re) • T x + T (T x) := by
      module
    _ = _ := by rw [ha, hm]; module

/-- For a complex-linear physical evolution, a spectral point of its doubling is
spectral for the physical operator or has a conjugate which is. -/
lemma spectrum_doubled_subset (T : X →L[ℂ] X) {z : ℂ}
    (hz : z ∈ spectrum ℂ (doubled (T.restrictScalars ℝ))) :
    z ∈ spectrum ℂ T ∨ conj z ∈ spectrum ℂ T := by
  by_contra! h
  simp only [spectrum.mem_iff, not_not] at h
  rw [mem_spectrum_iff, pencil_factor, ContinuousLinearMap.isUnit_iff_bijective] at hz
  have hb := ContinuousLinearMap.isUnit_iff_bijective.mp (h.1.mul h.2)
  exact hz hb

private lemma conj_monodromy {d : Drive} (hc : Continuous d.zeeman) {P : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (monodromy d.zeeman hc P)) :
    conj z ∈ spectrum ℂ (monodromy d.zeeman hc P) := by
  rw [mem_floquet_spectrum] at hz ⊢
  rcases hz with rfl | h
  · simp
  · right
    simpa [monodromy, Matrix.trace] using congrArg (starRingEnd ℂ) h

private lemma conj_phase {d : Drive} {P : ℝ} {a : ℂ} (ha : a ∈ phaseSet d P) :
    conj a ∈ phaseSet d P := by
  obtain ⟨w, hw, rfl⟩ := ha
  refine ⟨-w, AddSubgroup.neg_mem _ hw, ?_⟩
  change ((-w).toCircle : ℂ) = conj (w.toCircle : ℂ)
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

/-- The full spectrum of a noninteracting three-dimensional trapped return is exactly the
product of the spin spectrum and the trap phase group. Every spectral point is Fredholm
essential. The reference phase is that of an arbitrary chosen Hermite level. -/
lemma full_spectrum {d : Drive} (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (hs : d.spinContact = 0) (hg : d.dipole = 0)
    (u : ℝ → Spin → S) (n : Spin → ℕ) {P : ℝ} {D : X →L[ℝ] X}
    (hD : IsReturn d (fun s x i => u s i x) P (phase (frequency d h n) P) D)
    (hc : Continuous d.zeeman) (ξ : ℂ) :
    ξ ∈ spectrum ℂ (doubled D) ↔ ∃ z ∈ spectrum ℂ (monodromy d.zeeman hc P),
      ∃ η ∈ phaseSet d P, ξ = z * η := by
  let T := HilbertBlockSpectrum.operator (momentumBasis (oscillator d h))
    (orbitalPhase d h P n) (symbol d hc P)
  have hT := return_eq_operator h h₀ hs hg u n hD hc
  have hu {y : ℂ} (hy : y ∈ spectrum ℂ T) :
      ∃ z ∈ spectrum ℂ (monodromy d.zeeman hc P), ∃ η ∈ phaseSet d P, y = z * η := by
    obtain ⟨a, ha⟩ := HilbertBlockSpectrum.spectrum_subset _ _ _ hy
    change y ∈ spectrum ℂ (a.val • monodromy _ hc P) at ha
    rw [spectrum.smul_eq_smul _ _ ⟨1, (mem_floquet_spectrum _ _ _ _).mpr (Or.inl rfl)⟩] at ha
    obtain ⟨z, hz, rfl⟩ := ha
    exact ⟨z, hz, a.val, a.property, mul_comm ..⟩
  constructor
  · intro hx
    rw [hT] at hx
    rcases spectrum_doubled_subset T hx with h | h
    · exact hu h
    · obtain ⟨z, hz, a, ha, he⟩ := hu h
      exact ⟨conj z, conj_monodromy hc hz, conj a, conj_phase ha,
        by simpa using congrArg (starRingEnd ℂ) he⟩
  · rintro ⟨z, hz, a, ha, rfl⟩
    have hn := spin_coset_essential h h₀ hs hg u n hD hc hz ha 0 isCompactOperator_zero
    rw [add_zero] at hn
    apply spectrum.mem_iff.mpr
    rintro ⟨v, hv⟩
    apply hn
    rw [← hv]
    exact (ContinuousLinearEquiv.unitsEquiv _ _ v).isFredholm

/-- In the full noninteracting continuum spectrum every spectral point is Fredholm
essential. No spatial or spin sector is removed. -/
lemma full_essential_iff {d : Drive} (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (hs : d.spinContact = 0) (hg : d.dipole = 0)
    (u : ℝ → Spin → S) (n : Spin → ℕ) {P : ℝ} {D : X →L[ℝ] X}
    (hD : IsReturn d (fun s x i => u s i x) P (phase (frequency d h n) P) D)
    (hc : Continuous d.zeeman) (ξ : ℂ) :
    ¬ (algebraMap ℂ (Doubled →L[ℂ] Doubled) ξ - doubled D).IsFredholm ↔
      ξ ∈ spectrum ℂ (doubled D) := by
  constructor
  · intro hn
    apply spectrum.mem_iff.mpr
    rintro ⟨v, hv⟩
    apply hn
    rw [← hv]
    exact (ContinuousLinearEquiv.unitsEquiv _ _ v).isFredholm
  · intro hx
    obtain ⟨z, hz, a, ha, rfl⟩ := (full_spectrum h h₀ hs hg u n hD hc ξ).mp hx
    simpa only [add_zero] using
      spin_coset_essential h h₀ hs hg u n hD hc hz ha 0 isCompactOperator_zero

open DipolarCircularSpectrum Real in
/-- At unit trap and drive frequencies, the three spin multipliers exhaust the entire
spatial continuum spectrum. The transverse field amplitude is arbitrary. -/
lemma resonant_full_spectrum (p : ℝ) (u : ℝ → Spin → S) (n : Spin → ℕ) {D : X →L[ℝ] X}
    (hD : IsReturn (resonantDrive p 0 0) (fun s x i => u s i x) (2 * π)
      (phase (frequency _ (resonant_trap p 0 0) n) (2 * π)) D) (ξ : ℂ) :
    ξ ∈ spectrum ℂ (doubled D) ↔ ξ = 1 ∨
      ξ = Complex.exp ((|p| * (2 * π) : ℝ) * Complex.I) ∨
      ξ = Complex.exp (-((|p| * (2 * π) : ℝ) * Complex.I)) := by
  have hc := resonant_continuous p 0 0
  refine (full_spectrum (d := resonantDrive p 0 0) (D := D) (resonant_trap p 0 0)
    rfl rfl rfl u n hD hc ξ).trans ?_
  rw [resonant_phaseSet]
  refine Iff.trans ?_ (resonant_spin_spectrum p 0 0 ξ)
  constructor
  · rintro ⟨z, hz, η, hη, rfl⟩
    rw [mem_singleton_iff.mp hη, mul_one]
    exact hz
  · exact fun hz => ⟨ξ, hz, 1, rfl, (mul_one ξ).symm⟩

end ColdAtoms.DipolarFreeFullSpectrum
