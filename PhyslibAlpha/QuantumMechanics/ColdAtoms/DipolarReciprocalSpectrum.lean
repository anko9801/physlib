/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import PhyslibAlpha.Mathematics.OperatorGrowth
public import PhyslibAlpha.Mathematics.ReciprocalQuadratic
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarHamiltonianHessian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reciprocal symmetry of the full continuum Floquet spectrum

Reciprocity of the spin interaction pairs the interior and exterior spectra of the period map.

## i. Overview

The return acts on a finite family of infinite-dimensional amplitudes with the product norm.
Transport to the equivalent Hilbert norm represents the symplectic form by an invertible operator.
Reversing the real quadratic resolvent then tests all complex spectral values.

## ii. Key results

- `reciprocal_spectrum` gives inversion symmetry for an invertible symplectic return.
- `spinOne_spectrum_quartet` specializes the full quartet symmetry to physical couplings.
- `spectrum_outside_iff_orbit` detects spectral instability on a single physical orbit.

## iii. Table of contents

- A. The Hilbert realization of the canonical form
- B. Reciprocal spectral points
- C. Growth of physical perturbations

## iv. References

None.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarReciprocalSpectrum

open DipolarEuclidean DipolarFloquetResolvent DipolarBogoliubovGenerator DipolarFloquetBranch
open DipolarHamiltonianHessian MeasureTheory Algebra.ReciprocalQuadratic
open scoped ComplexConjugate

/-! ## A. The Hilbert realization of the canonical form -/

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private abbrev HilbertFamily (ι H : Type*) := PiLp 2 (fun _ : ι => H)

/-- The real Hilbert structure induced by the complex direct-sum inner product. -/
private local instance realFamily : InnerProductSpace ℝ (HilbertFamily ι H) :=
  InnerProductSpace.rclikeToReal ℂ _

private lemma symplecticPair_ofLp (x y : HilbertFamily ι H) :
    symplecticPair x.ofLp y.ofLp = 2 * inner ℝ (Complex.I • x) y := by
  change _ = 2 * (inner ℂ (Complex.I • x) y).re
  rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
  simp only [symplecticPair, massSlope, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [two_nsmul, two_mul]
  rfl

/-- The real quadratic resolvents of any bounded invertible symplectic evolution on
a finite family of complex Hilbert spaces have reciprocal invertibility. -/
lemma symplectic_quadratic_iff [CompleteSpace H] (D : (ι → H) →L[ℝ] (ι → H)) (hD : IsUnit D)
    (hω : ∀ x y, symplecticPair (D x) (D y) = symplecticPair x y) (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    IsUnit (eval D b c) ↔ IsUnit (eval D (b / c) c⁻¹) := by
  let V := HilbertFamily ι H
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)).symm
  let F := e.conjContinuousAlgEquiv.toAlgEquiv
  let A := F D
  let J : V →L[ℝ] V := Complex.I • ContinuousLinearMap.id ℝ V
  have hJ : IsUnit J := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ((isUnit_iff_ne_zero.mpr Complex.I_ne_zero).smul_bijective (α := ℂ) (β := V))
  have he : star A * J * A = J := by
    ext x : 1
    apply ext_inner_right ℝ
    intro y
    change inner ℝ (A.adjoint (J (A x))) y = inner ℝ (J x) y
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h : symplecticPair (A x).ofLp (A y).ofLp = symplecticPair x.ofLp y.ofLp :=
      hω x.ofLp y.ofLp
    rw [symplecticPair_ofLp, symplecticPair_ofLp] at h
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h
  have hu := isUnit_reciprocal_iff (a := A) (j := J) (hD.map F) hJ he b hc
  have hmap (r s : ℝ) : F (eval D r s) = eval A r s := map_eval F.toAlgHom D r s
  rw [← hmap, ← hmap, isUnit_map_iff, isUnit_map_iff] at hu
  exact hu

/-! ## B. Reciprocal spectral points -/

private lemma pencil_eq_eval (D : X →L[ℝ] X) (z : ℂ) :
    pencil D z = eval D (2 * z.re) (Complex.normSq z) := by
  rw [Complex.normSq_apply, eval_shift, pencil, pow_two z.im]

/-- Full-spectrum inversion for the doubled real-linear monodromy, including failure
of bounded invertibility without an eigenvector. -/
lemma reciprocal_spectrum (D : X →L[ℝ] X) (hD : IsUnit D)
    (hω : ∀ x y, symplecticPair (D x) (D y) = symplecticPair x y) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (doubled D) ↔ z⁻¹ ∈ spectrum ℂ (doubled D) := by
  rw [mem_spectrum_iff, mem_spectrum_iff, pencil_eq_eval, pencil_eq_eval, Complex.normSq_inv,
    Complex.inv_re, mul_div_assoc']
  exact not_congr (symplectic_quadratic_iff D hD hω _ (Complex.normSq_eq_zero.not.mpr hz))

/-- The physical contact and dipole coupling produces reciprocal conjugate quartets
throughout the complex spectrum on any self-consistent background with a mass-preserving
free frame. Degenerate quartets may collapse on the real axis or the unit circle. -/
lemma spinOne_spectrum_quartet (a : Background) {P : ℝ} (hP : 0 < P) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g₀ g₁ d : ℝ} (hm : a.m = spinOneCoupling g₀ g₁ d)
    (hF : ∀ t ∈ Set.Icc 0 P, ∀ x, particleNumber (a.frame t x) = particleNumber x)
    (hB : ∀ t ∈ Set.Icc 0 P, ∃ u : X, (∀ i, ⇑(a.b t i) =ᵐ[volume] ⇑(u i)) ∧
      ∀ i q, ⇑(a.f t i q) =ᵐ[volume] ⇑(pairField (a.m i q) (a.b t q.1) (u q.2.1)))
    {z : ℂ} (hz : z ∈ spectrum ℂ (doubled (a.periodMap hP ζ))) :
    let S := spectrum ℂ (doubled (a.periodMap hP ζ))
    z ≠ 0 ∧ conj z ∈ S ∧ z⁻¹ ∈ S ∧ conj (z⁻¹) ∈ S := by
  have hζ₀ : ζ ≠ 0 := fun h => by simp [h] at hζ
  have h₀ : z ≠ 0 := fun h => zero_notMem_spectrum a hP hζ₀ (h ▸ hz)
  have hR : Reciprocal a.m := hm ▸ spinOne_reciprocal g₀ g₁ d
  have hi := (reciprocal_spectrum _ (a.isUnit_periodMap hP hζ₀)
    (hR.periodMap_symplectic hP hζ hF hB) h₀).mp hz
  exact ⟨h₀, (conjugate_spectrum _ _).mpr hz, hi, (conjugate_spectrum _ _).mpr hi⟩

/-! ## C. Growth of physical perturbations -/

open scoped ENNReal Topology
open Filter

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- Complexification preserves the exponential growth rate in the physical product norm. -/
lemma gelfandRadius_doubled (D : X →L[ℝ] X) : gelfandRadius (doubled D) = gelfandRadius D :=
  ContinuousLinearMap.gelfandRadius_eq_of_diagonal packEquiv D (doubled D) (doubled_pack D)

/-- Exact asymptotic maximum amplification per period of real physical perturbations. -/
lemma physical_growth (D : X →L[ℝ] X) :
    Tendsto (fun n : ℕ => ‖D ^ n‖ ^ (n : ℝ)⁻¹) atTop
      (𝓝 (spectralRadius ℂ (doubled D)).toReal) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_doubled,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg D)]
  exact tendsto_gelfandRadius D

/-- Every positive rate below the full spectral radius is exceeded by one physical orbit
with arbitrarily large relative amplitude, even for nonmodal instability. -/
lemma physical_orbit_growth (D : X →L[ℝ] X) {q : ℝ} (hq : 0 < q)
    (h : q < (spectralRadius ℂ (doubled D)).toReal) :
    ∃ x : X, ∀ C : ℝ, ∃ n : ℕ, C * q ^ n < ‖(D ^ n) x‖ := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_doubled,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg D)] at h
  exact D.exists_orbit_exceeds_geometric hq h

/-- Spectral instability beyond any prescribed radius is equivalent to faster geometric
growth on a single real physical perturbation. Taking radius one detects instability. -/
lemma spectrum_outside_iff_orbit (D : X →L[ℝ] X) {r : ℝ} (hr : 0 ≤ r) :
    (∃ z ∈ spectrum ℂ (doubled D), r < ‖z‖) ↔
      ∃ q > r, ∃ x : X, ∀ C : ℝ, ∃ n : ℕ, C * q ^ n < ‖(D ^ n) x‖ := by
  rw [← D.lt_gelfandRadius_iff_orbit hr, ← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr,
    ← gelfandRadius_doubled, ← spectrum.spectralRadius_eq_gelfandRadius,
    spectralRadius_eq_of_unital]
  simp only [lt_iSup_iff, exists_prop]
  apply exists_congr
  intro z
  apply and_congr_right'
  change r < ‖z‖ ↔ ENNReal.ofReal r < ‖z‖ₑ
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr]

/-- Baire-generically, one physical perturbation realizes the full spectral radius as
its upper asymptotic growth factor per period. -/
lemma residual_physical_growth (D : X →L[ℝ] X) :
    ∀ᶠ x in residual X, limsup (fun n : ℕ => ‖(D ^ n) x‖ ^ (n : ℝ)⁻¹) atTop =
      (spectralRadius ℂ (doubled D)).toReal := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_doubled,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg D)]
  exact D.residual_limsup_root_norm_pow_apply

end ColdAtoms.DipolarReciprocalSpectrum
