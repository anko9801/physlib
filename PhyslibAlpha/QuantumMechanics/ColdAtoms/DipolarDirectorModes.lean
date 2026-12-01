/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarPolarModes

/-!
# Transverse director modes of a polar spinor

## i. Overview

A real tilt perpendicular to a polar director changes neither spin density nor number
density to first order. Transporting this tilt produces an exact strong solution of the
full variational equation about a stationary polar condensate.

## ii. Key results

- `director_variation` lifts a transverse real spin perturbation to the continuum equation.
- `exists_polar_spin_modes` gives a periodic director and the spin multipliers from the trace.

## iii. Table of contents

- A. Response of a common polar orbital
- B. Transverse solutions
- C. Spin multipliers in the continuum spectrum

## iv. References

- `DipolarZeemanFlow.monodromy_action`.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarDirectorModes

open DipolarEuclidean DipolarKineticHeating DipolarTensor DipolarFloquetResolvent
open DipolarPolarFloquet DipolarPolarModes DipolarZeemanFlow DipolarContinuumFloquet
open MeasureTheory Matrix
open scoped FourierTransform Topology

/-! ## A. Response of a common polar orbital -/

private def polar (p : Wave → ℂ) (a : Cartesian) : Field := fun x i => p x * a i

private lemma polar_spin (p : Wave → ℂ) (a : Cartesian) : spin (polar p a) = 0 :=
  funext fun x => DipolarHarmonicTrap.polar_density p a x

private lemma response (p : Wave → ℂ) (a b : Cartesian) :
    spinResponse (polar p a) (polar p b) = 0 := by
  funext x i
  fin_cases i <;> simp [spinResponse, polar, DipolarSpinor.spinOne, mulVec, dotProduct,
    Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;> ring

private lemma density (p : Wave → ℂ) (a b : Cartesian) (x : Wave) :
    densityResponse (polar p a) (polar p b) x = 2 * ‖p x‖ ^ 2 * (a ⬝ᵥ b) := by
  simp [densityResponse, polar, dotProduct, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private lemma lifted_polar (d : Drive) (hc : Continuous d.zeeman) (μ t : ℝ) (p : Wave → ℂ)
    (a : Cartesian) : lifted d hc a μ p t =
      polar (fun x => phase μ t * p x) (transport d.zeeman hc t a) := by
  funext x i; simp [lifted, polar, coeff]; ring

/-! ## B. Transverse solutions -/

/-- Every transverse real director tilt gives a strong variational solution. The density,
spin-contact and dipolar couplings may all be nonzero. -/
lemma director_variation {d : Drive} {μ : ℝ} {φ : Wave → ℂ} {f : Profile}
    (h : IsStationary d μ φ f) (hc : Continuous d.zeeman) {v w : Cartesian}
    (hv : v ⬝ᵥ v = 1) (hw : v ⬝ᵥ w = 0) (t : ℝ) :
    IsBdGAt d (lifted d hc v μ φ) (lifted d hc w μ φ)
      (fun s i => coeff d hc w μ s i • f) t := by
  have hs (a : Cartesian) : spin (lifted d hc a μ φ t) = 0 := by rw [lifted_polar, polar_spin]
  have hr : spinResponse (lifted d hc v μ φ t) (lifted d hc w μ φ t) = 0 := by
    rw [lifted_polar, lifted_polar, response]
  have hρ (x : Wave) : densityResponse (lifted d hc v μ φ t) (lifted d hc w μ φ t) x = 0 := by
    rw [lifted_polar, lifted_polar, density, transport_dot, hw, mul_zero]
  have hN (x : Wave) : ∑ j, ‖lifted d hc v μ φ t x j‖ ^ 2 = ‖φ x‖ ^ 2 := by
    have hu : ‖phase μ t‖ = 1 := by simp [phase, Complex.norm_exp, Complex.mul_re]
    simp only [lifted, coeff, norm_mul, hu, one_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, ← Finset.sum_mul]
    have he := (transport_dot d.zeeman hc v v t).trans hv
    simpa only [dotProduct, ← sq] using congrArg (fun z : ℝ => z * ‖φ x‖ ^ 2) he |>.trans
      (one_mul _)
  have he i : variation d t (lifted d hc v μ φ t) (lifted d hc w μ φ t) i =
      fun x => coeff d hc w μ t i * scalarForce d φ x + fieldCoeff d hc w μ t i * φ x := by
    funext x
    simp only [variation, frozen, hs, hr, hρ, hN]
    simp [DipolarHarmonicTrap.interactionField, Real.fourier_eq, Real.fourierInv_eq,
      lifted, coeff, fieldCoeff, scalarForce, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨h.coeff_represents hc w t, fun i => ?_, hs _ ▸ regular_zero, hr ▸ regular_zero,
    hs _ ▸ regular_zero, fun i => h.integrable.const_mul _, fun i => ?_⟩
  · rw [he]; exact h.coeff_equation hc w t i
  · rw [he]; exact (h.force_integrable.const_mul _).add (h.integrable.const_mul _)

/-! ## C. Spin multipliers in the continuum spectrum -/

private lemma director_pair (B : ℝ → Cartesian) (hc : Continuous B) {P : ℝ} {v : Cartesian}
    (hfix : transport B hc P v = v) {z : ℂ} (hz : z ∈ spectrum ℂ (monodromy B hc P))
    (h₁ : z ≠ 1) :
    ∃ a b : Cartesian, (a ≠ 0 ∨ b ≠ 0) ∧ v ⬝ᵥ a = 0 ∧ v ⬝ᵥ b = 0 ∧
      transport B hc P a = z.re • a - z.im • b ∧ transport B hc P b = z.im • a + z.re • b := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨w, hw, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero, monodromy_action] at he
  let a : Cartesian := fun i => (w i).re
  let b : Cartesian := fun i => (w i).im
  have ha : transport B hc P a = z.re • a - z.im • b := by
    funext i
    simpa [spinor, a, b, Complex.mul_re] using congrArg Complex.re (congrFun he.symm i)
  have hb : transport B hc P b = z.im • a + z.re • b := by
    funext i
    simpa [spinor, a, b, Complex.mul_im, add_comm] using congrArg Complex.im (congrFun he.symm i)
  have hu := transport_dot B hc v a P
  have hv := transport_dot B hc v b P
  rw [hfix, ha, dotProduct_sub, dotProduct_smul, dotProduct_smul] at hu
  rw [hfix, hb, dotProduct_add, dotProduct_smul, dotProduct_smul] at hv
  let p : ℂ := ⟨v ⬝ᵥ a, v ⬝ᵥ b⟩
  have hh : z * p = 1 * p := by
    rw [one_mul]
    apply Complex.ext
    · simpa only [Complex.mul_re, p, smul_eq_mul] using hu
    · simpa only [Complex.mul_im, p, smul_eq_mul, add_comm] using hv
  have h0 : p = 0 := by
    by_contra hne
    exact h₁ (mul_right_cancel₀ hne hh)
  refine ⟨a, b, ?_, congrArg Complex.re h0, congrArg Complex.im h0, ha, hb⟩
  by_contra! h
  apply hw
  funext i
  exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)

private lemma positive_kinetic {d : Drive} (hc : Continuous d.zeeman) {μ : ℝ} {f : Profile}
    (hf : f ≠ 0) {a : Cartesian} (ha : a ≠ 0) :
    0 < kinetic (fun i => coeff d hc a μ 0 i • f) := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h; exact ha (funext h)
  have hn : coeff d hc a μ 0 i • f ≠ 0 := smul_ne_zero (by simpa [coeff, phase] using hi) hf
  exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖coeff d hc a μ 0 j • f‖) (Finset.mem_univ i))

/-- All spin rotation multipliers occur in the strong continuum point spectrum at an
arbitrary nonzero stationary polar orbital, with arbitrary contact and dipolar couplings. -/
lemma monodromy_subset_pointSpectrum {d : Drive} {μ : ℝ} {φ : Wave → ℂ} {f : Profile}
    (h : IsStationary d μ φ f) (hf : f ≠ 0) (hc : Continuous d.zeeman) {v : Cartesian}
    (hv : v ⬝ᵥ v = 1) {P : ℝ} (hP : 0 < P) (hp : Function.Periodic d.zeeman P)
    (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P) :
    spectrum ℂ (monodromy d.zeeman hc P) ⊆ pointSpectrum d (lifted d hc v μ φ) P (phase μ P) := by
  intro z hz
  obtain ⟨hstrong, hnon, hbg, _⟩ := h.periodic_solution hf hc hv hr
  have hunit : ‖phase μ P‖ = 1 := by simp [phase, Complex.norm_exp, Complex.mul_re]
  by_cases h₁ : z = 1
  · subst z; exact one_mem_pointSpectrum hstrong hP hp hunit hbg hnon
  obtain ⟨a, b, hab, hpa, hpb, ha, hb⟩ :=
    director_pair d.zeeman hc (by simpa using hr 0) hz h₁
  let U := transport d.zeeman hc
  have heA (t : ℝ) : U (t + P) a = z.re • U t a - z.im • U t b := by
    dsimp only [U]
    rw [transport_add_period _ _ hp, ha]
    simp only [← frame_action, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have heB (t : ℝ) : U (t + P) b = z.im • U t a + z.re • U t b := by
    dsimp only [U]
    rw [transport_add_period _ _ hp, hb]
    simp only [← frame_action, Matrix.mulVec_add, Matrix.mulVec_smul]
  let F (w : Cartesian) (t : ℝ) (i : Spin) := coeff d hc w μ t i • f
  refine ⟨F a, F b, hP, hp, hunit, hbg, ⟨_, director_variation h hc hv hpa⟩,
    ⟨_, director_variation h hc hv hpb⟩, ?_, ?_, ?_⟩
  · rcases hab with h | h
    · exact add_pos_of_pos_of_nonneg (positive_kinetic hc hf h)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (positive_kinetic hc hf h)
  · intro t i
    change _ • f = phase μ P • ((z.re : ℂ) • (coeff d hc a μ t i • f) -
      (z.im : ℂ) • (coeff d hc b μ t i • f))
    simp only [smul_smul, ← sub_smul]
    apply congrArg (· • f)
    simp only [coeff, phase, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [show transport d.zeeman hc (t + P) a i = _ from congrFun (heA t) i]
    simp [U]; ring
  · intro t i
    change _ • f = phase μ P • ((z.im : ℂ) • (coeff d hc a μ t i • f) +
      (z.re : ℂ) • (coeff d hc b μ t i • f))
    simp only [smul_smul, ← add_smul]
    apply congrArg (· • f)
    simp only [coeff, phase, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [show transport d.zeeman hc (t + P) b i = _ from congrFun (heB t) i]
    simp [U]; ring

/-- Every continuous periodic drive admits a polar background realizing the spin-one
trace formula inside its continuum point spectrum. -/
lemma exists_polar_spin_modes {d : Drive} {μ : ℝ} {φ : Wave → ℂ} {f : Profile}
    (h : IsStationary d μ φ f) (hf : f ≠ 0) (hc : Continuous d.zeeman)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic d.zeeman P) :
    ∃ v : Cartesian, v ⬝ᵥ v = 1 ∧ Function.Periodic (fun t => transport d.zeeman hc t v) P ∧
      (∀ t, IsStrongAt d (lifted d hc v μ φ) (fun s i => coeff d hc v μ s i • f) t) ∧
      ∀ z : ℂ, z = 1 ∨ z ^ 2 + (1 - (monodromy d.zeeman hc P).trace) * z + 1 = 0 →
        z ∈ pointSpectrum d (lifted d hc v μ φ) P (phase μ P) := by
  obtain ⟨v, hv, hr⟩ := exists_periodic_director d.zeeman hc hp
  exact ⟨v, hv, hr, h.strong hc hv, fun z hz =>
    monodromy_subset_pointSpectrum h hf hc hv hP hp hr ((mem_floquet_spectrum _ _ _ z).mpr hz)⟩

end ColdAtoms.DipolarDirectorModes
