/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarContinuumFloquet
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Nonlinear polar Floquet backgrounds

## i. Overview

A spatially uniform drive transports a real polar director by a rotation. Its fixed
axis gives a relative-periodic strong solution over each stationary scalar orbital,
including orbitals with a nonlinear density interaction in an anisotropic harmonic trap.

## ii. Key results

- `exists_relative_periodic` lifts stationary scalar orbitals at arbitrary drive amplitude.
- `relative_periodic_iff` characterizes return up to phase of a prescribed director.

## iii. Table of contents

- A. Periodic directors
- B. Scalar orbitals in the kinetic energy space
- C. Return of a prescribed stationary condensate

## iv. References

- Y. Kawaguchi and M. Ueda, *Spinor Bose–Einstein condensates*. https://arxiv.org/abs/1001.2072
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarPolarFloquet

open DipolarTensor DipolarEuclidean DipolarZeemanFlow DipolarKineticHeating
open DipolarContinuumFloquet Matrix MeasureTheory
open scoped FourierTransform Topology

/-! ## A. Periodic directors -/

/-- A periodic spatially uniform field admits a unit real director returning at every period. -/
lemma exists_periodic_director (B : ℝ → Cartesian) (hc : Continuous B) {P : ℝ}
    (hp : Function.Periodic B P) : ∃ d : Cartesian, d ⬝ᵥ d = 1 ∧
      Function.Periodic (fun t => transport B hc t d) P := by
  have hz := (mem_floquet_spectrum B hc P 1).mpr (Or.inl rfl)
  rw [spectrum.mem_iff, map_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨z, hz₀, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, monodromy_action] at he
  let a : Cartesian := fun i => (z i).re
  let b : Cartesian := fun i => (z i).im
  have ha : transport B hc P a = a := by
    funext i
    simpa [spinor, a] using congrArg Complex.re (congrFun he.symm i)
  have hb : transport B hc P b = b := by
    funext i
    simpa [spinor, b] using congrArg Complex.im (congrFun he.symm i)
  obtain ⟨v, hv, hfix⟩ : ∃ v : Cartesian, v ≠ 0 ∧ transport B hc P v = v := by
    by_cases h : a = 0
    · refine ⟨b, ?_, hb⟩
      intro h'
      apply hz₀
      funext i
      exact Complex.ext (congrFun h i) (congrFun h' i)
    · exact ⟨a, h, ha⟩
  have hvp : 0 < v ⬝ᵥ v := lt_of_le_of_ne (by
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hv))
  let k := (Real.sqrt (v ⬝ᵥ v))⁻¹
  have hu : (k • v) ⬝ᵥ (k • v) = 1 := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq, k, inv_pow,
      Real.sq_sqrt hvp.le, inv_mul_cancel₀ hvp.ne']
  have hk : transport B hc P (k • v) = k • v := by
    rw [← frame_action, Matrix.mulVec_smul, frame_action, hfix]
  refine ⟨k • v, hu, ?_⟩
  intro t
  exact (transport_add_period B hc hp _ t).trans (congrArg (transport B hc t) hk)

/-! ## B. Scalar orbitals in the kinetic energy space -/

/-- The scalar trap and density-contact force in the same units as the spinor equation. -/
def scalarForce (d : Drive) (φ : Wave → ℂ) (x : Wave) : ℂ :=
  (((∑ j, (d.trap j * x j) ^ 2) / 2 + d.densityContact * ‖φ x‖ ^ 2 : ℝ) : ℂ) * φ x

/-- A scalar stationary condensate in the Fourier kinetic-energy space. -/
structure IsStationary (d : Drive) (μ : ℝ) (φ : Wave → ℂ) (f : Profile) : Prop where
  integrable : Integrable φ
  force_integrable : Integrable (scalarForce d φ)
  represents : ⇑f =ᵐ[kineticMeasure] 𝓕 φ
  equation : ∀ᵐ k ∂kineticMeasure, (μ : ℂ) * f k =
    (dispersion k : ℝ) * f k + 𝓕 (scalarForce d φ) k

/-- Scalar dynamical phase in angular-frequency units. -/
def phase (μ t : ℝ) := Complex.exp ((t : ℂ) * (-Complex.I * μ))

private lemma phase_unit (μ t : ℝ) : ‖phase μ t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma phase_add (μ s t : ℝ) : phase μ (s + t) = phase μ s * phase μ t := by
  simp [phase, add_mul, Complex.exp_add, mul_comm]

/-- Spin amplitude multiplying the common stationary orbital. -/
def coeff (d : Drive) (hc : Continuous d.zeeman) (v : Cartesian) (μ t : ℝ) (i : Spin) :=
  phase μ t * (transport d.zeeman hc t v i : ℂ)

/-- Zeeman force on the transported spin coefficient of a scalar orbital. -/
def fieldCoeff (d : Drive) (hc : Continuous d.zeeman) (v : Cartesian)
    (μ t : ℝ) (i : Spin) := phase μ t * (DipolarSpinor.fieldCoupling DipolarSpinor.spinOne
      (d.zeeman t) *ᵥ (fun j => (transport d.zeeman hc t v j : ℂ))) i

private lemma coeff_deriv (d : Drive) (hc : Continuous d.zeeman) (v : Cartesian) (μ t : ℝ)
    (i : Spin) : HasDerivAt (fun s => coeff d hc v μ s i)
      (-Complex.I * (μ * coeff d hc v μ t i + fieldCoeff d hc v μ t i)) t := by
  have hp : HasDerivAt (phase μ) (phase μ t * (-Complex.I * μ)) t :=
    ((Complex.ofReal_hasDerivAt.mul_const _).cexp).congr_deriv (by simp [phase])
  have hv := (hasDerivAt_pi.mp (transport_deriv d.zeeman hc v t) i).ofReal_comp
  apply (hp.mul hv).congr_deriv
  have he := generator (d.zeeman t) (transport d.zeeman hc t v) 0 i
  simp only [map_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero] at he
  rw [he]
  unfold coeff fieldCoeff
  ring

private lemma spin_zero (d : Drive) (hc : Continuous d.zeeman) (v : Cartesian)
    (φ : Wave → ℂ) (μ t : ℝ) : DipolarSpinor.spinDensity DipolarSpinor.spinOne
      (fun q : Spin × Wave => coeff d hc v μ t q.1 * φ q.2) = 0 := by
  funext y
  have h (x : Wave) (j : Spin) : coeff d hc v μ t j * φ x =
      phase μ t * φ x * (transport d.zeeman hc t v j : ℂ) := by unfold coeff; ring
  simp_rw [h]
  exact DipolarHarmonicTrap.polar_density (fun x => phase μ t * φ x) _ y

private lemma force_coeff (d : Drive) (hc : Continuous d.zeeman) {v : Cartesian}
    (hv : v ⬝ᵥ v = 1) (φ : Wave → ℂ) (μ t : ℝ) (i : Spin) :
    force d t (fun x j => coeff d hc v μ t j * φ x) i = fun x =>
      coeff d hc v μ t i * scalarForce d φ x + fieldCoeff d hc v μ t i * φ x := by
  let w := transport d.zeeman hc t v
  have hw : ∑ j, w j ^ 2 = 1 := by simpa [dotProduct, sq, w, transport_dot] using
    (transport_dot d.zeeman hc v v t).trans hv
  have hpolar (x : Wave) (j : Spin) : coeff d hc v μ t j * φ x =
      (phase μ t * φ x) * (w j : ℂ) := by unfold coeff; ring
  funext x
  simp only [force, spin_zero]
  simp only [hpolar]
  have hn : ∑ j, ‖(phase μ t * φ x) * (w j : ℂ)‖ ^ 2 = ‖φ x‖ ^ 2 := by
    simp_rw [norm_mul, phase_unit, one_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, hw, mul_one]
  rw [hn]
  simp [DipolarHarmonicTrap.interactionField, Real.fourier_eq, Real.fourierInv_eq,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, coeff, scalarForce, fieldCoeff, w]
  ring

private lemma fourier_sum (a b : ℂ) {f g : Wave → ℂ} (hf : Integrable f) (hg : Integrable g)
    (k : Wave) : 𝓕 (fun x => a * f x + b * g x) k = a * 𝓕 f k + b * 𝓕 g k := by
  have hs (z : ℂ) (h : Wave → ℂ) : 𝓕 (fun x => z * h x) k = z * 𝓕 h k :=
    congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ h z) k
  rw [← hs, ← hs]
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, mul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff k).mpr (hf.const_mul a))
    ((Real.fourierIntegral_convergent_iff k).mpr (hg.const_mul b))

lemma IsStationary.coeff_represents {d : Drive} {μ : ℝ} {φ : Wave → ℂ} {f : Profile}
    (h : IsStationary d μ φ f) (hc : Continuous d.zeeman) (v : Cartesian) (t : ℝ) (i : Spin) :
    ⇑(coeff d hc v μ t i • f) =ᵐ[kineticMeasure] 𝓕 (fun x => coeff d hc v μ t i * φ x) := by
  filter_upwards [Lp.coeFn_smul (coeff d hc v μ t i) f, h.represents] with k hk hk'
  exact (hk.trans (congrArg (coeff d hc v μ t i * ·) hk')).trans
    (congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ φ _) k).symm

/-- Fourier evolution of a stationary orbital with any real director amplitude. -/
lemma IsStationary.coeff_equation {d : Drive} {μ : ℝ} {φ : Wave → ℂ} {f : Profile}
    (h : IsStationary d μ φ f) (hc : Continuous d.zeeman) (v : Cartesian) (t : ℝ) (i : Spin) :
    ∃ y : Profile, HasDerivAt (fun s => coeff d hc v μ s i • f) y t ∧
      ⇑y =ᵐ[kineticMeasure] fun k => -Complex.I *
        ((dispersion k : ℝ) * (coeff d hc v μ t i • f) k +
          𝓕 (fun x => coeff d hc v μ t i * scalarForce d φ x +
            fieldCoeff d hc v μ t i * φ x) k) := by
  let a := coeff d hc v μ t i
  let b := fieldCoeff d hc v μ t i
  refine ⟨(-Complex.I * (μ * a + b)) • f, (coeff_deriv d hc v μ t i).smul_const f, ?_⟩
  filter_upwards [Lp.coeFn_smul (-Complex.I * (μ * a + b)) f, Lp.coeFn_smul a f,
    h.represents, h.equation] with k hk hk' hf he
  change _ = -Complex.I * ((dispersion k : ℝ) * (a • f) k + _)
  rw [hk, hk', fourier_sum _ _ h.force_integrable h.integrable]
  change (-Complex.I * (μ * a + b)) * f k =
    -Complex.I * ((dispersion k : ℝ) * (a * f k) + (a * _ + b * _))
  rw [← hf]
  linear_combination -Complex.I * a * he

/-- Lift a nonlinear stationary orbital to a global strong solution for any transported
unit director. The three-dimensional Fourier dipolar force is evaluated on the whole field. -/
lemma IsStationary.strong {d : Drive} {μ : ℝ} {φ : Wave → ℂ} {f : Profile}
    (h : IsStationary d μ φ f) (hc : Continuous d.zeeman) {v : Cartesian} (hv : v ⬝ᵥ v = 1)
    (t : ℝ) :
    IsStrongAt d (fun s x i => coeff d hc v μ s i * φ x)
      (fun s i => coeff d hc v μ s i • f) t := by
  constructor
  · intro i; exact h.integrable.const_mul _
  · intro i
    rw [force_coeff d hc hv]
    exact (h.force_integrable.const_mul _).add (h.integrable.const_mul _)
  · intro b
    simp [spin_zero]
  · intro b
    simp [spin_zero, Real.fourier_eq]
  · exact h.coeff_represents hc v t
  · intro i
    rw [force_coeff d hc hv]
    exact h.coeff_equation hc v t i

/-- The lifting formulas preserve the pointwise density and the scalar relative period
whenever the chosen unit director returns after one period. -/
lemma IsStationary.periodic_solution {d : Drive} {μ : ℝ} {φ : Wave → ℂ} {f : Profile}
    (h : IsStationary d μ φ f) (hf : f ≠ 0) (hc : Continuous d.zeeman) {P : ℝ} {v : Cartesian}
    (hv : v ⬝ᵥ v = 1) (hpv : Function.Periodic (fun t => transport d.zeeman hc t v) P) :
    let a := coeff d hc v μ
    (∀ t, IsStrongAt d (fun s x i => a s i * φ x) (fun s i => a s i • f) t) ∧
      (∃ i, a 0 i • f ≠ 0) ∧ (∀ t x i, a (t + P) i * φ x = phase μ P * (a t i * φ x)) ∧
      ∀ t x, ∑ i, ‖a t i * φ x‖ ^ 2 = ‖φ x‖ ^ 2 := by
  refine ⟨h.strong hc hv, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hh
      simp [dotProduct, hh] at hv
    exact ⟨i, smul_ne_zero (by simpa [coeff, phase] using hi) hf⟩
  · intro t x i
    simp only [coeff, hpv t, phase_add]
    ring
  · intro t x
    simp only [coeff, norm_mul, phase_unit, one_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
    change (∑ i, (transport d.zeeman hc t v i) ^ 2) * _ = _
    have he := (transport_dot d.zeeman hc v v t).trans hv
    simpa only [dotProduct, ← sq] using (congrArg (fun z : ℝ => z * ‖φ x‖ ^ 2) he).trans
      (one_mul _)

/-- A nonzero stationary scalar condensate supports a global relative-periodic solution
of the full driven equation with the original spatial density, for arbitrary drive amplitude. -/
lemma exists_relative_periodic {d : Drive} {μ : ℝ} {φ : Wave → ℂ} {f : Profile}
    (h : IsStationary d μ φ f) (hf : f ≠ 0) (hc : Continuous d.zeeman) {P : ℝ}
    (hp : Function.Periodic d.zeeman P) :
    ∃ (ψ : ℝ → Field) (u : ℝ → Spin → Profile),
      (∀ t, IsStrongAt d ψ u t) ∧ (∃ i, u 0 i ≠ 0) ∧
      (∀ t x i, ψ (t + P) x i = Complex.exp ((P : ℂ) * (-Complex.I * μ)) * ψ t x i) ∧
      ∀ t x, ∑ i, ‖ψ t x i‖ ^ 2 = ‖φ x‖ ^ 2 := by
  obtain ⟨v, hv, hpv⟩ := exists_periodic_director d.zeeman hc hp
  exact ⟨_, _, h.periodic_solution hf hc hv hpv⟩

/-! ## C. Return of a prescribed stationary condensate -/

/-- A nonzero real family and its scalar multiple can both be real only for a real
multiplier. For a unit complex multiplier the only possibilities are the two signs. -/
private lemma real_line_phase {ι : Type*} {u w : ι → ℝ} {z : ℂ} (hu : u ≠ 0)
    (hz : ‖z‖ = 1) (h : ∀ i, (w i : ℂ) = z * (u i : ℂ)) :
    (w = u ∧ z = 1) ∨ (w = -u ∧ z = -1) := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by simpa [funext_iff] using hu
  have him : z.im = 0 := by
    have := congrArg Complex.im (h i)
    simpa [Complex.mul_im, hi] using this.symm
  have he : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  have hr : |z.re| = 1 := by
    calc |z.re| = ‖(z.re : ℂ)‖ := by simp
         _ = 1 := (congrArg norm he).symm.trans hz
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hr with hr | hr
  · have hz' : z = 1 := by rw [he, hr]; norm_num
    exact Or.inl ⟨funext fun j => by simpa [hz'] using congrArg Complex.re (h j), hz'⟩
  · have hz' : z = -1 := by rw [he, hr]; norm_num
    exact Or.inr ⟨funext fun j => by simpa [hz'] using congrArg Complex.re (h j), hz'⟩

/-- Necessary and sufficient resonance condition at an arbitrary prescribed polar director.
A director reversal contributes an extra minus sign to the scalar orbital phase. -/
lemma relative_periodic_iff {d : Drive} (hc : Continuous d.zeeman) {P : ℝ}
    (hp : Function.Periodic d.zeeman P) {v : Cartesian} (hv : v ≠ 0)
    {φ : Wave → ℂ} (hφ : ∃ x, φ x ≠ 0) (μ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (∀ t x i, coeff d hc v μ (t + P) i * φ x = ζ * (coeff d hc v μ t i * φ x)) ↔
      (transport d.zeeman hc P v = v ∧ ζ = phase μ P) ∨
      (transport d.zeeman hc P v = -v ∧ ζ = -phase μ P) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hφ
    let p := phase μ P
    have hp₀ : p ≠ 0 := Complex.exp_ne_zero _
    have he (i : Spin) : (transport d.zeeman hc P v i : ℂ) = (ζ / p) * (v i : ℂ) := by
      have ha := h 0 x i
      simp only [zero_add, coeff, transport_zero, show phase μ 0 = 1 by simp [phase], one_mul,
        ← mul_assoc] at ha
      have hb : p * (transport d.zeeman hc P v i : ℂ) = ζ * (v i : ℂ) :=
        mul_right_cancel₀ hx ha
      field_simp
      linear_combination hb
    have hz : ‖ζ / p‖ = 1 := by rw [norm_div, hζ, phase_unit, div_one]
    rcases real_line_phase hv hz he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, by simpa using (div_eq_iff hp₀).mp h₂⟩
    · exact Or.inr ⟨h₁, by simpa using (div_eq_iff hp₀).mp h₂⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) t x i
    · rw [coeff, phase_add, transport_add_period _ hc hp, h]
      unfold coeff
      ring
    · have hn : transport d.zeeman hc t (-v) = -(transport d.zeeman hc t v) := by
        rw [← frame_action, Matrix.mulVec_neg, frame_action]
      rw [coeff, phase_add, transport_add_period _ hc hp, h, hn]
      simp only [Pi.neg_apply, Complex.ofReal_neg, coeff]
      ring

/-- A drive reversed in sign and time about the midpoint retraces each director and
has identity return, even when fields at different times do not commute. -/
lemma transport_reflected_period (B : ℝ → Cartesian) (hc : Continuous B) {P : ℝ}
    (h : ∀ s, B (P - s) = -B s) (v : Cartesian) : transport B hc P v = v := by
  let a := P / 2
  let u := fun s => transport B hc s v
  have hd (s : ℝ) : HasDerivAt u (crossProduct (B s) (u s)) s := transport_deriv B hc v s
  have he : (fun t => u (a - t)) = (fun t => u (a + t)) := by
    apply precession_unique (B := fun t => B (a + t))
    · intro t
      have hf : B (a - t) = -B (a + t) := by convert h (a + t) using 2; dsimp [a]; ring
      have ht : HasDerivAt (fun s : ℝ => a - s) (-1) t := by
        simpa [Pi.sub_def] using! (hasDerivAt_const t a).sub (hasDerivAt_id t)
      simpa [hf, Function.comp_def] using (hd (a - t)).scomp t ht
    · intro t
      simpa [add_comm] using (hd (t + a)).comp_add_const t a
    · simp
  have ht := congrFun he a
  simpa [u, a, add_halves] using ht.symm

end ColdAtoms.DipolarPolarFloquet
