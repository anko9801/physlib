/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarPolarFloquet
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarFloquetResolvent
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Longitudinal Floquet modes about an interacting polar condensate

## i. Overview

Spin contact and dipolar forces vanish to first order between two complex orbitals sharing a
real spin director. With zero density coupling, this gives strong Bogoliubov modes of a
nonuniform polar background at the differences of scalar orbital frequencies.

## ii. Key results

- `longitudinal_mode` embeds a scalar trapped eigenmode into the doubled variational equation.
- `longitudinal_spectrum` places each resulting phase in the full bounded return spectrum.

## iii. Table of contents

- A. Longitudinal variations
- B. Relative Floquet phases

## iv. References

None.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarPolarModes

open DipolarEuclidean DipolarTensor DipolarKineticHeating DipolarZeemanFlow DipolarPolarFloquet
open DipolarContinuumFloquet DipolarFloquetResolvent MeasureTheory Matrix
open scoped FourierTransform Topology

/-! ## A. Longitudinal variations -/

private lemma response_zero (a b : Wave → ℂ) (v : Cartesian) :
    spinResponse (fun x i => a x * v i) (fun x i => b x * v i) = 0 := by
  funext x j
  fin_cases j <;> simp [spinResponse, DipolarSpinor.spinOne, mulVec, dotProduct,
    Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;> ring

/-- Any strong solution sharing the background's real director solves its exact longitudinal
variational equation when the density coupling vanishes. The director can vary in time. -/
lemma longitudinal_variation {d : Drive} (h₀ : d.densityContact = 0)
    (v : ℝ → Cartesian) (a b : ℝ → Wave → ℂ) {u : ℝ → Spin → Profile} {t : ℝ}
    (h : IsStrongAt d (fun s x i => b s x * v s i) u t) :
    IsBdGAt d (fun s x i => a s x * v s i) (fun s x i => b s x * v s i) u t := by
  have hpol (f : Wave → ℂ) : spin (fun x i => f x * v t i) = 0 :=
    funext fun x => DipolarHarmonicTrap.polar_density f (v t) x
  have hreg : RegularSource 0 := by
    constructor
    · simp
    · intro j
      change Integrable (fun k => dipoleSource 0 j k)
      simp [dipoleSource, Real.fourier_eq]
  have he i : variation d t (fun x j => a t x * v t j) (fun x j => b t x * v t j) i =
      force d t (fun x j => b t x * v t j) i := by
    funext x
    have hs : DipolarSpinor.spinDensity DipolarSpinor.spinOne
        (fun z : Spin × Wave => b t z.2 * v t z.1) = 0 := hpol _
    simp only [variation, frozen, force, hs, hpol, response_zero, h₀]
    simp [DipolarHarmonicTrap.interactionField, Real.fourier_eq, Real.fourierInv_eq]
  exact ⟨h.represents, by simpa only [he] using h.equation,
    hpol _ ▸ hreg, response_zero .. ▸ hreg, hpol _ ▸ hreg, h.integrable_wave,
    by simpa only [he] using h.integrable_force⟩

/-! ## B. Relative Floquet phases -/

/-- Spatial wave of the scalar orbital in the transported director. -/
def lifted (d : Drive) (hc : Continuous d.zeeman) (v : Cartesian) (μ : ℝ) (φ : Wave → ℂ)
    (t : ℝ) (x : Wave) (i : Spin) := coeff d hc v μ t i * φ x

private lemma stationary_smul {d : Drive} (h₀ : d.densityContact = 0) {μ φ f}
    (h : IsStationary d μ φ f) (z : ℂ) : IsStationary d μ (fun x => z * φ x) (z • f) := by
  have he : scalarForce d (fun x => z * φ x) = fun x => z * scalarForce d φ x := by
    funext x
    simp [scalarForce, h₀]; ring
  have hF (g : Wave → ℂ) (k : Wave) : 𝓕 (fun x => z * g x) k = z * 𝓕 g k :=
    congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ g z) k
  refine ⟨h.integrable.const_mul _, he ▸ h.force_integrable.const_mul _, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul z f, h.represents] with k hu hf
    simp [hu, hf, hF]
  · filter_upwards [Lp.coeFn_smul z f, h.equation] with k hu hf
    rw [hu, he, hF]; change _ * (z * _) = _ * (z * _) + _
    linear_combination z * hf

private lemma bdg {d : Drive} {μ ν φ f} (h : IsStationary d ν φ f)
    (h₀ : d.densityContact = 0) (ψ : Wave → ℂ) (hc : Continuous d.zeeman) {v : Cartesian}
    (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    IsBdGAt d (lifted d hc v μ ψ) (lifted d hc v ν φ) (fun s i => coeff d hc v ν s i • f) t := by
  have hp (ω : ℝ) (g : Wave → ℂ) : lifted d hc v ω g =
      fun s x i => (phase ω s * g x) * (transport d.zeeman hc s v i : ℂ) := by
    funext s x i; simp [lifted, coeff]; ring
  rw [hp, hp]
  apply longitudinal_variation h₀
  rw [← hp]
  exact h.strong hc hv t

/-- The two strong profiles associated to a longitudinal scalar eigenorbital. -/
lemma longitudinal_isMode {d : Drive} (h₀ : d.densityContact = 0)
    {μ ν : ℝ} {φ χ : Wave → ℂ} {f g : Profile} (hμ : IsStationary d μ φ f)
    (hν : IsStationary d ν χ g) (hf : f ≠ 0) (hg : g ≠ 0)
    (hc : Continuous d.zeeman) {v : Cartesian} (hv : v ⬝ᵥ v = 1) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P)
    (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P) :
    IsMode d (lifted d hc v μ φ) P (phase μ P) (phase (ν - μ) P)
      (fun t i => coeff d hc v ν t i • g) (fun t i => coeff d hc v ν t i • ((-Complex.I) • g)) := by
  let α := coeff d hc v ν
  let z := phase (ν - μ) P
  let ζ := phase μ P
  have he : ζ * z = phase ν P := by
    simp only [ζ, z, phase, ← Complex.exp_add, Complex.ofReal_sub]
    congr 1; ring
  have hα (t : ℝ) (i : Spin) : α (t + P) i = (ζ * z) * α t i := by
    rw [he]
    simp only [α, coeff, phase, Complex.ofReal_add, add_mul, Complex.exp_add, hr t]
    ring
  obtain ⟨_, _, hb, _⟩ := hμ.periodic_solution hf hc hv hr
  obtain ⟨_, ⟨i, hi⟩, _, _⟩ := hν.periodic_solution hg hc hv hr
  refine ⟨hP, hp, ?_, hb,
    ⟨_, fun t => bdg hν h₀ φ hc hv t⟩,
    ⟨_, fun t => bdg (stationary_smul h₀ hν (-Complex.I)) h₀ φ hc hv t⟩, ?_, ?_, ?_⟩
  · simp [phase, Complex.norm_exp, Complex.mul_re]
  · have hk : 0 < kinetic (fun i => α 0 i • g) := (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖α 0 j • g‖) (Finset.mem_univ i))
    exact add_pos_of_pos_of_nonneg hk (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro t i
    change α (t+P) i • g = ζ • (((z.re : ℂ) • (α t i • g)) -
      (z.im : ℂ) • (α t i • ((-Complex.I) • g)))
    rw [hα]
    simp only [smul_smul, ← sub_smul]
    apply congrArg (· • g)
    linear_combination (ζ * α t i) * (Complex.re_add_im z).symm
  · intro t i
    change α (t+P) i • ((-Complex.I) • g) = ζ • (((z.im : ℂ) • (α t i • g)) +
      (z.re : ℂ) • (α t i • ((-Complex.I) • g)))
    rw [hα]
    simp only [smul_smul, ← add_smul]
    apply congrArg (· • g)
    linear_combination (-Complex.I * ζ * α t i) * (Complex.re_add_im z).symm -
      (ζ * α t i * (z.im : ℂ)) * Complex.I_sq

/-- Every occupied scalar eigenmode of frequency `ν` yields the relative multiplier
`exp(-i(ν-μ)P)` about a polar orbital of frequency `μ`, including with dipolar interactions. -/
lemma longitudinal_mode {d : Drive} (h₀ : d.densityContact = 0)
    {μ ν : ℝ} {φ χ : Wave → ℂ} {f g : Profile} (hμ : IsStationary d μ φ f)
    (hν : IsStationary d ν χ g) (hf : f ≠ 0) (hg : g ≠ 0)
    (hc : Continuous d.zeeman) {v : Cartesian} (hv : v ⬝ᵥ v = 1) {P : ℝ} (hP : 0 < P)
    (hp : Function.Periodic d.zeeman P)
    (hr : Function.Periodic (fun t => transport d.zeeman hc t v) P) :
    phase (ν - μ) P ∈ pointSpectrum d (lifted d hc v μ φ) P (phase μ P) := by
  exact ⟨_, _, longitudinal_isMode h₀ hμ hν hf hg hc hv hP hp hr⟩

/-- The longitudinal phases are spectral points of the full doubled one-period operator. -/
lemma longitudinal_spectrum {d : Drive} {μ : ℝ} {φ : Wave → ℂ} (hc : Continuous d.zeeman)
    {v : Cartesian} {P : ℝ} {D : X →L[ℝ] X}
    (hD : IsReturn d (lifted d hc v μ φ) P (phase μ P) D) :
    closure (pointSpectrum d (lifted d hc v μ φ) P (phase μ P)) ⊆ spectrum ℂ (doubled D) := by
  apply closure_minimal _ (spectrum.isClosed _)
  rintro z ⟨u, w, hm⟩
  exact spectrum_of_mode hD hm

end ColdAtoms.DipolarPolarModes
