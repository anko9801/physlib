/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarCircularSpectrum

/-!
# Spin-resolved harmonic Floquet spectrum

## i. Overview

In the absence of interactions a spinor perturbation follows the same linear
equation at every background. Hermite propagation and uniform Zeeman transport
act on separate factors of the ordinary amplitude.

## ii. Key results

- `free_variation` constructs continuum perturbations at arbitrary Schwartz backgrounds.
- `spin_coset_essential` puts all spin translates of the trap phase group in the essential spectrum.
- `tune_essential_multiplier` realizes any prescribed unit multiplier at fixed trap frequencies.

## iii. Table of contents

- A. Regularity of Schwartz spin sources
- B. Free variations
- C. Particle multipliers
- D. Spin-resolved essential spectrum

## iv. References

- `DipolarPolarFloquet.IsStationary.coeff_equation`.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarFreeSpinSpectrum

open DipolarEuclidean DipolarKineticHeating DipolarFloquetResolvent DipolarTensor
open DipolarPolarFloquet DipolarPolarModes DipolarHarmonicModes DipolarHarmonicEssential
open DipolarContinuumFloquet DipolarZeemanFlow MeasureTheory Matrix SchwartzMap Filter
open scoped NNReal Topology FourierTransform SchwartzMap ComplexConjugate

local notation "S" => 𝓢(Wave, ℂ)
local notation "Amp" => Wave →₂[(volume : Measure Wave)] ℂ

/-! ## A. Regularity of Schwartz spin sources -/

/-- Every real spin density represented componentwise by Schwartz functions has
an absolutely convergent dipolar Fourier source. -/
lemma regular_of_schwartz {F : Wave → Cartesian} (s : Spin → S)
    (h : ∀ a x, s a x = (F x a : ℂ)) : RegularSource F := by
  have he (i : Spin) : (fun x => (F x i : ℂ)) = ⇑(s i) := funext fun x => (h i x).symm
  refine ⟨fun i => he i ▸ (s i).integrable, fun b => ?_⟩
  have eq : dipoleSource F b = DipolarMixedHeating.spinSymbol s b := by
    funext k
    simp only [dipoleSource, he, fourier_coe, DipolarMixedHeating.spinSymbol]
  exact eq ▸ DipolarMixedHeating.integrable_spinSymbol s b

private def form (A : Matrix Spin Spin ℂ) (u v : Spin → S) : S :=
  ∑ i, smulLeftCLM ℂ (u i |>.postcompCLM Complex.conjCLE.toContinuousLinearMap)
    (∑ j, A i j • v j)

private lemma form_apply (A : Matrix Spin Spin ℂ) (u v : Spin → S) (x : Wave) :
    form A u v x = star (fun i => u i x) ⬝ᵥ (A *ᵥ fun i => v i x) := by
  simp [form, dotProduct, mulVec, smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _),
    postcompCLM_apply, Finset.mul_sum, mul_left_comm]

private def realPart (s : S) : S := (s.postcompCLM Complex.reCLM).postcompCLM Complex.ofRealCLM

lemma regular_spin (u : Spin → S) : RegularSource (spin (fun x i => u i x)) := by
  apply regular_of_schwartz (fun b => realPart (form (DipolarSpinor.spinOne b) u u))
  intro b x
  simp [realPart, postcompCLM_apply, form_apply, spin, DipolarSpinor.spinDensity]

lemma regular_response (u v : Spin → S) :
    RegularSource (spinResponse (fun x i => u i x) (fun x i => v i x)) := by
  apply regular_of_schwartz (fun b => realPart
    (form (DipolarSpinor.spinOne b) v u + form (DipolarSpinor.spinOne b) u v))
  intro b x
  simp [realPart, postcompCLM_apply, form_apply, spinResponse]

/-! ## B. Free variations -/

/-- Any stationary Schwartz orbital and any real spin direction generate a strong
variational solution on an arbitrary spatially Schwartz background when all couplings vanish. -/
lemma free_variation {d : Drive} (h₀ : d.densityContact = 0) (hs : d.spinContact = 0)
    (hg : d.dipole = 0) (u : ℝ → Spin → S) {μ : ℝ} {φ : S} {f : Profile}
    (h : IsStationary d μ φ f) (hc : Continuous d.zeeman) (v : Cartesian) (t : ℝ) :
    IsBdGAt d (fun s x i => u s i x) (lifted d hc v μ φ)
      (fun s i => coeff d hc v μ s i • f) t := by
  let g (i : Spin) := coeff d hc v μ t i • φ
  have he i : variation d t (fun x j => u t j x) (lifted d hc v μ φ t) i =
      fun x => coeff d hc v μ t i * scalarForce d φ x + fieldCoeff d hc v μ t i * φ x := by
    funext x
    simp [variation, frozen, scalarForce, fieldCoeff, lifted, coeff, h₀, hs, hg,
      DipolarHarmonicTrap.interactionField, Real.fourierInv_eq, mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  refine ⟨h.coeff_represents hc v t, fun i => ?_, regular_spin _, regular_response (u t) g,
    regular_spin g, fun i => h.integrable.const_mul _, fun i => ?_⟩
  · rw [he]; exact h.coeff_equation hc v t i
  · rw [he]; exact (h.force_integrable.const_mul _).add (h.integrable.const_mul _)

private lemma scalar_rep (φ : S) (c : ℂ) :
    ⇑(c • amplitude φ) =ᵐ[kineticMeasure] ⇑(c • profile φ) := by
  have lift {p : Wave → Prop} (h : ∀ᵐ k ∂volume, p k) : ∀ᵐ k ∂kineticMeasure, p k :=
    (withDensity_absolutelyContinuous _ _).ae_le h
  filter_upwards [lift (Lp.coeFn_smul c (amplitude φ)), Lp.coeFn_smul c (profile φ),
    lift ((𝓕 φ : S).coeFn_toLp 2 volume), profile_coe φ] with k h₁ h₂ h₃ h₄
  change amplitude φ k = _ at h₃
  simp [h₁, h₂, h₃, h₄]

private lemma transport_rep (d : Drive) (hc : Continuous d.zeeman) (v : Cartesian) (μ t : ℝ)
    (φ : S) (q c : ℂ) :
    Represents ((q * phase μ t * c) • spinAmp (transport d.zeeman hc t v) (amplitude φ))
      (q • fun i => coeff d hc v μ t i • (c • profile φ)) := by
  intro i
  change ⇑((q * phase μ t * c) • ((transport d.zeeman hc t v i : ℂ) • amplitude φ))
    =ᵐ[kineticMeasure] ⇑(q • (coeff d hc v μ t i • (c • profile φ)))
  simp only [smul_smul, coeff]
  convert scalar_rep φ _ using 2
  congr 2
  ring

/-- The actual return on each scalar eigenorbital factors as its phase times the spin
transport, at any Schwartz background and with any endpoint phase correction. -/
lemma return_orbital {d : Drive} (h₀ : d.densityContact = 0) (hs : d.spinContact = 0)
    (hg : d.dipole = 0) (u : ℝ → Spin → S) {P : ℝ} {ζ : ℂ} {D : X →L[ℝ] X}
    (hD : IsReturn d (fun s x i => u s i x) P ζ D) {μ : ℝ} {φ : S}
    (h : IsStationary d μ φ (profile φ)) (hc : Continuous d.zeeman) (v : Cartesian) (c : ℂ) :
    D (c • spinAmp v (amplitude φ)) =
      (conj ζ * phase μ P * c) • spinAmp (transport d.zeeman hc P v) (amplitude φ) := by
  apply Eq.symm
  apply (hD _ _).mp
  apply subset_closure
  refine ⟨lifted d hc v μ (c • φ), fun s i => coeff d hc v μ s i • (c • profile φ),
    fun t _ => free_variation h₀ hs hg u (φ := c • φ) (stationary_smul h₀ h c) hc v t, ?_, ?_⟩
  · simpa [phase] using transport_rep d hc v μ 0 φ 1 c
  · exact transport_rep d hc v μ P φ (conj ζ) c

/-! ## C. Particle multipliers -/

private lemma doubled_particle {D : X →L[ℝ] X} {a b : X} {q : ℂ}
    (h : ∀ c : ℂ, D (c • a) = (q * c) • b) :
    doubled D (a, (0 : X)) = q • (b, (0 : X)) := by
  have h₁ : D a = q • b := by simpa using h 1
  have h₂ : D ((-Complex.I) • a) = (-Complex.I) • (q • b) := by
    rw [h, smul_smul, mul_comm]
  have he := doubled_pack D (a, (-Complex.I) • a)
  simp only [pack_particle, map_smul, h₁, h₂] at he
  apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
  simpa only [Prod.smul_mk, smul_zero] using he

/-- Embed a scalar orbital with an arbitrary complex spin amplitude in the particle sector. -/
def spinParticle (v : Spin → ℂ) : Amp →L[ℂ] Doubled :=
  (ContinuousLinearMap.pi fun i => v i • ContinuousLinearMap.id ℂ Amp).prod 0

private lemma spinParticle_join (a b : Cartesian) (x : Amp) :
    spinParticle (fun i => (a i : ℂ) + (b i : ℂ) * Complex.I) x =
      particle a x + Complex.I • particle b x := by
  apply Prod.ext
  · funext i
    change ((a i : ℂ) + (b i : ℂ) * Complex.I) • x = (a i : ℂ) • x + Complex.I • ((b i : ℂ) • x)
    rw [add_smul, smul_smul, mul_comm (b i : ℂ)]
  · simp [spinParticle, particle]

private lemma spinParticle_smul (c : ℂ) (v : Spin → ℂ) (x : Amp) :
    spinParticle (c • v) x = c • spinParticle v x := by
  apply Prod.ext
  · funext i; exact (mul_smul c (v i) x)
  · simp [spinParticle]

/-- The doubled return on a spin-orbital product evolves its complex spin by the actual
Zeeman monodromy matrix. No boundary condition on the initial spin is required. -/
lemma spinParticle_return {d : Drive} (h₀ : d.densityContact = 0) (hs : d.spinContact = 0)
    (hg : d.dipole = 0) (u : ℝ → Spin → S) {P : ℝ} {ζ : ℂ} {D : X →L[ℝ] X}
    (hD : IsReturn d (fun s x i => u s i x) P ζ D) {μ : ℝ} {φ : S}
    (h : IsStationary d μ φ (profile φ)) (hc : Continuous d.zeeman) (w : Spin → ℂ) :
    doubled D (spinParticle w (amplitude φ)) =
      (conj ζ * phase μ P) • spinParticle (monodromy d.zeeman hc P *ᵥ w) (amplitude φ) := by
  let q := conj ζ * phase μ P
  have hh (v : Cartesian) : doubled D (particle v (amplitude φ)) =
      q • particle (transport _ hc P v) (amplitude φ) :=
    doubled_particle (return_orbital h₀ hs hg u hD h hc v)
  let a : Cartesian := fun i => (w i).re
  let b : Cartesian := fun i => (w i).im
  have he : spinParticle w (amplitude φ) = particle a (amplitude φ) +
      Complex.I • particle b (amplitude φ) := by
    simpa [a, b, Complex.re_add_im] using spinParticle_join a b (amplitude φ)
  rw [he, map_add, map_smul, hh, hh, smul_comm Complex.I q, ← smul_add,
    monodromy_action]
  exact congrArg (q • ·) (spinParticle_join _ _ _).symm

open DipolarLongitudinalSpectrum

private lemma relative (ν μ P : ℝ) : conj (phase μ P) * phase ν P = phase (ν - μ) P := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, map_neg,
    Complex.conj_I, neg_neg, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

/-- Every product of a spin multiplier and a relative oscillator phase is an eigenvalue
with the indicated physical momentum eigenvector. -/
lemma free_particle_eigen {d : Drive} (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (hs : d.spinContact = 0) (hg : d.dipole = 0)
    (u : ℝ → Spin → S) (n m : Spin → ℕ) {P : ℝ} {D : X →L[ℝ] X}
    (hD : IsReturn d (fun s x i => u s i x) P (phase (frequency d h n) P) D)
    (hc : Continuous d.zeeman) {w : Spin → ℂ} {z : ℂ} (hw : monodromy _ hc P *ᵥ w = z • w) :
    let x := spinParticle w (amplitude (packet (oscillator d h) m))
    doubled D x = (z * phase (frequency d h m - frequency d h n) P) • x := by
  intro x
  rw [show x = _ from rfl, spinParticle_return h₀ hs hg u hD (stationary_packet d h h₀ m) hc,
    hw, spinParticle_smul, smul_smul, relative, mul_comm]

private lemma spinParticle_bound {w : Spin → ℂ} (hw : w ≠ 0) :
    ∃ L : ℝ≥0, ∀ x : Amp, ‖x‖ ≤ L * ‖spinParticle w x‖ := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  have hp := norm_pos_iff.mpr hi
  refine ⟨⟨‖w i‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩, fun x => ?_⟩
  change ‖x‖ ≤ ‖w i‖⁻¹ * ‖spinParticle w x‖
  rw [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
  calc
    _ = ‖w i • x‖ := (norm_smul _ _).symm
    _ ≤ ‖(spinParticle w x).1‖ := norm_le_pi_norm (spinParticle w x).1 i
    _ ≤ _ := le_max_left _ _

private lemma spin_eigenvector {B : ℝ → Cartesian} (hc : Continuous B) {P : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (monodromy B hc P)) : ∃ w ≠ 0, monodromy B hc P *ᵥ w = z • w := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨w, hw, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at he
  exact ⟨w, hw, he.symm⟩

/-! ## D. Spin-resolved essential spectrum -/

/-- In a noninteracting trap each spin multiplier translates the entire trap phase
group into the full Fredholm essential spectrum. The inclusion survives every compact
perturbation of the doubled return. -/
lemma spin_coset_essential {d : Drive} (h : ∀ j, 0 < d.trap j)
    (h₀ : d.densityContact = 0) (hs : d.spinContact = 0) (hg : d.dipole = 0)
    (u : ℝ → Spin → S) (n : Spin → ℕ) {P : ℝ} {D : X →L[ℝ] X}
    (hD : IsReturn d (fun s x i => u s i x) P (phase (frequency d h n) P) D)
    (hc : Continuous d.zeeman) {z η : ℂ} (hz : z ∈ spectrum ℂ (monodromy _ hc P))
    (hη : η ∈ phaseSet d P) (K : Doubled →L[ℂ] Doubled) (hK : IsCompactOperator K) :
    ¬ (algebraMap ℂ (Doubled →L[ℂ] Doubled) (z * η) - (doubled D + K)).IsFredholm := by
  obtain ⟨w, hw, he⟩ := spin_eigenvector hc hz
  obtain ⟨L, hL⟩ := spinParticle_bound hw
  refine DiagonalSpectrum.not_isFredholm_of_cluster (amplitude_orthonormal (oscillator d h))
    (spinParticle w) hL (doubled D) _ (fun m => free_particle_eigen h h₀ hs hg u n m hD hc he)
    (frequency d h) ?_ K hK
  exact (relative_phase_cluster d h P n hη).continuousAt_comp
    (continuousAt_const.mul continuousAt_id)

open DipolarCircularSpectrum Real

/-- At fixed unit trap frequencies a resonant circular field can place any chosen
unit multiplier in the essential spectrum even though all the orbital phases are one. -/
lemma tune_essential_multiplier {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ∃ p : ℝ, 0 < p ∧
      let d := resonantDrive p 0 0
      let P := 2 * π
      phaseSet d P = {1} ∧ ∀ (u : ℝ → Spin → S) (n : Spin → ℕ) (D : X →L[ℝ] X),
        IsReturn d (fun s x i => u s i x) P (phase (frequency d (resonant_trap p 0 0) n) P) D →
          ∀ K : Doubled →L[ℂ] Doubled, IsCompactOperator K →
            ¬ (algebraMap ℂ (Doubled →L[ℂ] Doubled) ξ - (doubled D + K)).IsFredholm := by
  obtain ⟨p, hp, he⟩ := tune_spin_multiplier 0 0 hξ
  refine ⟨p, hp, resonant_phaseSet .., fun u n D hD K hK => ?_⟩
  have hone : (1 : ℂ) ∈ phaseSet (resonantDrive p 0 0) (2 * π) := by simp [resonant_phaseSet]
  simpa only [mul_one] using spin_coset_essential (resonant_trap p 0 0) rfl rfl rfl u n hD
    (resonant_continuous p 0 0) he hone K hK

end ColdAtoms.DipolarFreeSpinSpectrum
