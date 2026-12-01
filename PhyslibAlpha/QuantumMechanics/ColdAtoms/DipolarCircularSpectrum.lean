/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarDirectorModes
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarLongitudinalSpectrum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Spin multipliers of a rotating field

## i. Overview

A differentiable axial change of frame transforms the exact spin propagator at every
time. When the effective field in this frame has fixed direction, only its integrated
signed strength enters the one-cycle spin spectrum.

## ii. Key results

- `rotating_solution` transports any precession solution through a moving axial frame.
- `spectrum_field` computes the spin spectrum for a fixed effective axis with variable strength.
- `polar_circular_modes` lifts all three exact circular-drive multipliers to continuum modes.
- `tune_continuum_multiplier` realizes any unit multiplier with the same trap and couplings.

## iii. Table of contents

- A. Change of frame
- B. Fixed effective direction
- C. Continuum spin modes
- D. Tuning a multiplier at fixed trap frequencies

## iv. References

- `DipolarZeemanFlow.precession_unique`.
- H.-J. Schmidt, *On the geometry of the classical Rabi problem*, arXiv:1910.02444.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarCircularSpectrum

open DipolarUniformSpinStability DipolarRotatingField DipolarZeemanFlow DipolarSpinor
open DipolarTensor DipolarKineticHeating DipolarEuclidean DipolarPolarFloquet DipolarDirectorModes
open DipolarPolarModes DipolarFloquetResolvent
open DipolarLongitudinalSpectrum DipolarHarmonicModes DipolarContinuumFloquet Real Matrix

/-! ## A. Change of frame -/

private lemma rotate_cross (θ : ℝ) (x y : Cartesian) :
    rotate θ (crossProduct x y) = crossProduct (rotate θ x) (rotate θ y) := by
  have hs : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  funext i
  fin_cases i <;> simp [rotate, crossProduct] <;> ring_nf
  rw [hs]
  ring

/-- Precession in an arbitrary differentiable axial frame, with its inertial field. -/
lemma rotating_solution {θ : ℝ → ℝ} {m : ℝ → Cartesian} {b : Cartesian} {t ω : ℝ}
    (hθ : HasDerivAt θ ω t) (hm : HasDerivAt m (crossProduct b (m t)) t) :
    HasDerivAt (fun s => rotate (θ s) (m s))
      (crossProduct (ω • axis + rotate (θ t) b) (rotate (θ t) (m t))) t := by
  simpa only [rotate_cross, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    hasDerivAt_rotate hθ hm

/-! ## B. Fixed effective direction -/

/-- Rotation about the second axis, with sine `a` and cosine `b`. -/
def tilt (a b : ℝ) (v : Cartesian) : Cartesian :=
  ![b * v 0 + a * v 2, v 1, -a * v 0 + b * v 2]

private lemma untilt (a b : ℝ) (hu : a ^ 2 + b ^ 2 = 1) (v : Cartesian) :
    tilt a b (tilt (-a) b v) = v := by
  funext i
  fin_cases i <;> simp [tilt]
  · linear_combination v 0 * hu
  · linear_combination v 2 * hu

private lemma tilt_solution {r : ℝ → ℝ} {t ρ : ℝ} (hr : HasDerivAt r ρ t)
    (a b : ℝ) (hu : a ^ 2 + b ^ 2 = 1) (v : Cartesian) :
    HasDerivAt (fun s => tilt a b (rotate (r s) v))
      (crossProduct ![ρ * a, 0, ρ * b] (tilt a b (rotate (r t) v))) t := by
  have h := hasDerivAt_pi.mp (hasDerivAt_rotate hr (hasDerivAt_const t v))
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((h 0).const_mul b).add ((h 2).const_mul a) using 1
    · rfl
    · simp [tilt, rotate, axis, crossProduct]; ring
  · convert h 1 using 1
    · rfl
    · simp [tilt, rotate, axis, crossProduct]
      linear_combination (ρ * (cos (r t) * v 0 - sin (r t) * v 1)) * hu
  · convert ((h 0).const_mul (-a)).add ((h 2).const_mul b) using 1
    · rfl
    · simp [tilt, rotate, axis, crossProduct]; ring

/-- Laboratory field obtained from an effective axis `(a,0,b)` of signed strength `ρ`
in a frame of angle `θ` and angular speed `ω`. -/
def field (a b θ ω ρ : ℝ) : Cartesian := ω • axis + rotate θ ![ρ * a, 0, ρ * b]

private lemma rotate_id (v : Cartesian) : rotate 0 v = v := by
  funext i
  fin_cases i <;> simp [rotate]

/-- The exact propagator for arbitrary differentiable frame and accumulated effective angles. -/
lemma transport_field {θ r ω ρ : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hr : ∀ t, HasDerivAt r (ρ t) t) (hθ₀ : θ 0 = 0) (hr₀ : r 0 = 0)
    (a b : ℝ) (hu : a ^ 2 + b ^ 2 = 1)
    (hc : Continuous fun t => field a b (θ t) (ω t) (ρ t)) (t : ℝ) (v : Cartesian) :
    transport _ hc t v = rotate (θ t) (tilt a b (rotate (r t) (tilt (-a) b v))) := by
  apply congrFun (f := fun s => transport _ hc s v)
    (g := fun s => rotate (θ s) (tilt a b (rotate (r s) (tilt (-a) b v)))) _ t
  apply precession_unique (transport_deriv _ hc v)
  · intro s
    exact rotating_solution (hθ s) (tilt_solution (hr s) a b hu _)
  · simp [hθ₀, hr₀, rotate_id, untilt a b hu]

private lemma rotate_winding (k : ℤ) (v : Cartesian) : rotate (k * (2 * π)) v = v := by
  funext i
  have hs : sin (k * (2 * π)) = 0 := by simpa using sin_add_int_mul_two_pi 0 k
  fin_cases i <;> simp [rotate, cos_int_mul_two_pi, hs]

/-- A closed frame with accumulated effective angle `α` gives the spin-one trace
`1 + 2 cos α` at the observation time. -/
lemma trace_of_transport {B : ℝ → Cartesian} (hc : Continuous B) {P a b α : ℝ}
    (hu : a ^ 2 + b ^ 2 = 1)
    (h : ∀ v, transport B hc P v = tilt a b (rotate α (tilt (-a) b v))) :
    (monodromy B hc P).trace = ((1 + 2 * cos α : ℝ) : ℂ) := by
  simp [monodromy, Matrix.trace, frame, Fin.sum_univ_three, h, tilt, rotate, Pi.single_apply]
  have hh := congrArg (fun x : ℝ => (x : ℂ)) hu
  push_cast at hh
  linear_combination (1 + Complex.cos α) * hh

/-- The complete spin spectrum after any integer winding of the moving frame. -/
lemma spectrum_field {θ r ω ρ : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hr : ∀ t, HasDerivAt r (ρ t) t) (hθ₀ : θ 0 = 0) (hr₀ : r 0 = 0)
    (a b : ℝ) (hu : a ^ 2 + b ^ 2 = 1) (hc : Continuous fun t => field a b (θ t) (ω t) (ρ t))
    {P : ℝ} {k : ℤ} (hP : θ P = k * (2 * π)) (z : ℂ) :
    z ∈ spectrum ℂ (monodromy _ hc P) ↔
      z = 1 ∨ z = Complex.exp (r P * Complex.I) ∨ z = Complex.exp (-(r P * Complex.I)) := by
  have ht := trace_of_transport hc hu (fun v => by
    rw [transport_field hθ hr hθ₀ hr₀ a b hu hc P v, hP, rotate_winding])
  rw [mem_floquet_spectrum, ht]
  apply or_congr_right
  let x : ℂ := r P * Complex.I
  have hprod : Complex.exp x * Complex.exp (-x) = 1 := by rw [← Complex.exp_add]; simp
  have hsum : Complex.exp x + Complex.exp (-x) = 2 * (cos (r P) : ℂ) := by
    simp only [x, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  have hfactor : z ^ 2 + (1 - ((1 + 2 * cos (r P) : ℝ) : ℂ)) * z + 1 =
      (z - Complex.exp x) * (z - Complex.exp (-x)) := by
    push_cast
    push_cast at hsum
    linear_combination z * hsum - hprod
  rw [hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Effective angular frequency, including zero transverse field and zero detuning. -/
def effectiveFrequency (p z ω : ℝ) : ℝ := √(p ^ 2 + (z - ω) ^ 2)

private lemma effective_axis (p z ω : ℝ) :
    ∃ a b, a ^ 2 + b ^ 2 = 1 ∧ effectiveFrequency p z ω * a = p ∧
      effectiveFrequency p z ω * b = z - ω := by
  let R := effectiveFrequency p z ω
  have hs : R ^ 2 = p ^ 2 + (z - ω) ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h : R = 0
  · rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
    exact ⟨0, 1, by norm_num, by change R * 0 = p; nlinarith [sq_nonneg (z - ω)],
      by change R * 1 = z - ω; nlinarith [sq_nonneg p]⟩
  · refine ⟨p / R, (z - ω) / R, ?_, ?_, ?_⟩
    · field_simp
      nlinarith
    · change R * (p / R) = p
      field_simp
    · change R * ((z - ω) / R) = z - ω
      field_simp

private lemma monodromy_congr {B C : ℝ → Cartesian} (h : B = C) {hc : Continuous B}
    {hc' : Continuous C} (P : ℝ) : monodromy B hc P = monodromy C hc' P := by
  subst C
  rfl

/-- Exact monodromy spectrum for all amplitudes and detunings of a circular drive. -/
lemma spectrum_circular (p z ω : ℝ) (hc : Continuous fun t => orbit p z (ω * t))
    {P : ℝ} {k : ℤ} (hw : ω * P = k * (2 * π)) (ξ : ℂ) :
    let α := effectiveFrequency p z ω * P
    ξ ∈ spectrum ℂ (monodromy _ hc P) ↔
      ξ = 1 ∨ ξ = Complex.exp (α * Complex.I) ∨ ξ = Complex.exp (-(α * Complex.I)) := by
  obtain ⟨a, b, hu, ha, hb⟩ := effective_axis p z ω
  let R := effectiveFrequency p z ω
  have hB : (fun t : ℝ => field a b (ω * t) ω R) = fun t => orbit p z (ω * t) := by
    funext t i
    fin_cases i <;> simp [field, orbit, rotate, axis, R, ha, hb] <;> ring
  have hc' : Continuous fun t : ℝ => field a b (ω * t) ω R := hB.symm ▸ hc
  have hd (c t : ℝ) : HasDerivAt (fun s => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  rw [← monodromy_congr (hc := hc') hB P]
  exact spectrum_field (hd ω) (hd R) (mul_zero _) (mul_zero _) a b hu hc' hw ξ

/-- A full winding of the circular laboratory field is a period. -/
lemma periodic_orbit (p z ω : ℝ) {P : ℝ} {k : ℤ} (hw : ω * P = k * (2 * π)) :
    Function.Periodic (fun t => orbit p z (ω * t)) P := by
  intro t
  simp only [mul_add, hw, orbit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-! ## C. Continuum spin modes -/

/-- Every nonzero stationary scalar orbital realizes the three explicit circular-drive
multipliers in the strong continuum point spectrum, with unrestricted couplings. -/
lemma polar_circular_modes {d : Drive} {μ : ℝ} {φ : Wave → ℂ} {f : Profile}
    (h : IsStationary d μ φ f) (hf : f ≠ 0) (hc : Continuous d.zeeman) {p z ω P : ℝ}
    (hB : d.zeeman = fun t => orbit p z (ω * t)) (hP : 0 < P) {k : ℤ}
    (hw : ω * P = k * (2 * π)) :
    let α := effectiveFrequency p z ω * P
    ∃ v : Cartesian, v ⬝ᵥ v = 1 ∧ Function.Periodic (fun t => transport d.zeeman hc t v) P ∧
      (∀ t, IsStrongAt d (lifted d hc v μ φ) (fun s i => coeff d hc v μ s i • f) t) ∧
      ∀ ξ : ℂ, ξ = 1 ∨ ξ = Complex.exp (α * Complex.I) ∨ ξ = Complex.exp (-(α * Complex.I)) →
        ξ ∈ pointSpectrum d (lifted d hc v μ φ) P (phase μ P) := by
  have hp : Function.Periodic d.zeeman P := hB ▸ periodic_orbit p z ω hw
  obtain ⟨v, hv, hr⟩ := exists_periodic_director _ hc hp
  refine ⟨v, hv, hr, h.strong hc hv, fun ξ hξ => ?_⟩
  apply monodromy_subset_pointSpectrum h hf hc hv hP hp hr
  have hm := (spectrum_circular p z ω (hB ▸ hc) hw ξ).mpr hξ
  rwa [monodromy_congr (hc := hc) (hc' := hB ▸ hc) hB P]

/-- A trap making an integer number of turns on every axis has trivial phase group. -/
lemma phaseSet_eq_one {d : Drive} {P : ℝ}
    (h : ∀ j, (DipolarHarmonicPhases.turns (d.trap j) P : AddCircle (1 : ℝ)) = 0) :
    phaseSet d P = {1} := by
  unfold phaseSet
  rw [show AddSubgroup.closure (Set.range fun j =>
      (DipolarHarmonicPhases.turns (d.trap j) P : AddCircle (1 : ℝ))) = ⊥ from
    AddSubgroup.closure_eq_bot_iff.mpr (by rintro _ ⟨i, rfl⟩; exact h i),
    AddSubgroup.coe_topologicalClosure_bot]
  simp

/-! ## D. Tuning a multiplier at fixed trap frequencies -/

/-- Unit isotropic trap and resonant circular field. Only its transverse amplitude `p`
is varied when tuning a multiplier; the contact spin and dipolar strengths are fixed. -/
def resonantDrive (p c g : ℝ) : Drive :=
  ⟨fun _ => 1, fun t => orbit p 1 t, 0, c, g⟩

lemma resonant_continuous (p c g : ℝ) : Continuous (resonantDrive p c g).zeeman := by
  change Continuous (fun t : ℝ => orbit p 1 t)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [orbit] <;> fun_prop

/-- The spin monodromy at unit circular resonance, including vanishing transverse field. -/
lemma resonant_spin_spectrum (p c g : ℝ) (ξ : ℂ) :
    ξ ∈ spectrum ℂ (monodromy _ (resonant_continuous p c g) (2 * π)) ↔ ξ = 1 ∨
      ξ = Complex.exp ((|p| * (2 * π) : ℝ) * Complex.I) ∨
      ξ = Complex.exp (-((|p| * (2 * π) : ℝ) * Complex.I)) := by
  have hB : (resonantDrive p c g).zeeman = fun t => orbit p 1 (1 * t) := by
    simp [resonantDrive]
  rw [monodromy_congr (hc := resonant_continuous p c g) (hc' := hB ▸ resonant_continuous p c g) hB]
  have hR : effectiveFrequency p 1 1 = |p| := by simp [effectiveFrequency, sqrt_sq_eq_abs]
  simpa only [hR] using spectrum_circular p 1 1 (hB ▸ resonant_continuous p c g)
    (P := 2 * π) (k := 1) (by simp) ξ

lemma resonant_periodic (p c g : ℝ) : Function.Periodic (resonantDrive p c g).zeeman (2 * π) := by
  simpa [resonantDrive] using periodic_orbit p 1 1 (P := 2 * π) (k := 1) (by simp)

lemma resonant_trap (p c g : ℝ) (j : Spin) : 0 < (resonantDrive p c g).trap j := zero_lt_one

lemma resonant_phaseSet (p c g : ℝ) : phaseSet (resonantDrive p c g) (2 * π) = {1} := by
  apply phaseSet_eq_one
  intro j
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨-1, ?_⟩
  change (-1 : ℤ) • (1 : ℝ) = -(2 * π) * 1 / (2 * π)
  simp [Real.pi_ne_zero]

private lemma tune_phase {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ∃ p : ℝ, 0 < p ∧ Complex.exp ((effectiveFrequency p 1 1 * (2 * π) : ℝ) * Complex.I) = ξ := by
  let p := (ξ.arg + 2 * π) / (2 * π)
  have hp : 0 < p := div_pos (by linarith [Complex.neg_pi_lt_arg ξ, Real.pi_pos]) (by positivity)
  refine ⟨p, hp, ?_⟩
  have hR : effectiveFrequency p 1 1 = p := by simp [effectiveFrequency, Real.sqrt_sq hp.le]
  have hangle : p * (2 * π) = ξ.arg + 2 * π := by
    dsimp [p]
    field_simp
  rw [hR, hangle]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simpa [hξ] using Complex.norm_mul_exp_arg_mul_I ξ

/-- Choose the transverse field so the spin monodromy has the prescribed multiplier. -/
lemma tune_spin_multiplier (c g : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ∃ p : ℝ, 0 < p ∧ ξ ∈ spectrum ℂ (monodromy _ (resonant_continuous p c g) (2 * π)) := by
  obtain ⟨p, hp, he⟩ := tune_phase hξ
  have hB : (resonantDrive p c g).zeeman = fun t => orbit p 1 (1 * t) := by simp [resonantDrive]
  have hc := resonant_continuous p c g
  refine ⟨p, hp, ?_⟩
  rw [monodromy_congr (hc := hc) (hc' := hB ▸ hc) hB]
  exact (spectrum_circular p 1 1 _ (k := 1) (by simp) ξ).mpr (Or.inr (Or.inl he.symm))

open DipolarHarmonicEssential in
/-- For fixed couplings and any Hermite level, every target on the unit circle occurs in a
strong continuum mode for some positive transverse drive amplitude. For any bounded return,
the target is spectral on the full space while the longitudinal spectrum stays `{1}`. -/
lemma tune_continuum_multiplier (c g : ℝ) (n : Spin → ℕ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ∃ p : ℝ, 0 < p ∧
      let d := resonantDrive p c g
      let h := resonant_trap p c g
      let hc := resonant_continuous p c g
      let P := 2 * π
      let μ := frequency d h n
      let φ := packet (oscillator d h) n
      ∃ v : Cartesian, ∃ hv : v ⬝ᵥ v = 1,
        ∃ hr : Function.Periodic (fun t => transport d.zeeman hc t v) P,
        (∀ t, IsStrongAt d (lifted d hc v μ φ) (fun s i => coeff d hc v μ s i • profile φ) t) ∧
        ξ ∈ pointSpectrum d (lifted d hc v μ φ) P (phase μ P) ∧
        ∀ (D : X →L[ℝ] X) (hD : IsReturn d (lifted d hc v μ φ) P (phase μ P) D),
          let u (m : Spin → ℕ) := amplitude (packet (oscillator d h) m)
          let he := fun m => particle_eigen d h rfl n m hc
            (by positivity : 0 < 2 * π) (resonant_periodic p c g)
            hv hr hD
          ξ ∈ spectrum ℂ (doubled D) ∧
            spectrum ℂ (DiagonalSpectrum.part (particle v ∘ u)
              (doubled D) he) = {1} := by
  obtain ⟨p, hp, he⟩ := tune_spin_multiplier c g hξ
  refine ⟨p, hp, ?_⟩
  intro d h hc P μ φ
  have hP : 0 < P := mul_pos zero_lt_two Real.pi_pos
  have hfield := resonant_periodic p c g
  obtain ⟨v, hv, hr⟩ := exists_periodic_director _ hc hfield
  have hstat := stationary_packet d h rfl n
  have hmode := monodromy_subset_pointSpectrum hstat (profile_ne_zero (packet_ne_zero _ _))
    hc hv hP hfield hr he
  refine ⟨v, hv, hr, hstat.strong hc hv, hmode, fun D hD => ?_⟩
  obtain ⟨u, w, hw⟩ := hmode
  exact ⟨spectrum_of_mode hD hw, (spectrum_longitudinal d h rfl n hc hP
    hfield hv hr hD).trans (resonant_phaseSet ..)⟩

end ColdAtoms.DipolarCircularSpectrum
