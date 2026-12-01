/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarCriticalHeatingRate

/-!
# Dipolar spin torque and kinetic heating

## i. Overview

Spin rotations alone vary the dipolar energy. Combined spin and orbital rotations leave
the interaction invariant. The two variation laws determine the angular impulse transferred
to the orbital motion and the energy supplied to the spatial degrees of freedom.

## ii. Key results

- `internalEnergy_sub_eq` gives the energy transfer for an arbitrary differentiable field.
- `dipolarTorque_fourier` expresses the internal torque through Fourier spin correlations.
- `polarized_kinetic_bound_and_rate` excludes heating for wave-number-dependent polarization.
- `kinetic_unbounded_iff_dipolar_impulse` characterizes escape for every circular drive speed.
- `critical_torque_rate_balance` computes the kinetic heating rate from the mean internal torque.
- `zero_heating_iff_sublinear_impulse` characterizes zero kinetic heating at all rotation speeds.

## iii. Table of contents

- A. Energy and angular momentum transfer
- B. Fourier polarization
- C. Kinetic escape and angular impulse at arbitrary rotation speed

## iv. References

- `ColdAtoms.DipolarCircularHeating.magnetization_rate_eq` gives the spin evolution law.
- Y. Kawaguchi, H. Saito and M. Ueda, *Einstein–de Haas Effect in Dipolar Bose–Einstein
  Condensates*, https://arxiv.org/abs/cond-mat/0511052.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarSpinTorque

open DipolarEuclidean DipolarKineticHeating ContactKineticHeating DipolarMixedHeating
open DipolarCircularHeating MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology InnerProductSpace

/-! ## A. Energy and angular momentum transfer -/

/-- The axial orbital torque in an axisymmetric trap is entirely due to dipolar interactions. -/
lemma orbitalZ_rate {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s => orbitalZ (p.orbital s))
      (dipolarTorque d.dipole (fun j => (p.s t j).toLp 2 volume) 2) (Set.Ici 0) t := by
  have h := (angular_momentum_rate p hax hν hc hs ht).sub
    (magnetization_rate_eq p ht 2).hasDerivWithinAt
  change HasDerivWithinAt (fun s => (orbitalZ (p.orbital s) + magnetization p s 2) -
    magnetization p s 2) _ _ _ at h
  simpa [axisAction, Fin.sum_univ_three, sub_sub, sub_eq_add_neg, add_comm, add_left_comm,
    add_assoc] using h

/-- The instantaneous torque depends linearly on the dipolar coupling. An isotropic scalar
shift of the interaction contributes zero to pairing a density with its infinitesimal rotation. -/
lemma dipolarTorque_eq (c : ℝ) (s : Spin → DipolarBogoliubovGenerator.Amp) (a : Spin) :
    dipolarTorque c s a = c * ∑ b, inner ℝ
      (∑ j, DipolarBogoliubovGenerator.transfer (entry b j) (s j)) (axisAction a s b) := by
  have hz : (∑ b, inner ℝ (s b) (axisAction a s b)) = 0 := by
    simpa only [real_inner_comm (axisAction a s _) (s _)] using axisAction_orthogonal a s
  simp only [dipolarTorque, DipolarMixedHeating.residual, inner_sub_left, real_inner_smul_left,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]

/-- Time-dependent internal torque of the spatial spin distribution. -/
def transferTorque {d : Drive} (p : Trajectory d) (t : ℝ) (a : Spin) : ℝ :=
  dipolarTorque d.dipole (fun j => (p.s t j).toLp 2 volume) a

lemma transferTorque_continuous {d : Drive} (p : Trajectory d) (a : Spin) :
    Continuous (fun t => transferTorque p t a) := by
  have hc b : Continuous (fun t => (p.s t b).toLp 2 volume) :=
    continuous_iff_continuousAt.mpr fun t => (p.deriv_two t b).continuousAt
  simp only [transferTorque, dipolarTorque_eq]
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro b _
  apply Continuous.inner
  · apply continuous_finsetSum
    exact fun j _ => (DipolarBogoliubovGenerator.transfer (entry b j)).continuous.comp (hc j)
  · fin_cases a <;> fin_cases b <;> simp [axisAction] <;> fun_prop

/-- Energy available to the spatial degrees of freedom, after removing the explicit Zeeman term. -/
def internalEnergy {d : Drive} (p : Trajectory d) (t : ℝ) :=
  kinetic (p.u t) + (∫ x, stored (reference d) (p.wave t) x) + nonlocalEnergy p t

/-- For an arbitrary differentiable uniform field only the internal dipolar torque can
change the kinetic, trap and interaction energy combined. -/
lemma internalEnergy_rate {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) {v : Spin → ℝ}
    (hB : ∀ b, HasDerivAt (fun z => d.zeeman z b) (v b) t) :
    HasDerivAt (internalEnergy p) (∑ b, d.zeeman t b * transferTorque p t b) t := by
  have h := (energy_rate p ht hB).sub (HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hB b).mul (magnetization_rate_eq p ht b))
  change HasDerivAt (fun z => energy p z - ∑ b, d.zeeman z b * magnetization p z b) _ _ at h
  simp only [energy, add_sub_cancel_right] at h
  apply h.congr_deriv
  simp [transferTorque, axisAction, Fin.sum_univ_three]
  ring

/-- Finite-time transfer law, with arbitrary time dependence of the uniform field. -/
lemma internalEnergy_sub_eq {d : Drive} (p : Trajectory d)
    (hB : ∀ t b, DifferentiableAt ℝ (fun z => d.zeeman z b) t) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    internalEnergy p v - internalEnergy p u =
      ∫ t in u..v, ∑ b, d.zeeman t b * transferTorque p t b := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    exact internalEnergy_rate p (hu.trans ((Set.uIcc_of_le huv ▸ ht).1)) fun b =>
      (hB t b).hasDerivAt
  · apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    exact fun b _ => (continuous_iff_continuousAt.mpr fun t => (hB t b).continuousAt).mul
      (transferTorque_continuous p b)

/-- The observable axial orbital angular momentum records precisely the signed cumulative
dipolar torque, including for a nonperiodic applied field. -/
lemma orbitalZ_sub_eq {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    orbitalZ (p.orbital v) - orbitalZ (p.orbital u) = ∫ t in u..v, transferTorque p t 2 := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le huv
  · exact fun t ht => (orbitalZ_rate p hax hν hc hs (hu.trans ht.1)).continuousWithinAt.mono
      (fun _ hx => hu.trans hx.1)
  · exact fun t ht => (orbitalZ_rate p hax hν hc hs (hu.trans ht.1.le)).mono
      (fun _ hx => (hu.trans ht.1.le).trans hx.le)
  · exact (transferTorque_continuous p 2).intervalIntegrable ..

/-! ## B. Fourier polarization -/

/-- Contraction of a Cartesian complex amplitude with a real wave vector. -/
def contraction (k : Wave) (z : Spin → ℂ) : ℂ := ∑ b, (k b : ℝ) • z b

/-- Fourier expression for the internal torque. Only the real correlation between the
longitudinal spin amplitude and the amplitude contracted after an infinitesimal rotation enters. -/
lemma dipolarTorque_fourier (c : ℝ) (s : Spin → 𝓢(Wave, ℂ)) (a : Spin) :
    dipolarTorque c (fun j => (s j).toLp 2 volume) a =
      ∫ k, (3 * c / ‖k‖ ^ 2) * inner ℝ
        (contraction k (axisAction a (fun j => 𝓕 (s j) k)))
        (contraction k (fun j => 𝓕 (s j) k)) := by
  have hh (b : Spin) (k : Wave) :
      𝓕 (axisAction a s b) k = axisAction a (fun j => 𝓕 (s j) k) b := by
    fin_cases a <;> fin_cases b <;> simp [axisAction]
  unfold dipolarTorque
  rw [show (∑ b, _) = ∑ b, inner ℝ ((axisAction a s b).toLp 2 volume)
      (DipolarMixedHeating.residual c (fun j => (s j).toLp 2 volume) b) from
    Finset.sum_congr rfl fun b _ => by rw [action_lp, real_inner_comm]]
  rw [residual_pair_integral]
  simp only [hh]
  apply integral_congr_ae
  have hn : ∀ᵐ k : Wave, k ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with k hk
  simp only [mode_formula c hk, inner_sub_right, real_inner_smul_right, Finset.sum_sub_distrib,
    ← Finset.mul_sum, axisAction_orthogonal, mul_zero, sub_zero]
  simp only [contraction, sum_inner, real_inner_smul_left]
  simp only [Complex.real_smul]

/-- A Fourier spin amplitude can be transverse at some wave numbers and longitudinal at others.
The choice of polarization is made independently at each wave number. -/
def polarizedAt (k : Wave) (z : Spin → ℂ) : Prop :=
  contraction k z = 0 ∨ ∃ q : ℂ, ∀ j, z j = (k j : ℝ) • q

private lemma rotated_contraction_eq_zero (a : Spin) (k : Wave) (q : ℂ) :
    contraction k (axisAction a (fun j => (k j : ℝ) • q)) = 0 := by
  fin_cases a <;> simp [contraction, axisAction, Fin.sum_univ_three, Complex.real_smul] <;> ring

/-- Wave-number-dependent polarization annuls the internal torque even if the spin
densities occupy both dipolar eigenspaces at the same time. -/
lemma dipolarTorque_eq_zero_of_polarized (c : ℝ) (s : Spin → 𝓢(Wave, ℂ))
    (h : ∀ᵐ k : Wave, polarizedAt k (fun j => 𝓕 (s j) k)) (a : Spin) :
    dipolarTorque c (fun j => (s j).toLp 2 volume) a = 0 := by
  rw [dipolarTorque_fourier]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with k hk
  change _ = (0 : ℝ)
  rcases hk with ht | ⟨q, hq⟩
  · simp [ht]
  · simp only [hq, rotated_contraction_eq_zero, inner_zero_left, mul_zero]

/-- Stable contact and dipolar interactions leave a nonnegative energy above the kinetic energy. -/
lemma kinetic_le_internalEnergy {d : Drive} (p : Trajectory d) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) (t : ℝ) :
    kinetic (p.u t) ≤ internalEnergy p t := by
  have hloc : 0 ≤ ∫ x, stored (reference d) (p.wave t) x :=
    integral_nonneg fun _ => (stored_nonneg_iff (reference d)).2 ⟨hc, hs⟩ _ _
  have hd : 0 ≤ nonlocalEnergy p t := div_nonneg (residual_nonneg ..) (by norm_num)
  dsimp only [internalEnergy]
  linarith

/-- On a trajectory polarized independently at each wave number and time, arbitrary
differentiable uniform fields preserve the full non-Zeeman energy, including the dipolar term. -/
lemma internalEnergy_eq_of_polarized {d : Drive} (p : Trajectory d)
    (hB : ∀ t b, DifferentiableAt ℝ (fun z => d.zeeman z b) t)
    (hp : ∀ t ≥ 0, ∀ᵐ k : Wave, polarizedAt k (fun j => 𝓕 (p.s t j) k)) {t : ℝ} (ht : 0 ≤ t) :
    internalEnergy p t = internalEnergy p 0 := by
  apply sub_eq_zero.mp
  rw [internalEnergy_sub_eq p hB le_rfl ht]
  calc
    _ = ∫ _ : ℝ in 0..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have h := dipolarTorque_eq_zero_of_polarized d.dipole _ (hp s ((Set.uIcc_of_le ht ▸ hs).1))
      simp [transferTorque, h]
    _ = 0 := by simp

/-- All-time kinetic bound and zero asymptotic heating for wave-number-dependent
polarization, including at and above the critical rotation speed and in asymmetric traps. -/
lemma polarized_kinetic_bound_and_rate {d : Drive} (p : Trajectory d)
    (hB : ∀ t b, DifferentiableAt ℝ (fun z => d.zeeman z b) t)
    (hp : ∀ t ≥ 0, ∀ᵐ k : Wave, polarizedAt k (fun j => 𝓕 (p.s t j) k))
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    (∀ t ≥ 0, kinetic (p.u t) ≤ internalEnergy p 0) ∧
      Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 0) := by
  have hb (t : ℝ) (ht : 0 ≤ t) := (kinetic_le_internalEnergy p hc hs t).trans_eq
    (internalEnergy_eq_of_polarized p hB hp ht)
  refine ⟨hb, tendsto_bdd_div_atTop_nhds_zero (b := -kinetic (p.u 0))
    (B := internalEnergy p 0 - kinetic (p.u 0)) ?_ ?_ tendsto_id⟩
  · exact .of_forall fun t => by
      linarith [show 0 ≤ kinetic (p.u t) from Finset.sum_nonneg fun _ _ => sq_nonneg _]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact sub_le_sub_right (hb t ht) _

/-! ## C. Kinetic escape and angular impulse at arbitrary rotation speed -/

/-- The angular momentum term can always be absorbed into half the transverse trapping
energy at the cost of a speed-dependent multiple of the kinetic energy. -/
lemma rotation_mul_orbitalZ_le {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t)
    (Ω : ℝ) {ν : ℝ} (hν : 0 < ν) :
    Ω * orbitalZ (p.orbital t) ≤ (2 * (Ω / ν)^2) * kinetic (p.u t) +
      (ν^2 / 2) * transverseMoment (p.orbital t) := by
  by_cases hΩ : Ω = 0
  · simp [hΩ, mul_nonneg (by positivity : 0 ≤ ν^2 / 2) (transverseMoment_nonneg _)]
  have h := magneticKinetic_nonneg (ν^2 / (2*Ω)) (p.orbital t)
  rw [magneticKinetic_eq p ht] at h
  have h₁ : (2 * (Ω / ν)^2) * (ν^2 / (2*Ω)) = Ω := by field_simp
  have h₂ : (2 * (Ω / ν)^2) * (ν^2 / (2*Ω))^2 = ν^2 / 2 := by field_simp
  have hh := mul_nonneg (show 0 ≤ 2 * (Ω / ν)^2 by positivity) h
  rw [mul_sub, mul_add, ← mul_assoc _ _ (transverseMoment _), h₂,
    ← mul_assoc _ _ (orbitalZ _), h₁] at hh
  linarith

section Circular

variable {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0) {Ω : ℝ}
  {B : DipolarTensor.Cartesian}
  (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
  (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
  (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
include hax hB hν hc hs

/-- At any rotation speed, spatial energy is bounded above by an affine function of kinetic
energy along a circularly driven trajectory. The constants depend only on the initial state. -/
lemma internalEnergy_le_kinetic {t : ℝ} (ht : 0 ≤ t) :
    internalEnergy p t ≤ 2 * (jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|)) +
      4 * (Ω / d.trap 0)^2 * kinetic (p.u t) := by
  have hJ := jacobi_conserved p hax hB hν hc hs ht
  change internalEnergy p t + (∑ b, d.zeeman t b * magnetization p t b) -
    Ω * (orbitalZ (p.orbital t) + magnetization p t 2) = _ at hJ
  have hm : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz := (abs_dot_le (d.zeeman t) _ (mag_bound p ht)).trans
    (mul_le_mul_of_nonneg_left (by simpa only [hB t] using field_size B (Ω*t)) hm)
  have hspin := le_abs_self (Ω * magnetization p t 2)
  rw [abs_mul] at hspin
  have htor := rotation_mul_orbitalZ_le p ht Ω hν
  have hM : d.trap 0 ^ 2 * transverseMoment (p.orbital t) ≤ internalEnergy p t := by
    have hpot := moment_le_stored p t hax hc hs
    have hK : 0 ≤ kinetic (p.u t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hD : 0 ≤ nonlocalEnergy p t := div_nonneg (residual_nonneg ..) (by norm_num)
    dsimp only [internalEnergy]
    linarith
  nlinarith only [hJ, hM, htor, neg_le_of_abs_le hz, hspin,
    mul_le_mul_of_nonneg_left (mag_bound p ht 2) (abs_nonneg Ω)]

/-- After subtracting the directed internal impulse, the spatial energy stays within a
fixed interval determined by the initial Jacobi energy, axial current and particle number. -/
lemma abs_internalEnergy_sub_impulse_le {t : ℝ} (ht : 0 ≤ t) :
    |internalEnergy p t - (jacobi p Ω 0 + Ω * orbitalZ (p.orbital 0) +
      Ω * ∫ s in 0..t, transferTorque p s 2)| ≤ mass p 0 * (fieldSize B + |Ω|) := by
  let L := Ω * orbitalZ (p.orbital 0)
  let C := mass p 0 * (fieldSize B + |Ω|)
  let J := jacobi p Ω 0
  change |internalEnergy p t - (J + L + Ω * ∫ s in 0..t, transferTorque p s 2)| ≤ C
  rw [← orbitalZ_sub_eq p hax hν hc hs le_rfl ht]
  have hJ := jacobi_conserved p hax hB hν hc hs ht
  change internalEnergy p t + (∑ b, d.zeeman t b * magnetization p t b) -
    Ω * (orbitalZ (p.orbital t) + magnetization p t 2) = J at hJ
  have he : internalEnergy p t -
      (J + L + Ω * (orbitalZ (p.orbital t) - orbitalZ (p.orbital 0))) =
      Ω * magnetization p t 2 - ∑ b, d.zeeman t b * magnetization p t b := by
    dsimp only [L]
    linarith only [hJ]
  rw [he]
  have hm : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz := (abs_dot_le (d.zeeman t) _ (mag_bound p ht)).trans
    (mul_le_mul_of_nonneg_left (by simpa only [hB t] using field_size B (Ω*t)) hm)
  apply (abs_sub ..).trans
  rw [abs_mul]
  dsimp only [C]
  linarith only [hz, mul_le_mul_of_nonneg_left (mag_bound p ht 2) (abs_nonneg Ω)]

/-- For every circular drive, unbounded kinetic energy on a given orbit is equivalent
to unbounded directed internal angular impulse. The impulse depends only on spin densities. -/
lemma kinetic_unbounded_iff_dipolar_impulse :
    (∀ R : ℝ, ∃ t ≥ 0, R < kinetic (p.u t)) ↔
      ∀ R : ℝ, ∃ t ≥ 0, R < Ω * ∫ s in 0..t, transferTorque p s 2 := by
  let L := Ω * orbitalZ (p.orbital 0)
  let C := mass p 0 * (fieldSize B + |Ω|)
  let J := jacobi p Ω 0
  have hh t (ht : 0 ≤ t) := abs_internalEnergy_sub_impulse_le p hax hB hν hc hs ht
  change ∀ t ≥ 0, |internalEnergy p t - (J + L + Ω * ∫ s in 0..t, transferTorque p s 2)| ≤ C at hh
  constructor
  · intro h R
    obtain ⟨t, ht, hk⟩ := h (J + L + C + R)
    exact ⟨t, ht, by
      linarith only [hk, kinetic_le_internalEnergy p hc hs t, (abs_le.mp (hh t ht)).2]⟩
  · intro h R
    let A := 4 * (Ω / d.trap 0)^2
    obtain ⟨t, ht, hτ⟩ := h (2 * (J + C) + A * R + C - J - L)
    refine ⟨t, ht, lt_of_not_ge fun hk => ?_⟩
    have he := internalEnergy_le_kinetic p hax hB hν hc hs ht
    change internalEnergy p t ≤ 2 * (J + C) + A * kinetic (p.u t) at he
    linarith only [hτ, (abs_le.mp (hh t ht)).1, he,
      mul_le_mul_of_nonneg_left hk (by dsimp [A]; positivity : 0 ≤ A)]

/-- At every circular speed the exact work differs from the directed orbital impulse only
by the Zeeman rotation speed times the change in the bounded axial spin. -/
lemma circularWork_eq_impulse {t : ℝ} (ht : 0 ≤ t) :
    circularWork p Ω t = Ω * (∫ s in 0..t, transferTorque p s 2) +
      Ω * (magnetization p t 2 - magnetization p 0 2) := by
  rw [← orbitalZ_sub_eq p hax hν hc hs le_rfl ht, circularWork_eq p hB ht]
  have h := jacobi_conserved p hax hB hν hc hs ht
  unfold jacobi at h
  linarith only [h]

/-- At critical rotation the difference between the directed mean dipolar torque and twice
the net kinetic heating rate tends to zero on every regular global trajectory. -/
lemma critical_torque_rate_balance (hcrit : |Ω| = d.trap 0) :
    Tendsto (fun t : ℝ => Ω * (∫ s in 0..t, transferTorque p s 2) / t -
      2 * ((kinetic (p.u t) - kinetic (p.u 0)) / t)) atTop (𝓝 0) := by
  have hm : Tendsto (fun t : ℝ => magnetization p t 2 / t) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := -mass p 0) (B := mass p 0) _ _ tendsto_id
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (abs_le.mp (mag_bound p ht 2)).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (abs_le.mp (mag_bound p ht 2)).2
  have hg : Tendsto (fun t : ℝ => magnetization p 0 2 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (critical_rate_balance p hax hB hν hcrit hc hs).sub
    ((hm.sub hg).const_mul Ω)
  simp only [sub_zero, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [circularWork_eq_impulse p hax hB hν hc hs ht]
  ring

/-- At any rotation speed, kinetic heating vanishes exactly when the directed internal
angular impulse grows sublinearly. No convergence of the instantaneous torque is required. -/
lemma zero_heating_iff_sublinear_impulse :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 0) ↔
      Tendsto (fun t : ℝ => Ω * (∫ s in 0..t, transferTorque p s 2) / t) atTop (𝓝 0) := by
  let K t := kinetic (p.u t)
  let I := internalEnergy p
  let F t := Ω * ∫ s in 0..t, transferTorque p s 2
  let C := mass p 0 * (fieldSize B + |Ω|)
  let J := jacobi p Ω 0
  let L := Ω * orbitalZ (p.orbital 0)
  let A := 4 * (Ω / d.trap 0)^2
  have h₀ (x : ℝ) : Tendsto (fun t : ℝ => x / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsand t (ht : 0 ≤ t) : |I t - (J + L + F t)| ≤ C :=
    abs_internalEnergy_sub_impulse_le p hax hB hν hc hs ht
  have herr : Tendsto (fun t : ℝ => (I t - F t) / t) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := J + L - C) (B := J + L + C) _ _ tendsto_id
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith only [(abs_le.mp (hsand t ht)).1]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith only [(abs_le.mp (hsand t ht)).2]
  have hKI t : K t ≤ I t := kinetic_le_internalEnergy p hc hs t
  have hK t : 0 ≤ K t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro h
    have hk : Tendsto (fun t : ℝ => K t / t) atTop (𝓝 0) := by
      simpa [K, sub_div] using h.add (h₀ (K 0))
    have hi : Tendsto (fun t : ℝ => I t / t) atTop (𝓝 0) := by
      have hup := (h₀ (2 * (J + C))).add (hk.const_mul A)
      simp only [mul_zero, add_zero] at hup
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hk hup
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
          div_le_div_of_nonneg_right (hKI t) ht
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hcmp : I t ≤ 2 * (J + C) + A * K t := internalEnergy_le_kinetic p hax hB hν hc hs ht
        simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hcmp ht
    simpa [F, sub_div] using hi.sub herr
  · intro h
    have hi : Tendsto (fun t : ℝ => I t / t) atTop (𝓝 0) := by
      simpa [F, sub_div] using herr.add h
    have hk : Tendsto (fun t : ℝ => K t / t) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ hi
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using div_nonneg (hK _) ht
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
          div_le_div_of_nonneg_right (hKI t) ht
    simpa [sub_div, K] using hk.sub (h₀ (K 0))

end Circular

end ColdAtoms.DipolarSpinTorque
