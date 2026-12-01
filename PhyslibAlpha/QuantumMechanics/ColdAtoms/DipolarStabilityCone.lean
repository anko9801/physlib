/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarGeometricWork
import PhyslibAlpha.Mathematics.MeasureTheory.ShearConcentration
import PhyslibAlpha.Mathematics.Fourier.LinearChange
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Sharp stability of the spin-one dipolar interaction

Volume-preserving shears concentrate a physical density's Fourier weight near an axis
while preserving particle number and the integral of squared density.

## i. Overview

A ferromagnetic spinor with a scalar envelope realizes both extremal dipolar energies by
changing its polarization relative to the Fourier concentration axis.

## ii. Key results

- `interactionEnergy_nonneg_iff` characterizes stability on Schwartz spinors of prescribed mass.
- `interactionForm_nonneg_iff` gives the same cone on the full domain of the interaction integrals.
- `interactionForm_lower_bound_iff` gives the optimal coefficient of the squared-density integral.

## iii. Table of contents

- A. Fourier transforms and shears
- B. Angular concentration
- C. Interaction energy of spatial spinors
- D. Sharpness at prescribed particle number

## iv. References

- R. Carles, P. Markowich and C. Sparber, *On the Gross–Pitaevskii equation for trapped
  dipolar quantum gases*, https://arxiv.org/abs/0805.0716.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarStabilityCone

open DipolarEuclidean ContactKineticHeating DipolarMixedHeating MeasureTheory Filter
open scoped SchwartzMap FourierTransform Topology InnerProductSpace ContDiff

/-! ## A. Fourier transforms and shears -/

private def axis (j : Spin) : Wave := EuclideanSpace.single j 1

private def coord (i : Spin) : Wave →ₗ[ℝ] ℝ := (PiLp.proj 2 _ i : Wave →L[ℝ] ℝ).toLinearMap

private lemma coord_axis {i j : Spin} (h : i ≠ j) (a : ℝ) :
    coord i (a • axis j) = 0 := by simp [coord, axis, h]

/-- Add `a` times coordinate `i` to coordinate `j`. -/
private def shear (i j : Spin) (h : i ≠ j) (a : ℝ) : Wave ≃L[ℝ] Wave :=
  (LinearEquiv.transvection (coord_axis h a)).toContinuousLinearEquiv

private lemma shear_apply (i j : Spin) (h : i ≠ j) (a : ℝ) (k : Wave) :
    shear i j h a k = k + k i • a • axis j := rfl

private lemma shear_preserving (i j : Spin) (h : i ≠ j) (a : ℝ) :
    MeasurePreserving (shear i j h a) volume volume := by
  let A := LinearEquiv.transvection (coord_axis h a)
  have hd : LinearMap.det A.toLinearMap = 1 := by
    simpa only [LinearEquiv.coe_det, Units.val_one] using congrArg Units.val
      (LinearEquiv.transvection.det_eq_one (coord_axis h a))
  refine ⟨(shear i j h a).continuous.measurable, ?_⟩
  change Measure.map A.toLinearMap volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f := A.toLinearMap)
    (hd ▸ one_ne_zero), hd]
  simp

private lemma shear_adjoint (i j : Spin) (h : i ≠ j) (a : ℝ) (x k : Wave) :
    inner ℝ x (shear j i h.symm a k) = inner ℝ (shear i j h a x) k := by
  simp [shear_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    axis, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]
  ring

/-! ## B. Angular concentration -/

private lemma entry_smul (j : Spin) {a : ℝ} (ha : 0 < a) (k : Wave) :
    dipoleEntry j j (a • k) = dipoleEntry j j k := by
  by_cases hk : k = 0
  · simp [hk]
  simp [dipoleEntry, hk, ha.ne', norm_smul, abs_of_pos ha, mul_div_mul_left]

private lemma entry_axis (j : Spin) {a : ℝ} (ha : a ≠ 0) :
    dipoleEntry j j (a • axis 0) = if j = 0 then 2 else -1 := by
  have he : axis 0 ≠ 0 := by simp [axis]
  simp only [dipoleEntry, smul_ne_zero ha he, ite_false, ite_true, norm_smul, Real.norm_eq_abs]
  fin_cases j <;> simp [axis, ← sq]
  field_simp [ha]
  nlinarith [sq_abs a]

private lemma entry_continuousAt (j : Spin) {k : Wave} (hk : k ≠ 0) :
    ContinuousAt (dipoleEntry j j) k := by
  let f (x : Wave) := 3 * ((x j / ‖x‖) * (x j / ‖x‖)) - 1
  have hf : ContinuousAt f k := by dsimp [f]; fun_prop (disch := exact norm_ne_zero_iff.mpr hk)
  apply hf.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hk] with x hx
  simp [f, dipoleEntry, hx]

private lemma coord_ne_zero_ae : ∀ᵐ k : Wave, k 1 ≠ 0 := by
  let s := LinearMap.ker (coord 1)
  have h : s ≠ ⊤ := by
    intro h
    have hh : axis 1 ∈ s := h ▸ Submodule.mem_top
    change coord 1 (axis 1) = 0 at hh
    simp [coord, axis] at hh
  change ∀ᵐ k : Wave, k ∉ s
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume s h

private abbrev freqShear (n : ℕ) := shear 1 0 (by decide) (n : ℝ)
private abbrev spaceShear (n : ℕ) := shear 0 1 (by decide) (n : ℝ)

private lemma weighted_shear_limit (j : Spin) {w : Wave → ℝ} (hw : Integrable w) :
    Tendsto (fun n : ℕ => ∫ k, dipoleEntry j j (freqShear n k) * w k) atTop
      (𝓝 ((if j = 0 then 2 else -1) * ∫ k, w k)) := by
  have hscale (a : ℝ) (ha : a ≠ 0) (k : Wave) :
      dipoleEntry j j (a • k) = dipoleEntry j j k := by
    rcases lt_or_gt_of_ne ha with hn | hp
    · have hneg (y : Wave) : dipoleEntry j j (-y) = dipoleEntry j j y := by
        simp [dipoleEntry, PiLp.neg_apply, neg_div]
      simpa only [neg_smul, neg_neg] using
        (hneg (a • k)).symm.trans (by simpa using entry_smul j (neg_pos.mpr hn) k)
    · exact entry_smul j hp k
  have h := tendsto_integral_rankOne_mul (v := axis 0) (by simp [axis])
    (measurable_dipoleEntry j j) (abs_dipoleEntry_le j j) (fun _ => entry_continuousAt j)
    hscale (PiLp.proj 2 _ 1 : Wave →L[ℝ] ℝ).continuous.measurable coord_ne_zero_ae hw
  have he := entry_axis j (a := 1) one_ne_zero
  rw [one_smul] at he
  rw [he] at h
  exact h.congr fun n => by
    congr 1
    ext k
    simp [freqShear, shear_apply, smul_comm (n : ℝ) (k 1)]

/-! ## C. Interaction energy of spatial spinors -/

open DipolarKineticHeating

/-- Fourier transform of the physical spin density, component by component. -/
def spinFourier (ψ : Wave → Spin → ℂ) (k : Wave) (j : Spin) : ℂ :=
  𝓕 (fun x => (spin ψ x j : ℂ)) k

/-- Contact and dipolar interaction energy of a spatial spinor in oscillator units. The
local term includes the least dipolar eigenvalue, which is removed from the Fourier term. -/
def interactionForm (d : Drive) (ψ : Wave → Spin → ℂ) : ℝ :=
  (∫ x, stored {reference d with trap := 0} ψ x) +
    (∫ k, ∑ b, inner ℝ (spinFourier ψ k b) (mode d.dipole k (spinFourier ψ k) b)) / 2

/-- Absolute integrability of the particle density, spin densities and both energy integrands. -/
structure HasFiniteInteraction (d : Drive) (ψ : Wave → Spin → ℂ) : Prop where
  particle : Integrable (density ψ)
  spinDensity : ∀ b, Integrable (fun x => (spin ψ x b : ℂ))
  localPart : Integrable (stored {reference d with trap := 0} ψ)
  fourierPart : Integrable (fun k => ∑ b, inner ℝ (spinFourier ψ k b)
    (mode d.dipole k (spinFourier ψ k) b))

/-- Restriction of the interaction form to Schwartz orbitals. -/
def interactionEnergy (d : Drive) (f : Spin → 𝓢(Wave, ℂ)) : ℝ :=
  interactionForm d (fun x i => f i x)

/-- Agreement with the interaction part of the laboratory energy on every trajectory. -/
lemma interactionEnergy_orbital {d : Drive} (p : Trajectory d) (t : ℝ) :
    interactionEnergy d (p.orbital t) =
      (∫ x, stored {reference d with trap := 0} (p.wave t) x) + nonlocalEnergy p t := by
  have he b : (fun x => (spin (p.wave t) x b : ℂ)) = (p.s t b : Wave → ℂ) :=
    funext fun x => (p.density_eq t b x).symm
  have hhat k : spinFourier (p.wave t) k = fun j => 𝓕 (p.s t j) k := by
    funext j
    simp only [spinFourier, he, SchwartzMap.fourier_coe]
  simp only [interactionEnergy, interactionForm, p.wave_eq, nonlocalEnergy, residual_integral, hhat]

lemma interactionForm_nonneg (d : Drive) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    (ψ : Wave → Spin → ℂ) : 0 ≤ interactionForm d ψ := by
  unfold interactionForm
  apply add_nonneg (integral_nonneg fun x =>
    (stored_nonneg_iff {reference d with trap := 0}).2 ⟨hc, hs⟩ _ x)
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg_of_ae
  have h : ∀ᵐ k : Wave, k ≠ 0 := by simp [ae_iff]
  filter_upwards [h] with k hk
  exact mode_nonneg _ hk _

lemma interactionEnergy_nonneg (d : Drive) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    (f : Spin → 𝓢(Wave, ℂ)) : 0 ≤ interactionEnergy d f :=
  interactionForm_nonneg d hc hs _

private inductive Polarization | polar | parallel | transverse

private def coeff : Polarization → Spin → ℂ
  | .polar => ![1, 1, 0]
  | .parallel => ![0, 1, Complex.I]
  | .transverse => ![1, Complex.I, 0]

private def spinAxis : Polarization → Spin → ℝ
  | .polar => 0
  | .parallel => ![1, 0, 0]
  | .transverse => ![0, 0, 1]

private def polarized (o : Polarization) (g : 𝓢(Wave, ℂ)) (i : Spin) : 𝓢(Wave, ℂ) :=
  coeff o i • g

private lemma packet_spin (o : Polarization) (g : 𝓢(Wave, ℂ)) (x : Wave) (b : Spin) :
    spin (fun y i => polarized o g i y) x b = spinAxis o b * (2 * ‖g x‖ ^ 2) := by
  cases o <;> fin_cases b <;>
    simp [polarized, coeff, spinAxis, spin, DipolarSpinor.spinDensity, DipolarSpinor.spinOne,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im,
      Complex.sq_norm, Complex.normSq_apply] <;> ring

private def spinFactor : Polarization → ℝ
  | .polar => 0
  | .parallel | .transverse => 1

private lemma packet_stored (d : Drive) (o : Polarization) (g : 𝓢(Wave, ℂ)) (x : Wave) :
    stored {reference d with trap := 0} (fun y i => polarized o g i y) x =
      ((d.densityContact + spinFactor o * (d.spinContact + floorCoupling d.dipole)) / 2) *
        (2 * ‖g x‖ ^ 2) ^ 2 := by
  have hρ : density (fun y i => polarized o g i y) x = 2 * ‖g x‖^2 := by
    cases o <;> simp [density, polarized, coeff, Fin.sum_univ_three, two_mul]
  have hid := DipolarGeometricWork.spin_singlet_identity (fun y i => polarized o g i y) x
  rw [EuclideanSpace.real_norm_sq_eq] at hid
  change (∑ b, spin (fun y i => polarized o g i y) x b ^ 2) + _ = _ at hid
  simp only [packet_spin, hρ] at hid
  simp only [stored, reference, trap, Pi.zero_apply, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_div, zero_add, hρ]
  cases o <;> simp [spinAxis, spinFactor, Fin.sum_univ_three] at hid ⊢ <;>
    simp only [hid, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, sub_zero] <;> ring

private def spinIndex : Polarization → Spin
  | .polar | .parallel => 0
  | .transverse => 2

private lemma packet_mode (d : Drive) (o : Polarization) (k : Wave) (z : ℂ) :
    (∑ b, inner ℝ ((spinAxis o b : ℂ) * z)
      (mode d.dipole k (fun i => (spinAxis o i : ℂ) * z) b)) =
    spinFactor o * (d.dipole * dipoleEntry (spinIndex o) (spinIndex o) k -
      floorCoupling d.dipole) * ‖z‖^2 := by
  cases o <;> simp [mode, spinAxis, spinFactor, spinIndex, Fin.sum_univ_three,
    real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply, Complex.sq_norm] <;> ring

private def pulled (g : 𝓢(Wave, ℂ)) (n : ℕ) : 𝓢(Wave, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spaceShear n) g

private lemma packet_spectrum (o : Polarization) (g R : 𝓢(Wave, ℂ))
    (hR : ∀ x, R x = ((2 * ‖g x‖^2 : ℝ) : ℂ)) (n : ℕ) (k : Wave) :
    spinFourier (fun y i => polarized o (pulled g n) i y) (freqShear n k) =
      fun b => (spinAxis o b : ℂ) * 𝓕 R k := by
  funext b
  have he : (fun x => (spin (fun y i => polarized o (pulled g n) i y) x b : ℂ)) =
      fun x => (spinAxis o b : ℂ) * R (spaceShear n x) := by
    funext x
    rw [packet_spin, hR]
    push_cast
    rfl
  have hhat : 𝓕 ((R : Wave → ℂ) ∘ (spaceShear n)) (freqShear n k) = 𝓕 R k := by
    rw [SchwartzMap.fourier_coe]
    exact Fourier.fourier_comp_at_adjoint _ (shear_preserving ..) _ _ _ (fun x => shear_adjoint ..)
  rw [spinFourier, he]
  have hz : 𝓕 (fun _ : Wave => (0 : ℂ)) (freqShear n k) = 0 := by simp [Real.fourier_eq]
  cases o <;> fin_cases b <;> simp [spinAxis] <;> first | exact hhat | exact hz

private lemma integrable_entry_mul (j : Spin) (n : ℕ) {w : Wave → ℝ} (hw : Integrable w) :
    Integrable (fun k => dipoleEntry j j (freqShear n k) * w k) := by
  apply (hw.norm.const_mul 4).mono'
  · exact (((measurable_dipoleEntry ..).comp
      (freqShear n).continuous.measurable).aestronglyMeasurable).mul hw.aestronglyMeasurable
  · exact .of_forall fun k => by rw [norm_mul]; gcongr; exact abs_dipoleEntry_le ..

private lemma packet_finite (d : Drive) (o : Polarization) (g R : 𝓢(Wave, ℂ))
    (hR : ∀ x, R x = ((2 * ‖g x‖^2 : ℝ) : ℂ)) (n : ℕ) :
    HasFiniteInteraction d (fun x i => polarized o (pulled g n) i x) := by
  let u := pulled g n
  change HasFiniteInteraction d (fun x i => polarized o u i x)
  have hu : Integrable (fun x => ‖u x‖^2) := by
    simpa only [real_inner_self_eq_norm_sq] using integrable_pair u u
  have hsq x : (2 * ‖u x‖^2)^2 = ‖pulled R n x‖^2 := by
    change _ = ‖R (spaceShear n x)‖^2
    rw [hR, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  constructor
  · have he x : density (fun y i => polarized o u i y) x = 2 * ‖u x‖^2 := by
      cases o <;> simp [density, polarized, coeff, Fin.sum_univ_three, two_mul]
    change Integrable (fun x => density (fun y i => polarized o u i y) x)
    simpa only [he] using (hu.const_mul 2)
  · intro b
    have he x : (spin (fun y i => polarized o u i y) x b : ℂ) =
        (spinAxis o b : ℂ) * pulled R n x := by
      rw [packet_spin, Complex.ofReal_mul]
      change _ = _ * R (spaceShear n x)
      rw [hR]
      rfl
    simp_rw [he]
    exact (pulled R n).integrable.const_mul _
  · change Integrable (fun x =>
      stored {reference d with trap := 0} (fun y i => polarized o u i y) x)
    simp_rw [packet_stored, hsq]
    apply Integrable.const_mul
    simpa only [real_inner_self_eq_norm_sq] using integrable_pair (pulled R n) (pulled R n)
  · apply ((shear_preserving 1 0 (by decide) (n : ℝ)).integrable_comp_emb
      (freqShear n).toHomeomorph.measurableEmbedding).mp
    change Integrable (fun k => ∑ b, inner ℝ
      (spinFourier (fun x i => polarized o (pulled g n) i x) (freqShear n k) b)
      (mode d.dipole (freqShear n k)
        (spinFourier (fun x i => polarized o (pulled g n) i x) (freqShear n k)) b))
    simp_rw [packet_spectrum o g R hR n, packet_mode]
    have hw : Integrable (fun k => ‖𝓕 R k‖^2) := by
      simpa only [real_inner_self_eq_norm_sq] using integrable_pair (𝓕 R) (𝓕 R)
    convert (((integrable_entry_mul (spinIndex o) n hw).const_mul d.dipole).sub
      (hw.const_mul (floorCoupling d.dipole))).const_mul (spinFactor o) using 1
    ext k
    simp only [Pi.sub_apply]
    ring

private lemma packet_energy (d : Drive) (o : Polarization) (g R : 𝓢(Wave, ℂ))
    (hR : ∀ x, R x = ((2 * ‖g x‖^2 : ℝ) : ℂ)) (n : ℕ) :
    interactionEnergy d (polarized o (pulled g n)) =
      ((d.densityContact + spinFactor o * d.spinContact) * (∫ k, ‖𝓕 R k‖^2) +
        spinFactor o * d.dipole * (∫ k, dipoleEntry (spinIndex o) (spinIndex o) (freqShear n k) *
          ‖𝓕 R k‖^2)) / 2 := by
  let w (k : Wave) := ‖𝓕 R k‖^2
  let m (k : Wave) := dipoleEntry (spinIndex o) (spinIndex o) (freqShear n k)
  have hw : Integrable w := by
    simpa only [real_inner_self_eq_norm_sq] using integrable_pair (𝓕 R) (𝓕 R)
  have hm : Integrable (fun k => m k * w k) := integrable_entry_mul _ _ hw
  have hloc : (∫ x, (2 * ‖pulled g n x‖^2)^2) = ∫ k, w k := by
    have hsq (x : Wave) : (2 * ‖pulled g n x‖^2)^2 = ‖R (spaceShear n x)‖^2 := by
      rw [hR, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rfl
    simp_rw [hsq]
    rw [(shear_preserving 0 1 (by decide) (n : ℝ)).integral_comp
      (spaceShear n).toHomeomorph.measurableEmbedding (fun x => ‖R x‖^2)]
    simpa only [real_inner_self_eq_norm_sq] using (parseval_pair R R).symm
  unfold interactionEnergy interactionForm
  simp only [packet_stored, integral_const_mul, hloc]
  rw [← (shear_preserving 1 0 (by decide) (n : ℝ)).integral_comp
    (freqShear n).toHomeomorph.measurableEmbedding (fun k => ∑ b, inner ℝ
      (spinFourier (fun x i => polarized o (pulled g n) i x) k b)
      (mode d.dipole k (spinFourier (fun x i => polarized o (pulled g n) i x) k) b))]
  simp_rw [packet_spectrum o g R hR n, packet_mode]
  have hex (k : Wave) : spinFactor o * (d.dipole * m k - floorCoupling d.dipole) * w k =
      (spinFactor o * d.dipole) * (m k * w k) -
        (spinFactor o * floorCoupling d.dipole) * w k := by ring
  change _ + (∫ k, spinFactor o * (d.dipole * m k - floorCoupling d.dipole) * w k) / 2 = _
  simp_rw [hex]
  rw [integral_sub (hm.const_mul _) (hw.const_mul _), integral_const_mul, integral_const_mul]
  dsimp only [w, m]
  ring

/-! ## D. Sharpness at prescribed particle number -/

/-- Spatial particle number of a Schwartz spinor. -/
def particleNumber (f : Spin → 𝓢(Wave, ℂ)) : ℝ := ∫ x, density (fun y i => f i y) x

lemma particleNumber_orbital {d : Drive} (p : Trajectory d) (t : ℝ) :
    particleNumber (p.orbital t) = mass p t := by simp [particleNumber, mass_integral, p.wave_eq]

private lemma packet_number (o : Polarization) (g : 𝓢(Wave, ℂ)) (n : ℕ) :
    particleNumber (polarized o (pulled g n)) = ∫ x, 2 * ‖g x‖^2 := by
  have hρ x : density (fun y i => polarized o (pulled g n) i y) x =
      2 * ‖pulled g n x‖^2 := by
    cases o <;> simp [density, polarized, coeff, Fin.sum_univ_three, two_mul]
  simp only [particleNumber, hρ]
  exact (shear_preserving 0 1 (by decide) (n : ℝ)).integral_comp
    (spaceShear n).toHomeomorph.measurableEmbedding (fun x => 2 * ‖g x‖^2)

private lemma exists_envelope {N : ℝ} (hN : 0 < N) :
    ∃ g R : 𝓢(Wave, ℂ), (∀ x, R x = ((2 * ‖g x‖^2 : ℝ) : ℂ)) ∧
      (∫ x, 2 * ‖g x‖^2) = N ∧ 0 < ∫ k, ‖𝓕 R k‖^2 := by
  let b : ContDiffBump (0 : Wave) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  let q (x : Wave) := 2 * b x ^ 2
  have hq : HasCompactSupport q := b.hasCompactSupport.comp_left
    (g := fun r : ℝ => 2*r^2) (by norm_num)
  have hI : 0 < ∫ x, q x := Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 0) (continuous_const.mul (b.continuous.pow 2)) hq
    (fun _ => by dsimp [q]; positivity) (by simp [q, hb])
  let s := √(N / ∫ x, q x)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hN hI)
  have hs₂ : s^2 = N / ∫ x, q x := Real.sq_sqrt (div_nonneg hN.le hI.le)
  let u (x : Wave) := s * b x
  have hu : HasCompactSupport u := b.hasCompactSupport.comp_left
    (g := fun r : ℝ => s*r) (by simp)
  have hd : ContDiff ℝ ∞ u := contDiff_const.mul b.contDiff
  let g : 𝓢(Wave, ℂ) := (hu.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  let R : 𝓢(Wave, ℂ) := (hu.comp_left (g := fun r : ℝ => ((2*r^2 : ℝ) : ℂ))
    (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hd.pow 2)))
  have hg x : g x = (u x : ℂ) := rfl
  have hr x : R x = ((2 * u x ^ 2 : ℝ) : ℂ) := rfl
  refine ⟨g, R, fun x => by simp [hg, hr], ?_, ?_⟩
  · have he x : 2 * ‖g x‖^2 = s^2 * q x := by simp [hg, u, q, mul_pow]; ring
    simp_rw [he]
    rw [integral_const_mul, hs₂, div_mul_cancel₀ _ hI.ne']
  · have he : (∫ k, ‖𝓕 R k‖^2) = ∫ x, ‖R x‖^2 := by
      simpa only [real_inner_self_eq_norm_sq] using parseval_pair R R
    rw [he]
    have hi : Integrable (fun x => ‖R x‖^2) := by
      simpa only [real_inner_self_eq_norm_sq] using integrable_pair R R
    exact integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      (R.continuous.norm.pow 2) hi (fun _ => sq_nonneg _) (by simp [hr, u, hb, hs.ne'])

private def endpoint : Polarization → ℝ
  | .polar => 0
  | .parallel => 2
  | .transverse => -1

private lemma packet_energy_limit (d : Drive) (o : Polarization) (g R : 𝓢(Wave, ℂ))
    (hR : ∀ x, R x = ((2 * ‖g x‖^2 : ℝ) : ℂ)) :
    Tendsto (fun n : ℕ => interactionEnergy d (polarized o (pulled g n))) atTop
      (𝓝 ((d.densityContact + spinFactor o * (d.spinContact + d.dipole * endpoint o)) *
        (∫ k, ‖𝓕 R k‖^2) / 2)) := by
  have hi : Integrable (fun k => ‖𝓕 R k‖^2) := by
    simpa only [real_inner_self_eq_norm_sq] using integrable_pair (𝓕 R) (𝓕 R)
  have h := weighted_shear_limit (spinIndex o) hi
  simp_rw [packet_energy d o g R hR]
  convert ((h.const_mul (spinFactor o * d.dipole)).const_add
    ((d.densityContact + spinFactor o * d.spinContact) * (∫ k, ‖𝓕 R k‖^2))).div_const 2 using 1
  congr 1
  cases o <;> simp [endpoint, spinFactor, spinIndex] <;> ring

/-- Outside the stable cone a fixed-mass sequence of physical Schwartz spinors has strictly
negative limiting interaction energy. Each spinor has absolutely convergent energy integrals. -/
lemma exists_negative_limit (d : Drive) {N : ℝ} (hN : 0 < N)
    (hu : ¬(0 ≤ d.densityContact ∧
      0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))) :
    ∃ (f : ℕ → Spin → 𝓢(Wave, ℂ)) (e : ℝ), e < 0 ∧
      (∀ n, particleNumber (f n) = N ∧ ∀ d', HasFiniteInteraction d' (fun x i => f n i x)) ∧
      Tendsto (fun n => interactionEnergy d (f n)) atTop (𝓝 e) := by
  obtain ⟨g, R, hR, hn, hI⟩ := exists_envelope hN
  have pick : ∃ o : Polarization,
      d.densityContact + spinFactor o * (d.spinContact + d.dipole * endpoint o) < 0 := by
    by_cases hc : 0 ≤ d.densityContact
    · have hh := lt_of_not_ge (fun h => hu ⟨hc, h⟩)
      rcases le_total (-d.dipole) (2 * d.dipole) with hd | hd
      · exact ⟨.transverse, by simpa [spinFactor, endpoint, floorCoupling, min_eq_left hd] using hh⟩
      · refine ⟨.parallel, ?_⟩
        rw [floorCoupling, min_eq_right hd] at hh
        simp only [spinFactor, endpoint, one_mul]
        linarith
    · exact ⟨.polar, by simpa [spinFactor] using lt_of_not_ge hc⟩
  obtain ⟨o, ho⟩ := pick
  exact ⟨fun n => polarized o (pulled g n), _,
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ho hI) (by norm_num),
    fun n => ⟨(packet_number o g n).trans hn, fun d' => packet_finite d' o g R hR n⟩,
    packet_energy_limit d o g R hR⟩

/-- At every positive particle number, the stable coupling cone is both necessary and
sufficient for nonnegative interaction energy on all physical Schwartz spinors. -/
lemma interactionEnergy_nonneg_iff (d : Drive) {N : ℝ} (hN : 0 < N) :
    (∀ f : Spin → 𝓢(Wave, ℂ), particleNumber f = N → 0 ≤ interactionEnergy d f) ↔
      0 ≤ d.densityContact ∧
        0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole) := by
  refine ⟨fun h => ?_, fun h f _ => interactionEnergy_nonneg d h.1 h.2 f⟩
  by_contra hu
  obtain ⟨f, e, he, hf, hl⟩ := exists_negative_limit d hN hu
  exact he.not_ge (ge_of_tendsto hl (.of_forall fun n => h _ (hf n).1))

/-- Sharp stability at prescribed particle number on the domain of absolute convergence of
the interaction integrals, with no spatial smoothness or time-evolution assumptions. -/
lemma interactionForm_nonneg_iff (d : Drive) {N : ℝ} (hN : 0 < N) :
    (∀ ψ : Wave → Spin → ℂ, HasFiniteInteraction d ψ → (∫ x, density ψ x) = N →
      0 ≤ interactionForm d ψ) ↔
      0 ≤ d.densityContact ∧
        0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole) := by
  refine ⟨fun h => ?_, fun h ψ _ _ => interactionForm_nonneg d h.1 h.2 ψ⟩
  by_contra hu
  obtain ⟨f, e, he, hf, hl⟩ := exists_negative_limit d hN hu
  exact he.not_ge (ge_of_tendsto hl (.of_forall fun n => h _ ((hf n).2 d) (hf n).1))

private lemma density_sq_integrable {ψ : Wave → Spin → ℂ} (d : Drive)
    (h : ∀ d', HasFiniteInteraction d' ψ) : Integrable (fun x => density ψ x ^ 2) := by
  let d' := {d with densityContact := 2, spinContact := 0, dipole := 0}
  have hi := (h d').localPart
  change Integrable (fun x => stored {reference d' with trap := 0} ψ x) at hi
  simpa [d', stored, reference, floorCoupling, trap] using hi

/-- Shifting the density coupling subtracts an explicit multiple of the squared-density integral. -/
lemma interactionForm_sub_densityContact (d : Drive) (a : ℝ) (ψ : Wave → Spin → ℂ)
    (h : HasFiniteInteraction d ψ) (hρ : Integrable (fun x => density ψ x ^ 2)) :
    interactionForm {d with densityContact := d.densityContact - a} ψ =
      interactionForm d ψ - (a / 2) * ∫ x, density ψ x ^ 2 := by
  let d' := {d with densityContact := d.densityContact - a}
  have hx x : stored {reference d' with trap := 0} ψ x =
      stored {reference d with trap := 0} ψ x - (a / 2) * density ψ x ^ 2 := by
    simp only [stored, reference, d', trap]
    ring
  change interactionForm d' ψ = _
  simp only [interactionForm, hx]
  rw [integral_sub h.localPart (hρ.const_mul _), integral_const_mul]
  dsimp only [d']
  ring

/-- Sharp lower bound by the squared density. At each positive mass the admissible coefficients
form a closed half-line, including when the optimal coefficient is zero or negative. -/
lemma interactionForm_lower_bound_iff (d : Drive) (a : ℝ) {N : ℝ} (hN : 0 < N) :
    (∀ ψ : Wave → Spin → ℂ, HasFiniteInteraction d ψ → Integrable (fun x => density ψ x ^ 2) →
      (∫ x, density ψ x) = N → (a / 2) * (∫ x, density ψ x ^ 2) ≤ interactionForm d ψ) ↔
      a ≤ min d.densityContact (d.densityContact + (d.spinContact + floorCoupling d.dipole)) := by
  let d' := {d with densityContact := d.densityContact - a}
  have hcone : (0 ≤ d'.densityContact ∧
      0 ≤ d'.densityContact + (d'.spinContact + floorCoupling d'.dipole)) ↔
      a ≤ min d.densityContact (d.densityContact + (d.spinContact + floorCoupling d.dipole)) := by
    rw [le_min_iff]
    dsimp only [d']
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [← hcone]
  constructor
  · intro h
    by_contra hn
    obtain ⟨f, e, he, hf, hl⟩ := exists_negative_limit d' hN hn
    apply he.not_ge (ge_of_tendsto hl (.of_forall fun n => ?_))
    have hρ := density_sq_integrable d (hf n).2
    change 0 ≤ interactionForm {d with densityContact := d.densityContact - a} _
    rw [interactionForm_sub_densityContact d a _ ((hf n).2 d) hρ]
    exact sub_nonneg.mpr (h _ ((hf n).2 d) hρ (hf n).1)
  · rintro ⟨hc, hs⟩ ψ hψ hρ _
    have h := interactionForm_nonneg d' hc hs ψ
    rw [interactionForm_sub_densityContact d a ψ hψ hρ] at h
    exact sub_nonneg.mp h

end ColdAtoms.DipolarStabilityCone
