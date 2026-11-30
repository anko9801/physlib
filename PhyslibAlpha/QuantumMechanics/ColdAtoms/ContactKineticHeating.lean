/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarKineticHeating
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Kinetic heating under homogeneous spin driving with spin-dependent contact interactions

The orbital energy is conserved even when the drive changes direction with time.

## i. Overview

The field acts on all three components in an arbitrary static harmonic trap. Its
spin rotation preserves the local particle density and the complex singlet amplitude.
Plancherel identifies the trap and contact energy derivative with the opposite kinetic work.
On the sharp positivity region of the contact energy this gives a kinetic bound on every regular
forward-global trajectory, without a recurrence or ensemble assumption.

## ii. Key results

- `stored_nonneg_iff` characterizes the coupling region with nonnegative local orbital energy.
- `orbital_energy_conserved` gives a first integral for arbitrary contact couplings.
- `zero_heating_of_repulsive` gives the real-time long-time net kinetic absorption rate.
- `zero_heating_in_spinSector` includes nonlocal interactions on polarized Fourier spin densities.

## iii. Table of contents

- A. Spin-dependent contact interaction and regularity
- B. Orbital work balance
- C. Continuous-time absorption
- D. Longitudinal and transverse dipolar spin densities

## iv. References

- The three-component contact model and its energy functional appear in W. Bao and F. Y. Lim,
  *Computing ground states of spin-1 Bose–Einstein condensates by the normalized gradient flow*,
  https://doi.org/10.1137/070698488.
-/

@[expose] public noncomputable section

namespace ColdAtoms.ContactKineticHeating

open DipolarEuclidean DipolarKineticHeating MeasureTheory Filter Matrix
open scoped FourierTransform SchwartzMap Topology InnerProductSpace NNReal ENNReal

/-! ## A. Spin-dependent contact interaction and regularity -/

/-- Static oscillator potential in the units of the kinetic-energy measure. -/
def trap (d : Drive) (x : Wave) : ℝ := (∑ j, (d.trap j * x j) ^ 2) / 2

/-- Particle density of an arbitrary three-component spatial spinor. -/
def density (ψ : Wave → Spin → ℂ) (x : Wave) : ℝ := ∑ i, ‖ψ x i‖ ^ 2

/-- Cartesian singlet-pair amplitude without normalization. -/
def singlet (z : Spin → ℂ) : ℂ := ∑ i, z i ^ 2

/-- Potential and spin-dependent contact energy per unit volume, excluding the Zeeman term. -/
def stored (d : Drive) (ψ : Wave → Spin → ℂ) (x : Wave) : ℝ :=
  trap d x * density ψ x + (d.densityContact + d.spinContact) * density ψ x ^ 2 / 2 -
    d.spinContact * ‖singlet (ψ x)‖ ^ 2 / 2

/-- Pointwise sharp positivity region, including the two marginal coupling surfaces. -/
lemma stored_nonneg_iff (d : Drive) :
    (∀ (ψ : Wave → Spin → ℂ) x, 0 ≤ stored d ψ x) ↔
      0 ≤ d.densityContact ∧ 0 ≤ d.densityContact + d.spinContact := by
  constructor
  · intro h
    have hp := h (fun _ => ![1, 0, 0]) 0
    have hf := h (fun _ => ![1, Complex.I, 0]) 0
    simp [stored, trap, density, singlet, Fin.sum_univ_three, Complex.I_sq] at hp hf
    constructor <;> linarith
  · rintro ⟨hp, hsum⟩ ψ x
    have hn : ‖singlet (ψ x)‖ ≤ density ψ x :=
      (norm_sum_le _ _).trans_eq (by simp [norm_pow, density])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have htrap : 0 ≤ trap d x * density ψ x := by unfold trap density; positivity
    unfold stored
    by_cases hg : 0 ≤ d.spinContact
    · nlinarith [mul_nonneg hg (sub_nonneg.mpr hsq), mul_nonneg hp (sq_nonneg (density ψ x))]
    · nlinarith [mul_nonneg hsum (sq_nonneg (density ψ x)),
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hg) (sq_nonneg ‖singlet (ψ x)‖)]

/-- The variational force of the orbital potential energy. -/
def contactForce (d : Drive) (ψ : Wave → Spin → ℂ) (i : Spin) (x : Wave) : ℂ :=
  ((trap d x + (d.densityContact + d.spinContact) * density ψ x : ℝ) : ℂ) * ψ x i -
    (d.spinContact : ℂ) * (singlet (ψ x) * star (ψ x i))

/-- Spatially uniform Hermitian Zeeman generator. -/
abbrev field (d : Drive) (t : ℝ) :=
  DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (d.zeeman t)

private lemma spin_exchange (ψ : Wave → Spin → ℂ) (x : Wave) (i : Spin) :
    (∑ b : Spin, ((DipolarSpinor.spinDensity DipolarSpinor.spinOne
      (fun p : Spin × Wave => ψ p.2 p.1) x b : ℝ) : ℂ) * (DipolarSpinor.spinOne b *ᵥ ψ x) i) =
      (density ψ x : ℂ) * ψ x i - singlet (ψ x) * star (ψ x i) := by
  fin_cases i <;> apply Complex.ext <;>
    simp [DipolarSpinor.spinDensity, DipolarSpinor.spinOne, singlet, density, mulVec, dotProduct,
      Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, Complex.norm_mul_self_eq_normSq,
      Complex.normSq_apply, sq] <;> ring

/-- With dipolar coupling zero the full spin-exchange force is a contact variation. -/
lemma internal_contact (d : Drive) (hc : d.dipole = 0) (ψ : Wave → Spin → ℂ) (t : ℝ) :
    internalForce d t ψ = contactForce d ψ := by
  funext i x
  simp only [internalForce, force, DipolarHarmonicTrap.interactionField, hc,
    Complex.ofReal_zero, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, spin_exchange]
  unfold contactForce trap density
  push_cast
  ring

/-- A regular velocity in the frame with the instantaneous Zeeman generator subtracted.
The two time derivatives represent the same velocity in position and kinetic coordinates.
The last bound permits differentiation of the spatial potential integral near each time. -/
structure Regular (d : Drive) (ψ : ℝ → Wave → Spin → ℂ) (u : ℝ → Spin → Profile)
    (q w : ℝ → Spin → 𝓢(Wave, ℂ)) : Prop where
  /-- Schwartz representative of the orbital force. -/
  orbital : ∀ t i, (q t i : Wave → ℂ) = contactForce d (ψ t) i
  /-- Laboratory derivative in position space. -/
  position : ∀ t x i, HasDerivAt (fun s => ψ s x i)
    (w t i x - Complex.I * (field d t *ᵥ ψ t x) i) t
  /-- Laboratory derivative in the kinetic Hilbert norm with the same spatial velocity. -/
  momentum : ∀ t ≥ 0, ∀ i, ∃ v : Profile, HasDerivAt (fun s => u s i) v t ∧
    ⇑v =ᵐ[kineticMeasure] fun k => 𝓕 (w t i) k - Complex.I *
      (field d t *ᵥ fun j => 𝓕 (fun x => ψ t x j) k) i
  /-- Spatial integrability of the energy in the trap and contact interaction. -/
  integrable : ∀ t, Integrable (stored d (ψ t))
  /-- Local domination of orbital work, with no uniform-in-time requirement. -/
  domination : ∀ t, ∃ s ∈ 𝓝 t, ∃ b : Wave → ℝ, Integrable b ∧
    ∀ᵐ x, ∀ z ∈ s, ‖2 * ∑ i, inner ℝ (q z i x) (w z i x)‖ ≤ b x

/-! ## B. Orbital work balance -/

private lemma density_rate {d ψ u q w} (h : Regular d ψ u q w) (t : ℝ) (x : Wave) :
    HasDerivAt (fun s => density (ψ s) x)
      (2 * ∑ i, inner ℝ (ψ t x i) (w t i x)) t := by
  let z := ψ t x
  let H := field d t
  have hz := (DipolarSpinor.fieldCoupling_isHermitian DipolarSpinor.spinOne_isHermitian
    (d.zeeman t)).im_star_dotProduct_mulVec_self z
  change (∑ i, star (z i) * (H *ᵥ z) i).im = 0 at hz
  rw [Complex.im_sum] at hz
  have hin (a b c : ℂ) : inner ℝ a (b - Complex.I * c) =
      inner ℝ a b + (star a * c).im := by
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
    ring
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h.position t x i).norm_sq).congr_deriv
  change (∑ i, 2 * inner ℝ (z i) (w t i x - Complex.I * (H *ᵥ z) i)) = _
  simp_rw [hin, ← Finset.mul_sum, Finset.sum_add_distrib, hz, add_zero]
  rfl

private lemma singlet_rate {d ψ u q w} (h : Regular d ψ u q w) (t : ℝ) (x : Wave) :
    HasDerivAt (fun s => singlet (ψ s x)) (2 * ∑ i, ψ t x i * w t i x) t := by
  have hz : (∑ i, ψ t x i * (field d t *ᵥ ψ t x) i) = 0 := by
    simp [field, DipolarSpinor.fieldCoupling, DipolarSpinor.spinOne, mulVec, dotProduct,
      Fin.sum_univ_three, Complex.real_smul]
    ring
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h.position t x i).pow 2).congr_deriv
  push_cast
  simp only [pow_one, mul_assoc, mul_sub]
  simp_rw [mul_left_comm (ψ t x _) Complex.I, Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
  ring

private lemma position_rate {d ψ u q w} (h : Regular d ψ u q w) (t : ℝ) (x : Wave) :
    HasDerivAt (fun s => stored d (ψ s) x)
      (2 * ∑ i, inner ℝ (q t i x) (w t i x)) t := by
  let z := ψ t x
  have hr := density_rate h t x
  have ha := (singlet_rate h t x).norm_sq
  apply (((hr.const_mul _).add (((hr.pow 2).const_mul _).div_const 2)).sub
    ((ha.const_mul _).div_const 2)).congr_deriv
  have hx (A y v : ℂ) : inner ℝ (A * star y) v = inner ℝ A (y * v) := by
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm, mul_left_comm]
    ring
  have hq i : inner ℝ (q t i x) (w t i x) =
      (trap d x + (d.densityContact + d.spinContact) * density (ψ t) x) *
        inner ℝ (z i) (w t i x) - d.spinContact * inner ℝ (singlet z) (z i * w t i x) := by
    rw [show q t i x = contactForce d (ψ t) i x from congrFun (h.orbital t i) x]
    unfold contactForce
    rw [inner_sub_left]
    simp only [← Complex.real_smul]
    rw [real_inner_smul_left, real_inner_smul_left, hx]
  simp_rw [hq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ + _ - d.spinContact * (2 * inner ℝ (singlet z)
    ((2 : ℝ) • ∑ i, z i * w t i x)) / 2 = _
  rw [real_inner_smul_right, inner_sum]
  dsimp [z]
  ring

/-- Time derivative of the integrated contact and trap energy. -/
lemma stored_rate {d ψ u q w} (h : Regular d ψ u q w) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, stored d (ψ s) x)
      (2 * ∫ x, ∑ i, inner ℝ (q t i x) (w t i x)) t := by
  obtain ⟨s, hs, b, hb, hdom⟩ := h.domination t
  have hc : Continuous (fun x => 2 * ∑ i, inner ℝ (q t i x) (w t i x)) := by fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (.of_forall fun z => (h.integrable z).aestronglyMeasurable) (h.integrable t)
    hc.aestronglyMeasurable hdom hb (ae_of_all _ fun x z _ => position_rate h z x)
  simpa only [integral_const_mul] using hd.2

/-- Real pairing of two spatial Schwartz profiles is integrable. -/
lemma integrable_pair (f g : 𝓢(Wave, ℂ)) :
    Integrable (fun x => inner ℝ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (f.toLp 2 volume) (g.toLp 2 volume)).congr
  filter_upwards [f.coeFn_toLp 2, g.coeFn_toLp 2] with x hf hg
  rw [hf, hg]

/-- Real Plancherel pairing of complex orbital velocities and forces. -/
lemma parseval_pair (f g : 𝓢(Wave, ℂ)) :
    (∫ k, inner ℝ (𝓕 f k) (𝓕 g k)) = ∫ x, inner ℝ (f x) (g x) := by
  have hi (a b : 𝓢(Wave, ℂ)) : Integrable (fun x => inner ℂ (a x) (b x)) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (a.toLp 2 volume) (b.toLp 2 volume)).congr
    filter_upwards [a.coeFn_toLp 2, b.coeFn_toLp 2] with x ha hb
    rw [ha, hb]
  simp_rw [real_inner_eq_re_inner ℂ]
  rw [integral_re (hi _ _), integral_re (hi _ _), SchwartzMap.integral_inner_fourier_fourier]

/-- The kinetic weight only vanishes at the null set consisting of zero momentum. -/
lemma volume_kinetic : (volume : Measure Wave) ≪ kineticMeasure := by
  apply withDensity_absolutelyContinuous' (by unfold dispersion; fun_prop)
  have hn : ∀ᵐ k : Wave, k ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with k hk
  have : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hp : 0 < 2 * Real.pi ^ 2 * ‖k‖ ^ 2 := by positivity
  simpa [dispersion] using hp

private lemma velocity_fourier {d ψ u q w t} (hr : Regular d ψ u q w) (ht : 0 ≤ t)
    (h : IsStrongAt d ψ u t) (hf : internalForce d t (ψ t) = contactForce d (ψ t)) (i : Spin) :
    ∀ᵐ k, 𝓕 (w t i) k = -Complex.I *
      ((dispersion k : ℝ) * 𝓕 (fun x => ψ t x i) k + 𝓕 (q t i) k) := by
  obtain ⟨v, hv, he⟩ := hr.momentum t ht i
  obtain ⟨v', hv', he'⟩ := h.equation i
  rw [← hv.unique hv'] at he'
  apply volume_kinetic.ae_le
  filter_upwards [he, he', h.represents i] with k hk hk' hu
  have heq := fourier_internal h i k
  rw [hf, ← hr.orbital t i, ← SchwartzMap.fourier_coe] at heq
  rw [hu, hk] at hk'
  change _ = _ - (field d t *ᵥ _) i at heq
  linear_combination hk' + Complex.I * heq

private lemma work_cancel {d ψ u q w t} (hr : Regular d ψ u q w) (ht : 0 ≤ t)
    (h : IsStrongAt d ψ u t) (hf : internalForce d t (ψ t) = contactForce d (ψ t)) :
    (∫ k, ∑ i, ((star (𝓕 (fun x => ψ t x i) k)) *
      𝓕 (internalForce d t (ψ t) i) k).im ∂kineticMeasure) =
    -(∫ x, ∑ i, inner ℝ (q t i x) (w t i x)) := by
  rw [kineticMeasure, integral_withDensity_eq_integral_smul (by unfold dispersion; fun_prop)]
  rw [integral_finsetSum _ (fun i _ => integrable_pair _ _), ← Finset.sum_neg_distrib]
  simp_rw [← parseval_pair (q t _) (w t _), ← integral_neg]
  have hi (i : Spin) : Integrable (fun k => -inner ℝ (𝓕 (q t i) k) (𝓕 (w t i) k)) :=
    (integrable_pair (𝓕 (q t i)) (𝓕 (w t i))).neg
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (velocity_fourier hr ht h hf)] with k hk
  change (dispersion k : ℝ) * _ = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf, ← hr.orbital t i, ← SchwartzMap.fourier_coe, hk]
  simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

/-! ## C. Continuous-time absorption -/

/-- Conservation of kinetic, trap and spin-dependent contact energy when the internal
force equals its contact part. Both contact couplings can have either sign. -/
lemma orbital_energy_conserved {d ψ u q w} (hr : Regular d ψ u q w)
    (hs : ∀ t ≥ 0, IsStrongAt d ψ u t)
    (hf : ∀ t ≥ 0, internalForce d t (ψ t) = contactForce d (ψ t)) {t : ℝ} (ht : 0 ≤ t) :
    kinetic (u t) + (∫ x, stored d (ψ t) x) = kinetic (u 0) + ∫ x, stored d (ψ 0) x := by
  let E s := kinetic (u s) + ∫ x, stored d (ψ s) x
  have hd z (hz : 0 ≤ z) : HasDerivAt E 0 z := by
    apply ((kinetic_power_internal (hs z hz)).add (stored_rate hr z)).congr_deriv
    rw [work_cancel hr hz (hs z hz) (hf z hz)]
    ring
  exact constant_of_has_deriv_right_zero (f := E) (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- Finite-time gain is bounded by the initially stored orbital energy. The lower bound
expresses positivity of kinetic energy. Neither bound contains the drive amplitude. -/
lemma kinetic_gain_bounds {d ψ u q w} (hr : Regular d ψ u q w)
    (hs : ∀ t ≥ 0, IsStrongAt d ψ u t) (hc : d.dipole = 0)
    (hp : 0 ≤ d.densityContact) (hsum : 0 ≤ d.densityContact + d.spinContact)
    {t : ℝ} (ht : 0 ≤ t) :
    -kinetic (u 0) ≤ kinetic (u t) - kinetic (u 0) ∧
      kinetic (u t) - kinetic (u 0) ≤ ∫ x, stored d (ψ 0) x := by
  have he := orbital_energy_conserved hr hs (fun s _ => internal_contact d hc (ψ s) s) ht
  have hn : 0 ≤ ∫ x, stored d (ψ t) x :=
    integral_nonneg fun x => (stored_nonneg_iff d).2 ⟨hp, hsum⟩ (ψ t) x
  have hk : 0 ≤ kinetic (u t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor <;> linarith

/-- Every regular global spinor in the positive contact-energy region has zero net
kinetic heating rate at continuous real times, including ferromagnetic spin exchange. -/
lemma zero_heating_of_repulsive {d ψ u q w} (hr : Regular d ψ u q w)
    (hs : ∀ t ≥ 0, IsStrongAt d ψ u t)
    (hc : d.dipole = 0) (hp : 0 ≤ d.densityContact)
    (hsum : 0 ≤ d.densityContact + d.spinContact) :
    Tendsto (fun t : ℝ => (kinetic (u t) - kinetic (u 0)) / t) atTop (𝓝 0) := by
  have hb := (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => kinetic_gain_bounds hr hs hc hp hsum ht
  exact tendsto_bdd_div_atTop_nhds_zero (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) tendsto_id

/-! ## D. Longitudinal and transverse dipolar spin densities -/

/-- Spin density of the physical field in the same Cartesian basis as the dipolar tensor. -/
def spin (ψ : Wave → Spin → ℂ) : Wave → DipolarTensor.Cartesian :=
  DipolarSpinor.spinDensity DipolarSpinor.spinOne (fun p : Spin × Wave => ψ p.2 p.1)

/-- Contact parameters after restricting the dipolar multiplier to an eigenspace. -/
def effective (d : Drive) (μs : ℝ) : Drive :=
  { d with spinContact := d.spinContact + μs * d.dipole, dipole := 0 }

/-- Spectral polarization of the continuous spin-density field at almost every momentum.
A Schwartz representative is used only to invert its Fourier transform. -/
structure SpinSector (ψ : Wave → Spin → ℂ) (μs : ℝ) where
  /-- Spatial spin-density components as complex Schwartz functions. -/
  components : Spin → 𝓢(Wave, ℂ)
  /-- The components represent the physical spin density. -/
  represents : ∀ b x, components b x = (spin ψ x b : ℂ)
  /-- Spin-density Fourier components lie in the specified dipolar tensor eigenspace. -/
  polarized : ∀ᵐ k : Wave, ∀ b, (∑ a, (dipoleEntry b a k : ℂ) * 𝓕 (components a) k) =
    (μs : ℂ) * 𝓕 (components b) k

/-- Action of the Cartesian dipolar multiplier on a complex spin mode. -/
lemma tensor_action (k : Wave) (hk : k ≠ 0) (s : Spin → ℂ) (b : Spin) :
    (∑ a, (dipoleEntry b a k : ℂ) * s a) =
      3 * ((k b / ‖k‖ : ℝ) : ℂ) * (∑ a, ((k a / ‖k‖ : ℝ) : ℂ) * s a) - s b := by
  simp only [dipoleEntry, ite_eq_right hk, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp [Finset.mul_sum, mul_assoc]

/-- A transverse Fourier spin density has tensor eigenvalue minus one. -/
def transverseSector {ψ} (s : Spin → 𝓢(Wave, ℂ)) (hs : ∀ b x, s b x = (spin ψ x b : ℂ))
    (ht : ∀ᵐ k : Wave, ∑ a, (k a : ℂ) * 𝓕 (s a) k = 0) : SpinSector ψ (-1) where
  components := s
  represents := hs
  polarized := by
    have hn : ∀ᵐ k : Wave, k ≠ 0 := by simp [ae_iff]
    filter_upwards [hn, ht] with k hk h b
    rw [tensor_action k hk]
    have he : (∑ a, ((k a / ‖k‖ : ℝ) : ℂ) * 𝓕 (s a) k) = 0 := by
      simp_rw [Complex.ofReal_div, div_mul_eq_mul_div, ← Finset.sum_div, h, zero_div]
    rw [he]
    simp

/-- A longitudinal Fourier spin density has tensor eigenvalue two. -/
def longitudinalSector {ψ} (s : Spin → 𝓢(Wave, ℂ)) (hs : ∀ b x, s b x = (spin ψ x b : ℂ))
    (hl : ∀ᵐ k : Wave, ∃ z : ℂ, ∀ a, 𝓕 (s a) k = (k a : ℂ) * z) : SpinSector ψ 2 where
  components := s
  represents := hs
  polarized := by
    have hn : ∀ᵐ k : Wave, k ≠ 0 := by simp [ae_iff]
    filter_upwards [hn, hl] with k hk h b
    obtain ⟨z, hz⟩ := h
    rw [tensor_action k hk]
    simp_rw [hz, Complex.ofReal_div]
    have he : (∑ a, (k a : ℂ) ^ 2) = (‖k‖ : ℂ) ^ 2 := by
      exact_mod_cast (by simpa [Real.norm_eq_abs] using
        (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) k).symm :
        (∑ a, (k a) ^ 2) = ‖k‖ ^ 2)
    have hterm a : (k a : ℂ) / ‖k‖ * ((k a : ℂ) * z) = (k a : ℂ) ^ 2 * (z / ‖k‖) := by ring
    simp_rw [hterm, ← Finset.sum_mul, he]
    have hn' : (‖k‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hk
    norm_num only [Complex.ofReal_ofNat]
    field_simp
    ring

private lemma sector_field {ψ μs} (h : SpinSector ψ μs) (d : Drive) (x : Wave) (b : Spin) :
    DipolarHarmonicTrap.interactionField d.spinContact d.dipole (spin ψ) x b =
      ((d.spinContact + μs * d.dipole : ℝ) : ℂ) * (spin ψ x b : ℂ) := by
  have hs a : (fun y => (spin ψ y a : ℂ)) = (h.components a : Wave → ℂ) :=
    funext fun y => (h.represents a y).symm
  have he : (fun k : Wave => ∑ a, (dipoleEntry b a k : ℂ) *
      𝓕 (fun y => (spin ψ y a : ℂ)) k) =ᵐ[volume]
      ((𝓕 ((μs : ℂ) • h.components b) : 𝓢(Wave, ℂ)) : Wave → ℂ) := by
    filter_upwards [h.polarized] with k hk
    simpa [hs, ← SchwartzMap.fourier_coe] using hk b
  unfold DipolarHarmonicTrap.interactionField
  rw [Real.fourierInv_congr_ae he x, ← SchwartzMap.fourierInv_coe]
  simp [h.represents]
  ring

private lemma transfer {d d' : Drive} {ψ u t} (h : IsStrongAt d ψ u t)
    (hf : force d' t (ψ t) = force d t (ψ t)) : IsStrongAt d' ψ u t :=
  { h with integrable_force := hf.symm ▸ h.integrable_force, equation := hf.symm ▸ h.equation }

/-- All-time real kinetic heating is zero on trajectories whose dipolar spin density stays
in one Fourier eigenspace, whenever the shifted contact energy is nonnegative. -/
lemma zero_heating_in_spinSector {d ψ u q w μs}
    (hr : Regular (effective d μs) ψ u q w) (hs : ∀ t ≥ 0, IsStrongAt d ψ u t)
    (hsector : ∀ t ≥ 0, SpinSector (ψ t) μs) (hp : 0 ≤ d.densityContact)
    (hc : 0 ≤ d.densityContact + (d.spinContact + μs * d.dipole)) :
    Tendsto (fun t : ℝ => (kinetic (u t) - kinetic (u 0)) / t) atTop (𝓝 0) := by
  apply zero_heating_of_repulsive hr _ rfl hp hc
  intro t ht
  apply transfer (hs t ht)
  funext i x
  change _ = _ + _ + ∑ b, DipolarHarmonicTrap.interactionField _ _ (spin (ψ t)) x b * _
  simp only [sector_field (hsector t ht) d]
  simp [force, effective, DipolarHarmonicTrap.interactionField, spin]

/-- A trajectory with zero spin density needs only repulsive density contact, even
for arbitrarily strong spin exchange and dipolar coupling. No radial symmetry is required. -/
lemma zero_heating_of_zero_spin {d ψ u q w}
    (hr : Regular { d with spinContact := 0, dipole := 0 } ψ u q w)
    (hs : ∀ t ≥ 0, IsStrongAt d ψ u t) (hz : ∀ t ≥ 0, spin (ψ t) = 0)
    (hp : 0 ≤ d.densityContact) :
    Tendsto (fun t : ℝ => (kinetic (u t) - kinetic (u 0)) / t) atTop (𝓝 0) := by
  apply zero_heating_of_repulsive hr _ rfl hp (by simpa using hp)
  intro t ht
  apply transfer (hs t ht)
  funext i x
  have hzero := hz t ht
  unfold spin at hzero
  simp [force, hzero, DipolarHarmonicTrap.interactionField, Real.fourier_eq, Real.fourierInv_eq]

end ColdAtoms.ContactKineticHeating
