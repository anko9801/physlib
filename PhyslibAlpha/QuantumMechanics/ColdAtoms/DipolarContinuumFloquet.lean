/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarKineticHeating

/-!
# Bogoliubov variations about a driven continuum spinor

The density and spin responses give a neutral phase mode of the full nonlocal GP equation.

## i. Overview

The background is a general three-component field on three-dimensional Euclidean space.
Both the normal and conjugate variations enter the spin-density response. On a relative
periodic orbit we remove the background phase at the return time to measure multipliers.

## ii. Key results

- `force_variation` differentiates the spatial mean field in a real perturbation direction.
- `one_mem_pointSpectrum` gives a neutral mode on every nonzero relative-periodic strong solution.
- `mode_kinetic` gives the stroboscopic kinetic energy of any complex Floquet mode.

## iii. Table of contents

- A. Variation of the interaction
- B. The relative-periodic phase mode

## iv. References

- Y. Kawaguchi and M. Ueda, *Spinor Bose–Einstein condensates*. https://arxiv.org/abs/1001.2072
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarContinuumFloquet

open DipolarEuclidean DipolarTensor DipolarKineticHeating Matrix MeasureTheory Filter
open scoped FourierTransform Topology ComplexConjugate

/-- A three-component spinor field on laboratory position space. -/
abbrev Field := Wave → Spin → ℂ

/-! ## A. Variation of the interaction -/

/-- Real Cartesian spin density on physical position space. -/
def spin (u : Field) (x : Wave) : Cartesian :=
  DipolarSpinor.spinDensity DipolarSpinor.spinOne (fun z : Spin × Wave => u z.2 z.1) x

/-- Cross terms from varying the bra and the ket in the spin density. -/
def spinResponse (u v : Field) (x : Wave) (b : Fin 3) : ℝ :=
  ((star (v x)) ⬝ᵥ (DipolarSpinor.spinOne b *ᵥ u x) +
   (star (u x)) ⬝ᵥ (DipolarSpinor.spinOne b *ᵥ v x)).re

/-- Directional derivative of the number density. -/
def densityResponse (u v : Field) (x : Wave) : ℝ :=
  ∑ j, 2 * ((star (u x j)) * v x j).re

/-- Action on a perturbation with the mean fields fixed at the background. -/
def frozen (d : Drive) (t : ℝ) (u v : Field) (i : Spin) (x : Wave) : ℂ :=
  let V := (∑ j, (d.trap j * x j) ^ 2) / 2
  ((V + d.densityContact * ∑ j, ‖u x j‖ ^ 2 : ℝ) : ℂ) * v x i +
    (DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (d.zeeman t) *ᵥ v x) i +
    ∑ b, DipolarHarmonicTrap.interactionField d.spinContact d.dipole (spin u) x b *
      (DipolarSpinor.spinOne b *ᵥ v x) i

/-- Nonkinetic real-linear Bogoliubov operator at a background field. -/
def variation (d : Drive) (t : ℝ) (u v : Field) (i : Spin) (x : Wave) : ℂ :=
  frozen d t u v i x + (d.densityContact * densityResponse u v x : ℝ) * u x i +
    ∑ b, DipolarHarmonicTrap.interactionField d.spinContact d.dipole (spinResponse u v) x b *
      (DipolarSpinor.spinOne b *ᵥ u x) i

private def pert (r : ℝ) (u v : Field) : Field := fun x => u x + (r : ℂ) • v x

private lemma spin_polynomial (r : ℝ) (u v : Field) (x : Wave) (b : Fin 3) :
    spin (pert r u v) x b = spin u x b + r * spinResponse u v x b + r ^ 2 * spin v x b := by
  change (star (u x + (r : ℂ) • v x) ⬝ᵥ
    (DipolarSpinor.spinOne b *ᵥ (u x + (r : ℂ) • v x))).re = _
  simp only [spin, DipolarSpinor.spinDensity, spinResponse, star_add, star_smul,
    Complex.star_def, Complex.conj_ofReal, mulVec_add, mulVec_smul, add_dotProduct,
    dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma density_polynomial (r : ℝ) (z v : ℂ) :
    ‖z + (r : ℂ) * v‖ ^ 2 = ‖z‖ ^ 2 + r * (2 * (star z * v).re) + r ^ 2 * ‖v‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Fourier-space dipolar response to a real spin-density profile. -/
def dipoleSource (S : Wave → Cartesian) (b : Fin 3) (k : Wave) : ℂ :=
  ∑ a : Fin 3, (dipoleEntry b a k : ℂ) * 𝓕 (fun x : Wave => (S x a : ℂ)) k

/-- Absolute convergence of the transforms entering the nonlocal field. -/
def RegularSource (S : Wave → Cartesian) : Prop :=
  (∀ b, Integrable (fun x => (S x b : ℂ))) ∧ ∀ b, Integrable (dipoleSource S b)

private lemma fourier_poly (A B C : Wave → ℂ) (ha : Integrable A) (hb : Integrable B)
    (hc : Integrable C) (r : ℝ) (k : Wave) :
    𝓕 (fun x => A x + (r : ℂ) * B x + (r : ℂ) ^ 2 * C x) k =
      𝓕 A k + (r : ℂ) * 𝓕 B k + (r : ℂ) ^ 2 * 𝓕 C k := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, mul_add]
  simp_rw [mul_left_comm _ (r : ℂ), mul_left_comm _ ((r : ℂ) ^ 2)]
  have h (f : Wave → ℂ) (hf : Integrable f) := (Real.fourierIntegral_convergent_iff k).mpr hf
  simp only [Circle.smul_def, smul_eq_mul] at h
  erw [integral_add ((h A ha).add ((h B hb).const_mul (r : ℂ))) ((h C hc).const_mul ((r : ℂ)^2)),
    integral_add (h A ha) ((h B hb).const_mul _), integral_const_mul, integral_const_mul]

private lemma field_polynomial (d : Drive) (u v : Field) (A : RegularSource (spin u))
    (B : RegularSource (spinResponse u v)) (C : RegularSource (spin v)) (r : ℝ)
    (x : Wave) (b : Fin 3) :
    let F := fun S => DipolarHarmonicTrap.interactionField d.spinContact d.dipole S x b
    F (spin (pert r u v)) = F (spin u) + r * F (spinResponse u v) + (r : ℂ) ^ 2 * F (spin v) := by
  have hs (j : Fin 3) : (fun y => (spin (pert r u v) y j : ℂ)) =
      fun y => (spin u y j : ℂ) + r * (spinResponse u v y j : ℂ) +
        (r : ℂ)^2 * (spin v y j : ℂ) := by
    funext y; rw [spin_polynomial]; push_cast; ring
  have he (k : Wave) : dipoleSource (spin (pert r u v)) b k =
      dipoleSource (spin u) b k + r * dipoleSource (spinResponse u v) b k +
        (r : ℂ) ^ 2 * dipoleSource (spin v) b k := by
    unfold dipoleSource
    simp_rw [hs, fourier_poly _ _ _ (A.1 _) (B.1 _) (C.1 _)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  change _ + _ * 𝓕⁻ (dipoleSource (spin (pert r u v)) b) x = _
  simp only [DipolarHarmonicTrap.interactionField, Real.fourierInv_eq_fourier_neg]
  rw [funext he, fourier_poly _ _ _ (A.2 _) (B.2 _) (C.2 _), spin_polynomial]
  unfold dipoleSource
  push_cast; ring

/-- Directional differentiation of the complete nonkinetic GP force. All spatial integrals
are those of the three-dimensional continuum. No mode expansion of the perturbation is used. -/
lemma force_variation (d : Drive) (t : ℝ) (u v : Field) (A : RegularSource (spin u))
    (B : RegularSource (spinResponse u v)) (C : RegularSource (spin v)) (i : Spin) (x : Wave) :
    HasDerivAt (fun r : ℝ => force d t (fun y => u y + (r : ℂ) • v y) i x)
      (variation d t u v i x) 0 := by
  have lin (z w : ℂ) : HasDerivAt (fun r : ℝ => z + r * w) w 0 := by
    simpa using (Complex.ofReal_hasDerivAt.mul_const w).const_add z
  have mat (M : Matrix Spin Spin ℂ) : HasDerivAt (fun r => (M *ᵥ pert r u v x) i)
      ((M *ᵥ v x) i) 0 := by
    simpa [pert, mulVec_add, mulVec_smul] using lin ((M *ᵥ u x) i) ((M *ᵥ v x) i)
  have dens (j : Spin) : HasDerivAt (fun r => ‖pert r u v x j‖ ^ 2)
      (2 * (star (u x j) * v x j).re) 0 := by
    simp only [pert, Pi.add_apply, Pi.smul_apply, smul_eq_mul, density_polynomial]
    simpa [Pi.add_def] using! (((hasDerivAt_id (0 : ℝ)).mul_const
      (2 * (star (u x j) * v x j).re)).const_add (‖u x j‖ ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v x j‖ ^ 2))
  let F := fun S b => DipolarHarmonicTrap.interactionField d.spinContact d.dipole S x b
  have fld (b) : HasDerivAt (fun r => F (spin (pert r u v)) b) (F (spinResponse u v) b) 0 := by
    simp_rw [show ∀ r, F (spin (pert r u v)) b = F (spin u) b +
      r * F (spinResponse u v) b + (r : ℂ)^2 * F (spin v) b from fun r =>
        field_polynomial d u v A B C r x b]
    simpa [Pi.add_def] using! (lin (F (spin u) b) (F (spinResponse u v) b)).add
      ((Complex.ofReal_hasDerivAt.pow 2).mul_const (F (spin v) b))
  let V := (∑ j, (d.trap j * x j) ^ 2) / 2
  have pot := (((HasDerivAt.fun_sum (u := Finset.univ) fun j _ => dens j).const_mul
    d.densityContact).const_add V).ofReal_comp.mul (lin (u x i) (v x i))
  apply ((pot.add (mat (DipolarSpinor.fieldCoupling DipolarSpinor.spinOne (d.zeeman t)))).add
    (HasDerivAt.fun_sum fun b _ => (fld b).mul (mat (DipolarSpinor.spinOne b)))).congr_deriv
  have hzero : pert 0 u v = u := by funext y; simp [pert]
  simp [hzero, variation, frozen, pert, F, V, densityResponse, Finset.sum_add_distrib]
  ring

/-! ## B. The relative-periodic phase mode -/

/-- Infinitesimal global phase variation. -/
def phaseDirection (u : Field) : Field := fun x => Complex.I • u x

private lemma phase_spin (u : Field) : spinResponse u (phaseDirection u) = 0 := by
  funext x b
  simp [spinResponse, phaseDirection, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]

private lemma phase_density (u : Field) (x : Wave) :
    densityResponse u (phaseDirection u) x = 0 := by
  simp [densityResponse, phaseDirection, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  apply Finset.sum_eq_zero; intro j _; ring

private lemma variation_phase (d : Drive) (t : ℝ) (u : Field) (i : Spin) (x : Wave) :
    variation d t u (phaseDirection u) i x = Complex.I * force d t u i x := by
  rw [variation, phase_spin, phase_density]
  simp [force, frozen, phaseDirection, spin, DipolarHarmonicTrap.interactionField,
    Real.fourier_eq, Real.fourierInv_eq, mulVec_smul, smul_eq_mul, Finset.mul_sum,
    mul_left_comm, mul_add]

/-- Fourier-weighted strong form of the full real-linear Bogoliubov equation. -/
structure IsBdGAt (d : Drive) (ψ η : ℝ → Field) (v : ℝ → Spin → Profile) (t : ℝ) : Prop where
  represents : ∀ i, ⇑(v t i) =ᵐ[kineticMeasure] 𝓕 (fun x => η t x i)
  equation : ∀ i, ∃ w : Profile, HasDerivAt (fun s => v s i) w t ∧
    ⇑w =ᵐ[kineticMeasure] fun k => -Complex.I *
      ((dispersion k : ℝ) * v t i k + 𝓕 (variation d t (ψ t) (η t) i) k)
  background_regular : RegularSource (spin (ψ t))
  response_regular : RegularSource (spinResponse (ψ t) (η t))
  second_regular : RegularSource (spin (η t))
  profile_integrable : ∀ i, Integrable (fun x => η t x i)
  force_integrable : ∀ i, Integrable (variation d t (ψ t) (η t) i)

private lemma regular_zero : RegularSource 0 := by
  constructor
  · simp
  · intro b
    change Integrable (fun k => dipoleSource 0 b k)
    simp [dipoleSource, Real.fourier_eq]

private lemma spin_phase_eq (u : Field) : spin (phaseDirection u) = spin u := by
  funext x b
  change (star (Complex.I • u x) ⬝ᵥ (DipolarSpinor.spinOne b *ᵥ (Complex.I • u x))).re = _
  simp [spin, DipolarSpinor.spinDensity, star_smul, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]

private lemma fourier_const (z : ℂ) (f : Wave → ℂ) (k : Wave) :
    𝓕 (fun x => z * f x) k = z * 𝓕 f k := by
  exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ f z) k

/-- Every nonzero relative-periodic strong GP background supplies a nonzero neutral
Bogoliubov solution. Its return acquires precisely the phase of the background. -/
lemma phase_mode {d : Drive} {ψ : ℝ → Field} {u : ℝ → Spin → Profile}
    (h : ∀ t, IsStrongAt d ψ u t) {P : ℝ} {ζ : ℂ}
    (hp : ∀ t x i, ψ (t + P) x i = ζ * ψ t x i) (hn : ∃ i, u 0 i ≠ 0) :
    ∃ η v, (∃ i, v 0 i ≠ 0) ∧ (∀ t, IsBdGAt d ψ η v t) ∧
      (∀ t x i, η (t + P) x i = ζ * η t x i) := by
  refine ⟨fun s => phaseDirection (ψ s), fun s i => Complex.I • u s i, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hn
    exact ⟨i, smul_ne_zero Complex.I_ne_zero hi⟩
  · intro t
    constructor
    · intro i
      filter_upwards [Lp.coeFn_smul Complex.I (u t i), (h t).represents i] with k hk he
      simp [hk, he, phaseDirection, fourier_const, smul_eq_mul]
    · intro i
      obtain ⟨w, hw, he⟩ := (h t).equation i
      refine ⟨Complex.I • w, ?_, ?_⟩
      · simpa only [Pi.smul_def] using! hw.const_smul Complex.I
      filter_upwards [Lp.coeFn_smul Complex.I w, he, Lp.coeFn_smul Complex.I (u t i)]
        with k hw he hu
      simp_rw [show variation d t (ψ t) (phaseDirection (ψ t)) i =
        fun y => Complex.I * force d t (ψ t) i y from funext (variation_phase d t (ψ t) i)]
      rw [fourier_const, hw, hu]; simp only [Pi.smul_apply, he]
      simp [smul_eq_mul]; ring
    · exact ⟨(h t).spin_integrable, (h t).field_integrable⟩
    · simpa [phase_spin] using regular_zero
    · rw [spin_phase_eq]; exact ⟨(h t).spin_integrable, (h t).field_integrable⟩
    · intro i; exact ((h t).integrable_wave i).const_mul Complex.I
    · intro i
      change Integrable (fun x => variation d t (ψ t) (phaseDirection (ψ t)) i x)
      simpa only [variation_phase] using ((h t).integrable_force i).const_mul Complex.I
  · intro t x i
    simp [phaseDirection, hp, smul_eq_mul, mul_left_comm]

/-- A complex Floquet mode of the real-linear Bogoliubov equation, written as two
physical perturbations. The periodic background phase is removed in the return condition.
In the weighted space the zero mode is excluded at the initial time. -/
structure IsMode (d : Drive) (ψ : ℝ → Field) (P : ℝ) (ζ z : ℂ)
    (v w : ℝ → Spin → Profile) : Prop where
  positive_period : 0 < P
  periodic_drive : Function.Periodic d.zeeman P
  phase_norm : ‖ζ‖ = 1
  background : ∀ t x i, ψ (t + P) x i = ζ * ψ t x i
  real_solution : ∃ η, ∀ t, IsBdGAt d ψ η v t
  imag_solution : ∃ η, ∀ t, IsBdGAt d ψ η w t
  nonzero : 0 < kinetic (v 0) + kinetic (w 0)
  real_return : ∀ t i, v (t + P) i = ζ • (z.re • v t i - z.im • w t i)
  imag_return : ∀ t i, w (t + P) i = ζ • (z.im • v t i + z.re • w t i)

/-- The point spectrum in the kinetic-energy space, defined by nonzero continuum solutions
of the doubled real-linear differential equation with Floquet return conditions. -/
def pointSpectrum (d : Drive) (ψ : ℝ → Field) (P : ℝ) (ζ : ℂ) : Set ℂ :=
  {z | ∃ v w, IsMode d ψ P ζ z v w}

/-- The gauge multiplier belongs to the actual continuum point spectrum. -/
lemma one_mem_pointSpectrum {d : Drive} {ψ : ℝ → Field} {u : ℝ → Spin → Profile}
    (h : ∀ t, IsStrongAt d ψ u t) {P : ℝ} (hP : 0 < P) (hfield : Function.Periodic d.zeeman P)
    {ζ : ℂ} (hz : ‖ζ‖ = 1) (hp : ∀ t x i, ψ (t + P) x i = ζ * ψ t x i)
    (hn : ∃ i, u 0 i ≠ 0) : 1 ∈ pointSpectrum d ψ P ζ := by
  obtain ⟨η, v, ⟨i, hi⟩, hv, hη⟩ := phase_mode h hp hn
  refine ⟨v, 0, hP, hfield, hz, hp, ⟨η, hv⟩, ⟨0, fun t => ?_⟩, ?_, ?_, ?_⟩
  · constructor
    · intro i
      filter_upwards [Lp.coeFn_zero ℂ 2 kineticMeasure] with k hk
      simpa [Real.fourier_eq] using hk
    · intro i
      refine ⟨0, hasDerivAt_const _ _, ?_⟩
      filter_upwards [Lp.coeFn_zero ℂ 2 kineticMeasure] with k hk
      simp [variation, frozen, spinResponse, densityResponse,
        DipolarHarmonicTrap.interactionField, Real.fourier_eq, Real.fourierInv_eq]
      simpa using congrArg (fun a : ℂ => a = -(Complex.I * ((dispersion k : ℝ) * a))) hk |>.mpr
        (by simp)
    · exact ⟨(h t).spin_integrable, (h t).field_integrable⟩
    · convert regular_zero using 1
      funext x b; simp [spinResponse]
    · convert regular_zero using 1
      funext x b; simp [spin, DipolarSpinor.spinDensity, dotProduct, mulVec]
    · simp
    · intro j
      change Integrable (fun x => variation d t (ψ t) 0 j x)
      simp [variation, frozen, spinResponse, densityResponse, DipolarHarmonicTrap.interactionField,
        Real.fourier_eq, Real.fourierInv_eq]
  · have hh : 0 < ‖v 0 i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
    apply lt_of_lt_of_le hh
    simp only [kinetic, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, add_zero]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v 0 j‖) (Finset.mem_univ i)
  · intro t i
    simpa using profile_return (fun t => (hv t).1) hη t i
  · simp

private lemma pair_norm (r s : ℝ) (v w : Profile) :
    ‖r • v - s • w‖ ^ 2 + ‖s • v + r • w‖ ^ 2 =
      (r ^ 2 + s ^ 2) * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    RCLike.conj_to_real]
  ring

/-- Exact kinetic energy of a general complexified Bogoliubov mode after any number of
periods. The result concerns the linear perturbation, including both real directions. -/
lemma mode_kinetic {d ψ P ζ z v w} (h : IsMode d ψ P ζ z v w) (n : ℕ) :
    kinetic (v (n * P)) + kinetic (w (n * P)) =
      (‖z‖ ^ 2) ^ n * (kinetic (v 0) + kinetic (w 0)) := by
  have step (t : ℝ) : kinetic (v (t + P)) + kinetic (w (t + P)) =
      ‖z‖ ^ 2 * (kinetic (v t) + kinetic (w t)) := by
    simp only [kinetic, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.real_return, h.imag_return, norm_smul, norm_smul, h.phase_norm, one_mul, one_mul,
      pair_norm, Complex.sq_norm, Complex.normSq_apply]
    ring
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, step, ih, pow_succ]; ring

/-- Stable or neutral multipliers give zero long-time net kinetic gain per unit time in
the linearized mode. -/
lemma mode_rate_of_le_one {d ψ P ζ z v w} (h : IsMode d ψ P ζ z v w) (hz : ‖z‖ ≤ 1) :
    Tendsto (fun n : ℕ => (kinetic (v (n * P)) + kinetic (w (n * P)) -
      (kinetic (v 0) + kinetic (w 0))) / (n * P)) atTop (𝓝 0) := by
  let E := kinetic (v 0) + kinetic (w 0)
  simp_rw [mode_kinetic h]
  apply tendsto_bdd_div_atTop_nhds_zero (b := -E) (B := 0)
  · exact Eventually.of_forall fun n => by
      dsimp [E]; linarith [mul_nonneg (pow_nonneg (sq_nonneg ‖z‖) n) h.nonzero.le]
  · exact Eventually.of_forall fun n => sub_nonpos.mpr (mul_le_of_le_one_left h.nonzero.le
      (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)))
  · exact Filter.Tendsto.atTop_mul_const h.positive_period tendsto_natCast_atTop_atTop

/-- An unstable Floquet mode has unbounded net kinetic gain per unit time within the
linearized equation. -/
lemma mode_rate_of_one_lt {d ψ P ζ z v w} (h : IsMode d ψ P ζ z v w) (hz : 1 < ‖z‖) :
    Tendsto (fun n : ℕ => (kinetic (v (n * P)) + kinetic (w (n * P)) -
      (kinetic (v 0) + kinetic (w 0))) / (n * P)) atTop atTop := by
  let E := kinetic (v 0) + kinetic (w 0)
  let q := ‖z‖ ^ 2
  have hq : 1 < q := one_lt_pow₀ hz (by decide)
  have he := Real.tendsto_mul_exp_add_div_pow_atTop (b := E / P) (c := -E / P) 1
    (div_pos h.nonzero h.positive_period)
  have hl := Real.log_pos hq
  have hx : Tendsto (fun n : ℕ => n * Real.log q) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hl tendsto_natCast_atTop_atTop
  have hlim := (he.comp hx).const_mul_atTop hl
  apply hlim.congr' (Eventually.of_forall fun n => ?_)
  rw [mode_kinetic h]
  simp only [Function.comp_apply, pow_one]
  rw [show Real.exp ((n : ℝ) * Real.log q) = q ^ n by
    rw [Real.exp_nat_mul, Real.exp_log (lt_trans zero_lt_one hq)]]
  change Real.log q * ((E / P * q ^ n + -E / P) / (n * Real.log q)) =
    (q ^ n * E - E) / (n * P)
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp [hl.ne', h.positive_period.ne', hn]; ring

end ColdAtoms.DipolarContinuumFloquet
