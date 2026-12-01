/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarMixedHeating
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarUniformSpinStability
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Axial rotation and kinetic energy

Orbital and spin angular momenta both contribute to the rotating Hamiltonian.

## i. Overview

A circular Zeeman field does work at the imposed angular speed times the total torque.
The contact and dipolar contributions to this torque cancel under simultaneous rotations.
The transverse trap controls the orbital current below its oscillator frequency.
All estimates use the original global Schwartz trajectories and oscillator units.

## ii. Key results

- `magnetization_rate_eq` gives the three-component spin torque for any uniform field.
- `jacobi_conserved` proves the rotating energy identity from the laboratory GP equation.
- `kinetic_bounded` gives an initial-data bound at all forward times.
- `zero_heating` gives the limit at continuous laboratory times.
- `critical_kinetic_unbounded_iff` characterizes growth by the transverse second moment.
- `critical_kinetic_unbounded_iff_work` characterizes growth by signed circular Zeeman work.
- `exists_critical_unbounded_iff_sampled_work` reduces existence to work at complete periods.

## iii. Table of contents

- A. Orbital angular momentum and the trap
- B. Joint rotations in position and Fourier space
- C. Variation of the laboratory Hamiltonian
- D. Angular and temporal regularity
- E. Conservation and subcritical heating
- F. Transverse confinement at critical rotation
- G. Spin and orbital torque

## iv. References

- S. B. Prasad et al., *Instability of Rotationally Tuned Dipolar Bose-Einstein Condensates*.
  https://doi.org/10.1103/PhysRevLett.122.050401
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarCircularHeating

open DipolarEuclidean DipolarKineticHeating ContactKineticHeating DipolarMixedHeating
open MeasureTheory Filter Matrix
open scoped FourierTransform SchwartzMap Topology InnerProductSpace NNReal ENNReal
open LineDeriv

/-! ## A. Orbital angular momentum and the trap -/

/-- Cartesian unit vector for a laboratory axis. -/
def axis (j : Spin) : Wave := EuclideanSpace.single j 1

/-- Momentum operator in oscillator units on a spatial Schwartz profile. -/
def momentum (j : Spin) (f : 𝓢(Wave, ℂ)) : 𝓢(Wave, ℂ) :=
  (-Complex.I) • ∂_{axis j} f

private lemma momentum_hat (j : Spin) (f : 𝓢(Wave, ℂ)) (k : Wave) :
    𝓕 (momentum j f) k = (2 * Real.pi * k j : ℝ) * 𝓕 f k := by
  have hg : (inner ℝ · (axis j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis j)).hasTemperateGrowth
  simp only [momentum, FourierTransform.fourier_smul, SchwartzMap.fourier_lineDerivOp_eq,
    smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp [axis, EuclideanSpace.inner_single_right, Complex.real_smul]
  ring_nf
  simp

private lemma integrable_sq (f : 𝓢(Wave, ℂ)) : Integrable (fun x => ‖f x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_pair f f

private lemma parseval_sq (f : 𝓢(Wave, ℂ)) :
    (∫ k, ‖𝓕 f k‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using parseval_pair f f

private lemma kinetic_component {u : Profile} (f : 𝓢(Wave, ℂ))
    (hu : ⇑u =ᵐ[kineticMeasure] 𝓕 (f : Wave → ℂ)) :
    ‖u‖ ^ 2 = (∑ j : Spin, ∫ x, ‖momentum j f x‖ ^ 2) / 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  have hr : (fun k => ‖u k‖ ^ 2) =ᵐ[kineticMeasure] fun k => ‖𝓕 (f : Wave → ℂ) k‖ ^ 2 := by
    filter_upwards [hu] with k hk using by rw [hk]
  rw [integral_congr_ae hr]
  rw [kineticMeasure, integral_withDensity_eq_integral_smul (by unfold dispersion; fun_prop)]
  simp_rw [← parseval_sq (momentum _ f)]
  rw [← integral_finsetSum _ (fun j _ => integrable_sq (𝓕 (momentum j f))),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with k
  have he := PiLp.norm_sq_eq_of_L2 (fun _ : Spin => ℝ) k
  simp only [Real.norm_eq_abs, sq_abs] at he
  change (dispersion k : ℝ) * ‖𝓕 (f : Wave → ℂ) k‖ ^ 2 = _
  simp only [dispersion, Real.coe_toNNReal _ (show 0 ≤ 2 * Real.pi ^ 2 * ‖k‖ ^ 2 by positivity),
    ← SchwartzMap.fourier_coe,
    momentum_hat, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.sum_mul, ← Finset.mul_sum, ← he]
  ring

/-- The laboratory Fourier kinetic energy is half the sum of squared spatial momenta. -/
lemma kinetic_gradient {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) :
    kinetic (p.u t) = ∑ i, (∑ j : Spin, ∫ x, ‖momentum j (p.orbital t i) x‖ ^ 2) / 2 := by
  apply Finset.sum_congr rfl
  intro i _
  apply kinetic_component
  rw [show (p.orbital t i : Wave → ℂ) = fun x => p.wave t x i from funext (p.wave_eq t i)]
  exact (p.strong t ht).represents i

/-- Multiplication by a Cartesian coordinate preserves the Schwartz class. -/
def position (j : Spin) (f : 𝓢(Wave, ℂ)) : 𝓢(Wave, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (inner ℝ · (axis j)) f

private lemma position_apply (j : Spin) (f : 𝓢(Wave, ℂ)) (x : Wave) :
    position j f x = (x j : ℝ) • f x := by
  have hg : (inner ℝ · (axis j)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis j)).hasTemperateGrowth
  rw [position, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp [axis, EuclideanSpace.inner_single_right]

/-- The real orbital current in the azimuthal direction, summed over spin. -/
def orbitalZ (f : Spin → 𝓢(Wave, ℂ)) : ℝ :=
  ∑ i, ∫ x, inner ℝ (position 0 (f i) x) (momentum 1 (f i) x) -
    inner ℝ (position 1 (f i) x) (momentum 0 (f i) x)

private lemma young_current (a : ℝ) (u v : ℂ) :
    a * |inner ℝ u v| ≤ ((a * ‖u‖) ^ 2 + ‖v‖ ^ 2) / 2 := by
  by_cases ha : 0 ≤ a
  · nlinarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) ha,
      sq_nonneg (a * ‖u‖ - ‖v‖)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (abs_nonneg _)).trans (by positivity)

private lemma orbital_point (ν : ℝ) (hν : 0 ≤ ν) (f : 𝓢(Wave, ℂ)) (x : Wave) :
    ν * |inner ℝ (position 0 f x) (momentum 1 f x) -
      inner ℝ (position 1 f x) (momentum 0 f x)| ≤
    ((ν * x 0) ^ 2 + (ν * x 1) ^ 2) / 2 * ‖f x‖ ^ 2 +
      (∑ j : Spin, ‖momentum j f x‖ ^ 2) / 2 := by
  have h₀ := young_current ν (position 0 f x) (momentum 1 f x)
  have h₁ := young_current ν (position 1 f x) (momentum 0 f x)
  simp only [mul_pow, position_apply, norm_smul, Real.norm_eq_abs, sq_abs] at h₀ h₁
  have h := mul_le_mul_of_nonneg_left (abs_sub (inner ℝ (position 0 f x) (momentum 1 f x))
    (inner ℝ (position 1 f x) (momentum 0 f x))) hν
  simp only [position_apply, Fin.sum_univ_three] at h ⊢
  nlinarith only [h₀, h₁, h, sq_nonneg ‖momentum 2 f x‖]

/-- Transverse harmonic potential in oscillator units at frequency `ν`. -/
def transverse (ν : ℝ) (x : Wave) := ((ν * x 0) ^ 2 + (ν * x 1) ^ 2) / 2

private lemma transverse_integrable (ν : ℝ) (f : 𝓢(Wave, ℂ)) :
    Integrable (fun x => transverse ν x * ‖f x‖ ^ 2) := by
  have h := ((integrable_sq (position 0 f)).add (integrable_sq (position 1 f))).const_mul (ν^2 / 2)
  convert h using 1
  funext x
  simp [transverse, position_apply, mul_pow]
  ring

private lemma component_current (ν : ℝ) (hν : 0 ≤ ν) (f : 𝓢(Wave, ℂ)) :
    ν * |∫ x, inner ℝ (position 0 f x) (momentum 1 f x) -
      inner ℝ (position 1 f x) (momentum 0 f x)| ≤
    (∫ x, transverse ν x * ‖f x‖ ^ 2) + (∑ j : Spin, ∫ x, ‖momentum j f x‖ ^ 2) / 2 := by
  let g x := inner ℝ (position 0 f x) (momentum 1 f x) -
    inner ℝ (position 1 f x) (momentum 0 f x)
  have hi := (integrable_pair (position 0 f) (momentum 1 f)).sub
    (integrable_pair (position 1 f) (momentum 0 f))
  have hm := integrable_finsetSum Finset.univ (fun j _ => integrable_sq (momentum j f))
  calc
    _ ≤ ν * ∫ x, |g x| := mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hν
    _ = ∫ x, ν * |g x| := (integral_const_mul ..).symm
    _ ≤ _ := by
      rw [← integral_finsetSum _ (fun j _ => integrable_sq (momentum j f)), ← integral_div,
        ← integral_add (transverse_integrable ν f) (hm.div_const 2)]
      exact integral_mono (hi.abs.const_mul ν) ((transverse_integrable ν f).add (hm.div_const 2))
        (orbital_point ν hν f)

private lemma transverse_le_stored (d : Drive) (hax : d.trap 1 = d.trap 0)
    (hc : 0 ≤ d.densityContact) (hs : 0 ≤ d.densityContact + d.spinContact)
    (ψ : Wave → Spin → ℂ) (x : Wave) :
    transverse (d.trap 0) x * density ψ x ≤ stored d ψ x := by
  let free := { d with trap := 0 }
  have hi := (stored_nonneg_iff free).2 ⟨hc, hs⟩ ψ x
  have hn : 0 ≤ density ψ x := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [stored, trap, free, Pi.zero_apply, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_div, zero_add] at hi
  simp only [stored, trap, Fin.sum_univ_three, hax, transverse]
  nlinarith only [hi, mul_nonneg (sq_nonneg (d.trap 2 * x 2)) hn]

/-- The oscillator energy bounds the physical orbital current at every laboratory time. -/
lemma orbital_bound {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 ≤ d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) :
    d.trap 0 * |orbitalZ (p.orbital t)| ≤
      kinetic (p.u t) + ∫ x, stored (reference d) (p.wave t) x := by
  let ν := d.trap 0
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => component_current ν hν (p.orbital t i)
  have ht' := Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun i => ∫ x,
    inner ℝ (position 0 (p.orbital t i) x) (momentum 1 (p.orbital t i) x) -
    inner ℝ (position 1 (p.orbital t i) x) (momentum 0 (p.orbital t i) x))
  have hi := integrable_finsetSum Finset.univ (fun i _ => transverse_integrable ν (p.orbital t i))
  have hpot := integral_mono hi (p.regular.integrable t) (fun x => by
    change (∑ i, transverse ν x * ‖p.orbital t i x‖ ^ 2) ≤ _
    simp only [p.wave_eq]
    simpa only [density, Finset.mul_sum, reference, ν] using
      transverse_le_stored (reference d) hax hc hs (p.wave t) x)
  rw [integral_finsetSum _ (fun i _ => transverse_integrable ν (p.orbital t i))] at hpot
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← kinetic_gradient p ht] at h
  unfold orbitalZ
  exact ((mul_le_mul_of_nonneg_left ht' hν).trans h).trans (by linarith)

/-! ## B. Joint rotations in position and Fourier space -/

/-- Rotation of a Cartesian triple about the laboratory z axis. -/
def turn {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) (z : Spin → E) : Spin → E :=
  ![Real.cos a • z 0 - Real.sin a • z 1, Real.sin a • z 0 + Real.cos a • z 1, z 2]

lemma turn_neg_turn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℝ) (z : Spin → E) : turn (-a) (turn a z) = z := by
  funext i
  fin_cases i <;> simp [turn, smul_add, smul_sub, smul_smul] <;>
    match_scalars <;> nlinarith [Real.sin_sq_add_cos_sq a]

/-- The spatial rotation paired with the rotation of the three spin components. -/
def spatial (a : ℝ) : Wave ≃ₗᵢ[ℝ] Wave where
  toFun x := WithLp.toLp 2 (turn a x.ofLp)
  invFun x := WithLp.toLp 2 (turn (-a) x.ofLp)
  left_inv x := congrArg (WithLp.toLp 2) (turn_neg_turn a x.ofLp)
  right_inv x := by simpa using congrArg (WithLp.toLp 2) (turn_neg_turn (-a) x.ofLp)
  map_add' x y := by ext i; fin_cases i <;> simp [turn] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [turn] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2, turn, Fin.sum_univ_three, Real.norm_eq_abs]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq a

/-- Rotate the spin by the active angle and pull back the orbital coordinate by its inverse. -/
def rotated (a : ℝ) (f : Spin → 𝓢(Wave, ℂ)) : Spin → 𝓢(Wave, ℂ) :=
  turn a (fun i => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (spatial (-a)).toContinuousLinearEquiv (f i))

private lemma rotated_apply (a : ℝ) (f : Spin → 𝓢(Wave, ℂ)) (x : Wave) (i : Spin) :
    rotated a f i x = turn a (fun j => f j (spatial (-a) x)) i := by
  fin_cases i <;> simp [rotated, turn]

private lemma rotated_hat (a : ℝ) (f : Spin → 𝓢(Wave, ℂ)) (k : Wave) (i : Spin) :
    𝓕 (rotated a f i) k = turn a (fun j => 𝓕 (f j) (spatial (-a) k)) i := by
  let g j := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (spatial (-a)).toContinuousLinearEquiv (f j)
  have he j : 𝓕 (g j) k = 𝓕 (f j) (spatial (-a) k) :=
    Real.fourier_comp_linearIsometry (spatial (-a)) (f j) k
  change 𝓕 (turn a g i) k = _
  have hr (c : ℝ) (v : 𝓢(Wave, ℂ)) : 𝓕 (c • v) = c • 𝓕 v :=
    (SchwartzMap.fourierTransformCLM ℝ).map_smul c v
  fin_cases i <;> simp [turn, FourierTransform.fourier_sub, FourierTransform.fourier_add, hr, he]

private lemma turn_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (z v : Spin → E) :
    (∑ b, inner ℝ (turn a z b) (turn a v b)) = ∑ b, inner ℝ (z b) (v b) := by
  simp [turn, Fin.sum_univ_three, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (inner ℝ (z 0) (v 0) + inner ℝ (z 1) (v 1)) * Real.sin_sq_add_cos_sq a

private lemma turn_projection (a : ℝ) (k : Wave) (z : Spin → ℂ) :
    (∑ j, ((spatial a k j : ℝ) : ℂ) * turn a z j) = ∑ j, ((k j : ℝ) : ℂ) * z j := by
  have ht : (Real.sin a : ℂ)^2 + (Real.cos a : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq a
  simp [spatial, turn, Fin.sum_univ_three, Complex.real_smul]
  simp only [Complex.ofReal_sin, Complex.ofReal_cos] at ht
  linear_combination ((k 0 : ℂ) * z 0 + (k 1 : ℂ) * z 1) * ht

/-- Longitudinal projection formula for the shifted three-dimensional dipolar symbol. -/
lemma mode_formula (c : ℝ) {k : Wave} (hk : k ≠ 0) (z : Spin → ℂ) (b : Spin) :
    mode c k z b = (3 * c / ‖k‖^2 : ℝ) • ((k b : ℝ) • (∑ j, ((k j : ℝ) : ℂ) * z j)) -
      (c + floorCoupling c) • z b := by
  rw [mode, tensor_action k hk]
  simp [Complex.real_smul, div_mul_eq_mul_div, ← Finset.sum_div]
  ring

private lemma mode_turn (c a : ℝ) {k : Wave} (hk : k ≠ 0) (z : Spin → ℂ) :
    mode c (spatial a k) (turn a z) = turn a (mode c k z) := by
  have hn : spatial a k ≠ 0 := by simpa using hk
  funext i
  rw [mode_formula c hn, turn_projection, (spatial a).norm_map]
  fin_cases i <;> simp [turn, spatial, mode_formula c hk, Complex.real_smul] <;> ring

private lemma residual_invariant (c a : ℝ) (s : Spin → 𝓢(Wave, ℂ)) :
    (∑ b, inner ℝ (((rotated a s) b).toLp 2 volume)
      (residual c (fun j => ((rotated a s) j).toLp 2 volume) b)) =
    ∑ b, inner ℝ ((s b).toLp 2 volume) (residual c (fun j => (s j).toLp 2 volume) b) := by
  rw [residual_integral, residual_integral, ← (spatial (-a)).measurePreserving.integral_comp
    (spatial (-a)).toHomeomorph.measurableEmbedding (fun k => ∑ b,
      inner ℝ (𝓕 (s b) k) (mode c k (fun j => 𝓕 (s j) k) b))]
  apply integral_congr_ae
  have hn : ∀ᵐ k : Wave, k ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with k hk
  let l := spatial (-a) k
  have hl : l ≠ 0 := by simpa [l] using hk
  have he : spatial a l = k := (spatial a).apply_symm_apply k
  simp only [rotated_hat]
  change (∑ b, inner ℝ (turn a (fun i => 𝓕 (s i) l) b)
    (mode c k (turn a (fun i => 𝓕 (s i) l)) b)) = _
  rw [← he, mode_turn c a hl, he]
  exact turn_pair ..

/-- The infinitesimal active joint rotation, including the rotation of the argument. -/
def tangent (f : Spin → 𝓢(Wave, ℂ)) (i : Spin) : 𝓢(Wave, ℂ) :=
  ![-f 1, f 0, 0] i + position 1 (∂_{axis 0} (f i)) - position 0 (∂_{axis 1} (f i))

private lemma spatial_zero (x : Wave) : spatial 0 x = x := by
  ext i
  fin_cases i <;> simp [spatial, turn]

private lemma rotated_zero (f : Spin → 𝓢(Wave, ℂ)) : rotated 0 f = f := by
  funext i
  ext x
  rw [rotated_apply, neg_zero, spatial_zero]
  fin_cases i <;> simp [turn]

private lemma spatial_deriv (x : Wave) :
    HasDerivAt (fun a => spatial (-a) x)
      (x 1 • axis 0 - x 0 • axis 1) 0 := by
  have h := DipolarUniformSpinStability.rotate_deriv (-1) 0 x.ofLp
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Spin => ℝ)).symm
  convert e.hasFDerivAt.comp_hasDerivAt 0 h using 1
  · funext a
    ext i
    fin_cases i <;> simp [e, spatial, turn, DipolarUniformSpinStability.rotate]
  · ext i
    fin_cases i <;> simp [e, axis, DipolarRotatingField.axis, DipolarUniformSpinStability.rotate,
      crossProduct]

private lemma orbital_deriv (f : 𝓢(Wave, ℂ)) (x : Wave) :
    HasDerivAt (fun a => f (spatial (-a) x))
      (position 1 (∂_{axis 0} f) x - position 0 (∂_{axis 1} f) x) 0 := by
  have h := (f.differentiable (spatial (-0) x)).hasFDerivAt.comp_hasDerivAt 0 (spatial_deriv x)
  simpa [Function.comp_def, spatial_zero, position_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv] using h

private lemma turn_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Spin → E} {v : Spin → E} (h : ∀ i, HasDerivAt (fun a => f a i) (v i) 0)
    (i : Spin) : HasDerivAt (fun a => turn a (f a) i) (![-f 0 1, f 0 0, 0] i + v i) 0 := by
  fin_cases i
  · convert (((Real.hasDerivAt_cos 0).smul (h 0)).sub ((Real.hasDerivAt_sin 0).smul (h 1))) using 1
    · rfl
    · simp [sub_eq_add_neg, add_comm]
  · convert (((Real.hasDerivAt_sin 0).smul (h 0)).add ((Real.hasDerivAt_cos 0).smul (h 1))) using 1
    · rfl
    · simp
  · simpa [turn] using h 2

private lemma tangent_apply (f : Spin → 𝓢(Wave, ℂ)) (x : Wave) (i : Spin) :
    HasDerivAt (fun a => rotated a f i x) (tangent f i x) 0 := by
  simp only [rotated_apply]
  convert turn_deriv (f := fun a j => f j (spatial (-a) x))
    (fun j => orbital_deriv (f j) x) i using 1
  fin_cases i <;> simp [tangent, spatial_zero] <;> abel

private lemma pair_lp (f g : 𝓢(Wave, ℂ)) :
    inner ℝ (f.toLp 2 volume) (g.toLp 2 volume) = ∫ x, inner ℝ (f x) (g x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg]

private def pair (f g : Spin → 𝓢(Wave, ℂ)) :=
  ∑ i, inner ℝ ((f i).toLp 2 volume) ((g i).toLp 2 volume)

private lemma pair_integral (f g : Spin → 𝓢(Wave, ℂ)) :
    pair f g = ∫ x, ∑ i, inner ℝ (f i x) (g i x) := by
  simp only [pair, pair_lp, integral_finsetSum _ (fun i _ => integrable_pair (f i) (g i))]

private lemma pair_invariant (a : ℝ) (f g : Spin → 𝓢(Wave, ℂ)) :
    pair (rotated a f) (rotated a g) = pair f g := by
  rw [pair_integral, pair_integral, ← (spatial (-a)).measurePreserving.integral_comp
    (spatial (-a)).toHomeomorph.measurableEmbedding (fun x => ∑ i, inner ℝ (f i x) (g i x))]
  simp only [rotated_apply, turn_pair]

/-- Angular differentiability in the ordinary particle norm. This is a regularity
condition on a single spatial profile, independent of the equation of motion. -/
def AngularSmooth (f : Spin → 𝓢(Wave, ℂ)) : Prop :=
  ∀ i, HasDerivAt (fun a => (rotated a f i).toLp 2 volume)
    ((tangent f i).toLp 2 volume) 0

private lemma turn_I (a : ℝ) (f : Spin → 𝓢(Wave, ℂ)) :
    rotated a (fun i => Complex.I • f i) = fun i => Complex.I • rotated a f i := by
  funext i
  ext x
  simp only [rotated_apply, smul_apply, smul_eq_mul]
  fin_cases i <;> simp [turn, Complex.real_smul] <;> ring

private lemma I_lp (f : 𝓢(Wave, ℂ)) :
    (Complex.I • f).toLp 2 volume = Complex.I • f.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul _ _

private lemma I_pair (f g : 𝓢(Wave, ℂ)) :
    inner ℝ ((Complex.I • f).toLp 2 volume) (g.toLp 2 volume) =
      -inner ℝ (f.toLp 2 volume) ((Complex.I • g).toLp 2 volume) := by
  rw [pair_lp, pair_lp, ← integral_neg]
  congr 1
  funext x
  simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

private lemma tangent_skew (f g : Spin → 𝓢(Wave, ℂ))
    (hf : AngularSmooth f) (hg : AngularSmooth g) :
    pair (fun i => Complex.I • tangent f i) g = pair f (fun i => Complex.I • tangent g i) := by
  have hr i := (hf i).const_smul Complex.I
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hr i).inner ℝ (hg i)
  have he : (fun a => ∑ i, inner ℝ (Complex.I • (rotated a f i).toLp 2 volume)
      ((rotated a g i).toLp 2 volume)) = fun _ : ℝ => pair (fun i => Complex.I • f i) g := by
    funext a
    simpa only [turn_I, pair, I_lp] using
      pair_invariant a (fun i => Complex.I • f i) g
  simp only [Pi.smul_def, he, rotated_zero, Finset.sum_add_distrib] at h
  have hz := h.unique (hasDerivAt_const 0 _)
  simp only [← I_lp] at hz
  simp only [I_pair (f _) (tangent g _), Finset.sum_neg_distrib] at hz
  unfold pair
  linarith

/-- The generator expectation for simultaneous orbital and spin rotations. -/
def totalZ (f : Spin → 𝓢(Wave, ℂ)) : ℝ :=
  ∑ i, inner ℝ ((Complex.I • tangent f i).toLp 2 volume) ((f i).toLp 2 volume)

/-! ## C. Variation of the laboratory Hamiltonian -/

private lemma turn_add {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : ℝ) (z : Spin → E) :
    turn (a+b) z = turn a (turn b z) := by
  funext i
  fin_cases i <;> simp [turn, Real.cos_add, Real.sin_add, smul_sub, smul_add, smul_smul] <;> module

private lemma spatial_add (a b : ℝ) (x : Wave) : spatial (a+b) x = spatial a (spatial b x) :=
  congrArg (WithLp.toLp 2) (turn_add a b x.ofLp)

private lemma rotated_add (a b : ℝ) (f : Spin → 𝓢(Wave, ℂ)) :
    rotated (a+b) f = rotated a (rotated b f) := by
  funext i
  ext x
  simp only [rotated_apply, neg_add_rev, spatial_add, turn_add]

/-- Free kinetic Hamiltonian on Schwartz profiles in the Fourier convention of the fork. -/
def free (f : 𝓢(Wave, ℂ)) : 𝓢(Wave, ℂ) :=
  𝓕⁻ ((2 * Real.pi ^ 2) • ∑ j : Spin, position j (position j (𝓕 f)))

private lemma free_hat (f : 𝓢(Wave, ℂ)) (k : Wave) :
    𝓕 (free f) k = (dispersion k : ℝ) • 𝓕 f k := by
  have he := PiLp.norm_sq_eq_of_L2 (fun _ : Spin => ℝ) k
  simp only [Real.norm_eq_abs, sq_abs] at he
  rw [show (dispersion k : ℝ) = 2 * Real.pi^2 * ‖k‖^2 from Real.coe_toNNReal _ (by positivity), he]
  simp [free, position_apply, Fin.sum_univ_three, Complex.real_smul]
  ring

private lemma free_symmetric (f g : 𝓢(Wave, ℂ)) :
    inner ℝ ((free f).toLp 2 volume) (g.toLp 2 volume) =
      inner ℝ (f.toLp 2 volume) ((free g).toLp 2 volume) := by
  simp only [pair_lp, ← parseval_pair (free f) g, ← parseval_pair f (free g), free_hat,
    real_inner_smul_left, real_inner_smul_right]

private lemma free_rotated (a : ℝ) (f : Spin → 𝓢(Wave, ℂ)) :
    (fun i => free (rotated a f i)) = rotated a (fun i => free (f i)) := by
  funext i
  apply (FourierTransform.fourierEquiv ℂ 𝓢(Wave, ℂ)).injective
  ext k
  change 𝓕 (free (rotated a f i)) k = 𝓕 (rotated a (fun b => free (f b)) i) k
  simp only [free_hat, rotated_hat]
  have he : dispersion (spatial (-a) k) = dispersion k := by simp [dispersion]
  rw [he]
  fin_cases i <;> simp [turn, Complex.real_smul] <;> ring

private lemma pair_comm (f g : Spin → 𝓢(Wave, ℂ)) : pair f g = pair g f :=
  Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

private lemma kinetic_torque (f : Spin → 𝓢(Wave, ℂ)) (hf : AngularSmooth f) :
    pair (fun i => free (f i)) (tangent f) = 0 := by
  let F a := pair (fun i => free (f i)) (rotated a f)
  have he a : F (-a) = F a := by
    dsimp only [F]
    rw [← pair_invariant a (fun i => free (f i)) (rotated (-a) f), ← rotated_add,
      add_neg_cancel, rotated_zero, ← free_rotated]
    rw [show pair (fun i => free (rotated a f i)) f = pair (rotated a f) (fun i => free (f i)) from
      Finset.sum_congr rfl fun i _ => free_symmetric _ _, pair_comm]
  have h : HasDerivAt F (pair (fun i => free (f i)) (tangent f)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (hasDerivAt_const 0 ((free (f i)).toLp 2 volume)).inner ℝ (hf i)
  have hn := (show HasDerivAt F _ (-(0 : ℝ)) by simpa using h).comp 0 ((hasDerivAt_id (0 : ℝ)).neg)
  have hneg : HasDerivAt (fun a => F (-a)) (-(pair (fun i => free (f i)) (tangent f))) 0 := by
    simpa [Function.comp_def] using hn
  simp only [he] at hneg
  linarith [h.unique hneg]

private lemma gp_velocity {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (i : Spin) :
    Complex.I • p.w t i = free (p.orbital t i) + p.f t i := by
  apply (FourierTransform.fourierEquiv ℂ 𝓢(Wave, ℂ)).injective
  ext k
  have hr : (fun x => p.wave t x i) = (p.orbital t i : Wave → ℂ) :=
    funext fun x => (p.wave_eq t i x).symm
  have ha := laboratory_fourier p ht i
  rw [hr, ← SchwartzMap.fourier_coe] at ha
  have he : (𝓕 (Complex.I • p.w t i) : 𝓢(Wave, ℂ)) =ᵐ[volume]
      (𝓕 (free (p.orbital t i) + p.f t i) : 𝓢(Wave, ℂ)) := by
    filter_upwards [ha] with y hy
    simp [FourierTransform.fourier_smul, FourierTransform.fourier_add, free_hat, hy,
      Complex.real_smul, ← mul_assoc]
  exact congrFun ((Continuous.ae_eq_iff_eq volume (SchwartzMap.continuous _)
    (SchwartzMap.continuous _)).mp he) k

private lemma velocity_pair {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t)
    (v : Spin → 𝓢(Wave, ℂ)) :
    pair (fun i => Complex.I • v i) (p.w t) =
      -(pair (fun i => free (p.orbital t i)) v + pair (p.f t) v) := by
  rw [pair_comm (fun i => free _) v, pair_comm (p.f t) v]
  simp only [pair, I_pair, gp_velocity p ht]
  have hadd (f g : 𝓢(Wave, ℂ)) : (f+g).toLp 2 volume = f.toLp 2 volume + g.toLp 2 volume :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add f g
  simp only [hadd, inner_add_right, Finset.sum_add_distrib, Finset.sum_neg_distrib]

private lemma spatial_continuous : Continuous (fun z : ℝ × Wave => spatial (-z.1) z.2) := by
  change Continuous (fun z : ℝ × Wave => WithLp.toLp 2 (turn (-z.1) z.2.ofLp))
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Spin => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [turn, smul_eq_mul] <;> fun_prop

private lemma integral_spatial (a : ℝ) (f : Wave → ℝ) :
    (∫ x, f (spatial a x)) = ∫ x, f x :=
  (spatial a).measurePreserving.integral_comp (spatial a).toHomeomorph.measurableEmbedding f

/-- An infinitesimal spatial rotation integrates to zero. Fubini along a unit interval
of angles avoids any global bound on the supremum of the angular derivative. -/
private lemma angular_integral_zero {e g : Wave → ℝ} (he : Integrable e) (hg : Integrable g)
    (hc : Continuous g) (hd : ∀ x, HasDerivAt (fun a => e (spatial (-a) x)) (g x) 0) :
    ∫ x, g x = 0 := by
  let μ : Measure ℝ := volume.restrict (Set.uIoc 0 1)
  have hc' := hc.comp spatial_continuous
  have hi : Integrable (fun z : ℝ × Wave => g (spatial (-z.1) z.2)) (μ.prod volume) := by
    apply (integrable_prod_iff hc'.aestronglyMeasurable).2
    constructor
    · exact .of_forall fun a => (spatial (-a)).measurePreserving.integrable_comp_of_integrable hg
    · change Integrable (fun a : ℝ => ∫ x, ‖g (spatial (-a) x)‖) μ
      simp_rw [integral_spatial _ (fun x => ‖g x‖)]
      exact integrableOn_const (by simp)
  have hder a x : HasDerivAt (fun b => e (spatial (-b) x)) (g (spatial (-a) x)) a := by
    have h₀ := hd (spatial (-a) x)
    rw [← sub_self a] at h₀
    have hh := h₀.comp (h := fun b : ℝ => b-a) a
      (show HasDerivAt (fun b : ℝ => b-a) 1 a by simpa using (hasDerivAt_id a).sub_const a)
    simpa [Function.comp_def, ← spatial_add,
      show ∀ b : ℝ, a - b + -a = -b by intro b; ring] using hh
  have hFTC x : (∫ a in (0:ℝ)..1, g (spatial (-a) x)) = e (spatial (-1) x) - e x := by
    have hh : Continuous (fun a : ℝ => (a,x)) := continuous_id.prodMk continuous_const
    have hcont := Continuous.comp (g := fun z : ℝ × Wave => g (spatial (-z.1) z.2))
      (f := fun a : ℝ => (a,x)) hc' hh
    simpa [spatial_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b => e (spatial (-b) x)) (f' := fun b => g (spatial (-b) x))
      (a := (0:ℝ)) (b := 1) (fun a _ => hder a x) (hcont.intervalIntegrable ..)
  have hswap := intervalIntegral_integral_swap (f := fun a x => g (spatial (-a) x)) hi
  simp_rw [hFTC, integral_spatial _ g] at hswap
  have hi' : Integrable (fun x => e (spatial (-1) x)) :=
    (spatial (-1)).measurePreserving.integrable_comp_of_integrable he
  rw [integral_sub hi' he,
    integral_spatial] at hswap
  simpa using hswap

private lemma trap_spatial (d : Drive) (ha : d.trap 1 = d.trap 0) (a : ℝ) (x : Wave) :
    trap d (spatial a x) = trap d x := by
  simp [trap, spatial, turn, Fin.sum_univ_three, ha]
  linear_combination (d.trap 0 ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) * Real.sin_sq_add_cos_sq a

private lemma singlet_turn (a : ℝ) (z : Spin → ℂ) : singlet (turn a z) = singlet z := by
  simp [turn, singlet, Fin.sum_univ_three, Complex.real_smul]
  linear_combination (z 0 ^ 2 + z 1 ^ 2) * Complex.sin_sq_add_cos_sq (a : ℂ)

private lemma stored_rotated (d : Drive) (ha : d.trap 1 = d.trap 0)
    (f : Spin → 𝓢(Wave, ℂ)) (a : ℝ) (x : Wave) :
    stored d (fun y i => rotated a f i y) x = stored d (fun y i => f i y) (spatial (-a) x) := by
  have hr := turn_pair a (fun i => f i (spatial (-a) x)) (fun i => f i (spatial (-a) x))
  simp only [real_inner_self_eq_norm_sq] at hr
  simp only [stored, rotated_apply, density, hr, singlet_turn, trap_spatial d ha]

private lemma stored_variation (d : Drive) (x : Wave) {ψ : ℝ → Wave → Spin → ℂ}
    {v : Spin → ℂ} (h : ∀ i, HasDerivAt (fun a => ψ a x i) (v i) 0) :
    HasDerivAt (fun a => stored d (ψ a) x)
      (2 * ∑ i, inner ℝ (contactForce d (ψ 0) i x) (v i)) 0 := by
  let z := ψ 0 x
  have hr := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h i).norm_sq
  have hsing := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h i).pow 2
  have hr' : HasDerivAt (fun a => density (ψ a) x) (2 * ∑ i, inner ℝ (z i) (v i)) 0 := by
    simpa [density, z, Finset.mul_sum] using hr
  have ha : HasDerivAt (fun a => singlet (ψ a x)) ((2 : ℝ) • ∑ i, z i * v i) 0 := by
    simpa [singlet, z, Complex.real_smul, Finset.mul_sum, mul_assoc] using hsing
  apply (((hr'.const_mul _).add (((hr'.pow 2).const_mul _).div_const 2)).sub
    ((ha.norm_sq.const_mul _).div_const 2)).congr_deriv
  have hx (A y w : ℂ) : inner ℝ (A * star y) w = inner ℝ A (y * w) := by
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm, mul_left_comm]
    ring
  simp only [contactForce, inner_sub_left, ← Complex.real_smul, real_inner_smul_left, hx,
    Finset.sum_sub_distrib, ← Finset.mul_sum, real_inner_smul_right, inner_sum]
  dsimp [z]
  ring

private lemma contact_torque {d : Drive} (p : Trajectory d) (ha : d.trap 1 = d.trap 0) (t : ℝ) :
    pair (p.q t) (tangent (p.orbital t)) = 0 := by
  let f := p.orbital t
  let g x := 2 * ∑ i, inner ℝ (p.q t i x) (tangent f i x)
  have hq i x : contactForce (reference d) (p.wave t) i x = p.q t i x :=
    (congrFun (p.regular.orbital t i) x).symm
  have hd x : HasDerivAt (fun a => stored (reference d) (p.wave t) (spatial (-a) x)) (g x) 0 := by
    have h := stored_variation (reference d) x (ψ := fun a y i => rotated a f i y)
      (fun i => tangent_apply f x i)
    have he (a : ℝ) := stored_rotated (reference d) (by exact ha) f a x
    simp only [he, rotated_zero, f, p.wave_eq, hq, g] at h ⊢
    exact h
  have hg : Integrable g := (integrable_finsetSum _ (fun i _ => integrable_pair _ _)).const_mul 2
  have hc : Continuous g := by dsimp [g]; fun_prop
  have hz := angular_integral_zero (p.regular.integrable t) hg hc hd
  simp only [g, integral_const_mul, ← pair_integral] at hz
  linarith

private def spinVal (z : Spin → ℂ) (b : Spin) := (star z ⬝ᵥ (DipolarSpinor.spinOne b *ᵥ z)).re

private lemma spin_turn (a : ℝ) (z : Spin → ℂ) (b : Spin) :
    spinVal (turn a z) b = turn a (spinVal z) b := by
  have ht := Real.sin_sq_add_cos_sq a
  fin_cases b <;> simp [spinVal, turn, DipolarSpinor.spinOne, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin,
    Complex.real_smul]
  · ring
  · ring
  · linear_combination (2 * ((z 0).re * (z 1).im - (z 0).im * (z 1).re)) * ht

private lemma spin_deriv {z : ℝ → Spin → ℂ} {v : Spin → ℂ}
    (hz : ∀ i, HasDerivAt (fun a => z a i) (v i) 0) (b : Spin) :
    HasDerivAt (fun a => spinVal (z a) b) (spinSlope (z 0) v b) 0 := by
  let J := DipolarSpinor.spinOne b
  have hJ i : HasDerivAt (fun a => (J *ᵥ z a) i) ((J *ᵥ v) i) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hz j).const_mul _
  have h i := ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hz i)).mul (hJ i))
  have hsum := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i)
  apply hsum.congr_deriv
  fin_cases b <;> simp [J, spinSlope, DipolarSpinor.spinOne, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
    Complex.mul_re, Complex.mul_im] <;> ring

private lemma spin_tangent {d : Drive} (p : Trajectory d) (t : ℝ) (b : Spin) (x : Wave) :
    tangent (p.s t) b x = (spinSlope (p.wave t x) (fun i => tangent (p.orbital t) i x) b : ℂ) := by
  let f := p.orbital t
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (spin_deriv (fun i => tangent_apply f x i) b)
  have he a : rotated a (p.s t) b x = (spinVal (fun i => rotated a f i x) b : ℂ) := by
    simp only [rotated_apply, spin_turn, p.density_eq, f, p.wave_eq]
    change turn a (fun j => (spinVal (p.wave t (spatial (-a) x)) j : ℂ)) b = _
    fin_cases b <;> simp [turn, Complex.real_smul]
  apply (tangent_apply (p.s t) x b).unique
  simpa only [he, rotated_zero, Function.comp_def, f, p.wave_eq, Complex.ofRealCLM_apply] using h

private lemma residual_torque (c : ℝ) (s : Spin → 𝓢(Wave, ℂ)) (hs : AngularSmooth s) :
    (∑ b, inner ℝ (residual c (fun j => (s j).toLp 2 volume) b)
      ((tangent s b).toLp 2 volume)) = 0 := by
  have h := residual_variation c hs
  simp only [rotated_zero, residual_invariant] at h
  exact h.unique (hasDerivAt_const 0 _)

private lemma tangent_integral (s : Spin → 𝓢(Wave, ℂ)) (b : Spin) :
    (∫ x, tangent s b x).re = ![-(∫ x, s 1 x).re, (∫ x, s 0 x).re, 0] b := by
  let g := position 1 (∂_{axis 0} (s b)) - position 0 (∂_{axis 1} (s b))
  have hzero : (∫ x, (g x).re) = 0 := by
    apply angular_integral_zero ((s b).integrable.re) g.integrable.re
      (Complex.continuous_re.comp g.continuous)
    intro x
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (orbital_deriv (s b) x)
  have he : (fun x => tangent s b x) = fun x => (![-s 1, s 0, 0] b) x + g x := by
    funext x
    simp [tangent, g]
    abel
  have hg : (∫ x, (g x).re) = (∫ x, g x).re := integral_re g.integrable
  rw [he, integral_add (![-s 1, s 0, 0] b).integrable g.integrable, Complex.add_re,
    ← hg, hzero, add_zero]
  fin_cases b <;> simp [integral_neg]

private lemma torque {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    {t : ℝ} (ht : 0 ≤ t) (hf : AngularSmooth (p.orbital t)) (hs : AngularSmooth (p.s t)) :
    2 * pair (fun i => Complex.I • tangent (p.orbital t) i) (p.w t) =
      d.zeeman t 0 * magnetization p t 1 - d.zeeman t 1 * magnetization p t 0 := by
  let v := tangent (p.orbital t)
  have h := force_pairing p t v (tangent (p.s t)) (spin_tangent p t)
  rw [← pair_integral, ← pair_integral, contact_torque p hax t, residual_torque _ _ hs] at h
  simp [tangent_integral, Fin.sum_univ_three, magnetization] at h ⊢
  change 2 * pair (fun i => Complex.I • v i) (p.w t) = _
  rw [velocity_pair p ht v, kinetic_torque _ hf]
  linarith

private lemma charge_split {d : Drive} (p : Trajectory d) (t : ℝ) :
    totalZ (p.orbital t) = orbitalZ (p.orbital t) + magnetization p t 2 := by
  let f := p.orbital t
  let S : Spin → 𝓢(Wave, ℂ) := ![-f 1, f 0, 0]
  have h i x : inner ℝ ((Complex.I • tangent f i) x) (f i x) =
      (inner ℝ (position 0 (f i) x) (momentum 1 (f i) x) -
        inner ℝ (position 1 (f i) x) (momentum 0 (f i) x)) +
          inner ℝ (Complex.I * S i x) (f i x) := by
    simp only [tangent, momentum, position_apply, smul_apply, smul_eq_mul, sub_apply, add_apply,
      Complex.real_smul, S]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hS x : (∑ i, inner ℝ (Complex.I * S i x) (f i x)) = (p.s t 2 x).re := by
    simp [p.density_eq, spin, DipolarSpinor.spinDensity, DipolarSpinor.spinOne,
      Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, S, f, p.wave_eq, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
      Complex.mul_re, Complex.mul_im]
    ring
  have hi i : Integrable (fun x => inner ℝ (Complex.I * S i x) (f i x)) :=
    integrable_pair (Complex.I • S i) (f i)
  change pair (fun i => Complex.I • tangent f i) f = orbitalZ f + _
  have hj i : Integrable (fun x => inner ℝ (position 0 (f i) x) (momentum 1 (f i) x) -
      inner ℝ (position 1 (f i) x) (momentum 0 (f i) x)) :=
    (integrable_pair _ _).sub (integrable_pair _ _)
  simp only [pair, pair_lp, h, fun i => integral_add (hj i) (hi i),
    Finset.sum_add_distrib, orbitalZ]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [hS, magnetization]
  rw [show (∫ x, (p.s t 2 x).re) = (∫ x, p.s t 2 x).re from integral_re (p.s t 2).integrable]

/-! ## D. Angular and temporal regularity -/

private lemma rotated_deriv (f : Spin → 𝓢(Wave, ℂ)) (a : ℝ) (x : Wave) (i : Spin) :
    HasDerivAt (fun b => rotated b f i x) (rotated a (tangent f) i x) a := by
  let y := spatial (-a) x
  have hd j := tangent_apply f y j
  have h : HasDerivAt (fun b => rotated (a+b) f i x) (rotated a (tangent f) i x) 0 := by
    simp only [rotated_add a, rotated_apply a]
    fin_cases i
    · exact ((hd 0).const_smul _).sub ((hd 1).const_smul _)
    · exact ((hd 0).const_smul _).add ((hd 1).const_smul _)
    · exact hd 2
  have hh := (show HasDerivAt _ _ (a-a) from sub_self a ▸ h).comp_sub_const a a
  simpa using hh

private lemma turn_norm_le (a : ℝ) (z : Spin → ℂ) (i : Spin) :
    ‖turn a z i‖ ≤ ∑ j, ‖z j‖ := by
  have hc j : ‖Real.cos a • z j‖ ≤ ‖z j‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hs j : ‖Real.sin a • z j‖ ≤ ‖z j‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  simp only [Fin.sum_univ_three]
  fin_cases i
  · exact (norm_sub_le ..).trans (by linarith [hc 0, hs 1, norm_nonneg (z 2)])
  · exact (norm_add_le ..).trans (by linarith [hs 0, hc 1, norm_nonneg (z 2)])
  · change ‖z 2‖ ≤ _
    linarith [norm_nonneg (z 0), norm_nonneg (z 1)]

private lemma radial_envelope (f : Spin → 𝓢(Wave, ℂ)) :
    ∃ W : Wave → ℝ, MemLp W 2 volume ∧ ∀ a i x, ‖rotated a f i x‖ ≤ W x := by
  obtain ⟨k, hk⟩ := Measure.HasTemperateGrowth.exists_eLpNorm_lt_top
    (μ := (volume : Measure Wave)) 2 inferInstance
  let w (x : Wave) := (1 + ‖x‖) ^ (-(k : ℝ))
  have hw : MemLp w 2 volume := hk
  let C (i : Spin) := 2 ^ k * (Finset.Iic (k,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) (f i)
  have hle i x : ‖f i x‖ ≤ C i * w x := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0)) le_rfl le_rfl (f i) x
    have hp : 0 < 1 + ‖x‖ := by positivity
    dsimp only [w]
    rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp _)]
    simpa [C, mul_comm] using h
  refine ⟨fun x => (∑ i, C i) * w x, hw.const_mul _, ?_⟩
  intro a i x
  dsimp only
  rw [rotated_apply, Finset.sum_mul]
  apply (turn_norm_le ..).trans
  exact Finset.sum_le_sum fun j _ => by simpa [w] using hle j (spatial (-a) x)

private lemma slope_bound (f : Spin → 𝓢(Wave, ℂ)) {W : Wave → ℝ}
    (hW : ∀ a i x, ‖rotated a (tangent f) i x‖ ≤ W x) (a : ℝ) (i : Spin) (x : Wave) :
    ‖a⁻¹ • (rotated a f i x - f i x)‖ ≤ W x := by
  have hn : 0 ≤ W x := (norm_nonneg _).trans (hW 0 i x)
  by_cases ha : a = 0
  · simpa [ha] using hn
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun b _ => (rotated_deriv f b x i).hasDerivWithinAt) (fun b _ => hW b i x)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ a)
  simp only [rotated_zero, sub_zero] at h
  rw [norm_smul, norm_inv, ← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr ha)]
  exact h

/-- Every spatial Schwartz triple is differentiable under simultaneous rotations in the
particle norm. The angular derivative can be unbounded as an operator on unrestricted L². -/
lemma angular_smooth (f : Spin → 𝓢(Wave, ℂ)) : AngularSmooth f := by
  intro i
  obtain ⟨W, hW, hb⟩ := radial_envelope (tangent f)
  let r (a : ℝ) := a⁻¹ • (rotated a f i - f i) - tangent f i
  have hr a x : ‖r a x‖ ≤ 2 * ‖W x‖ := by
    have h₁ := slope_bound f hb a i x
    have h₂ := hb 0 i x
    rw [rotated_zero] at h₂
    apply (norm_sub_le _ _).trans
    change ‖a⁻¹ • (rotated a f i x - f i x)‖ + ‖tangent f i x‖ ≤ _
    linarith [le_abs_self (W x), Real.norm_eq_abs (W x)]
  have hlim x : Tendsto (fun a => ‖r a x‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h := (tangent_apply f x i).tendsto_slope_zero
    simp only [zero_add, rotated_zero] at h
    simpa [r, Complex.real_smul] using (tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2
  have hI : Integrable (fun x => (2 * ‖W x‖) ^ 2) := by
    have hp : MemLp W (↑(2 : ℕ)) volume := hW
    simpa [mul_pow] using (hp.integrable_norm_pow (by decide)).const_mul (2^2 : ℝ)
  have h := tendsto_integral_filter_of_dominated_convergence (f := fun _ : Wave => (0:ℝ))
    (F := fun a x => ‖r a x‖ ^ 2) _ (.of_forall fun a => by fun_prop)
    (.of_forall fun a => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hr a x) 2) hI (ae_of_all _ hlim)
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm a : ‖(r a).toLp 2 volume‖ ^ 2 = ∫ x, ‖r a x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using pair_lp (r a) (r a)
  have hl := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simp only [← hnorm, Function.comp_def, Real.sqrt_sq (norm_nonneg _),
    integral_zero, Real.sqrt_zero] at hl
  have he a : (r a).toLp 2 volume = a⁻¹ • ((rotated a f i).toLp 2 volume - (f i).toLp 2 volume) -
      (tangent f i).toLp 2 volume := by
    change (SchwartzMap.toLpCLM ℝ ℂ 2 volume) _ = _
    simp only [r, map_sub, map_smul, SchwartzMap.toLpCLM_apply]
  simpa only [he, zero_add, rotated_zero] using hl

private abbrev particle (f : 𝓢(Wave, ℂ)) := f.toLp 2 volume

private lemma position_symmetric (j : Spin) (f g : 𝓢(Wave, ℂ)) :
    inner ℝ (particle (position j f)) (particle g) =
      inner ℝ (particle f) (particle (position j g)) := by
  simp only [pair_lp, position_apply, real_inner_smul_left, real_inner_smul_right]

private lemma position_norm (j : Spin) (f : 𝓢(Wave, ℂ)) :
    ‖particle (position j f)‖ ^ 2 = ∫ x, (x j)^2 * ‖f x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq, position_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] using pair_lp (position j f) (position j f)

private lemma position_local {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    (t : ℝ) (j : Spin) (hj : j = 0 ∨ j = 1) (i : Spin) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖particle (position j (p.orbital s i))‖ ≤ C := by
  let E s := ∫ x, stored (reference d) (p.wave s) x
  have he : ContinuousAt E t := (stored_rate p.regular t).continuousAt
  refine ⟨Real.sqrt (2 * (E t + 1) / (d.trap 0)^2), ?_⟩
  filter_upwards [he.eventually_lt_const (show E t < E t + 1 by linarith)] with s hE
  have hpoint x : ((d.trap 0)^2 / 2) * ((x j)^2 * ‖p.orbital s i x‖^2) ≤
      stored (reference d) (p.wave s) x := by
    apply le_trans _ (transverse_le_stored (reference d) hax hc hs (p.wave s) x)
    have hd := Finset.single_le_sum (s := Finset.univ) (f := fun l => ‖p.wave s x l‖ ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ i)
    change _ ≤ transverse (d.trap 0) x * density (p.wave s) x
    rw [p.wave_eq]
    have hh : (d.trap 0)^2 / 2 * (x j)^2 ≤ transverse (d.trap 0) x := by
      rcases hj with rfl | rfl <;> unfold transverse <;>
        nlinarith [sq_nonneg (d.trap 0 * x 0), sq_nonneg (d.trap 0 * x 1)]
    rw [← mul_assoc]
    exact mul_le_mul hh hd (sq_nonneg _) (by unfold transverse; positivity)
  have hi : Integrable (fun x => (x j)^2 * ‖p.orbital s i x‖^2) := by
    simpa only [position_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      integrable_sq (position j (p.orbital s i))
  have h := integral_mono (hi.const_mul _) (p.regular.integrable s) hpoint
  rw [integral_const_mul, ← position_norm] at h
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (sq_pos_of_pos hν)]
  change _ ≤ E s at h
  linarith

private lemma packet_momentum_le {u : Profile} (f : 𝓢(Wave, ℂ))
    (hu : ⇑u =ᵐ[kineticMeasure] 𝓕 (f : Wave → ℂ)) (j : Spin) :
    ‖particle (momentum j f)‖ ≤ 2 * ‖u‖ := by
  have h := kinetic_component f hu
  have he i : ‖particle (momentum i f)‖^2 = ∫ x, ‖momentum i f x‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using pair_lp (momentum i f) (momentum i f)
  simp_rw [← he] at h
  have hle := Finset.single_le_sum (s := Finset.univ) (f := fun i => ‖particle (momentum i f)‖^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [norm_nonneg u, norm_nonneg (particle (momentum j f)), sq_nonneg ‖u‖]

private abbrev forwardSlope (t : ℝ) := 𝓝[Set.Ici (0 : ℝ) \ {t}] t

private lemma momentum_slope {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (i j : Spin) :
    Tendsto (fun s => particle (momentum j (slope (fun z => p.orbital z i) t s)))
      (forwardSlope t) (𝓝 (particle (momentum j (p.w t i)))) := by
  obtain ⟨v, hv, hvk⟩ := p.regular.momentum t ht i
  suffices h : Tendsto
    (fun s => ‖particle (momentum j (slope (fun z => p.orbital z i) t s - p.w t i))‖)
      (forwardSlope t) (𝓝 0) by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    convert h using 1
    funext s
    congr 1
    let P := (-Complex.I) • (lineDerivOpCLM ℂ 𝓢(Wave, ℂ) (axis j))
    change _ = (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (P (_ - _))
    rw [map_sub, map_sub]
    rfl
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp (hv.tendsto_slope.mono_left
    (nhdsWithin_mono t (show Set.Ici (0:ℝ) \ {t} ⊆ {t}ᶜ from fun _ hs => hs.2)))
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (g := fun s => 2 * ‖slope (fun z => p.u z i) t s - v‖)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    apply packet_momentum_le
    let a := (s-t)⁻¹
    let f := p.orbital s i - p.orbital t i
    have hrep z (hz : 0 ≤ z) : ⇑(p.u z i) =ᵐ[kineticMeasure]
      (𝓕 (p.orbital z i) : 𝓢(Wave, ℂ)) := by
      rw [SchwartzMap.fourier_coe,
        show (p.orbital z i : Wave → ℂ) = fun x => p.wave z x i from funext (p.wave_eq z i)]
      exact (p.strong z hz).represents i
    have hu := Lp.coeFn_sub (a • (p.u s i - p.u t i)) v
    have hr (A : ℝ) (g : 𝓢(Wave, ℂ)) : 𝓕 (A • g) = A • 𝓕 g :=
      (SchwartzMap.fourierTransformCLM ℝ).map_smul A g
    filter_upwards [hu, Lp.coeFn_smul a (p.u s i - p.u t i), Lp.coeFn_sub (p.u s i) (p.u t i),
      hrep s hs.1, hrep t ht, hvk] with k h₁ h₂ h₃ h₄ h₅ h₆
    change (a • (p.u s i - p.u t i) - v : Profile) k =
      𝓕 ((a • f - p.w t i : 𝓢(Wave, ℂ)) : Wave → ℂ) k
    rw [← SchwartzMap.fourier_coe]
    simp [reference, field, DipolarSpinor.fieldCoupling] at h₆
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, Pi.smul_apply, Pi.sub_apply, f, FourierTransform.fourier_sub,
      smul_apply, sub_apply, hr]
  · simpa using hlim.const_mul 2

private lemma moving_pair {ι : Type*} {l : Filter ι} {u v : ι → 𝓢(Wave, ℂ)}
    {U V : 𝓢(Wave, ℂ)} (j : Spin) (hu : Tendsto (fun n => particle (u n)) l (𝓝 (particle U)))
    (hv : Tendsto (fun n => particle (v n)) l (𝓝 (particle V)))
    (hb : ∃ C : ℝ, ∀ᶠ n in l, ‖particle (position j (v n))‖ ≤ C) :
    Tendsto (fun n => inner ℝ (particle (u n)) (particle (position j (v n)))) l
      (𝓝 (inner ℝ (particle U) (particle (position j V)))) := by
  obtain ⟨C, hC⟩ := hb
  have hz : Tendsto (fun n => inner ℝ (particle (u n) - particle U) (particle (position j (v n)))) l
    (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (g := fun n => ‖particle (u n) - particle U‖ * C)
    · filter_upwards [hC] with n hn
      exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const C
  have hh : Tendsto (fun n => inner ℝ (particle (position j U)) (particle (v n))) l
      (𝓝 (inner ℝ (particle (position j U)) (particle V))) := tendsto_const_nhds.inner hv
  simp_rw [position_symmetric] at hh
  simpa [inner_sub_left] using hz.add hh

private abbrev chargeForm (f g : Spin → 𝓢(Wave, ℂ)) :=
  pair (fun i => Complex.I • tangent f i) g

private lemma chargeForm_symm (f g : Spin → 𝓢(Wave, ℂ)) : chargeForm f g = chargeForm g f :=
  (tangent_skew f g (angular_smooth f) (angular_smooth g)).trans (pair_comm ..)

private def spinAction (f : Spin → 𝓢(Wave, ℂ)) (i : Spin) := Complex.I • ![-f 1, f 0, 0] i

private lemma chargeForm_eq (f g : Spin → 𝓢(Wave, ℂ)) :
    chargeForm f g = ∑ i, (
      (inner ℝ (particle (momentum 1 (f i))) (particle (position 0 (g i))) -
      inner ℝ (particle (momentum 0 (f i))) (particle (position 1 (g i)))) +
      inner ℝ (particle (spinAction f i)) (particle (g i))) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [pair_lp, ← integral_sub (integrable_pair _ _) (integrable_pair _ _)]
  have hi : Integrable (fun x => inner ℝ (momentum 1 (f i) x) (position 0 (g i) x) -
      inner ℝ (momentum 0 (f i) x) (position 1 (g i) x)) :=
    (integrable_pair (momentum 1 (f i)) (position 0 (g i))).sub
    (integrable_pair (momentum 0 (f i)) (position 1 (g i)))
  rw [← integral_add hi (integrable_pair (spinAction f i) (g i))]
  congr 1
  funext x
  simp [tangent, momentum, position_apply, spinAction, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
    Complex.mul_re, Complex.mul_im, Complex.real_smul]
  ring

private lemma particle_slope (f : ℝ → 𝓢(Wave, ℂ)) (s t : ℝ) :
    particle (slope f t s) = slope (fun z => particle (f z)) t s := by
  change (SchwartzMap.toLpCLM ℝ ℂ 2 volume) _ = _
  simp only [slope_def_module, map_smul, map_sub, SchwartzMap.toLpCLM_apply]

private lemma chargeForm_slope (v : Spin → 𝓢(Wave, ℂ)) (f : ℝ → Spin → 𝓢(Wave, ℂ)) (s t : ℝ) :
    chargeForm v (fun i => slope (fun z => f z i) t s) =
      slope (fun z => chargeForm v (f z)) t s := by
  simp only [chargeForm, pair, ← particle.eq_def, particle_slope]
  simp only [slope_def_module, real_inner_smul_right,
    inner_sub_right, ← Finset.mul_sum, Finset.sum_sub_distrib, smul_eq_mul]

private lemma spinAction_limit {ι : Type*} {l : Filter ι}
    {f : ι → Spin → 𝓢(Wave, ℂ)} {F : Spin → 𝓢(Wave, ℂ)}
    (hf : ∀ j, Tendsto (fun n => particle (f n j)) l (𝓝 (particle (F j)))) (i : Spin) :
    Tendsto (fun n => particle (spinAction (f n) i)) l (𝓝 (particle (spinAction F i))) := by
  have hn (u : 𝓢(Wave, ℂ)) : particle (-u) = -particle u :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_neg _
  fin_cases i
  · simpa [spinAction, I_lp, hn, particle] using (hf 1).neg.const_smul Complex.I
  · simpa [spinAction, I_lp, particle] using (hf 0).const_smul Complex.I
  · simp [spinAction, particle]; exact tendsto_const_nhds

private lemma form_limit {ι : Type*} {l : Filter ι} {f g : ι → Spin → 𝓢(Wave, ℂ)}
    {F G : Spin → 𝓢(Wave, ℂ)}
      (hf : ∀ i, Tendsto (fun n => particle (f n i)) l (𝓝 (particle (F i))))
    (hg : ∀ i, Tendsto (fun n => particle (g n i)) l (𝓝 (particle (G i))))
    (hm : ∀ j i, Tendsto (fun n => particle (momentum j (f n i))) l
      (𝓝 (particle (momentum j (F i)))))
    (hb : ∀ j, j = 0 ∨ j = 1 → ∀ i, ∃ C : ℝ, ∀ᶠ n in l, ‖particle (position j (g n i))‖ ≤ C) :
    Tendsto (fun n => chargeForm (f n) (g n)) l (𝓝 (chargeForm F G)) := by
  simp only [chargeForm_eq]
  apply tendsto_finsetSum
  intro i _
  exact (((moving_pair 0 (hm 1 i) (hg i) (hb 0 (Or.inl rfl) i)).sub
    (moving_pair 1 (hm 0 i) (hg i) (hb 1 (Or.inr rfl) i))).add
    ((spinAction_limit hf i).inner (hg i)))

/-- Differentiate the quadratic form using momentum difference quotients. Local bounds
on transverse position moments suffice because position can be moved to a fixed test vector. -/
private lemma charge_rate_stable {d : Drive} (p : Trajectory d)
    (hax : d.trap 1 = d.trap 0) (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => totalZ (p.orbital s))
      (2 * chargeForm (p.orbital t) (p.w t)) (Set.Ici 0) t := by
  let F := forwardSlope t
  let v (s : ℝ) (i : Spin) := slope (fun z => p.orbital z i) t s
  have hf i : Tendsto (fun s => particle (v s i)) F (𝓝 (particle (p.w t i))) := by
    simp only [v, particle_slope]
    exact (p.wave_deriv t i).tendsto_slope.mono_left (nhdsWithin_mono t (fun _ h => h.2))
  have hg i : Tendsto (fun s => particle (p.orbital s i)) F (𝓝 (particle (p.orbital t i))) :=
    (p.wave_deriv t i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb j hj i := (position_local p hax hν hc hs t j hj i).imp fun C h => h.filter_mono
    (show F ≤ 𝓝 t from nhdsWithin_le_nhds)
  have h₁ := form_limit hf hg (fun j i => momentum_slope p ht i j) hb
  have h₂ : Tendsto (fun s => chargeForm (p.orbital t) (v s)) F
    (𝓝 (chargeForm (p.orbital t) (p.w t))) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.inner (hf i)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have he s : slope (fun z => totalZ (p.orbital z)) t s =
      chargeForm (v s) (p.orbital s) + chargeForm (p.orbital t) (v s) := by
    rw [chargeForm_symm (v s), chargeForm_slope, chargeForm_slope]
    simp only [slope_def_field]
    rw [chargeForm_symm (p.orbital s) (p.orbital t)]
    unfold totalZ chargeForm pair
    ring
  rw [funext he]
  rw [chargeForm_symm (p.w t) (p.orbital t)] at h₁
  simpa only [two_mul] using h₁.add h₂

/-! ## E. Conservation and subcritical heating -/

/-- The conserved laboratory energy minus the imposed angular speed times total angular momentum. -/
def jacobi {d : Drive} (p : Trajectory d) (Ω t : ℝ) :=
  energy p t - Ω * (orbitalZ (p.orbital t) + magnetization p t 2)

/-- The axial component of the total angular momentum changes at the rate of the external
Zeeman torque in an axisymmetric trap, for any applied field. -/
lemma angular_momentum_rate {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt
      (fun s => orbitalZ (p.orbital s) + magnetization p s 2)
      (d.zeeman t 0 * magnetization p t 1 - d.zeeman t 1 * magnetization p t 0)
      (Set.Ici 0) t := by
  have hJ := charge_rate_stable p hax hν hc hs ht
  unfold chargeForm at hJ
  rw [torque p hax ht (angular_smooth _) (angular_smooth _)] at hJ
  simpa only [charge_split] using hJ

/-- The rotating Hamiltonian responds only to the applied-field velocity relative to a rigid
rotation. The torque identity remains valid when the driving field traces an ellipse. -/
lemma jacobi_rate {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    (Ω : ℝ) {t : ℝ} (ht : 0 ≤ t) {v : DipolarTensor.Cartesian}
    (hv : ∀ i, HasDerivAt (fun z => d.zeeman z i) (v i) t) :
    HasDerivWithinAt (jacobi p Ω)
      ((∑ b, v b * magnetization p t b) -
        Ω * (d.zeeman t 0 * magnetization p t 1 - d.zeeman t 1 * magnetization p t 0))
      (Set.Ici 0) t := by
  exact (energy_rate p ht hv).hasDerivWithinAt.sub
    ((angular_momentum_rate p hax hν hc hs ht).const_mul Ω)

/-- The laboratory GP equation conserves the rotating Hamiltonian for an arbitrary tilted
circular field in an axisymmetric trap. No polarization condition is required. -/
lemma jacobi_conserved {d : Drive} (p : Trajectory d)
    (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hc₁ : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) : jacobi p Ω t = jacobi p Ω 0 := by
  have hd s (hs : 0 ≤ s) : HasDerivWithinAt (jacobi p Ω) 0 (Set.Ici 0) s := by
    let b := DipolarUniformSpinStability.rotate (Ω * s) B
    have hb := (hasDerivAt_pi.1 (DipolarUniformSpinStability.rotate_deriv Ω s B))
    have hb' i : HasDerivAt (fun a => d.zeeman a i)
        ((Ω • crossProduct DipolarRotatingField.axis b) i) s := by simpa only [hB] using hb i
    apply (jacobi_rate p hax hν hc hc₁ Ω hs hb').congr_deriv
    simp [DipolarRotatingField.axis, crossProduct, Fin.sum_univ_three, hB, b]
    ring
  exact constant_of_has_deriv_right_zero (f := jacobi p Ω) (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono (fun _ h => h.1))
    (fun s hs => (hd s hs.1).mono (fun z hz => le_trans hs.1 hz)) t ⟨ht, le_rfl⟩

/-- A uniform bound for the Cartesian sum of absolute field components over a circular drive. -/
def fieldSize (B : DipolarTensor.Cartesian) := 2 * (|B 0| + |B 1|) + |B 2|

/-- The componentwise absolute field sum is uniformly bounded along the entire circle. -/
lemma field_size (B : DipolarTensor.Cartesian) (a : ℝ) :
    ∑ b, |DipolarUniformSpinStability.rotate a B b| ≤ fieldSize B := by
  have hc i := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (abs_nonneg (B i))
  have hs i := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one a) (abs_nonneg (B i))
  have h₁ := abs_sub (Real.cos a * B 0) (Real.sin a * B 1)
  have h₂ := abs_add_le (Real.sin a * B 0) (Real.cos a * B 1)
  simp only [abs_mul] at h₁ h₂
  simp [DipolarUniformSpinStability.rotate, Fin.sum_univ_three, fieldSize]
  linarith [hc 0, hc 1, hs 0, hs 1]

/-- Uniform physical kinetic bound at every real forward time, below the transverse trap
frequency. The constant depends only on the parameters and the initial state. -/
lemma kinetic_bounded {d : Drive} (p : Trajectory d)
    (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hΩ : |Ω| < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) :
    kinetic (p.u t) ≤ (jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|)) /
      (1 - |Ω| / d.trap 0) := by
  have hν := lt_of_le_of_lt (abs_nonneg Ω) hΩ
  have hfrac : |Ω| / d.trap 0 < 1 := (div_lt_one hν).mpr hΩ
  have hm : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz := abs_dot_le (d.zeeman t) _ (mag_bound p ht)
  have hsize := field_size B (Ω * t)
  rw [← hB t] at hsize
  have he := jacobi_conserved p hax hB hν hc hs ht
  have hL := mul_le_mul_of_nonneg_left (orbital_bound p hax hν.le hc hs ht)
    (div_nonneg (abs_nonneg Ω) hν.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hν.ne'] at hL
  have hp : 0 ≤ ∫ x, stored (reference d) (p.wave t) x :=
    integral_nonneg fun x => (stored_nonneg_iff (reference d)).2 ⟨hc, hs⟩ _ x
  have hn : 0 ≤ nonlocalEnergy p t :=
    div_nonneg (residual_nonneg _ _) (by norm_num)
  have hM := mul_le_mul_of_nonneg_left (mag_bound p ht 2) (abs_nonneg Ω)
  have hmul (x : ℝ) : Ω * x ≤ |Ω| * |x| := (le_abs_self (Ω * x)).trans_eq (abs_mul Ω x)
  rw [le_div_iff₀ (sub_pos.mpr hfrac)]
  unfold jacobi energy at he ⊢
  nlinarith only [he, neg_le_of_abs_le hz, mul_le_mul_of_nonneg_left hsize hm, hn, hL, hM,
    hmul (orbitalZ (p.orbital t)), hmul (magnetization p t 2), mul_nonneg hp (sub_pos.mpr hfrac).le]

/-- Zero asymptotic net kinetic heating at continuous laboratory times for any subcritical
circular Zeeman drive, including finite-amplitude motion of a mixed dipolar spin density. -/
lemma zero_heating {d : Drive} (p : Trajectory d)
    (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hΩ : |Ω| < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 0) := by
  apply tendsto_bdd_div_atTop_nhds_zero (b := -kinetic (p.u 0))
  · exact .of_forall fun t => by
      linarith [show 0 ≤ kinetic (p.u t) from Finset.sum_nonneg fun _ _ => sq_nonneg _]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact sub_le_sub_right (kinetic_bounded p hax hB hΩ hc hs ht) _
  · exact tendsto_id

/-! ## F. Transverse confinement at critical rotation -/

/-- Half the unnormalised transverse second moment of the particle density. -/
def transverseMoment (f : Spin → 𝓢(Wave, ℂ)) : ℝ :=
  ∑ i, ∫ x, transverse 1 x * ‖f i x‖ ^ 2

lemma transverseMoment_nonneg (f : Spin → 𝓢(Wave, ℂ)) : 0 ≤ transverseMoment f :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun x => by unfold transverse; positivity

/-- Kinetic energy in the rotating frame after completing the transverse magnetic squares. -/
def magneticKinetic (a : ℝ) (f : Spin → 𝓢(Wave, ℂ)) : ℝ :=
  ∑ i, (‖(momentum 0 (f i)).toLp 2 volume + a • (position 1 (f i)).toLp 2 volume‖ ^ 2 +
    ‖(momentum 1 (f i)).toLp 2 volume - a • (position 0 (f i)).toLp 2 volume‖ ^ 2 +
    ‖(momentum 2 (f i)).toLp 2 volume‖ ^ 2) / 2

lemma magneticKinetic_nonneg (a : ℝ) (f : Spin → 𝓢(Wave, ℂ)) : 0 ≤ magneticKinetic a f :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma position_moment (f : 𝓢(Wave, ℂ)) :
    (‖particle (position 0 f)‖ ^ 2 + ‖particle (position 1 f)‖ ^ 2) / 2 =
      ∫ x, transverse 1 x * ‖f x‖ ^ 2 := by
  have hi (j : Spin) : Integrable (fun x : Wave => (x j)^2 * ‖f x‖^2) := by
    simpa only [position_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      integrable_sq (position j f)
  rw [position_norm, position_norm, ← integral_add (hi 0) (hi 1), ← integral_div]
  congr 1
  funext x
  simp [transverse]
  ring

/-- Magnetic square completion on the continuum laboratory wave, valid for every trial speed. -/
lemma magneticKinetic_eq {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    magneticKinetic a (p.orbital t) = kinetic (p.u t) + a ^ 2 * transverseMoment (p.orbital t) -
      a * orbitalZ (p.orbital t) := by
  rw [kinetic_gradient p ht]
  unfold magneticKinetic transverseMoment orbitalZ
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let f := p.orbital t i
  have hn (g : 𝓢(Wave, ℂ)) : (∫ x, ‖g x‖ ^ 2) = ‖particle g‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (pair_lp g g).symm
  rw [← position_moment, integral_sub (integrable_pair _ _) (integrable_pair _ _),
    ← pair_lp, ← pair_lp]
  simp only [Fin.sum_univ_three, hn, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, particle]
  rw [real_inner_comm ((momentum 0 f).toLp 2 volume) ((position 1 f).toLp 2 volume),
    real_inner_comm ((momentum 1 f).toLp 2 volume) ((position 0 f).toLp 2 volume)]
  ring

/-- The reference energy controls the transverse moment including on the stable cone boundary. -/
lemma moment_le_stored {d : Drive} (p : Trajectory d) (t : ℝ)
    (hax : d.trap 1 = d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    d.trap 0 ^ 2 * transverseMoment (p.orbital t) ≤ ∫ x, stored (reference d) (p.wave t) x := by
  let ν := d.trap 0
  have hi := integrable_finsetSum Finset.univ (fun i _ => transverse_integrable ν (p.orbital t i))
  have h := integral_mono hi (p.regular.integrable t) (fun x => by
    change (∑ i, transverse ν x * ‖p.orbital t i x‖ ^ 2) ≤ _
    simp only [p.wave_eq]
    simpa only [density, Finset.mul_sum, reference, ν] using
      transverse_le_stored (reference d) hax hc hs (p.wave t) x)
  have he x : transverse ν x = ν ^ 2 * transverse 1 x := by unfold transverse; ring
  rw [integral_finsetSum _ (fun i _ => transverse_integrable ν (p.orbital t i))] at h
  simpa only [he, mul_assoc, integral_const_mul, ← Finset.mul_sum, transverseMoment, ν] using h

/-- The covariant kinetic energy stays bounded at the critical speed, for either sense of
rotation and every tilt. The bound uses the initial Jacobi energy and particle number. -/
lemma critical_magneticKinetic_le {d : Drive} (p : Trajectory d)
    (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) :
    magneticKinetic Ω (p.orbital t) ≤ jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|) := by
  have he := jacobi_conserved p hax hB hν hc hs ht
  have hp := moment_le_stored p t hax hc hs
  rw [← hcrit, sq_abs] at hp
  have hm : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsize := field_size B (Ω * t)
  rw [← hB t] at hsize
  have hz := abs_dot_le (d.zeeman t) _ (mag_bound p ht)
  have hM := mul_le_mul_of_nonneg_left (mag_bound p ht 2) (abs_nonneg Ω)
  have hn : 0 ≤ nonlocalEnergy p t := div_nonneg (residual_nonneg _ _) (by norm_num)
  have hspin := le_abs_self (Ω * magnetization p t 2)
  rw [abs_mul] at hspin
  rw [magneticKinetic_eq p ht]
  unfold jacobi energy at he ⊢
  linarith only [he, hp, hn, hspin, hM, neg_le_of_abs_le hz, mul_le_mul_of_nonneg_left hsize hm]

/-- Cauchy-Schwarz for axial orbital angular momentum and the transverse spatial moment. -/
lemma orbitalZ_sq_le {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) :
    orbitalZ (p.orbital t) ^ 2 ≤ 4 * transverseMoment (p.orbital t) * kinetic (p.u t) := by
  apply sub_nonpos.mp
  have h (z : ℝ) := magneticKinetic_nonneg z (p.orbital t)
  simp_rw [magneticKinetic_eq p ht] at h
  simpa only [discrim, neg_sq] using discrim_le_zero
    (show ∀ z : ℝ, 0 ≤ transverseMoment (p.orbital t) * (z * z) +
      (-orbitalZ (p.orbital t)) * z + kinetic (p.u t) from fun z => by linarith only [h z])

/-- The square roots of the physical kinetic and transverse trap energies differ by at most
the square root of the covariant kinetic energy, with the sharp coefficient one. -/
lemma sqrt_energy_gap_le {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    |√(kinetic (p.u t)) - √(a ^ 2 * transverseMoment (p.orbital t))| ≤
      √(magneticKinetic a (p.orbital t)) := by
  let K := kinetic (p.u t)
  let V := a ^ 2 * transverseMoment (p.orbital t)
  let L := a * orbitalZ (p.orbital t)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := mul_nonneg (sq_nonneg _) (transverseMoment_nonneg _)
  have hD : L ^ 2 ≤ 4 * V * K := by
    dsimp only [L, V, K]
    linarith only [mul_le_mul_of_nonneg_left (orbitalZ_sq_le p ht) (sq_nonneg a)]
  have H : L ≤ 2 * √V * √K := by
    apply (le_abs_self L).trans
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow (2 * √V), mul_pow 2, Real.sq_sqrt hK, Real.sq_sqrt hV]
    linarith
  apply Real.abs_le_sqrt
  rw [magneticKinetic_eq p ht]
  change (√K - √V) ^ 2 ≤ K + V - L
  nlinarith only [Real.sq_sqrt hK, Real.sq_sqrt hV, H]

/-- On a single global critical orbit, the laboratory kinetic energy is unbounded exactly
when the transverse spatial second moment is unbounded. -/
lemma critical_kinetic_unbounded_iff {d : Drive} (p : Trajectory d)
    (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    (∀ R : ℝ, ∃ t ≥ 0, R < kinetic (p.u t)) ↔
      ∀ R : ℝ, ∃ t ≥ 0, R < transverseMoment (p.orbital t) := by
  let C := jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|)
  have hC t (ht : 0 ≤ t) : magneticKinetic Ω (p.orbital t) ≤ C :=
    critical_magneticKinetic_le p hax hB hν hcrit hc hs ht
  have hΩ : 0 < Ω ^ 2 := by rw [← sq_abs, hcrit]; positivity
  constructor
  · intro h R
    obtain ⟨t, ht, hK⟩ := h (2 * C + 2 * Ω ^ 2 * R)
    have hh := magneticKinetic_nonneg (2 * Ω) (p.orbital t)
    have hm := hC t ht
    rw [magneticKinetic_eq p ht] at hh hm
    refine ⟨t, ht, (mul_lt_mul_iff_right₀ hΩ).mp ?_⟩
    linarith only [hh, hm, hK]
  · intro h R
    obtain ⟨t, ht, hM⟩ := h ((2 * C + 2 * R) / Ω ^ 2)
    rw [div_lt_iff₀ hΩ] at hM
    have hh := magneticKinetic_nonneg (Ω / 2) (p.orbital t)
    have hm := hC t ht
    rw [magneticKinetic_eq p ht] at hh hm
    exact ⟨t, ht, by linarith only [hh, hm, hM]⟩

/-- Signed work supplied by a circular Zeeman field, as measured by the transverse
magnetization. Integration is in laboratory time. -/
def circularWork {d : Drive} (p : Trajectory d) (Ω t : ℝ) : ℝ :=
  ∫ s in 0..t, Ω * (d.zeeman s 0 * magnetization p s 1 - d.zeeman s 1 * magnetization p s 0)

private lemma circular_field_deriv {d : Drive} {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (s : ℝ) (i : Spin) : HasDerivAt (fun z => d.zeeman z i)
      ((Ω • crossProduct DipolarRotatingField.axis (d.zeeman s)) i) s := by
  simpa only [hB] using (hasDerivAt_pi.1 (DipolarUniformSpinStability.rotate_deriv Ω s B)) i

private lemma circular_energy_rate {d : Drive} (p : Trajectory d) {Ω : ℝ}
    {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (energy p)
      (Ω * (d.zeeman t 0 * magnetization p t 1 - d.zeeman t 1 * magnetization p t 0)) t := by
  apply (energy_rate p ht (circular_field_deriv hB t)).congr_deriv
  simp [DipolarRotatingField.axis, crossProduct, Fin.sum_univ_three]
  ring

/-- The measured work equals the change of total laboratory energy along the GP flow. -/
lemma circularWork_eq {d : Drive} (p : Trajectory d) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    {t : ℝ} (ht : 0 ≤ t) : circularWork p Ω t = energy p t - energy p 0 := by
  have hc i : Continuous (fun s => d.zeeman s i) :=
    continuous_iff_continuousAt.mpr fun s => (circular_field_deriv hB s i).continuousAt
  have hm i : Continuous (fun s => magnetization p s i) :=
    continuous_iff_continuousAt.mpr fun s => (mag_rate p s i).continuousAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · exact fun s h => circular_energy_rate p hB ((Set.uIcc_of_le ht ▸ h).1)
  · exact ((((hc 0).mul (hm 1)).sub ((hc 1).mul (hm 0))).const_mul Ω).intervalIntegrable ..

/-- A single critical trajectory has unbounded laboratory kinetic energy if and only if its
signed cumulative transverse Zeeman work is unbounded above. -/
lemma critical_kinetic_unbounded_iff_work {d : Drive} (p : Trajectory d)
    (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    (∀ R : ℝ, ∃ t ≥ 0, R < kinetic (p.u t)) ↔ ∀ R : ℝ, ∃ t ≥ 0, R < circularWork p Ω t := by
  let C := jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|)
  have hmass : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro h R
    obtain ⟨t, ht, hK⟩ := h (R + energy p 0 + mass p 0 * fieldSize B)
    have hsize := field_size B (Ω * t)
    rw [← hB t] at hsize
    have hz := abs_dot_le (d.zeeman t) _ (mag_bound p ht)
    have hp : 0 ≤ ∫ x, stored (reference d) (p.wave t) x :=
      integral_nonneg fun _ => (stored_nonneg_iff (reference d)).2 ⟨hc, hs⟩ _ _
    have hn : 0 ≤ nonlocalEnergy p t := div_nonneg (residual_nonneg _ _) (by norm_num)
    refine ⟨t, ht, ?_⟩
    rw [circularWork_eq p hB ht, energy]
    linarith only [hK, hp, hn, neg_le_of_abs_le hz, mul_le_mul_of_nonneg_left hsize hmass]
  · intro h R
    obtain ⟨t, ht, hw⟩ := h (3 * R + C + jacobi p Ω 0 + |Ω| * mass p 0 - energy p 0)
    rw [circularWork_eq p hB ht] at hw
    have hm : magneticKinetic Ω (p.orbital t) ≤ C :=
      critical_magneticKinetic_le p hax hB hν hcrit hc hs ht
    have hh := magneticKinetic_nonneg (Ω / 2) (p.orbital t)
    rw [magneticKinetic_eq p ht] at hm hh
    have hJ := jacobi_conserved p hax hB hν hc hs ht
    rw [jacobi] at hJ
    have hspin := le_abs_self (Ω * magnetization p t 2)
    rw [abs_mul] at hspin
    exact ⟨t, ht, by linarith only [hw, hm, hh, hJ, hspin,
      mul_le_mul_of_nonneg_left (mag_bound p ht 2) (abs_nonneg Ω)]⟩

/-- A time-independent bound on the absolute work supplied between any two forward times. -/
lemma abs_work_increment_le {d : Drive} (p : Trajectory d) {Ω : ℝ}
    {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |circularWork p Ω t - circularWork p Ω s| ≤ |Ω| * (fieldSize B * mass p 0) * (t - s) := by
  have hn : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow z (hz : 0 ≤ z) :
      ‖Ω * (d.zeeman z 0 * magnetization p z 1 - d.zeeman z 1 * magnetization p z 0)‖ ≤
        |Ω| * (fieldSize B * mass p 0) := by
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hb := field_size B (Ω * z)
    rw [← hB z, Fin.sum_univ_three] at hb
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul]
    have hh := mul_le_mul_of_nonneg_right (show |d.zeeman z 0| + |d.zeeman z 1| ≤ fieldSize B
      by linarith [abs_nonneg (d.zeeman z 2)]) hn
    linarith only [hh, mul_le_mul_of_nonneg_left (mag_bound p hz 1) (abs_nonneg (d.zeeman z 0)),
      mul_le_mul_of_nonneg_left (mag_bound p hz 0) (abs_nonneg (d.zeeman z 1))]
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (circular_energy_rate p hB hz).hasDerivWithinAt) hpow hs (hs.trans hst)
  rw [circularWork_eq p hB (hs.trans hst), circularWork_eq p hB hs, sub_sub_sub_cancel_right]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using h

/-- For fixed critical drive parameters, existence of an escaping orbit is equivalent to
unbounded accumulated spin work on one orbit sampled at multiples of any fixed positive period.
In particular the period may be chosen to be one complete turn of the field. -/
lemma exists_critical_unbounded_iff_sampled_work {d : Drive}
    (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {P : ℝ} (hP : 0 < P) :
    (∃ p : Trajectory d, ∀ R : ℝ, ∃ t ≥ 0, R < kinetic (p.u t)) ↔
      ∃ p : Trajectory d, ∀ R : ℝ, ∃ n : ℕ, R < circularWork p Ω (n * P) := by
  apply exists_congr
  intro p
  rw [critical_kinetic_unbounded_iff_work p hax hB hν hcrit hc hs]
  constructor
  · intro h R
    let C := |Ω| * (fieldSize B * mass p 0)
    have hN : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hC : 0 ≤ C := by dsimp [C, fieldSize]; positivity
    obtain ⟨t, ht, hw⟩ := h (R + C * P)
    let n := ⌊t / P⌋₊
    have hn : (n : ℝ) ≤ t / P := Nat.floor_le (div_nonneg ht hP.le)
    have hnt : (n : ℝ) * P ≤ t := (le_div_iff₀ hP).mp hn
    have ht' : t < ((n : ℝ) + 1) * P := (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one _)
    have hinc := (le_abs_self _).trans
      (abs_work_increment_le p hB (show 0 ≤ (n : ℝ) * P by positivity) hnt)
    change _ ≤ C * (t - n * P) at hinc
    exact ⟨n, by linarith [mul_le_mul_of_nonneg_left (show t - n * P ≤ P by linarith) hC]⟩
  · intro h R
    obtain ⟨n, hn⟩ := h R
    exact ⟨n * P, by positivity, hn⟩

/-! ## G. Spin and orbital torque -/

/-- Infinitesimal rotation about a Cartesian basis axis on triples of additive quantities. -/
def axisAction {E : Type*} [AddCommGroup E] (a : Spin) (z : Spin → E) : Spin → E :=
  ![![0, -z 2, z 1], ![z 2, 0, -z 0], ![-z 1, z 0, 0]] a

/-- An infinitesimal rotation is orthogonal to the rotated vector in the real inner product. -/
lemma axisAction_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Spin) (z : Spin → E) : (∑ b, inner ℝ (axisAction a z b) (z b)) = 0 := by
  fin_cases a <;> simp [axisAction, Fin.sum_univ_three, real_inner_comm (z 1) (z 0),
    real_inner_comm (z 2) (z 0), real_inner_comm (z 2) (z 1)]

/-- Torque transferred from spin to orbital motion, evaluated from the instantaneous spatial
spin density and the self-consistent dipolar field. -/
def dipolarTorque (c : ℝ) (s : Spin → DipolarBogoliubovGenerator.Amp) (a : Spin) : ℝ :=
  ∑ b, inner ℝ (residual c s b) (axisAction a s b)

private lemma generator_apply (a : Spin) (z : Spin → ℂ) (i : Spin) :
    (DipolarSpinor.spinOne a *ᵥ z) i = Complex.I * axisAction a z i := by
  fin_cases a <;> fin_cases i <;> simp [axisAction, DipolarSpinor.spinOne, mulVec, dotProduct,
    Fin.sum_univ_three]

private lemma action_eval (a : Spin) (f : Spin → 𝓢(Wave, ℂ)) (x : Wave) (b : Spin) :
    axisAction a f b x = axisAction a (fun i => f i x) b := by
  fin_cases a <;> fin_cases b <;> simp [axisAction]

/-- Infinitesimal Cartesian spin rotation commutes with passage to the square-integrable class. -/
lemma action_lp (a : Spin) (f : Spin → 𝓢(Wave, ℂ)) (b : Spin) :
    (axisAction a f b).toLp 2 volume = axisAction a (fun j => (f j).toLp 2 volume) b := by
  have hneg (u : 𝓢(Wave, ℂ)) : (-u).toLp 2 volume = -u.toLp 2 volume :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_neg u
  have hz : (0 : 𝓢(Wave, ℂ)).toLp 2 volume = 0 := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_zero
  fin_cases a <;> fin_cases b <;> simp [axisAction, hneg, hz]

private lemma spin_action_slope {d : Drive} (p : Trajectory d) (t : ℝ) (a b : Spin) (x : Wave) :
    axisAction a (p.s t) b x =
      (spinSlope (p.wave t x) (fun i => axisAction a (p.orbital t) i x) b : ℂ) := by
  simp only [action_eval, p.wave_eq, p.density_eq]
  fin_cases a <;> fin_cases b <;> simp [axisAction, spinSlope, spin, DipolarSpinor.spinDensity,
    DipolarSpinor.spinOne, mulVec, dotProduct, Fin.sum_univ_three, real_inner_eq_re_inner ℂ,
    RCLike.inner_apply, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_neg] <;>
    push_cast <;> ring

private lemma contact_spin_pair {d : Drive} (p : Trajectory d) (t : ℝ) (a : Spin) :
    pair (p.q t) (axisAction a (p.orbital t)) = 0 := by
  rw [pair_integral]
  have hx x : (∑ i, inner ℝ (p.q t i x) (axisAction a (p.orbital t) i x)) = 0 := by
    simp only [fun i => congrFun (p.regular.orbital t i) x, action_eval, p.wave_eq, contactForce]
    fin_cases a <;> simp [axisAction, Fin.sum_univ_three, real_inner_eq_re_inner ℂ,
      RCLike.inner_apply, Complex.mul_re, Complex.mul_im] <;> ring
  simp only [hx, integral_zero]

private lemma free_spin_pair (f : Spin → 𝓢(Wave, ℂ)) (a : Spin) :
    pair (fun i => free (f i)) (axisAction a f) = 0 := by
  have h (u v : 𝓢(Wave, ℂ)) : inner ℝ ((free u).toLp 2 volume) (v.toLp 2 volume) =
      inner ℝ ((free v).toLp 2 volume) (u.toLp 2 volume) :=
    (free_symmetric u v).trans (real_inner_comm ..)
  simp only [pair, action_lp]
  fin_cases a <;> simp [axisAction, Fin.sum_univ_three, h (f 0) (f 1), h (f 0) (f 2),
    h (f 1) (f 2)]

private lemma mag_slope_pair {d : Drive} (p : Trajectory d) (t : ℝ) (a : Spin) :
    (∫ x, p.ds t a x).re =
      2 * pair (fun i => Complex.I • axisAction a (p.orbital t) i) (p.w t) := by
  have hr : (∫ x, (p.ds t a x).re) = (∫ x, p.ds t a x).re := integral_re (p.ds t a).integrable
  rw [← hr, pair_integral, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp [p.slope_eq, spinSlope, generator_apply, action_eval, p.wave_eq]

private lemma action_integral {d : Drive} (p : Trajectory d) (t : ℝ) (a b : Spin) :
    (∫ x, axisAction a (p.s t) b x).re = axisAction a (magnetization p t) b := by
  fin_cases a <;> fin_cases b <;> simp [axisAction, magnetization, integral_neg]

/-- Total spin precesses in the uniform applied field and exchanges angular momentum with
the spatial dipolar field. This identity holds in anisotropic traps and at any coupling. -/
lemma magnetization_rate_eq {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (a : Spin) :
    HasDerivAt (fun z => magnetization p z a)
      (-(∑ b, d.zeeman t b * axisAction a (magnetization p t) b) -
        dipolarTorque d.dipole (fun j => (p.s t j).toLp 2 volume) a) t := by
  let v := axisAction a (p.orbital t)
  have h := force_pairing p t v (axisAction a (p.s t)) (spin_action_slope p t a)
  rw [← pair_integral, ← pair_integral, contact_spin_pair p t a] at h
  simp only [action_integral, action_lp] at h
  apply (mag_rate p t a).congr_deriv
  rw [mag_slope_pair, velocity_pair p ht v, free_spin_pair, dipolarTorque]
  linarith

end ColdAtoms.DipolarCircularHeating
