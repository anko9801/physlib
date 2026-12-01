/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarSpinTorque
import PhyslibAlpha.Mathematics.Analysis.Normed.SymmetricForm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Center of mass of the driven dipolar spinor

## i. Overview

The uniform field and the translation-invariant interactions exert zero total force.
In laboratory coordinates the trapped first moments obey harmonic oscillator equations.

## ii. Key results

- `first_moments_evolution` solves the exact first-moment equations in each confined direction.
- `bulk_heating_rate_zero` removes center-of-mass motion from every asymptotic heating rate.
- `critical_escape_iff_all_centers` characterizes escape by spreading about every possible center.
- `critical_kinetic_bounded_of_rigid_density` excludes escape of a rigidly moving density.
- `internal_angular_impulse` identifies where the dipolar torque transfers angular momentum.

## iii. Table of contents

- A. Canonical observables
- B. Spatial force balance
- C. Center-of-mass dynamics
- D. Motion relative to the center of mass

## iv. References

- Z. Wu and E. Zaremba, *Dynamics of harmonically-confined systems: Some rigorous results*,
  https://arxiv.org/abs/1310.7934.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarCenterOfMass

open DipolarEuclidean DipolarKineticHeating ContactKineticHeating DipolarMixedHeating
open DipolarCircularHeating MeasureTheory Filter Matrix LineDeriv
open scoped Topology InnerProductSpace FourierTransform SchwartzMap

/-! ## A. Canonical observables -/

private abbrev S := 𝓢(Wave, ℂ)
private abbrev emb := (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Wave)).toLinearMap
private abbrev X (j : Spin) := (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (axis j))).restrictScalars ℝ
private abbrev P (j : Spin) :=
  ((-Complex.I) • lineDerivOpCLM ℂ S (axis j)).restrictScalars ℝ

/-- Unnormalized first spatial moment in a Cartesian direction. -/
def firstMoment (j : Spin) (f : Spin → 𝓢(Wave, ℂ)) : ℝ := pair f (fun i => position j (f i))

/-- Total laboratory momentum in a Cartesian direction. -/
def totalMomentum (j : Spin) (f : Spin → 𝓢(Wave, ℂ)) : ℝ := pair f (fun i => momentum j (f i))

private lemma symmX (j : Spin) (f g : S) :
    inner ℝ (emb (X j f)) (emb g) = inner ℝ (emb f) (emb (X j g)) := by
  change inner ℝ ((position j f).toLp 2 volume) (g.toLp 2 volume) =
    inner ℝ (f.toLp 2 volume) ((position j g).toLp 2 volume)
  simp only [pair_lp, position_apply, real_inner_smul_left, real_inner_smul_right]

private lemma symmP (j : Spin) (f g : S) :
    inner ℝ (emb (P j f)) (emb g) = inner ℝ (emb f) (emb (P j g)) := by
  change inner ℝ ((momentum j f).toLp 2 volume) (g.toLp 2 volume) =
    inner ℝ (f.toLp 2 volume) ((momentum j g).toLp 2 volume)
  simp only [pair_lp, ← parseval_pair (momentum j f) g, ← parseval_pair f (momentum j g),
    momentum_hat, ← Complex.real_smul, real_inner_smul_left, real_inner_smul_right]

private lemma along (f : S) (x : Wave) (j : Spin) :
    HasDerivAt (fun a : ℝ => f (x + a • axis j)) (∂_{axis j} f x) 0 := by
  have hd := (hasDerivAt_id (0 : ℝ)).smul_const (axis j)
  simpa [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
    ((f.differentiable (x + (0 : ℝ) • axis j)).hasFDerivAt.comp_hasDerivAt 0 (hd.const_add x))

private lemma momentum_position (i j : Spin) (f : S) (x : Wave) :
    momentum i (position j f) x =
      (-Complex.I) * ((if j = i then 1 else 0 : ℝ) • f x) + (x j : ℝ) • momentum i f x := by
  have hc : HasDerivAt (fun a : ℝ => (x + a • axis i) j) (if j = i then 1 else 0) 0 := by
    simpa [axis, eq_comm] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (axis i j)).const_add (x j))
  have h := hc.smul (along f x i)
  have hd := along (position j f) x i
  simp only [position_apply] at hd
  have he := hd.unique h
  simp only [momentum, smul_apply, smul_eq_mul, he, zero_smul, add_zero]
  split <;> simp [Complex.real_smul] <;> ring

private lemma free_as_sum (f : S) :
    free f = (2 : ℝ)⁻¹ • ∑ i : Spin, momentum i (momentum i f) := by
  apply (FourierTransform.fourierEquiv ℂ S).injective
  ext k
  have hr : (𝓕 ((2 : ℝ)⁻¹ • ∑ i : Spin, momentum i (momentum i f)) : S) =
      (2 : ℝ)⁻¹ • ∑ i : Spin, 𝓕 (momentum i (momentum i f)) := by
    simp only [← SchwartzMap.fourierTransformCLM_apply ℝ, map_smul, map_sum]
  change 𝓕 (free f) k = 𝓕 ((2 : ℝ)⁻¹ • ∑ i : Spin, momentum i (momentum i f)) k
  rw [free_hat, hr]
  have he := PiLp.norm_sq_eq_of_L2 (fun _ : Spin => ℝ) k
  rw [show (dispersion k : ℝ) = 2 * Real.pi^2 * ‖k‖^2 from Real.coe_toNNReal _ (by positivity), he]
  simp [Fin.sum_univ_three, momentum_hat, Complex.real_smul, Real.norm_eq_abs]
  ring

/-- The free velocity paired with position equals the canonical momentum. -/
private lemma free_position (j : Spin) (f : S) :
    2 * inner ℝ ((free f).toLp 2 volume) ((Complex.I • position j f).toLp 2 volume) =
      inner ℝ (f.toLp 2 volume) ((momentum j f).toLp 2 volume) := by
  let g := Complex.I • position j f
  have h (i : Spin) : inner ℝ ((momentum i (momentum i f)).toLp 2 volume) (g.toLp 2 volume) =
      if j = i then inner ℝ (f.toLp 2 volume) ((momentum j f).toLp 2 volume) else 0 := by
    rw [show inner ℝ ((momentum i (momentum i f)).toLp 2 volume) (g.toLp 2 volume) =
      inner ℝ ((momentum i f).toLp 2 volume) ((momentum i g).toLp 2 volume) from symmP ..]
    have he : momentum i g = Complex.I • momentum i (position j f) := by
      exact (show ((-Complex.I) • lineDerivOpCLM ℂ S (axis i)) _ = _ from
        (((-Complex.I) • lineDerivOpCLM ℂ S (axis i))).map_smul _ _)
    rw [he, pair_lp]
    by_cases hij : j = i
    · subst i
      simp only [ite_true, pair_lp]
      apply integral_congr_ae
      exact .of_forall fun x => by
        simp [momentum_position, Complex.real_smul, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
          Complex.mul_re, Complex.mul_im]
        ring
    · simp only [hij, ite_false]
      apply integral_eq_zero_of_ae
      exact .of_forall fun x => by
        change _ = (0 : ℝ)
        simp [momentum_position, hij, Complex.real_smul, real_inner_eq_re_inner ℂ,
          RCLike.inner_apply]
        ring
  change 2 * inner ℝ (emb (free f)) (emb g) = _
  rw [free_as_sum, map_smul, map_sum, real_inner_smul_left, sum_inner]
  change 2 * ((2 : ℝ)⁻¹ * (∑ i, inner ℝ ((momentum i (momentum i f)).toLp 2 volume)
    (g.toLp 2 volume))) = _
  simp [h]

private lemma free_gradient (j : Spin) (f : S) :
    inner ℝ ((free f).toLp 2 volume) ((∂_{axis j} f).toLp 2 volume) = 0 := by
  rw [pair_lp, ← parseval_pair]
  apply integral_eq_zero_of_ae
  exact .of_forall fun k => by
    change inner ℝ (𝓕 (free f) k) (𝓕 (∂_{axis j} f) k) = 0
    rw [free_hat, SchwartzMap.fourier_lineDerivOp_eq]
    change inner ℝ ((dispersion k : ℝ) • 𝓕 f k)
      (((2 * Real.pi * Complex.I) • position j (𝓕 f) : S) k) = 0
    simp [position_apply, Complex.real_smul, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    ring

/-! ## B. Spatial force balance -/

private lemma integral_spatial_derivative {e g : Wave → ℝ} (he : Integrable e) (hg : Integrable g)
    (j : Spin) (hd : ∀ x, HasDerivAt (fun a : ℝ => e (x + a • axis j)) (g x) 0) :
    ∫ x, g x = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Wave)) (B := ContinuousLinearMap.mul ℝ ℝ) (v := axis j)
    (f := fun _ => (1 : ℝ)) (f' := fun _ => (0 : ℝ)) (g := e) (g' := g)
    (by simp) (by simpa using hg) (by simpa using he)
    (fun _ _ => hasDerivAt_const _ _) (fun x _ => hd x)
  simpa using h

private lemma trap_shift (d : Drive) (x : Wave) (j : Spin) (a : ℝ) :
    trap d (x + a • axis j) = trap d x + (d.trap j)^2 * (x j * a + a^2 / 2) := by
  fin_cases j <;> simp [trap, axis, Fin.sum_univ_three] <;> ring

private lemma moment_integrable (j : Spin) (f : Spin → S) :
    Integrable (fun x => x j * density (fun x i => f i x) x) := by
  have hi := integrable_finsetSum Finset.univ (fun i _ => integrable_pair (position j (f i)) (f i))
  simpa only [position_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, ← Finset.mul_sum,
    density] using hi

lemma firstMoment_eq_integral (j : Spin) (f : Spin → 𝓢(Wave, ℂ)) :
    firstMoment j f = ∫ x, x j * density (fun x i => f i x) x := by
  simp only [firstMoment, pair_integral, position_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← Finset.mul_sum, density]

private lemma local_force_integral {d : Drive} (p : Trajectory d) (t : ℝ) (j : Spin) :
    2 * pair (p.q t) (fun i => ∂_{axis j} (p.orbital t i)) =
      -(d.trap j)^2 * firstMoment j (p.orbital t) := by
  let f := p.orbital t
  let g x := 2 * ∑ i, inner ℝ (p.q t i x) ((∂_{axis j} (f i)) x)
  let ρ := density (p.wave t)
  have hρ : Integrable (fun x => x j * ρ x) := by
    simpa [ρ, f, p.wave_eq] using moment_integrable j f
  have hg : Integrable g := (integrable_finsetSum _ (fun i _ => integrable_pair _ _)).const_mul 2
  let e := stored (reference d) (p.wave t)
  have hd x : HasDerivAt (fun a : ℝ => e (x + a • axis j))
      (g x + (d.trap j)^2 * (x j * ρ x)) 0 := by
    let y (a : ℝ) := x + a • axis j
    have hf i : HasDerivAt (fun a => p.wave t (y a) i) (∂_{axis j} (f i) x) 0 := by
      simpa only [f, p.wave_eq, y] using along (f i) x j
    have hfix := stored_variation (reference d) x (ψ := fun a _ => p.wave t (y a)) hf
    have hr := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf i).norm_sq)
    have hpoly := (((hasDerivAt_id (0 : ℝ)).const_mul (x j)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2)).const_mul ((d.trap j)^2)
    have he a : e (y a) = stored (reference d) (fun _ => p.wave t (y a)) x +
        (d.trap j)^2 * (x j * a + a^2 / 2) * ρ (y a) := by
      simp only [e, stored, y, trap_shift, ρ, density, reference]
      ring
    change HasDerivAt (fun a => e (y a)) _ _
    simp_rw [he]
    have hq i : contactForce (reference d) (fun _ => p.wave t x) i x = p.q t i x := by
      simpa [contactForce, density] using (congrFun (p.regular.orbital t i) x).symm
    simpa [Pi.add_def, Pi.mul_def, y, hq, g, ρ, density, mul_assoc] using hfix.add (hpoly.mul hr)
  have hz := integral_spatial_derivative (p.regular.integrable t) (hg.add (hρ.const_mul _)) j hd
  simp only [Pi.add_apply] at hz
  rw [integral_add hg (hρ.const_mul _), integral_const_mul ((d.trap j)^2)] at hz
  have hm : firstMoment j f = ∫ x, x j * ρ x := by
    simpa [f, ρ, p.wave_eq] using firstMoment_eq_integral j f
  rw [show p.orbital t = f from rfl, hm, pair_integral, ← integral_const_mul]
  change (∫ x, g x) = _
  linarith

private lemma grad_spin {d : Drive} (p : Trajectory d) (t : ℝ) (i b : Spin) (x : Wave) :
    ∂_{axis i} (p.s t b) x =
      (spinSlope (p.wave t x) (fun j => ∂_{axis i} (p.orbital t j) x) b : ℂ) := by
  have hd j : HasDerivAt (fun a : ℝ => p.wave t (x + a • axis i) j)
      (∂_{axis i} (p.orbital t j) x) 0 := by simpa only [p.wave_eq] using along (p.orbital t j) x i
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (spin_deriv hd b)
  apply (along (p.s t b) x i).unique
  simpa [p.density_eq, spin, DipolarSpinor.spinDensity, spinVal, Function.comp_def] using h

private lemma residual_grad (c : ℝ) (s : Spin → S) (j : Spin) :
    (∑ b, inner ℝ (DipolarMixedHeating.residual c (fun a => (s a).toLp 2 volume) b)
      ((∂_{axis j} (s b)).toLp 2 volume)) = 0 := by
  trans ∑ b, inner ℝ ((∂_{axis j} (s b)).toLp 2 volume)
    (DipolarMixedHeating.residual c (fun a => (s a).toLp 2 volume) b)
  · exact Finset.sum_congr rfl fun _ _ => real_inner_comm ..
  rw [residual_pair_integral c s (fun b => ∂_{axis j} (s b))]
  apply integral_eq_zero_of_ae
  exact .of_forall fun k => by
    let z (b : Spin) := 𝓕 (s b) k
    let r := 2 * Real.pi * k j
    have hg b : 𝓕 (∂_{axis j} (s b)) k = r • (Complex.I * z b) := by
      rw [SchwartzMap.fourier_lineDerivOp_eq]
      change ((2 * Real.pi * Complex.I) • position j (𝓕 (s b)) : S) k = _
      simp [position_apply, z, r, Complex.real_smul]
      ring
    have hm b : mode c k (fun a => Complex.I * z a) b = Complex.I * mode c k z b := by
      simp [mode, Fin.sum_univ_three]
      ring
    have hi (a b : ℂ) : inner ℝ (Complex.I * a) b = -inner ℝ a (Complex.I * b) := by
      simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
      ring
    have h := mode_symm c k z (fun a => Complex.I * z a)
    have hflip b : inner ℝ (mode c k z b) (Complex.I * z b) =
        -inner ℝ (z b) (Complex.I * mode c k z b) :=
      (real_inner_comm ..).trans (hi ..)
    simp only [hm, hflip, Finset.sum_neg_distrib] at h
    change (∑ b, inner ℝ (𝓕 (∂_{axis j} (s b)) k) (mode c k z b)) = 0
    simp only [hg, real_inner_smul_left, ← Finset.mul_sum, hi, Finset.sum_neg_distrib]
    rw [show (∑ b, inner ℝ (z b) (Complex.I * mode c k z b)) = 0 from by linarith only [h]]
    simp

private lemma gradient_integral (f : S) (j : Spin) : (∫ x, ∂_{axis j} f x).re = 0 := by
  have hr : (∫ x, (∂_{axis j} f x).re) = (∫ x, ∂_{axis j} f x).re :=
    integral_re (∂_{axis j} f).integrable
  rw [← hr]
  exact integral_spatial_derivative f.integrable.re (∂_{axis j} f).integrable.re j
    (fun x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (along f x j))

private lemma momentum_velocity {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (j : Spin) :
    2 * pair (fun i => momentum j (p.orbital t i)) (p.w t) =
      -(d.trap j)^2 * firstMoment j (p.orbital t) := by
  let v (i : Spin) := ∂_{axis j} (p.orbital t i)
  have h := force_pairing p t v (fun b => ∂_{axis j} (p.s t b)) (grad_spin p t j)
  simp only [← pair_integral, gradient_integral, mul_zero, Finset.sum_const_zero, add_zero,
    residual_grad] at h
  have hv := velocity_pair p ht (fun i => -v i)
  have hfree : pair (fun i => free (p.orbital t i)) v = 0 := by simp [pair, v, free_gradient]
  have hn (f : Spin → S) : pair f (fun i => -v i) = -pair f v := by
    simp only [pair_integral, neg_apply, inner_neg_right, Finset.sum_neg_distrib, integral_neg]
  simp only [hn, hfree, neg_zero, zero_add, neg_neg] at hv
  simp only [smul_neg, ← neg_smul] at hv
  change pair (fun i => momentum j (p.orbital t i)) (p.w t) = pair (p.f t) v at hv
  rw [hv, h, local_force_integral]

private lemma position_velocity {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (j : Spin) :
    2 * pair (fun i => position j (p.orbital t i)) (p.w t) =
      totalMomentum j (p.orbital t) := by
  let q (i : Spin) := position j (p.orbital t i)
  have h := velocity_pair p ht (fun i => (-Complex.I) • q i)
  have hz i : Complex.I • (-Complex.I) • q i = q i := by rw [smul_smul]; simp
  have hforce : pair (p.f t) (fun i => Complex.I • q i) = 0 := by
    rw [pair_integral]
    apply integral_eq_zero_of_ae
    filter_upwards [particle_work p t] with x hx
    change (∑ i, inner ℝ _ _) = (0 : ℝ)
    have he i : (Complex.I • q i) x = (x j : ℝ) • (Complex.I * p.wave t x i) := by
      simp [q, position_apply, p.wave_eq, Complex.real_smul]
      ring
    simp only [he, real_inner_smul_right, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (g := fun i => inner ℝ (Complex.I * p.wave t x i) (p.f t i x))
      (fun i _ => real_inner_comm ..)]
    rw [hx, mul_zero]
  have hn (f : Spin → S) : pair f (fun i => (-Complex.I) • q i) =
      -pair f (fun i => Complex.I • q i) := by
    simp only [neg_smul, pair_integral, neg_apply, inner_neg_right, Finset.sum_neg_distrib,
      integral_neg]
  simp only [hz, hn, hforce, neg_zero, add_zero, neg_neg] at h
  change 2 * pair q (p.w t) = _
  rw [h]
  simp only [pair, totalMomentum, Finset.mul_sum, q, free_position]

/-! ## C. Center-of-mass dynamics -/

lemma totalMomentum_rate {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (j : Spin) :
    HasDerivWithinAt (fun r => totalMomentum j (p.orbital r))
      (-(d.trap j)^2 * firstMoment j (p.orbital t)) (Set.Ici 0) t := by
  have hd i : HasDerivWithinAt (fun r => inner ℝ (emb (p.orbital r i)) (emb (P j (p.orbital r i))))
      (2 * inner ℝ (emb (p.w t i)) (emb (P j (p.orbital t i)))) (Set.Ici 0) t := by
    apply hasDerivWithinAt_inner_symmetric emb (emb.comp (P j).toLinearMap) (symmP j)
      (p.wave_deriv t i).hasDerivWithinAt
    obtain ⟨v, hv, _⟩ := (p.strong t ht).equation i
    refine ⟨2 * (‖p.u t i‖ + 1), ?_⟩
    filter_upwards [self_mem_nhdsWithin, (hv.continuousAt.norm.eventually_lt_const
      (show ‖p.u t i‖ < ‖p.u t i‖ + 1 by linarith)).filter_mono nhdsWithin_le_nhds] with r hr h
    have hrep : ⇑(p.u r i) =ᵐ[kineticMeasure] 𝓕 (p.orbital r i : Wave → ℂ) := by
      have he : (p.orbital r i : Wave → ℂ) = fun x => p.wave r x i := funext (p.wave_eq r i)
      rw [he]
      exact (p.strong r hr).represents i
    exact (packet_momentum_le _ hrep j).trans (by linarith)
  apply (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => hd i).congr_deriv
  rw [← momentum_velocity p ht j, pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (2 * ·) (real_inner_comm ..)

lemma firstMoment_rate {d : Drive} (p : Trajectory d) (j : Spin) (hν : d.trap j ≠ 0)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => firstMoment j (p.orbital r))
      (totalMomentum j (p.orbital t)) (Set.Ici 0) t := by
  have hd i := hasDerivWithinAt_inner_symmetric emb (emb.comp (X j).toLinearMap) (symmX j)
    (p.wave_deriv t i).hasDerivWithinAt
    (show ∃ C : ℝ, ∀ᶠ s in 𝓝[Set.Ici 0] t, ‖emb (X j (p.orbital s i))‖ ≤ C from
      (position_local p j hν hc hs t i).imp fun _ h => h.filter_mono nhdsWithin_le_nhds)
  apply (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => hd i).congr_deriv
  rw [← position_velocity p ht j, pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (2 * ·) (real_inner_comm ..)

private lemma const_on_forward {f : ℝ → ℝ}
    (h : ∀ s ≥ 0, HasDerivWithinAt f 0 (Set.Ici 0) s) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 :=
  constant_of_has_deriv_right_zero (f := f) (a := 0) (b := t)
    (fun s hs => (h s hs.1).continuousWithinAt.mono fun _ hx => hx.1)
    (fun s hs => (h s hs.1).mono fun _ hx => hs.1.trans hx) t ⟨ht, le_rfl⟩

/-- Propagate a real oscillator on the closed half-line from its initial position and momentum.
Writing the first coordinate as `ν * q` also covers the zero-frequency momentum law. -/
lemma oscillator_evolution {q v : ℝ → ℝ} {ν : ℝ}
    (hq : ∀ t ≥ 0, HasDerivWithinAt q (v t) (Set.Ici 0) t)
    (hv : ∀ t ≥ 0, HasDerivWithinAt v (-(ν^2) * q t) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ν * q t = ν * q 0 * Real.cos (ν*t) + v 0 * Real.sin (ν*t) ∧
    v t = v 0 * Real.cos (ν*t) - ν * q 0 * Real.sin (ν*t) := by
  let a s := ν * q s * Real.cos (ν*s) - v s * Real.sin (ν*s)
  let b s := ν * q s * Real.sin (ν*s) + v s * Real.cos (ν*s)
  have ha s (hs : 0 ≤ s) : HasDerivWithinAt a 0 (Set.Ici 0) s := by
    have he := (hasDerivAt_id s).const_mul ν
    apply ((((hq s hs).const_mul ν).mul he.cos.hasDerivWithinAt).sub
      ((hv s hs).mul he.sin.hasDerivWithinAt)).congr_deriv
    ring
  have hb s (hs : 0 ≤ s) : HasDerivWithinAt b 0 (Set.Ici 0) s := by
    have he := (hasDerivAt_id s).const_mul ν
    apply ((((hq s hs).const_mul ν).mul he.sin.hasDerivWithinAt).add
      ((hv s hs).mul he.cos.hasDerivWithinAt)).congr_deriv
    ring
  have h₁ := const_on_forward ha ht
  have h₂ := const_on_forward hb ht
  simp [a, b] at h₁ h₂
  rw [← h₁, ← h₂]
  constructor <;> nlinarith only [Real.sin_sq_add_cos_sq (ν*t),
    congrArg (fun z : ℝ => (ν * q t) * z) (Real.sin_sq_add_cos_sq (ν*t)),
    congrArg (fun z : ℝ => v t * z) (Real.sin_sq_add_cos_sq (ν*t))]

section Moments

variable {d : Drive} (p : Trajectory d) (hc : 0 ≤ d.densityContact)
  (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
include hc hs

/-- The exact trapped center-of-mass mode for arbitrary time-dependent uniform fields and
mixed spinors. Divide both first moments by the conserved nonzero mass for mean values. -/
lemma first_moments_evolution (j : Spin) (hj : d.trap j ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    let ν := d.trap j
    let q s := firstMoment j (p.orbital s)
    let v s := totalMomentum j (p.orbital s)
    ν * q t = ν * q 0 * Real.cos (ν*t) + v 0 * Real.sin (ν*t) ∧
    v t = v 0 * Real.cos (ν*t) - ν * q 0 * Real.sin (ν*t) :=
  oscillator_evolution (fun _ h => firstMoment_rate p j hj hc hs h)
    (fun _ h => totalMomentum_rate p h j) ht

/-- Phase-space radius of a first moment. In an unconfined direction momentum is constant. -/
lemma first_moments_energy (j : Spin) {t : ℝ} (ht : 0 ≤ t) :
    (d.trap j * firstMoment j (p.orbital t))^2 + (totalMomentum j (p.orbital t))^2 =
      (d.trap j * firstMoment j (p.orbital 0))^2 + (totalMomentum j (p.orbital 0))^2 := by
  by_cases hj : d.trap j = 0
  · have h s (hs : 0 ≤ s) := totalMomentum_rate p hs j
    simp only [hj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul] at h
    rw [const_on_forward h ht, hj]
    simp
  · obtain ⟨ha, hb⟩ := first_moments_evolution p hc hs j hj ht
    dsimp only at ha hb
    rw [ha, hb]
    nlinarith only [
      congrArg (fun z : ℝ => (d.trap j * firstMoment j (p.orbital 0))^2 * z)
        (Real.sin_sq_add_cos_sq (d.trap j*t)),
      congrArg (fun z : ℝ => (totalMomentum j (p.orbital 0))^2 * z)
        (Real.sin_sq_add_cos_sq (d.trap j*t))]

end Moments

/-! ## D. Motion relative to the center of mass -/

private lemma sum_sq_sub {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z u : ι → H) (a : ℝ) :
    (∑ i, ‖z i - a • u i‖^2) = (∑ i, ‖z i‖^2) - 2*a*(∑ i, inner ℝ (u i) (z i)) +
      a^2 * ∑ i, ‖u i‖^2 := by
  simp only [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (u i) (z i)]
  ring

/-- Second position moment in one direction about the specified center. -/
def positionSpread (j : Spin) (q : ℝ) (f : Spin → 𝓢(Wave, ℂ)) : ℝ :=
  ∑ i, ‖(position j (f i)).toLp 2 volume - q • (f i).toLp 2 volume‖^2

lemma positionSpread_integral (j : Spin) (q : ℝ) (f : Spin → 𝓢(Wave, ℂ)) :
    positionSpread j q f = ∫ x, (x j - q)^2 * density (fun y i => f i y) x := by
  let g i := position j (f i) - q • f i
  have h i : emb (g i) = emb (position j (f i)) - q • emb (f i) := by
    simp only [g, map_sub, map_smul]
  have hi i : Integrable (fun x => ‖g i x‖^2) := by
    simpa only [real_inner_self_eq_norm_sq] using integrable_pair (g i) (g i)
  change (∑ i, ‖emb (position j (f i)) - q • emb (f i)‖^2) = _
  simp_rw [← h]
  have hI i : ‖emb (g i)‖^2 = ∫ x, ‖g i x‖^2 := by
    change ‖(g i).toLp 2 volume‖^2 = _
    simpa only [real_inner_self_eq_norm_sq] using pair_lp (g i) (g i)
  simp_rw [hI]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  funext x
  simp only [density, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖((position j (f i)) x) - q • f i x‖^2 = _
  rw [position_apply, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Parallel-axis identity using the conserved particle number. -/
lemma positionSpread_center {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t)
    (hN : 0 < mass p 0) (j : Spin) :
    positionSpread j (firstMoment j (p.orbital t) / mass p 0) (p.orbital t) =
      positionSpread j 0 (p.orbital t) - (firstMoment j (p.orbital t))^2 / mass p 0 := by
  unfold positionSpread
  rw [sum_sq_sub]
  simp only [zero_smul, sub_zero]
  change _ - 2 * _ * firstMoment j (p.orbital t) + _ * mass p t = _
  rw [mass_conserved p ht]
  field_simp
  ring

/-- Half the unnormalized transverse variance of the physical particle density. -/
def transverseVariance {d : Drive} (p : Trajectory d) (t : ℝ) :=
  (positionSpread 0 (firstMoment 0 (p.orbital t) / mass p 0) (p.orbital t) +
    positionSpread 1 (firstMoment 1 (p.orbital t) / mass p 0) (p.orbital t)) / 2

private lemma transverse_about_origin (f : Spin → S) :
    (positionSpread 0 0 f + positionSpread 1 0 f) / 2 = transverseMoment f := by
  have hdiag j : positionSpread j 0 f = ∑ i, ∫ x, ‖position j (f i) x‖^2 := by
    simp only [positionSpread, zero_smul, sub_zero]
    exact Finset.sum_congr rfl fun i _ => by
      simpa only [real_inner_self_eq_norm_sq] using pair_lp (position j (f i)) (position j (f i))
  simp only [hdiag, ← Finset.sum_add_distrib, Finset.sum_div, transverseMoment]
  apply Finset.sum_congr rfl
  intro i _
  have hi j : Integrable (fun x => ‖position j (f i) x‖^2) := by
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_pair (position j (f i)) (position j (f i))
  rw [← integral_add (hi 0) (hi 1), ← integral_div]
  congr 1
  funext x
  simp [position_apply, transverse, mul_pow]
  ring

/-- Double the energy of the unnormalized first moments in a Cartesian direction. -/
def initialMomentEnergy {d : Drive} (p : Trajectory d) (j : Spin) :=
  (d.trap j * firstMoment j (p.orbital 0))^2 + (totalMomentum j (p.orbital 0))^2

/-- Kinetic energy with the bulk momentum per particle subtracted from the momentum operator. -/
def relativeKinetic {d : Drive} (p : Trajectory d) (t : ℝ) :=
  (∑ j, ∑ i, ‖(momentum j (p.orbital t i)).toLp 2 volume -
    (totalMomentum j (p.orbital t) / mass p 0) • (p.orbital t i).toLp 2 volume‖^2) / 2

/-- Laboratory kinetic energy splits into internal kinetic energy and the center-of-mass
kinetic energy, evaluated in the continuum momentum norm. -/
lemma kinetic_split {d : Drive} (p : Trajectory d) (hN : 0 < mass p 0) {t : ℝ} (ht : 0 ≤ t) :
    kinetic (p.u t) = relativeKinetic p t +
      (∑ j, totalMomentum j (p.orbital t)^2) / (2 * mass p 0) := by
  let f := p.orbital t
  let p₂ (j : Spin) := ∑ i, ‖(momentum j (f i)).toLp 2 volume‖^2
  have hk : kinetic (p.u t) = (∑ j, p₂ j) / 2 := by
    rw [kinetic_gradient p ht, ← Finset.sum_div, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    symm
    simpa only [real_inner_self_eq_norm_sq] using pair_lp (momentum i (f j)) (momentum i (f j))
  have hrel j : (∑ i, ‖(momentum j (f i)).toLp 2 volume -
      (totalMomentum j f / mass p 0) • (f i).toLp 2 volume‖^2) =
      p₂ j - (totalMomentum j f)^2 / mass p 0 := by
    rw [sum_sq_sub]
    change p₂ j - 2 * _ * totalMomentum j f + _ * mass p t = _
    rw [mass_conserved p ht]
    field_simp
    ring
  rw [hk, relativeKinetic]
  change _ = (∑ j, ∑ i, ‖(momentum j (f i)).toLp 2 volume -
    (totalMomentum j f / mass p 0) • (f i).toLp 2 volume‖^2) / 2 + _
  simp_rw [hrel, Finset.sum_sub_distrib, ← Finset.sum_div]
  dsimp only [f]
  ring

section Heating

variable {d : Drive} (p : Trajectory d) (hN : 0 < mass p 0) (hc : 0 ≤ d.densityContact)
  (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
include hN hc hs

/-- Uniform initial-data bound on the part of the kinetic energy carried by the bulk
motion. Unconfined axes and fields without a time period are allowed. -/
lemma bulk_kinetic_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kinetic (p.u t) - relativeKinetic p t ∧
      kinetic (p.u t) - relativeKinetic p t ≤ (∑ j, initialMomentEnergy p j) / (2 * mass p 0) := by
  rw [kinetic_split p hN ht, add_sub_cancel_left]
  constructor
  · positivity
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro j _
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (first_moments_energy p hc hs j ht)

/-- At arbitrary forward observation times, bulk motion contributes zero to the long-time
net kinetic heating rate. No existence of a heating rate or periodicity is assumed. -/
lemma bulk_heating_rate_zero :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t -
      (relativeKinetic p t - relativeKinetic p 0) / t) atTop (𝓝 0) := by
  let K t := kinetic (p.u t) - relativeKinetic p t
  let C := (∑ j, initialMomentEnergy p j) / (2 * mass p 0)
  have hb : Tendsto (fun t : ℝ => K t / t) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := C) _ _ tendsto_id
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
        (bulk_kinetic_bounds p hN hc hs ht).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
        (bulk_kinetic_bounds p hN hc hs ht).2
  have h₀ : Tendsto (fun t : ℝ => K 0 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hh := hb.sub h₀
  rw [sub_zero] at hh
  apply hh.congr fun t => ?_
  dsimp [K]
  ring

/-- The change from an origin-based transverse moment to a center-of-mass variance is
uniformly bounded by the initial first moments whenever both transverse axes are confined. -/
lemma transverse_offset_bounds (h₀ : d.trap 0 ≠ 0) (h₁ : d.trap 1 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ transverseMoment (p.orbital t) - transverseVariance p t ∧
      transverseMoment (p.orbital t) - transverseVariance p t ≤
        (initialMomentEnergy p 0 / (d.trap 0)^2 + initialMomentEnergy p 1 / (d.trap 1)^2) /
          (2 * mass p 0) := by
  have hdiff : transverseMoment (p.orbital t) - transverseVariance p t =
      ((firstMoment 0 (p.orbital t))^2 + (firstMoment 1 (p.orbital t))^2) / (2 * mass p 0) := by
    rw [← transverse_about_origin, transverseVariance, positionSpread_center p ht hN,
      positionSpread_center p ht hN]
    ring
  rw [hdiff]
  constructor
  · positivity
  · have hb j (hj : d.trap j ≠ 0) : (firstMoment j (p.orbital t))^2 ≤
        initialMomentEnergy p j / (d.trap j)^2 := by
      apply (le_div_iff₀ (sq_pos_of_ne_zero hj)).mpr
      have hh := first_moments_energy p hc hs j ht
      dsimp only [initialMomentEnergy]
      nlinarith only [hh, sq_nonneg (totalMomentum j (p.orbital t))]
    exact div_le_div_of_nonneg_right (add_le_add (hb _ h₀) (hb _ h₁)) (by positivity)

/-- Along a critical circular orbit escape of the kinetic energy is equivalent to unbounded
internal transverse spreading measured about the moving center of mass. -/
lemma critical_escape_iff_variance (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) :
    (∀ R : ℝ, ∃ t ≥ 0, R < kinetic (p.u t)) ↔ ∀ R : ℝ, ∃ t ≥ 0, R < transverseVariance p t := by
  rw [critical_kinetic_unbounded_iff p hax hB hν hcrit hc hs]
  have h₁ : d.trap 1 ≠ 0 := hax ▸ hν.ne'
  let C := (initialMomentEnergy p 0 / (d.trap 0)^2 + initialMomentEnergy p 1 / (d.trap 1)^2) /
    (2 * mass p 0)
  have hh t (ht : 0 ≤ t) := transverse_offset_bounds p hN hc hs hν.ne' h₁ ht
  constructor
  · intro h R
    obtain ⟨t, ht, hR⟩ := h (R+C)
    exact ⟨t, ht, by dsimp only [C] at hR; linarith only [hR, (hh t ht).2]⟩
  · intro h R
    obtain ⟨t, ht, hR⟩ := h R
    exact ⟨t, ht, by linarith only [hR, (hh t ht).1]⟩

end Heating

/-- The density centroid minimizes the unnormalized position variance in each direction. -/
lemma positionSpread_min {d : Drive} (p : Trajectory d) (hN : 0 < mass p 0) {t : ℝ} (ht : 0 ≤ t)
    (j : Spin) (a : ℝ) : positionSpread j (firstMoment j (p.orbital t) / mass p 0) (p.orbital t) ≤
      positionSpread j a (p.orbital t) := by
  rw [positionSpread_center p ht hN]
  simp only [positionSpread, zero_smul, sub_zero]
  rw [sum_sq_sub]
  change _ ≤ _ - 2 * a * firstMoment j (p.orbital t) + a^2 * mass p t
  rw [mass_conserved p ht]
  field_simp
  nlinarith only [sq_nonneg (firstMoment j (p.orbital t) - a * mass p 0)]

private lemma squared_radius_integrable (f : Spin → S) :
    Integrable (fun x : Wave => ‖x‖^2 * density (fun y i => f i y) x) := by
  have he (x : Wave) : ‖x‖^2 = ∑ j, (x j)^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Spin => ℝ) x)
  simp_rw [he, density, Finset.sum_mul, Finset.mul_sum]
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro i _
  simpa only [position_apply, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] using integrable_pair (position j (f i)) (position j (f i))

private lemma square_offset_integrable (f : Spin → S) (j : Spin) (a : ℝ) :
    Integrable (fun x => (x j - a)^2 * density (fun y i => f i y) x) := by
  simp only [density, Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  let g := position j (f i) - a • f i
  have he x : g x = (x j - a) • f i x := by
    simp only [g, sub_apply, smul_apply, position_apply, sub_smul]
  simpa only [real_inner_self_eq_norm_sq, he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
    integrable_pair g g

/-- Rigid motion of the *particle density alone* cannot drive critical escape. The spin
texture and the phases may change; neither the rotations nor the shifts need time regularity. -/
lemma critical_kinetic_bounded_of_rigid_density {d : Drive} (p : Trajectory d)
    (hN : 0 < mass p 0) (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    (hrigid : ∀ t ≥ 0, ∃ (A : Wave ≃ₗᵢ[ℝ] Wave) (b : Wave), ∀ᵐ x : Wave,
      density (p.wave t) x = density (p.wave 0) (A (x - b))) :
    ∃ C : ℝ, ∀ t ≥ 0, kinetic (p.u t) ≤ C := by
  by_contra! h
  let R (x : Wave) := ‖x‖^2 * density (p.wave 0) x
  obtain ⟨t, ht, hV⟩ := (critical_escape_iff_variance p hN hc hs hax hB hν hcrit).1 h (∫ x, R x)
  obtain ⟨A, b, hb⟩ := hrigid t ht
  have hR : Integrable R := by
    simpa only [R, p.wave_eq] using squared_radius_integrable (p.orbital 0)
  have hA := A.measurePreserving.integrable_comp_of_integrable hR
  have he : (∫ x : Wave, R (A (x-b))) = ∫ x, R x := by
    rw [integral_sub_right_eq_self (fun y => R (A y)) b]
    exact A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding R
  have hbound (j : Spin) : positionSpread j (b j) (p.orbital t) ≤ ∫ x, R x := by
    rw [positionSpread_integral, ← he]
    apply integral_mono_ae (square_offset_integrable ..) (hA.comp_sub_right b)
    filter_upwards [hb] with x hx
    simp only [p.wave_eq, R, hx]
    have hn := PiLp.norm_apply_le (x - b) j
    change |x j - b j| ≤ ‖x-b‖ at hn
    have hsq : (x j - b j)^2 ≤ ‖A (x-b)‖^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (norm_nonneg _)]
      exact hn.trans_eq (A.norm_map (x-b)).symm
    exact mul_le_mul_of_nonneg_right hsq
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h₀ := (positionSpread_min p hN ht 0 (b 0)).trans (hbound 0)
  have h₁ := (positionSpread_min p hN ht 1 (b 1)).trans (hbound 1)
  unfold transverseVariance at hV
  linarith

/-- No time-dependent choice of origin can hide critical kinetic escape. At the times
selected by the theorem, the transverse spread exceeds the prescribed threshold for every
possible pair of transverse center coordinates simultaneously. -/
lemma critical_escape_iff_all_centers {d : Drive} (p : Trajectory d) (hN : 0 < mass p 0)
    (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    (∀ R : ℝ, ∃ t ≥ 0, R < kinetic (p.u t)) ↔ ∀ R : ℝ, ∃ t ≥ 0, ∀ a b : ℝ,
      R < (positionSpread 0 a (p.orbital t) + positionSpread 1 b (p.orbital t)) / 2 := by
  rw [critical_escape_iff_variance p hN hc hs hax hB hν hcrit]
  constructor
  · intro h R
    obtain ⟨t, ht, hR⟩ := h R
    refine ⟨t, ht, fun a b => hR.trans_le ?_⟩
    exact div_le_div_of_nonneg_right
      (add_le_add (positionSpread_min p hN ht 0 a) (positionSpread_min p hN ht 1 b)) (by norm_num)
  · intro h R
    obtain ⟨t, ht, hR⟩ := h R
    exact ⟨t, ht, hR _ _⟩

/-- Orbital angular momentum in the transverse center-of-mass mode. -/
def bulkOrbitalZ {d : Drive} (p : Trajectory d) (t : ℝ) : ℝ :=
  (firstMoment 0 (p.orbital t) * totalMomentum 1 (p.orbital t) -
    firstMoment 1 (p.orbital t) * totalMomentum 0 (p.orbital t)) / mass p 0

/-- In an axisymmetric trap the center-of-mass mode carries a constant axial angular
momentum even while the laboratory spin magnetization changes. -/
lemma bulkOrbitalZ_conserved {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : d.trap 0 ≠ 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {t : ℝ} (ht : 0 ≤ t) : bulkOrbitalZ p t = bulkOrbitalZ p 0 := by
  apply const_on_forward _ ht
  intro s h
  have h₀ := firstMoment_rate p 0 hν hc hs h
  have h₁ := firstMoment_rate p 1 (hax ▸ hν) hc hs h
  apply (((h₀.mul (totalMomentum_rate p h 1)).sub
    (h₁.mul (totalMomentum_rate p h 0))).div_const (mass p 0)).congr_deriv
  rw [hax]
  ring

/-- The entire integrated dipolar torque changes the angular momentum relative to the
center of mass. No circular-field or periodicity hypothesis is needed. -/
lemma internal_angular_impulse {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (orbitalZ (p.orbital v) - bulkOrbitalZ p v) - (orbitalZ (p.orbital u) - bulkOrbitalZ p u) =
      ∫ s in u..v, DipolarSpinTorque.transferTorque p s 2 := by
  rw [bulkOrbitalZ_conserved p hax hν.ne' hc hs hu,
    bulkOrbitalZ_conserved p hax hν.ne' hc hs (hu.trans huv),
    ← DipolarSpinTorque.orbitalZ_sub_eq p hax hν hc hs hu huv]
  ring

end ColdAtoms.DipolarCenterOfMass
