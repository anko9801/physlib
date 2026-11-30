/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarMixedHeating
import PhyslibAlpha.Mathematics.Calculus.IntervalIntegralEstimates
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Work and field path length in a driven spin-one condensate

The Euclidean length of the magnetic field path bounds the work on the condensate.

## i. Overview

The spin-one singlet identity bounds the length of the entire magnetization vector by the
particle number. Applying the laboratory energy balance then controls the signed work for a
general field, including a tilted ellipse.

## ii. Key results

- `magnetization_length_le` gives a rotation-invariant bound for the integrated spin.
- `ellipse_power_bounds` bounds the supremum over admissible trajectories at fixed mass.
- `reaches_ceiling_iff` characterizes saturation along any sequence of observation times.

## iii. Table of contents

- A. Spin length and magnetization
- B. Work over a finite interval and many periods
- C. Saturation and elliptical fields

## iv. References

- `ColdAtoms.DipolarMixedHeating.energy_rate` gives the laboratory energy balance.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarGeometricWork

open DipolarEuclidean DipolarKineticHeating ContactKineticHeating DipolarMixedHeating
open MeasureTheory Matrix Filter
open scoped Topology InnerProductSpace

/-! ## A. Spin length and magnetization -/

/-- Cartesian components with the Euclidean metric. -/
abbrev vector (a : DipolarTensor.Cartesian) : Wave := WithLp.toLp 2 a

/-- For a spin-one spinor, spin length squared plus singlet amplitude squared equals
particle density squared at each spatial point. -/
lemma spin_singlet_identity (ψ : Wave → Spin → ℂ) (x : Wave) :
    ‖vector (spin ψ x)‖ ^ 2 + ‖singlet (ψ x)‖ ^ 2 = density ψ x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [spin, DipolarSpinor.spinDensity, DipolarSpinor.spinOne, singlet, density,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

private lemma spin_length_le (ψ : Wave → Spin → ℂ) (x : Wave) :
    ‖vector (spin ψ x)‖ ≤ density ψ x := by
  have hρ : 0 ≤ density ψ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) hρ).mp
  linarith only [spin_singlet_identity ψ x, sq_nonneg ‖singlet (ψ x)‖]

variable {d : Drive}

/-- The Euclidean length of the integrated spin is at most the initial particle number. -/
lemma magnetization_length_le (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) :
    ‖vector (magnetization p t)‖ ≤ mass p 0 := by
  let f (x : Wave) := vector (spin (p.wave t) x)
  have he (b : Spin) x : f x b = (p.s t b x).re := by simp [f, p.density_eq]
  have hi b : Integrable (fun x => f x b) := by
    simp_rw [he]
    exact (p.s t b).integrable.re
  have hm : vector (magnetization p t) = ∫ x, f x := by
    ext b
    rw [eval_integral_piLp hi b, show (fun x => f x b) = _ from funext (he b)]
    exact (integral_re (p.s t b).integrable).symm
  rw [hm, ← mass_conserved p ht, mass_integral]
  apply (norm_integral_le_integral_norm f).trans
  apply integral_mono (Integrable.of_eval_piLp hi).norm _ (spin_length_le _)
  unfold density
  exact integrable_finsetSum _ fun i _ => by
    simpa only [real_inner_self_eq_norm_sq, p.wave_eq] using
      integrable_pair (p.orbital t i) (p.orbital t i)

/-! ## B. Work over a finite interval and many periods -/

/-- The Euclidean pairing in Cartesian spin coordinates. -/
lemma spin_projection (v m : DipolarTensor.Cartesian) :
    inner ℝ (vector m) (vector v) = ∑ b, v b * m b := by
  simp [vector, EuclideanSpace.inner_toLp_toLp, dotProduct]

/-- Euclidean length of the applied-field path between times zero and `t`. -/
def fieldLength (v : ℝ → DipolarTensor.Cartesian) (t : ℝ) : ℝ := ∫ s in 0..t, ‖vector (v s)‖

/-- Projection of the total magnetization on any laboratory direction. -/
lemma abs_projection_le (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (a : DipolarTensor.Cartesian) :
    |∑ b, a b * magnetization p t b| ≤ mass p 0 * ‖vector a‖ := by
  rw [← spin_projection]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (magnetization_length_le p ht) (norm_nonneg _))

private lemma speed_continuous {v : ℝ → DipolarTensor.Cartesian} (hv : Continuous v) :
    Continuous (fun s => ‖vector (v s)‖) := ((PiLp.continuous_toLp 2 _).comp hv).norm

private lemma power_continuous (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) : Continuous (fun s => ∑ b, v s b * magnetization p s b) :=
  continuous_finsetSum _ fun b _ => ((continuous_apply b).comp hv).mul
    (continuous_iff_continuousAt.mpr fun t => (mag_rate p t b).continuousAt)

/-- At any forward time the absolute laboratory work cannot exceed the particle number
times the Euclidean arc length traversed by the field. -/
lemma abs_work_le_length (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    {t : ℝ} (ht : 0 ≤ t) : |energy p t - energy p 0| ≤ mass p 0 * fieldLength v t := by
  have hw := power_continuous p hv
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => energy_rate p ((Set.uIcc_of_le ht ▸ hs).1) (hB s))
    (hw.intervalIntegrable 0 t), fieldLength, ← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  apply intervalIntegral.integral_mono_on ht (hw.abs.intervalIntegrable ..)
    (((speed_continuous hv).const_mul _).intervalIntegrable ..)
  intro s hs
  exact abs_projection_le p hs.1 (v s)


/-- A periodic derivative has an asymptotic field path length per unit time equal to
one traversal length divided by the period. -/
lemma fieldLength_rate {v : ℝ → DipolarTensor.Cartesian} {P : ℝ} (hP : 0 < P)
    (hv : Continuous v) (hp : Function.Periodic v P) :
    Tendsto (fun t : ℝ => fieldLength v t / t) atTop (𝓝 (fieldLength v P / P)) :=
  Function.Periodic.tendsto_intervalIntegral_div (fun t => by simp only [hp t]) hP
    ((speed_continuous hv).intervalIntegrable ..)

/-- Real-time upper bound on the physical average work. No trajectory periodicity or
convergence of its mean power is assumed. -/
lemma periodic_work_ceiling (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian} {P : ℝ}
    (hP : 0 < P) (hv : Continuous v) (hp : Function.Periodic v P)
    (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in atTop, (energy p t - energy p 0) / t ≤
      mass p 0 * (fieldLength v P / P) + ε := by
  have hh := ((fieldLength_rate hP hv hp).const_mul (mass p 0)).eventually_lt_const
    (lt_add_of_pos_right _ hε)
  filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with t h ht
  have hW := (le_abs_self _).trans (abs_work_le_length p hv hB ht.le)
  exact (div_le_div_of_nonneg_right hW ht.le).trans (by rw [mul_div_assoc]; exact h.le)

/-- Long-time upper mean power on a single physical trajectory. -/
def upperMeanPower (p : Trajectory d) : ℝ :=
  limsup (fun t : ℝ => (energy p t - energy p 0) / t) atTop

/-- In a stable condensate the upper mean power belongs to the interval from zero to
the per-period arc-length bound. The trajectory may be aperiodic. -/
lemma upperMeanPower_mem (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian} {P : ℝ}
    (hP : 0 < P) (hv : Continuous v) (hp : Function.Periodic v P)
    (hper : Function.Periodic d.zeeman P)
    (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    upperMeanPower p ∈ Set.Icc 0 (mass p 0 * (fieldLength v P / P)) := by
  let q (t : ℝ) := (energy p t - energy p 0) / t
  let U := mass p 0 * (fieldLength v P / P)
  have hu : ∀ ε > 0, ∀ᶠ t in atTop, q t ≤ U + ε :=
    fun _ hε => periodic_work_ceiling p hP hv hp hB hε
  have hb : atTop.IsBoundedUnder (· ≤ ·) q := ⟨U + 1, hu 1 one_pos⟩
  have hBc : Continuous d.zeeman := continuous_pi fun i =>
    continuous_iff_continuousAt.mpr fun t => (hB t i).continuousAt
  have hBp : Function.Periodic (fun s => ‖vector (d.zeeman s)‖) P := fun t => by simp only [hper t]
  obtain ⟨M, hM⟩ := (hBp.isBounded_of_continuous hP.ne' (speed_continuous hBc)).bddAbove
  let c := -(M * mass p 0) - energy p 0
  have hN : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he t (ht : 0 ≤ t) : c ≤ energy p t - energy p 0 := by
    have hZ := (abs_real_inner_le_norm (vector (magnetization p t)) (vector (d.zeeman t))).trans
      (mul_le_mul (magnetization_length_le p ht) (hM (Set.mem_range_self t)) (norm_nonneg _) hN)
    rw [spin_projection] at hZ
    have hV : 0 ≤ ∫ x, stored (reference d) (p.wave t) x :=
      integral_nonneg fun _ => (stored_nonneg_iff (reference d)).2 ⟨hc, hs⟩ _ _
    have hI : 0 ≤ nonlocalEnergy p t := div_nonneg (residual_nonneg _ _) (by norm_num)
    have hK : 0 ≤ kinetic (p.u t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [c]
    rw [sub_le_sub_iff_right, energy]
    linarith only [neg_le_of_abs_le hZ, hV, hI, hK]
  have hlo : ∀ᶠ t in atTop, c / t ≤ q t := (eventually_gt_atTop 0).mono
    fun t ht => div_le_div_of_nonneg_right (he t ht.le) ht.le
  have hz : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hbot : atTop.IsBoundedUnder (· ≥ ·) q := by
    refine ⟨-1, ?_⟩
    change ∀ᶠ t in atTop, -1 ≤ q t
    filter_upwards [hz.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num), hlo] with t ht h
    exact ht.le.trans h
  change 0 ≤ limsup q atTop ∧ limsup q atTop ≤ U
  refine ⟨le_limsup_of_le hb fun b h => le_of_tendsto hz ?_, ?_⟩
  · filter_upwards [hlo, h] with t h₁ h₂ using h₁.trans h₂
  · exact le_of_forall_pos_le_add fun ε hε => limsup_le_of_le hbot.isCoboundedUnder_le (hu ε hε)

/-- The fixed-particle-number supremum is taken only over solutions of the full driven GP
equation. A witness at that particle number ensures the admissible set is nonempty. -/
lemma fixed_mass_power_bounds {N : ℝ} (hne : ∃ p : Trajectory d, mass p 0 = N)
    {v : ℝ → DipolarTensor.Cartesian} {P : ℝ} (hP : 0 < P) (hv : Continuous v)
    (hp : Function.Periodic v P) (hper : Function.Periodic d.zeeman P)
    (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    sSup {r | ∃ p : Trajectory d, mass p 0 = N ∧ upperMeanPower p = r} ∈
      Set.Icc 0 (N * (fieldLength v P / P)) := by
  let S := {r | ∃ p : Trajectory d, mass p 0 = N ∧ upperMeanPower p = r}
  have hub : N * (fieldLength v P / P) ∈ upperBounds S := by
    rintro _ ⟨p, hm, rfl⟩
    simpa [hm] using (upperMeanPower_mem p hP hv hp hper hB hc hs).2
  obtain ⟨p, hm⟩ := hne
  have hmem : upperMeanPower p ∈ S := ⟨p, hm, rfl⟩
  exact ⟨(upperMeanPower_mem p hP hv hp hper hB hc hs).1.trans (le_csSup ⟨_, hub⟩ hmem),
    csSup_le ⟨_, hmem⟩ hub⟩

/-! ## C. Saturation and elliptical fields -/

/-- Weighted squared directional mismatch and spin-length deficit. The weight makes a
stationary field contribute zero, even when its unit tangent is undefined. -/
def alignmentLoss (N : ℝ) (v m : Wave) : ℝ :=
  ‖v‖ * (‖m - (N / ‖v‖) • v‖ ^ 2 + (N ^ 2 - ‖m‖ ^ 2))

lemma alignmentLoss_nonneg {N : ℝ} (v m : Wave) (hm : ‖m‖ ≤ N) : 0 ≤ alignmentLoss N v m :=
  mul_nonneg (norm_nonneg _) (add_nonneg (sq_nonneg _) (sub_nonneg.mpr
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hm)).mpr hm)))

private lemma alignmentLoss_eq (N : ℝ) (v m : Wave) :
    alignmentLoss N v m = 2 * N * (N * ‖v‖ - inner ℝ m v) := by
  by_cases hv : v = 0
  · simp [alignmentLoss, hv]
  have hn := norm_ne_zero_iff.mpr hv
  simp only [alignmentLoss, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  field_simp
  ring

/-- Exact identity on physical trajectories for the deficit from the geometric work bound.
Both terms in the integrand are nonnegative by the magnetization bound. -/
lemma integrated_alignment_loss (p : Trajectory d) {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v) (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, alignmentLoss (mass p 0) (vector (v s)) (vector (magnetization p s))) =
      2 * mass p 0 * (mass p 0 * fieldLength v t - (energy p t - energy p 0)) := by
  simp_rw [alignmentLoss_eq, spin_projection]
  have hw := power_continuous p hv
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (((speed_continuous hv).const_mul _).intervalIntegrable ..) (hw.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => energy_rate p ((Set.uIcc_of_le ht ▸ hs).1) (hB s)) (hw.intervalIntegrable ..)]
  rfl

/-- Along any diverging observation times, attainment of the geometric power ceiling is
equivalent to vanishing mean weighted spin mismatch and spin-length deficit. -/
lemma reaches_ceiling_iff (p : Trajectory d) (hN : 0 < mass p 0)
    {v : ℝ → DipolarTensor.Cartesian} {P : ℝ} (hP : 0 < P) (hv : Continuous v)
    (hp : Function.Periodic v P)
    (hB : ∀ s b, HasDerivAt (fun z => d.zeeman z b) (v s b) s)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => (energy p (t n) - energy p 0) / t n) atTop
      (𝓝 (mass p 0 * (fieldLength v P / P))) ↔
    Tendsto (fun n => (∫ s in 0..t n, alignmentLoss (mass p 0) (vector (v s))
      (vector (magnetization p s))) / t n) atTop (𝓝 0) := by
  let N := mass p 0
  let L n := N * (fieldLength v (t n) / t n)
  let q n := (energy p (t n) - energy p 0) / t n
  let U := N * (fieldLength v P / P)
  have hl : Tendsto L atTop (𝓝 U) := ((fieldLength_rate hP hv hp).comp ht).const_mul N
  have he : (fun n => (∫ s in 0..t n, alignmentLoss N (vector (v s))
      (vector (magnetization p s))) / t n) =ᶠ[atTop] fun n => 2 * N * (L n - q n) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    dsimp only [L, q, N]
    rw [integrated_alignment_loss p hv hB hn]
    ring
  rw [tendsto_congr' he]
  change Tendsto q atTop (𝓝 U) ↔ _
  constructor
  · intro h
    simpa using (hl.sub h).const_mul (2 * N)
  · intro h
    have h₂ : 2 * N ≠ 0 := mul_ne_zero (by norm_num) hN.ne'
    have hx := hl.sub (h.div_const (2 * N))
    simpa [h₂, mul_div_cancel_left₀] using hx

/-- Uniform bias plus a harmonic elliptical excursion, with independently chosen axes. -/
def ellipse (c a b : DipolarTensor.Cartesian) (ω t : ℝ) : DipolarTensor.Cartesian :=
  fun j => c j + a j * Real.cos (ω * t) + b j * Real.sin (ω * t)

/-- Laboratory velocity along the elliptical field path. -/
def ellipseVelocity (a b : DipolarTensor.Cartesian) (ω t : ℝ) : DipolarTensor.Cartesian :=
  fun j => ω * (b j * Real.cos (ω * t) - a j * Real.sin (ω * t))

lemma ellipse_deriv (c a b : DipolarTensor.Cartesian) (ω s : ℝ) (j : Spin) :
    HasDerivAt (fun z => ellipse c a b ω z j) (ellipseVelocity a b ω s j) s := by
  have h := (hasDerivAt_id s).const_mul ω
  apply (((hasDerivAt_const s (c j)).add (h.cos.const_mul (a j))).add
    (h.sin.const_mul (b j))).congr_deriv
  dsimp [ellipseVelocity]
  ring

lemma ellipse_periodic (c a b : DipolarTensor.Cartesian) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (ellipse c a b ω) (2 * Real.pi / ω) := by
  intro t
  have he : ω * (t + 2 * Real.pi / ω) = ω*t + 2*Real.pi := by field_simp
  funext j
  simp [ellipse, he]

lemma ellipseVelocity_continuous (a b : DipolarTensor.Cartesian) (ω : ℝ) :
    Continuous (ellipseVelocity a b ω) := by
  apply continuous_pi
  intro j
  dsimp [ellipseVelocity]
  fun_prop

/-- Fixed-mass envelope for an elliptical drive; the constant bias and the elliptic plane
can be chosen independently of the trap axes. -/
lemma ellipse_power_bounds (c a b : DipolarTensor.Cartesian) {ω N : ℝ} (hω : 0 < ω)
    (hfield : d.zeeman = ellipse c a b ω) (hne : ∃ p : Trajectory d, mass p 0 = N)
    (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    let P := 2 * Real.pi / ω
    sSup {r | ∃ p : Trajectory d, mass p 0 = N ∧ upperMeanPower p = r} ∈
      Set.Icc 0 (N * (fieldLength (ellipseVelocity a b ω) P / P)) := by
  let P := 2 * Real.pi / ω
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : ∀ t j, HasDerivAt (fun z => d.zeeman z j) (ellipseVelocity a b ω t j) t := by
    simpa only [hfield] using ellipse_deriv c a b ω
  have hp : Function.Periodic d.zeeman P := hfield ▸ ellipse_periodic c a b hω.ne'
  exact fixed_mass_power_bounds hne hP (ellipseVelocity_continuous a b ω)
    (periodic_field_derivative hB hp) hp hB hc hs

end ColdAtoms.DipolarGeometricWork
