/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.MatrixExpectation
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarCircularHeating
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Return obstructions for magnetized condensates

## i. Overview

The spin texture can vary throughout space. A phase return of the spatial wave restores its
orbital current and spin. In an axisymmetric trap this forces the transverse field and
magnetization to produce zero net axial torque. A closed drive also has zero net work.
Its first variation constrains the tangent of any differentiable returning branch.

## ii. Key results

- `limit_impulse_zero` tests even pointwise limits in particle space modulo phase.
- `separation_radius_le` gives a positive distance bound independent of the drive amplitude.
- `tangent_work_zero` tests a differentiable laboratory branch for any trap anisotropy.

## iii. Table of contents

- A. Spin expectation in particle space
- B. Angular impulse at a phase return
- C. Limits of phase-returning trajectories
- D. Quantitative exclusion of stationary backgrounds
- E. Work and first variation for arbitrary traps

## iv. References

None.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarReturnTorque

open DipolarEuclidean DipolarKineticHeating ContactKineticHeating DipolarMixedHeating
open DipolarCircularHeating DipolarTensor MeasureTheory Filter Set Matrix
open scoped SchwartzMap Topology InnerProductSpace
open LineDeriv

/-! ## A. Spin expectation in particle space -/

/-- The spatial orbitals in the ordinary particle norm. -/
abbrev particleState {d : Drive} (p : Trajectory d) (t : ℝ) (i : Spin) :=
  (p.orbital t i).toLp 2 volume

lemma magnetization_eq_expectation {d : Drive} (p : Trajectory d) (t : ℝ) (b : Spin) :
    magnetization p t b = realExpectation (DipolarSpinor.spinOne b) (particleState p t) := by
  let J := DipolarSpinor.spinOne b
  let f := p.orbital t
  let g (i : Spin) : 𝓢(Wave, ℂ) := ∑ j, J i j • f j
  have hg (i : Spin) : (g i).toLp 2 volume = ∑ j, J i j • particleState p t j := by
    change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ = _
    simp [g, map_sum, map_smul, f, particleState]
  have hl (u v : DipolarBogoliubovGenerator.Amp) : inner ℝ u v = (inner ℂ u v).re := by
    rw [L2.inner_def, L2.inner_def]
    simp_rw [real_inner_eq_re_inner ℂ]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) u v)
  have hpair : realExpectation J (particleState p t) = pair f g := by
    simp only [realExpectation, pair, hl, hg, Complex.re_sum]
    rfl
  have hr : (∫ x, (p.s t b x).re) = (∫ x, p.s t b x).re := integral_re (p.s t b).integrable
  rw [hpair, pair_integral, magnetization, ← hr]
  apply integral_congr_ae
  filter_upwards with x
  rw [p.density_eq]
  simp only [spin, DipolarSpinor.spinDensity, dotProduct, mulVec,
    Complex.ofReal_re, Complex.re_sum, real_inner_eq_re_inner ℂ]
  apply Finset.sum_congr rfl
  intro i _
  simp [g, f, J, p.wave_eq, RCLike.inner_apply, mul_comm]

private lemma real_inner_phase {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {z : ℂ} (hz : ‖z‖ = 1) (x y : H) :
    RCLike.re (inner ℂ (z • x) (z • y)) = RCLike.re (inner ℂ x y) := by
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hz]
  simp

private lemma orbitalZ_phase {z : ℂ} (hz : ‖z‖ = 1) (f : Spin → 𝓢(Wave, ℂ)) :
    orbitalZ (z • f) = orbitalZ f := by
  have hm (i j : Spin) : momentum j (z • f i) = z • momentum j (f i) :=
    (((-Complex.I) • lineDerivOpCLM ℂ 𝓢(Wave, ℂ) (axis j))).map_smul _ _
  have hp (i j : Spin) : position j (z • f i) = z • position j (f i) :=
    by ext x; simp [position_apply, mul_left_comm]
  simp only [orbitalZ, Pi.smul_apply, hp, hm, smul_apply, real_inner_eq_re_inner ℂ,
    real_inner_phase hz]

/-! ## B. Angular impulse at a phase return -/

/-- Relative return is required only at the two endpoints, with the same phase at every point. -/
def ReturnsAt {d : Drive} (p : Trajectory d) (P : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x i, p.wave P x i = z * p.wave 0 x i

private lemma charge_return {d : Drive} {p : Trajectory d} {P : ℝ} (hr : ReturnsAt p P) :
    orbitalZ (p.orbital P) + magnetization p P 2 =
      orbitalZ (p.orbital 0) + magnetization p 0 2 := by
  obtain ⟨z, hz, he⟩ := hr
  have hf : p.orbital P = z • p.orbital 0 := by
    ext i x
    simpa [p.wave_eq] using he x i
  have hu : particleState p P = z • particleState p 0 := by
    funext i
    change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (p.orbital P i) = _
    rw [hf]
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul _ _
  simp only [magnetization_eq_expectation, hu, hf, orbitalZ_phase hz,
    realExpectation_unit_smul _ _ hz]

/-- Axial torque produced by a spatially uniform field and the integrated spin. -/
def axialTorque (B M : Cartesian) : ℝ := B 0 * M 1 - B 1 * M 0

/-- A relative-periodic laboratory wave must have zero net axial torque over its return
interval. Neither the spin density nor the spatial orbital is required to factor. -/
lemma return_impulse_zero {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    (hB : Continuous d.zeeman) {P : ℝ} (hP : 0 ≤ P) (hr : ReturnsAt p P) :
    (∫ t in 0..P, axialTorque (d.zeeman t) (magnetization p t)) = 0 := by
  let J := fun t => orbitalZ (p.orbital t) + magnetization p t 2
  have hd {t : ℝ} (ht : 0 ≤ t) := angular_momentum_rate p hax hν hc hs ht
  suffices he : (∫ t in 0..P, axialTorque (d.zeeman t) (magnetization p t)) = J P - J 0 by
    simpa [J, charge_return hr] using he
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hP
  · exact fun t ht => (hd ht.1).continuousWithinAt.mono (fun _ h => h.1)
  · exact fun t ht => (hd ht.1.le).mono fun _ h => ht.1.le.trans h.le
  · apply Continuous.intervalIntegrable
    have hm i := continuous_iff_continuousAt.mpr fun t => (mag_rate p t i).continuousAt
    exact (((continuous_apply _).comp hB).mul (hm _)).sub
      (((continuous_apply _).comp hB).mul (hm _))

/-- A nonzero amplitude cancels from the impulse test. -/
lemma scaled_return_impulse_zero {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {B : ℝ → Cartesian} (hB : Continuous B) {r : ℝ} (hr : r ≠ 0)
    (hdrive : ∀ t, d.zeeman t = r • B t) {P : ℝ} (hP : 0 ≤ P) (hret : ReturnsAt p P) :
    (∫ t in 0..P, axialTorque (B t) (magnetization p t)) = 0 := by
  let F := fun t => axialTorque (B t) (magnetization p t)
  have hb : Continuous d.zeeman := by rw [funext hdrive]; fun_prop
  have he := return_impulse_zero p hax hν hc hs hb hP hret
  have he' (t : ℝ) : axialTorque (d.zeeman t) (magnetization p t) = r * F t := by
    simp [hdrive, axialTorque, F, mul_sub, mul_assoc]
  simp only [he', intervalIntegral.integral_const_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hr

/-! ## C. Limits of phase-returning trajectories -/

/-- Projective convergence of the physical orbitals in particle space at each time in a
period. Phases may depend on both the family index and time. -/
def ConvergesModuloPhase {ι : Type*} (l : Filter ι) {d : ι → Drive}
    (p : ∀ j, Trajectory (d j)) (P : ℝ) (u : ℝ → Spin → DipolarBogoliubovGenerator.Amp) : Prop :=
  ∀ t ∈ Icc 0 P, ∃ z : ι → ℂ, (∀ᶠ j in l, ‖z j‖ = 1) ∧
    Tendsto (fun j => z j • particleState (p j) t) l (𝓝 (u t))

private lemma magnetization_limit {ι : Type*} {l : Filter ι} {d : ι → Drive}
    {p : ∀ j, Trajectory (d j)} {P : ℝ} {u : ℝ → Spin → DipolarBogoliubovGenerator.Amp}
    (hl : ConvergesModuloPhase l p P u) {t : ℝ} (ht : t ∈ Icc 0 P) (i : Spin) :
    Tendsto (fun j => magnetization (p j) t i) l
      (𝓝 (realExpectation (DipolarSpinor.spinOne i) (u t))) := by
  obtain ⟨z, hz, hu⟩ := hl t ht
  apply ((continuous_realExpectation (DipolarSpinor.spinOne i)).continuousAt.tendsto.comp hu).congr'
  filter_upwards [hz] with j hj
  exact (realExpectation_unit_smul _ _ hj).trans (magnetization_eq_expectation ..).symm

/-- A whole-period limit of phase-returning condensates satisfies the axial impulse condition
for the unscaled waveform. The amplitudes may tend to zero and the spatial states are arbitrary.
Pointwise particle-norm convergence up to phase suffices, with no parameter derivatives. -/
lemma limit_impulse_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {d : ι → Drive} (p : ∀ j, Trajectory (d j)) {P : ℝ} (hP : 0 ≤ P)
    {B : ℝ → Cartesian} (hB : Continuous B) {r : ι → ℝ}
    (hdrive : ∀ j t, (d j).zeeman t = r j • B t)
    (hreg : ∀ᶠ j in l, (d j).trap 1 = (d j).trap 0 ∧ 0 < (d j).trap 0 ∧
      0 ≤ (d j).densityContact ∧
      0 ≤ (d j).densityContact + ((d j).spinContact + floorCoupling (d j).dipole))
    (hret : ∀ᶠ j in l, r j ≠ 0 ∧ ReturnsAt (p j) P)
    {u : ℝ → Spin → DipolarBogoliubovGenerator.Amp} (hl : ConvergesModuloPhase l p P u) :
    (∫ t in 0..P, axialTorque (B t)
      (fun i => realExpectation (DipolarSpinor.spinOne i) (u t))) = 0 := by
  let F := fun j t => axialTorque (B t) (magnetization (p j) t)
  have hF (j) : Continuous (F j) := by
    have hm i := continuous_iff_continuousAt.mpr fun t => (mag_rate (p j) t i).continuousAt
    exact (((continuous_apply _).comp hB).mul (hm _)).sub
      (((continuous_apply _).comp hB).mul (hm _))
  have hz : ∀ᶠ j in l, (∫ t in 0..P, F j t) = 0 := by
    filter_upwards [hreg, hret] with j hj hr
    exact scaled_return_impulse_zero (p j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 hB hr.1
      (hdrive j) hP hr.2
  let N := ∑ i, ‖u 0 i‖ ^ 2
  obtain ⟨z, hnorm, hstate⟩ := hl 0 ⟨le_rfl, hP⟩
  have hmass : Tendsto (fun j => mass (p j) 0) l (𝓝 N) := by
    have hh := tendsto_finsetSum Finset.univ fun i _ =>
      (((continuous_apply i).continuousAt.tendsto.comp hstate).norm.pow 2)
    apply hh.congr'
    filter_upwards [hnorm] with j hj
    simp [mass, particleState, norm_smul, hj]
  have hbd : ∀ᶠ j in l, mass (p j) 0 < N + 1 := hmass (gt_mem_nhds (show N < N + 1 by linarith))
  have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := P) (l := l) (F := F)
    (f := fun t => axialTorque (B t) (fun i => realExpectation (DipolarSpinor.spinOne i) (u t)))
    (fun t => (|B t 0| + |B t 1|) * (N + 1))
    (Eventually.of_forall fun j => (hF j).aestronglyMeasurable)
    (hbd.mono fun j hj => Eventually.of_forall fun t ht => by
      rw [uIoc_of_le hP] at ht
      have hm i := (mag_bound (p j) ht.1.le i).trans (le_of_lt hj)
      change |B t 0 * magnetization (p j) t 1 - B t 1 * magnetization (p j) t 0| ≤ _
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, add_mul]
      gcongr <;> apply hm)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (Eventually.of_forall fun t ht => by
      rw [uIoc_of_le hP] at ht
      have hm i := magnetization_limit hl ⟨ht.1.le, ht.2⟩ i
      exact (tendsto_const_nhds.mul (hm 1)).sub (tendsto_const_nhds.mul (hm 0)))
  exact tendsto_nhds_unique hdom (tendsto_const_nhds.congr' (hz.mono fun _ hj => hj.symm))

/-! ## D. Quantitative exclusion of stationary backgrounds -/

private lemma integrated_axial (B : ℝ → Cartesian) (hB : Continuous B) (P : ℝ) (m : Cartesian) :
    (∫ t in 0..P, axialTorque (B t) m) = axialTorque (∫ t in 0..P, B t) m := by
  have he (i : Spin) : (∫ t in 0..P, B t) i = ∫ t in 0..P, B t i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spin => ℝ) i).intervalIntegral_comp_comm
      (hB.intervalIntegrable 0 P)).symm
  have hi (i : Spin) : IntervalIntegrable (fun t => B t i) volume 0 P :=
    ((continuous_apply i).comp hB).intervalIntegrable 0 P
  simp only [axialTorque, he,
    intervalIntegral.integral_sub ((hi _).mul_const _) ((hi _).mul_const _),
    intervalIntegral.integral_mul_const]

/-- A stationary background with mismatched axial spin torque cannot be approached at all
times, even along a subsequence of returning solutions with arbitrary amplitude-dependent phase. -/
lemma not_converges_of_mean_torque {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {d : ι → Drive} (p : ∀ j, Trajectory (d j)) {P : ℝ} (hP : 0 ≤ P)
    {B : ℝ → Cartesian} (hB : Continuous B) {r : ι → ℝ}
    (hdrive : ∀ j t, (d j).zeeman t = r j • B t)
    (hreg : ∀ᶠ j in l, (d j).trap 1 = (d j).trap 0 ∧ 0 < (d j).trap 0 ∧
      0 ≤ (d j).densityContact ∧
      0 ≤ (d j).densityContact + ((d j).spinContact + floorCoupling (d j).dipole))
    (hret : ∀ᶠ j in l, r j ≠ 0 ∧ ReturnsAt (p j) P)
    (u : Spin → DipolarBogoliubovGenerator.Amp)
    (hne : axialTorque (∫ t in 0..P, B t)
      (fun i => realExpectation (DipolarSpinor.spinOne i) u) ≠ 0) :
    ¬ ConvergesModuloPhase l p P (fun _ => u) := by
  intro hlim
  apply hne
  rw [← integrated_axial B hB P]
  exact limit_impulse_zero p hP hB hdrive hreg hret hlim

private lemma spin_one_entry_norm (i : Spin) : ∑ j, ∑ k, ‖DipolarSpinor.spinOne i j k‖ = 2 := by
  fin_cases i <;> norm_num [DipolarSpinor.spinOne, Fin.sum_univ_three]

/-- Uniform particle-norm distance from a prescribed spatial state to an entire phase-returning
orbit controls its axial torque mismatch. The absolute drive amplitude cancels. -/
lemma mismatch_le_of_phase_close {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {B : ℝ → Cartesian} (hB : Continuous B) {r : ℝ} (hr : r ≠ 0)
    (hdrive : ∀ t, d.zeeman t = r • B t) {P : ℝ} (hP : 0 ≤ P) (hret : ReturnsAt p P)
    (u : Spin → DipolarBogoliubovGenerator.Amp) {ε : ℝ}
    (hclose : ∀ t ∈ Icc 0 P, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • particleState p t - u‖ ≤ ε) :
    |axialTorque (∫ t in 0..P, B t) (fun i => realExpectation (DipolarSpinor.spinOne i) u)| ≤
      (∫ t in 0..P, |B t 0| + |B t 1|) * (2 * (2 * ‖u‖ + ε) * ε) := by
  let m := fun i => realExpectation (DipolarSpinor.spinOne i) u
  let F := fun t => axialTorque (B t) (magnetization p t)
  have hz := scaled_return_impulse_zero p hax hν hc hs hB hr hdrive hP hret
  change (∫ t in 0..P, F t) = 0 at hz
  have hm (i : Spin) := continuous_iff_continuousAt.mpr fun t => (mag_rate p t i).continuousAt
  have hf : Continuous F :=
    (((continuous_apply _).comp hB).mul (hm _)).sub (((continuous_apply _).comp hB).mul (hm _))
  have hg : Continuous (fun t => axialTorque (B t) m) := by unfold axialTorque; fun_prop
  have hd (t : ℝ) (ht : t ∈ Icc 0 P) (i : Spin) :
      |magnetization p t i - m i| ≤ 2 * (2 * ‖u‖ + ε) * ε := by
    obtain ⟨z, hzn, hbnd⟩ := hclose t ht
    let v := z • particleState p t
    have hv : ‖v - u‖ ≤ ε := hbnd
    have hv' : ‖v‖ ≤ ‖u‖ + ε := (norm_le_insert' v u).trans (add_le_add_right hv _)
    have hx := abs_realExpectation_sub_le (DipolarSpinor.spinOne i) v u
    rw [spin_one_entry_norm, realExpectation_unit_smul _ _ hzn,
      ← magnetization_eq_expectation] at hx
    apply hx.trans
    change 2 * ((‖v‖ + ‖u‖) * ‖v - u‖) ≤ _
    rw [mul_assoc]
    have hε := (norm_nonneg (v - u)).trans hv
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hv']) hv (norm_nonneg _)
      (by positivity)) (by norm_num)
  rw [← integrated_axial B hB P]
  change |∫ t in 0..P, axialTorque (B t) m| ≤ _
  have hdiff : (∫ t in 0..P, axialTorque (B t) m - F t) = ∫ t in 0..P, axialTorque (B t) m := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable ..) (hf.intervalIntegrable ..), hz,
      sub_zero]
  rw [← hdiff,
    ← intervalIntegral.integral_mul_const]
  apply (intervalIntegral.abs_integral_le_integral_abs hP).trans
  apply intervalIntegral.integral_mono_on hP ((hg.sub hf).abs.intervalIntegrable ..)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro t ht
  change |B t 0 * m 1 - B t 1 * m 0 - (B t 0 * magnetization p t 1 -
    B t 1 * magnetization p t 0)| ≤ _
  rw [show B t 0 * m 1 - B t 1 * m 0 - (B t 0 * magnetization p t 1 -
      B t 1 * magnetization p t 0) = B t 0 * (m 1 - magnetization p t 1) -
      B t 1 * (m 0 - magnetization p t 0) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, add_mul, abs_sub_comm (m 1), abs_sub_comm (m 0)]
  gcongr <;> exact hd t ht _

/-- Positive separation radius for a magnetized profile with nonzero mean axial torque.
Every returning trajectory exits the open phase tube by this amount in supremum distance. -/
lemma separation_radius_le {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
    (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))
    {B : ℝ → Cartesian} (hB : Continuous B) {r : ℝ} (hr : r ≠ 0)
    (hdrive : ∀ t, d.zeeman t = r • B t) {P : ℝ} (hP : 0 ≤ P) (hret : ReturnsAt p P)
    (u : Spin → DipolarBogoliubovGenerator.Amp) {ε : ℝ}
    (hclose : ∀ t ∈ Icc 0 P, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • particleState p t - u‖ ≤ ε)
    (hneq : axialTorque (∫ t in 0..P, B t)
      (fun i => realExpectation (DipolarSpinor.spinOne i) u) ≠ 0) :
    let T := |axialTorque (∫ t in 0..P, B t) (fun i => realExpectation (DipolarSpinor.spinOne i) u)|
    let V := ∫ t in 0..P, |B t 0| + |B t 1|
    0 < Real.sqrt (‖u‖ ^ 2 + T / (2 * V)) - ‖u‖ ∧
      Real.sqrt (‖u‖ ^ 2 + T / (2 * V)) - ‖u‖ ≤ ε := by
  intro T V
  have ht : 0 < T := abs_pos.mpr hneq
  have hbound := mismatch_le_of_phase_close p hax hν hc hs hB hr hdrive hP hret u hclose
  change T ≤ V * (2 * (2 * ‖u‖ + ε) * ε) at hbound
  obtain ⟨z, _, hz⟩ := hclose 0 ⟨le_rfl, hP⟩
  have hε := (norm_nonneg _).trans hz
  have hv : 0 < V := pos_of_mul_pos_left (ht.trans_le hbound) (by positivity)
  have hfrac : T / (2 * V) ≤ (2 * ‖u‖ + ε) * ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hbound]
  constructor
  · apply sub_pos.mpr
    apply (Real.lt_sqrt (norm_nonneg _)).mpr
    linarith [div_pos ht (show 0 < 2 * V by positivity)]
  · apply sub_le_iff_le_add.mpr
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith only [hfrac]⟩

/-! ## E. Work and first variation for arbitrary traps -/

/-- When the wave returns up to a constant phase and the applied field closes, every term
of the laboratory Hamiltonian has returned. No axial symmetry or positivity is required. -/
lemma energy_return {d : Drive} {p : Trajectory d} {P : ℝ} (hP : 0 ≤ P) (hr : ReturnsAt p P)
    (hfield : d.zeeman P = d.zeeman 0) : energy p P = energy p 0 := by
  obtain ⟨z, hz, he⟩ := hr
  have hψ x : p.wave P x = z • p.wave 0 x := funext (he x)
  have hf (i : Spin) : p.orbital P i = z • p.orbital 0 i := by ext x; simpa [p.wave_eq] using he x i
  have hm (i j : Spin) : momentum j (p.orbital P i) = z • momentum j (p.orbital 0 i) := by
    rw [hf]
    exact (((-Complex.I) • lineDerivOpCLM ℂ 𝓢(Wave, ℂ) (axis j))).map_smul _ _
  have hs : p.s P = p.s 0 := by
    ext b x
    rw [p.density_eq, p.density_eq]
    congr 1
    change (star (p.wave P x) ⬝ᵥ (DipolarSpinor.spinOne b *ᵥ p.wave P x)).re = _
    rw [hψ, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul]
    simp [Complex.conj_mul', hz, spin, DipolarSpinor.spinDensity]
  have hstore (x : Wave) :
      stored (reference d) (p.wave P) x = stored (reference d) (p.wave 0) x := by
    have hsing : singlet (p.wave P x) = z ^ 2 * singlet (p.wave 0 x) := by
      simp [singlet, he, mul_pow, Finset.mul_sum]
    simp [stored, density, hsing, he, norm_pow, hz]
  simp only [energy, kinetic_gradient p hP, kinetic_gradient p le_rfl, hm, smul_apply, norm_smul,
    hz, one_mul, hstore, nonlocalEnergy, magnetization, hs, hfield]

/-- Total work vanishes on a phase return for an arbitrary anisotropic trap and arbitrary
contact and dipole couplings. -/
lemma return_work_zero {d : Drive} (p : Trajectory d) {P : ℝ} (hP : 0 ≤ P) (hr : ReturnsAt p P)
    (hfield : d.zeeman P = d.zeeman 0) {v : ℝ → Cartesian} (hv : Continuous v)
    (hd : ∀ t i, HasDerivAt (fun s => d.zeeman s i) (v t i) t) :
    (∫ t in 0..P, v t ⬝ᵥ magnetization p t) = 0 := by
  have hm (i : Spin) := continuous_iff_continuousAt.mpr fun t => (mag_rate p t i).continuousAt
  have hw : Continuous (fun t => v t ⬝ᵥ magnetization p t) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).mul (hm i)
  change (∫ t in 0..P, ∑ i, v t i * magnetization p t i) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => energy_rate p ((uIcc_of_le hP ▸ hs).1) (hd s)) (hw.intervalIntegrable 0 P),
    energy_return hP hr hfield, sub_self]

/-- A phase-returning branch at any trap anisotropy has zero cycle work against its linear
magnetization response. The difference quotients only need an integrable time bound and
almost-everywhere convergence. The baseline magnetization is arbitrary and constant. -/
lemma response_work_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {d : ι → Drive} (p : ∀ j, Trajectory (d j)) {P : ℝ} (hP : 0 ≤ P)
    {B v : ℝ → Cartesian} (hfield : B P = B 0) (hv : Continuous v)
    (hd : ∀ t i, HasDerivAt (fun s => B s i) (v t i) t)
    {r : ι → ℝ} (hdrive : ∀ j t, (d j).zeeman t = r j • B t)
    (hret : ∀ᶠ j in l, r j ≠ 0 ∧ ReturnsAt (p j) P)
    (m : Cartesian) {χ : ℝ → Cartesian} {bound : ℝ → ℝ}
    (hb : IntervalIntegrable bound volume 0 P)
    (hbound : ∀ᶠ j in l, ∀ᵐ t : ℝ, t ∈ uIoc 0 P →
      |v t ⬝ᵥ ((r j)⁻¹ • (magnetization (p j) t - m))| ≤ bound t)
    (hlim : ∀ᵐ t : ℝ, t ∈ uIoc 0 P → Tendsto
      (fun j => (r j)⁻¹ • (magnetization (p j) t - m)) l (𝓝 (χ t))) :
    (∫ t in 0..P, v t ⬝ᵥ χ t) = 0 := by
  let Q := fun j t => (r j)⁻¹ • (magnetization (p j) t - m)
  have hm j i := continuous_iff_continuousAt.mpr fun t => (mag_rate (p j) t i).continuousAt
  have hv' (i : Spin) := (continuous_apply i).comp hv
  have hw j : Continuous (fun t => v t ⬝ᵥ magnetization (p j) t) :=
    continuous_finsetSum _ fun i _ => (hv' i).mul (hm j i)
  have hc : Continuous (fun t => v t ⬝ᵥ m) := continuous_finsetSum _ fun i _ => (hv' i).mul_const _
  have hq j : Continuous (fun t => v t ⬝ᵥ Q j t) :=
    continuous_finsetSum _ fun i _ =>
      (hv' i).mul (continuous_const.mul ((hm j i).sub continuous_const))
  have hf : (∫ t in 0..P, v t ⬝ᵥ m) = 0 := by
    change (∫ t in 0..P, ∑ i, v t i * m i) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => B t ⬝ᵥ m)
      (fun t _ => HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd t i).mul_const _)
      (hc.intervalIntegrable ..), hfield, sub_self]
  have hzero : ∀ᶠ j in l, (∫ t in 0..P, v t ⬝ᵥ Q j t) = 0 := by
    filter_upwards [hret] with j hj
    have hw' := return_work_zero (p j) hP hj.2 (by rw [hdrive, hdrive, hfield])
      (v := fun t => r j • v t) (by fun_prop) (fun t i => by
        simpa only [hdrive, Pi.smul_apply, smul_eq_mul] using (hd t i).const_mul (r j))
    simp only [smul_dotProduct, smul_eq_mul, intervalIntegral.integral_const_mul] at hw'
    have hz := (mul_eq_zero.mp hw').resolve_left hj.1
    simp only [Q, dotProduct_smul, smul_eq_mul, dotProduct_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hw j).intervalIntegrable ..) (hc.intervalIntegrable ..),
      hz, hf, sub_self, mul_zero]
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun j t => v t ⬝ᵥ Q j t) (f := fun t => v t ⬝ᵥ χ t) bound
    (Eventually.of_forall fun j => (hq j).aestronglyMeasurable) hbound hb
    (hlim.mono fun t ht ht' => (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i) : Continuous (fun x : Cartesian => v t ⬝ᵥ x))
      |>.continuousAt.tendsto.comp (ht ht'))
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (hzero.mono fun _ hj => hj.symm))

/-- A differentiable relative-periodic branch in the uniform-in-time particle norm
satisfies the work obstruction with its actual Hilbert-space tangent. The phase gauge can
depend on amplitude and time. No symmetry of the trap is assumed. -/
lemma tangent_work_zero {d : ℝ → Drive} (p : ∀ r, Trajectory (d r)) {P : ℝ} (hP : 0 ≤ P)
    {B v : ℝ → Cartesian} (hfield : B P = B 0) (hv : Continuous v)
    (hd : ∀ t i, HasDerivAt (fun s => B s i) (v t i) t)
    (hdrive : ∀ r t, (d r).zeeman t = r • B t) (hret : ∀ᶠ r in 𝓝[≠] 0, ReturnsAt (p r) P)
    (U : ℝ → C(Icc 0 P, Spin → DipolarBogoliubovGenerator.Amp))
    {W : C(Icc 0 P, Spin → DipolarBogoliubovGenerator.Amp)} (hU : HasDerivAt U W 0)
    (hgauge : ∀ᶠ r in 𝓝[≠] 0, ∀ t : Icc 0 P, ∃ z : ℂ, ‖z‖ = 1 ∧
      U r t = z • particleState (p r) t)
    (m : Cartesian) (hstation : ∀ (t : Icc 0 P) i, realExpectation (DipolarSpinor.spinOne i)
      (U 0 t) = m i) :
    (∫ t in 0..P, v t ⬝ᵥ (fun i => expectationVariation (DipolarSpinor.spinOne i)
      (IccExtend hP (U 0) t) (IccExtend hP W t))) = 0 := by
  let C := 2 * (2 * ‖U 0‖ + 1) * (‖W‖ + 1)
  have hval (t : Icc 0 P) : HasDerivAt (fun r => U r t) (W t) 0 := by
    let ev : C(Icc 0 P, Spin → DipolarBogoliubovGenerator.Amp) →L[ℝ]
      (Spin → DipolarBogoliubovGenerator.Amp) := ContinuousMap.evalCLM ℝ t
    exact ev.hasFDerivAt.comp_hasDerivAt 0 hU
  have hmag : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ (t : Icc 0 P) i,
      magnetization (p r) t i = realExpectation (DipolarSpinor.spinOne i) (U r t) := by
    filter_upwards [hgauge] with r hr
    intro t i
    obtain ⟨z, hz, hu⟩ := hr t
    rw [hu, realExpectation_unit_smul _ _ hz, magnetization_eq_expectation]
  have hne : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 := self_mem_nhdsWithin
  apply response_work_zero (l := 𝓝[≠] (0 : ℝ)) p hP hfield hv hd hdrive (hne.and hret) m
    (bound := fun t => (∑ i, |v t i|) * C)
  · apply Continuous.intervalIntegrable
    fun_prop
  · have h₁ : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ‖U r‖ < ‖U 0‖ + 1 :=
      (hU.continuousAt.norm.eventually_lt continuousAt_const (by linarith)).filter_mono
        nhdsWithin_le_nhds
    have hh := (hasDerivAt_iff_tendsto_slope.mp hU).norm
    have h₂ : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ‖r⁻¹ • (U r - U 0)‖ < ‖W‖ + 1 := by
      have h : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ‖slope U 0 r‖ < ‖W‖ + 1 :=
        hh (gt_mem_nhds (show ‖W‖ < ‖W‖ + 1 by linarith))
      simpa only [slope_def_module, sub_zero] using h
    filter_upwards [hmag, h₁, h₂] with r hm hur hwr
    apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le hP] at ht
    let s : Icc 0 P := ⟨t, ht.1.le, ht.2⟩
    have hb (i : Spin) : |((r⁻¹ • (magnetization (p r) t - m)) : Cartesian) i| ≤ C := by
      change |r⁻¹ * (magnetization (p r) s i - m i)| ≤ C
      rw [abs_mul, hm s i, ← hstation s i]
      have he := abs_realExpectation_sub_le (DipolarSpinor.spinOne i) (U r s) (U 0 s)
      rw [spin_one_entry_norm] at he
      apply (mul_le_mul_of_nonneg_left he (abs_nonneg r⁻¹)).trans
      have hdiff : |r⁻¹| * ‖U r s - U 0 s‖ ≤ ‖W‖ + 1 := by
        have hle := (r⁻¹ • (U r - U 0)).norm_coe_le_norm s
        simpa only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, norm_smul,
          Real.norm_eq_abs] using hle.trans hwr.le
      calc
        _ = 2 * (‖U r s‖ + ‖U 0 s‖) * (|r⁻¹| * ‖U r s - U 0 s‖) := by ring
        _ ≤ C := by
          apply mul_le_mul _ hdiff (by positivity) (by positivity)
          have ha := ((U r).norm_coe_le_norm s).trans hur.le
          linarith [(U 0).norm_coe_le_norm s]
    exact (abs_dot_le _ _ hb).trans_eq (mul_comm ..)
  · apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le hP] at ht
    have ht' : t ∈ Icc 0 P := ⟨ht.1.le, ht.2⟩
    let s : Icc 0 P := ⟨t, ht'⟩
    simp only [IccExtend_of_mem _ _ ht']
    apply tendsto_pi_nhds.mpr
    intro i
    have hh := hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_realExpectation (DipolarSpinor.spinOne i) (hval s))
    apply hh.congr'
    filter_upwards [hmag] with r hr
    simp [slope_def_module, ← hr s i, hstation, s]

end ColdAtoms.DipolarReturnTorque
