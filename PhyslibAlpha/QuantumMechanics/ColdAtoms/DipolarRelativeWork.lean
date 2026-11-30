/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarCircularHeating
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarGeometricWork
import PhyslibAlpha.Mathematics.Calculus.IntervalIntegralEstimates

/-!
# Magnetic work relative to axial rotations

In an axisymmetric trap, laboratory energy and angular momentum couple to the same
magnetization. Their difference responds only to motion relative to a trial rotation.

## i. Overview

The trial speed is independent of the drive. Finite-time estimates allow arbitrary field
paths. For periodic fields the relative arc length yields a family of bounds on the mean
power, valid simultaneously for every subcritical trial speed.

## ii. Key results

- `abs_jacobi_increment_le` bounds relative work on any interval of forward times.
- `upperMeanPower_le_relative_length` gives the power envelope for periodic laboratory fields.
- `zero_heating_of_sublinear_relative_length` permits nonperiodic motion with sublinear residual
  field path length.

## iii. Table of contents

- A. Common response of energy and angular momentum
- B. Coercivity and mean power

## iv. References

- `ColdAtoms.DipolarCircularHeating.angular_momentum_rate` gives the axial torque law.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarRelativeWork

open DipolarEuclidean DipolarKineticHeating ContactKineticHeating DipolarMixedHeating
open DipolarCircularHeating DipolarGeometricWork MeasureTheory Filter
open scoped Topology InnerProductSpace

/-! ## A. Common response of energy and angular momentum -/

/-- Field velocity relative to axial rotation at the trial speed `ω`. -/
def relativeVelocity (ω : ℝ) (B v : DipolarTensor.Cartesian) : DipolarTensor.Cartesian :=
  v - ω • ![-B 1, B 0, 0]

private lemma relative_continuous {B v : ℝ → DipolarTensor.Cartesian}
    (hB : Continuous B) (hv : Continuous v) (ω : ℝ) :
    Continuous (fun t => relativeVelocity ω (B t) (v t)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [relativeVelocity] <;> fun_prop

variable {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
  (hν : 0 < d.trap 0) (hc : 0 ≤ d.densityContact)
  (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))

include hax hν hc hs

/-- Any constant trial speed and any differentiable applied field give a relative arc-length
bound, without a frequency, sign, or periodicity condition. -/
lemma abs_jacobi_increment_le {v : ℝ → DipolarTensor.Cartesian} (hv : Continuous v)
    (hB : ∀ t j, HasDerivAt (fun s => d.zeeman s j) (v t j) t)
    (ω : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |jacobi p ω b - jacobi p ω a| ≤ mass p 0 *
      ∫ t in a..b, ‖vector (relativeVelocity ω (d.zeeman t) (v t))‖ := by
  let M t := vector (magnetization p t)
  let L (t : ℝ) : Wave →L[ℝ] ℝ := innerSL ℝ (M t)
  let w t := vector (ω • ![-d.zeeman t 1, d.zeeman t 0, 0])
  let J t := ω * (orbitalZ (p.orbital t) + magnetization p t 2)
  have hBc : Continuous d.zeeman := continuous_pi fun j =>
    continuous_iff_continuousAt.mpr fun t => (hB t j).continuousAt
  have hM : Continuous M := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    continuous_iff_continuousAt.mpr fun t => (mag_rate p t j).continuousAt)
  have hrel : Continuous (fun t => vector (v t) - w t) :=
    (PiLp.continuous_toLp 2 _).comp (relative_continuous hBc hv ω)
  have hE t (ht : 0 ≤ t) : HasDerivAt (energy p) (L t (vector (v t))) t := by
    simpa only [L, M, innerSL_apply_apply, spin_projection] using energy_rate p ht (hB t)
  have hJ t (ht : 0 ≤ t) : HasDerivWithinAt J (L t (w t)) (Set.Ici 0) t := by
    apply ((angular_momentum_rate p hax hν hc hs ht).const_mul ω).congr_deriv
    simp [L, M, w, spin_projection, Fin.sum_univ_three]
    ring
  apply intervalIntegral.norm_sub_sub_le_of_hasDerivWithinAt_clm hab (L := L)
    (f := energy p) (g := J) (v := fun t => vector (v t)) (w := w)
  · exact fun t ht => (hE t (ha.trans ht.1)).continuousAt.continuousWithinAt
  · exact fun t ht => (hJ t (ha.trans ht.1)).continuousWithinAt.mono fun _ hx => ha.trans hx.1
  · exact fun t ht => (hE t (ha.trans ht.1.le)).hasDerivWithinAt
  · exact fun t ht => (hJ t (ha.trans ht.1.le)).mono fun _ hx => ha.trans (ht.1.trans hx).le
  · exact (hM.inner hrel).intervalIntegrable ..
  · exact hrel.norm.intervalIntegrable ..
  · intro t ht
    simpa [L, M, innerSL_apply_norm] using magnetization_length_le p (ha.trans ht.1)

/-! ## B. Coercivity and mean power -/

private lemma laboratory_energy_bounds {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) :
    let Z := mass p 0 * ‖vector (d.zeeman t)‖
    let r := |ω| / d.trap 0;
    -Z ≤ energy p t ∧ (1-r) * energy p t ≤ jacobi p ω t + r * Z + |ω| * mass p 0 := by
  let r := |ω| / d.trap 0
  let Z := mass p 0 * ‖vector (d.zeeman t)‖
  have hr : 0 ≤ r := div_nonneg (abs_nonneg _) hν.le
  have hz := abs_projection_le p ht (d.zeeman t)
  change |(∑ j, d.zeeman t j * magnetization p t j)| ≤ Z at hz
  have hV : 0 ≤ ∫ x, stored (reference d) (p.wave t) x :=
    integral_nonneg fun _ => (stored_nonneg_iff (reference d)).2 ⟨hc, hs⟩ _ _
  have hi : 0 ≤ nonlocalEnergy p t := div_nonneg (residual_nonneg _ _) (by norm_num)
  have hK : 0 ≤ kinetic (p.u t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL := mul_le_mul_of_nonneg_left (orbital_bound p hax hν.le hc hs ht) hr
  have hcancel : r * d.trap 0 = |ω| := div_mul_cancel₀ _ hν.ne'
  rw [← mul_assoc, hcancel] at hL
  have hm (x : ℝ) : ω * x ≤ |ω| * |x| := (le_abs_self _).trans_eq (abs_mul ω x)
  have hM := mul_le_mul_of_nonneg_left (mag_bound p ht 2) (abs_nonneg ω)
  change -Z ≤ energy p t ∧ (1-r) * energy p t ≤ jacobi p ω t + r * Z + _
  unfold jacobi energy
  constructor
  · linarith only [hK, hV, hi, neg_le_of_abs_le hz]
  · linarith only [hL, hm (orbitalZ (p.orbital t)), hM, hm (magnetization p t 2),
      mul_nonneg hr hi, mul_le_mul_of_nonneg_left (neg_le_of_abs_le hz) hr]

/-- The laboratory energy gain is controlled by the length of the relative field path and
an initial-data constant. Bounded fields suffice; periodicity is unnecessary. -/
lemma work_le_relative_length {v : ℝ → DipolarTensor.Cartesian} (hv : Continuous v)
    (hB : ∀ t j, HasDerivAt (fun s => d.zeeman s j) (v t j) t)
    {ω M : ℝ} (hω : |ω| < d.trap 0) (hM : ∀ t ≥ 0, ‖vector (d.zeeman t)‖ ≤ M) :
    ∃ A : ℝ, ∀ t ≥ 0, energy p t - energy p 0 ≤ A + mass p 0 / (1 - |ω| / d.trap 0) *
      fieldLength (fun s => relativeVelocity ω (d.zeeman s) (v s)) t := by
  let r := |ω| / d.trap 0
  have hδ : 0 < 1-r := sub_pos.mpr ((div_lt_one hν).mpr hω)
  have hN : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let A := jacobi p ω 0 + r * (mass p 0 * M) + |ω| * mass p 0
  refine ⟨A / (1-r) - energy p 0, ?_⟩
  intro t ht
  let len := fieldLength (fun s => relativeVelocity ω (d.zeeman s) (v s)) t
  have hj := (le_abs_self _).trans (abs_jacobi_increment_le p hax hν hc hs hv hB ω le_rfl ht)
  change jacobi p ω t - jacobi p ω 0 ≤ mass p 0 * len at hj
  have he := (laboratory_energy_bounds p hax hν hc hs ht ω).2
  have hz := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM t ht) hN)
    (div_nonneg (abs_nonneg ω) hν.le)
  have hb : (1-r) * energy p t ≤ A + mass p 0 * len := by
    dsimp only [A, r]
    linarith only [he, hz, hj]
  have hh := (le_div_iff₀ hδ).mpr (show energy p t * (1-r) ≤ _ by simpa [mul_comm] using hb)
  change energy p t - energy p 0 ≤ A / (1-r) - energy p 0 + mass p 0 / (1-r) * len
  linarith only [hh, show (A + mass p 0 * len) / (1-r) = A / (1-r) + mass p 0 / (1-r) * len
    by ring]

/-- For every smooth periodic field, each subcritical trial angular speed gives an upper
bound on mean power. Field speed and trial speed are independent parameters. -/
lemma upperMeanPower_le_relative_length {v : ℝ → DipolarTensor.Cartesian} (hv : Continuous v)
    (hB : ∀ t j, HasDerivAt (fun s => d.zeeman s j) (v t j) t)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic d.zeeman P) {ω : ℝ} (hω : |ω| < d.trap 0) :
    upperMeanPower p ≤ mass p 0 / (1 - |ω| / d.trap 0) *
      (fieldLength (fun t => relativeVelocity ω (d.zeeman t) (v t)) P / P) := by
  have hBc : Continuous d.zeeman := continuous_pi fun j =>
    continuous_iff_continuousAt.mpr fun t => (hB t j).continuousAt
  have hnorm := ((PiLp.continuous_toLp 2 _).comp hBc).norm
  have hper : Function.Periodic (fun t => ‖vector (d.zeeman t)‖) P := fun t => by simp only [hp t]
  obtain ⟨M, hM⟩ := (hper.isBounded_of_continuous hP.ne' hnorm).bddAbove
  have hN : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let D := mass p 0 / (1 - |ω| / d.trap 0)
  let w t := relativeVelocity ω (d.zeeman t) (v t)
  obtain ⟨A, hA⟩ := work_le_relative_length p hax hν hc hs hv hB hω
    (fun t _ => hM (Set.mem_range_self t))
  have hw : Function.Periodic w P := fun t => by
    simp only [w, hp t, periodic_field_derivative hB hp t]
  have hlim := (fieldLength_rate hP (relative_continuous hBc hv ω) hw).const_mul D
  let c := -(mass p 0 * M) - energy p 0
  have hc₀ t (ht : 0 ≤ t) : c ≤ energy p t - energy p 0 := by
    have h := (laboratory_energy_bounds p hax hν hc hs ht ω).1
    dsimp only [c]
    linarith [mul_le_mul_of_nonneg_left (hM (Set.mem_range_self t)) hN]
  let q t := (energy p t - energy p 0) / t
  have hbot : atTop.IsBoundedUnder (· ≥ ·) q := by
    refine ⟨min 0 c, ?_⟩
    change ∀ᶠ t in atTop, _ ≤ q t
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    apply (le_div_iff₀ (by linarith : 0 < t)).mpr
    linarith [mul_le_mul_of_nonpos_left ht (min_le_left 0 c), min_le_right 0 c,
      hc₀ t (by linarith)]
  have hzero : Tendsto (fun t : ℝ => A / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hupper := hzero.add hlim
  rw [zero_add] at hupper
  rw [← hupper.limsup_eq]
  apply limsup_le_limsup _ hbot.isCoboundedUnder_le hupper.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change (energy p t - energy p 0) / t ≤ A / t + D * (fieldLength w t / t)
  simpa only [add_div, mul_div_assoc, D, w] using div_le_div_of_nonneg_right (hA t ht.le) ht.le

/-- For bounded fields whose path relative to some subcritical rotation has sublinear length,
every regular global trajectory has zero kinetic heating. The field need not be periodic. -/
lemma zero_heating_of_sublinear_relative_length {v : ℝ → DipolarTensor.Cartesian}
    (hv : Continuous v)
    (hB : ∀ t j, HasDerivAt (fun s => d.zeeman s j) (v t j) t)
    {ω M : ℝ} (hω : |ω| < d.trap 0) (hM : ∀ t ≥ 0, ‖vector (d.zeeman t)‖ ≤ M)
    (hslow : Tendsto (fun t : ℝ => fieldLength (fun s =>
      relativeVelocity ω (d.zeeman s) (v s)) t / t) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := work_le_relative_length p hax hν hc hs hv hB hω hM
  let C := A + energy p 0 + mass p 0 * M
  let D := mass p 0 / (1 - |ω| / d.trap 0)
  have h₀ : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hu := h₀.add (hslow.const_mul D)
  simp only [mul_zero, add_zero] at hu
  have hk : Tendsto (fun t : ℝ => kinetic (p.u t) / t) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hu
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hV : 0 ≤ ∫ x, stored (reference d) (p.wave t) x :=
        integral_nonneg fun _ => (stored_nonneg_iff (reference d)).2 ⟨hc, hs⟩ _ _
      have hi : 0 ≤ nonlocalEnergy p t := div_nonneg (residual_nonneg _ _) (by norm_num)
      have hN : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hz := (abs_projection_le p ht.le (d.zeeman t)).trans
        (mul_le_mul_of_nonneg_left (hM t ht.le) hN)
      have he := hA t ht.le
      rw [energy] at he
      rw [← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ ht.le
      dsimp only [D, C]
      linarith only [he, hi, hV, neg_le_of_abs_le hz]
  simpa only [sub_div, sub_zero] using hk.sub
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun t : ℝ => kinetic (p.u 0) / t) atTop (𝓝 0))

/-- Taking the infimum allows every subcritical frame to compete in a single bound.
The admissible set contains zero, which recovers the laboratory arc-length estimate. -/
lemma upperMeanPower_le_iInf {v : ℝ → DipolarTensor.Cartesian} (hv : Continuous v)
    (hB : ∀ t j, HasDerivAt (fun s => d.zeeman s j) (v t j) t)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic d.zeeman P) :
    upperMeanPower p ≤ ⨅ ω : {w : ℝ // |w| < d.trap 0}, mass p 0 / (1 - |(ω : ℝ)| / d.trap 0) *
      (fieldLength (fun t => relativeVelocity ω (d.zeeman t) (v t)) P / P) := by
  let : Nonempty {w : ℝ // |w| < d.trap 0} := ⟨⟨0, by simpa using hν⟩⟩
  exact le_ciInf fun ω => upperMeanPower_le_relative_length p hax hν hc hs hv hB hP hp ω.property

/-- In a planar ellipse the corotating path speed is constant. The resulting bound vanishes
as the two semiaxes approach each other, at any fixed subcritical positive drive frequency. -/
lemma upperMeanPower_le_semiaxis_difference {a b c ω : ℝ} (hω : 0 < ω) (hsub : ω < d.trap 0)
    (hfield : d.zeeman = ellipse ![0, 0, c] ![a, 0, 0] ![0, b, 0] ω) :
    upperMeanPower p ≤ mass p 0 / (1 - ω / d.trap 0) * (ω * |b-a|) := by
  let v := ellipseVelocity ![a, 0, 0] ![0, b, 0] ω
  let P := 2 * Real.pi / ω
  have hP : 0 < P := by dsimp [P]; positivity
  have hp : Function.Periodic d.zeeman P := hfield ▸ ellipse_periodic _ _ _ hω.ne'
  have hB : ∀ t j, HasDerivAt (fun z => d.zeeman z j) (v t j) t := by
    simpa only [hfield] using ellipse_deriv ![0, 0, c] ![a, 0, 0] ![0, b, 0] ω
  have h := upperMeanPower_le_relative_length p hax hν hc hs (ellipseVelocity_continuous ..) hB
    hP hp (ω := ω) (by simpa [abs_of_pos hω] using hsub)
  have he t : ‖vector (relativeVelocity ω (d.zeeman t) (v t))‖ = ω * |b-a| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hω.le (abs_nonneg _))).mp
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, sq_abs]
    simp [relativeVelocity, hfield, ellipse, v, ellipseVelocity, Fin.sum_univ_three]
    linear_combination (ω^2 * (b-a)^2) * Real.sin_sq_add_cos_sq (ω*t)
  change upperMeanPower p ≤ _ * (fieldLength (fun t => relativeVelocity ω (d.zeeman t) (v t)) P / P)
    at h
  have hcancel : ω * (P * |b-a|) / P = ω * |b-a| := by field_simp
  simpa [fieldLength, he, abs_of_pos hω, hcancel] using h

end ColdAtoms.DipolarRelativeWork
