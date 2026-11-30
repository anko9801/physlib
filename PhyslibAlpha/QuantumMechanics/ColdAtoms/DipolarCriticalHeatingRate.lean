/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarCircularHeating

/-!
# Energy partition at critical circular rotation

This module relates laboratory energy measurements to the work of the rotating field.

## i. Overview

At the transverse trap frequency the covariant kinetic energy stays bounded. This controls
the difference between twice the laboratory kinetic energy gain and the supplied Zeeman work
even if both grow without bound.

## ii. Key results

- `critical_work_kinetic_error` bounds the squared energy discrepancy by an affine function
  of elapsed time.
- `critical_work_ratio_of_escape` determines the work along sequences of divergent kinetic energy.
- `critical_rate_all_times` recovers the continuous-time kinetic rate from discrete observations.
- `critical_energy_partition` divides a limiting work rate equally between kinetic and trap energy.

## iii. Table of contents

- A. Energy discrepancy on a single trajectory
- B. Long-time rates and discrete observations

## iv. References

- `ColdAtoms.DipolarCircularHeating.jacobi_conserved` gives the rotating energy identity.
- `ColdAtoms.DipolarCircularHeating.critical_magneticKinetic_le` gives the critical bound.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarCircularHeating

open DipolarEuclidean DipolarKineticHeating ContactKineticHeating DipolarMixedHeating
open Filter
open scoped Topology

/-! ## A. Energy discrepancy on a single trajectory -/

/-- At every trial speed the discrepancy between twice the kinetic energy and the scaled
orbital angular momentum is controlled by the magnetic kinetic energy. -/
lemma orbital_kinetic_error_sq {d : Drive} (p : Trajectory d) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    (a * orbitalZ (p.orbital t) - 2 * kinetic (p.u t)) ^ 2 ≤
      4 * kinetic (p.u t) * magneticKinetic a (p.orbital t) := by
  rw [magneticKinetic_eq p ht]
  linarith only [mul_le_mul_of_nonneg_left (orbitalZ_sq_le p ht) (sq_nonneg a)]

private lemma critical_orbit_estimates {d : Drive} (p : Trajectory d)
    (hax : d.trap 1 = d.trap 0) {Ω : ℝ} {B : DipolarTensor.Cartesian}
    (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
    (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) (hc : 0 ≤ d.densityContact)
    (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole)) :
    ∃ A D E v : ℝ, 0 ≤ D ∧ ∀ t ≥ 0,
      (circularWork p Ω t - 2 * (kinetic (p.u t) - kinetic (p.u 0))) ^ 2 ≤
        A + D * kinetic (p.u t) ∧ kinetic (p.u t) ≤ E + v * t := by
  let K t := kinetic (p.u t)
  let J := jacobi p Ω 0
  let N := mass p 0
  let C := J + N * (fieldSize B + |Ω|)
  let S := |Ω| * N
  let F := |J - energy p 0 + 2 * K 0| + S
  let v := |Ω| * (fieldSize B * N)
  have hmag t (ht : 0 ≤ t) : magneticKinetic Ω (p.orbital t) ≤ C :=
    critical_magneticKinetic_le p hax hB hν hcrit hc hs ht
  have hC := (magneticKinetic_nonneg Ω _).trans (hmag 0 le_rfl)
  refine ⟨2 * F ^ 2, 8 * C, C + energy p 0 - J + S, v, by positivity, ?_⟩
  intro t ht
  let L := Ω * orbitalZ (p.orbital t)
  let m := Ω * magnetization p t 2
  let W := circularWork p Ω t
  have hm : |m| ≤ S := by
    dsimp only [m, S, N]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (mag_bound p ht 2) (abs_nonneg _)
  have hJ := jacobi_conserved p hax hB hν hc hs ht
  rw [jacobi] at hJ
  have hw : W = J + L + m - energy p 0 := by
    dsimp only [W, J, L, m]
    rw [circularWork_eq p hB ht]
    linarith only [hJ]
  have hv : W ≤ v * t := by
    have h := abs_work_increment_le p hB (s := 0) le_rfl ht
    simpa [circularWork, v, N, W] using (le_abs_self _).trans h
  have hK : K t ≤ C + energy p 0 - J + S + v * t := by
    have h := hmag t ht
    rw [magneticKinetic_eq p ht] at h
    change K t + _ - L ≤ C at h
    linarith only [hw, h, hv, neg_le_of_abs_le hm,
      mul_nonneg (sq_nonneg Ω) (transverseMoment_nonneg (p.orbital t))]
  have hK₀ : 0 ≤ K t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (L - 2 * K t) ^ 2 ≤ 4 * K t * C :=
    (orbital_kinetic_error_sq p ht Ω).trans (mul_le_mul_of_nonneg_left (hmag t ht) (by positivity))
  have hb : |J - energy p 0 + 2 * K 0 + m| ≤ F := (abs_add_le ..).trans (add_le_add le_rfl hm)
  have hb₂ := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hb)).mpr hb
  rw [sq_abs] at hb₂
  refine ⟨?_, hK⟩
  change (W - 2 * (K t - K 0)) ^ 2 ≤ _
  rw [hw]
  nlinarith only [he, hb₂, sq_nonneg ((L - 2 * K t) - (J - energy p 0 + 2 * K 0 + m))]

/-! ## B. Long-time rates and discrete observations -/

private lemma sublinear_of_sq_le_affine {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {A D : ℝ}
    (hg : Tendsto g l atTop) (hf : ∀ᶠ t in l, (f t) ^ 2 ≤ A + D * g t) :
    Tendsto (fun t => f t / g t) l (𝓝 0) := by
  have hA : Tendsto (fun t => A / g t) l (𝓝 0) := tendsto_const_nhds.div_atTop hg
  have hlim : Tendsto (fun t => (A / g t + D) / g t) l (𝓝 0) := (hA.add_const D).div_atTop hg
  have hsq : Tendsto (fun t => (f t / g t) ^ 2) l (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => sq_nonneg _) _ hlim
    filter_upwards [hg.eventually (eventually_gt_atTop (0 : ℝ)), hf] with t ht h
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos ht) ht]
    calc
      _ ≤ (A + D * g t) * g t := mul_le_mul_of_nonneg_right h ht.le
      _ = _ := by field_simp
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, ← Real.norm_eq_abs,
    ← tendsto_zero_iff_norm_tendsto_zero] using hsq.sqrt

variable {d : Drive} (p : Trajectory d) (hax : d.trap 1 = d.trap 0)
  {Ω : ℝ} {B : DipolarTensor.Cartesian}
  (hB : ∀ s, d.zeeman s = DipolarUniformSpinStability.rotate (Ω * s) B)
  (hν : 0 < d.trap 0) (hcrit : |Ω| = d.trap 0) (hc : 0 ≤ d.densityContact)
  (hs : 0 ≤ d.densityContact + (d.spinContact + floorCoupling d.dipole))

include hax hB hν hcrit hc hs

/-- The squared discrepancy from twice the kinetic gain is bounded by an affine function
of elapsed time along every critical trajectory. -/
lemma critical_work_kinetic_error :
    ∃ A D : ℝ, ∀ t ≥ 0,
      (circularWork p Ω t - 2 * (kinetic (p.u t) - kinetic (p.u 0))) ^ 2 ≤ A + D * t := by
  obtain ⟨A, D, E, v, hD, h⟩ := critical_orbit_estimates p hax hB hν hcrit hc hs
  refine ⟨A + D * E, D * v, fun t ht => ?_⟩
  linarith only [(h t ht).1, mul_le_mul_of_nonneg_left (h t ht).2 hD]

/-- Along any sequence of forward times with divergent kinetic energy, signed work divided
by kinetic energy tends to two. No positive heating rate is required. -/
lemma critical_work_ratio_of_escape {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hK : Tendsto (fun n => kinetic (p.u (t n))) atTop atTop) :
    Tendsto (fun n => circularWork p Ω (t n) / kinetic (p.u (t n))) atTop (𝓝 2) := by
  obtain ⟨A, D, E, v, hD, h⟩ := critical_orbit_estimates p hax hB hν hcrit hc hs
  have he := sublinear_of_sq_le_affine hK (.of_forall fun n => (h (t n) (ht n)).1)
  have h₀ := (tendsto_const_nhds (x := 2 * kinetic (p.u 0))).div_atTop hK
  have hh := (he.sub h₀).add_const 2
  simp only [sub_zero, zero_add] at hh
  apply hh.congr'
  filter_upwards [hK.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  field_simp [ne_of_gt hn]
  ring

/-- At critical speed the external work rate and twice the net kinetic heating rate have
vanishing difference, whether or not either rate has a limit. -/
lemma critical_rate_balance :
    Tendsto (fun t : ℝ => circularWork p Ω t / t -
      2 * ((kinetic (p.u t) - kinetic (p.u 0)) / t)) atTop (𝓝 0) := by
  obtain ⟨A, D, h⟩ := critical_work_kinetic_error p hax hB hν hcrit hc hs
  simpa only [id_eq, sub_div, mul_div_assoc] using sublinear_of_sq_le_affine tendsto_id
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => h t ht)

/-- A finite work rate exists exactly when the kinetic rate converges to half its value. -/
lemma critical_heating_rate_iff_work (w : ℝ) :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 (w / 2)) ↔
      Tendsto (fun t : ℝ => circularWork p Ω t / t) atTop (𝓝 w) := by
  have he := critical_rate_balance p hax hB hν hcrit hc hs
  constructor
  · intro h
    convert he.add (h.const_mul 2) using 1 <;> simp
    ring
  · intro h
    convert (h.sub he).div_const 2 using 1 <;> simp

/-- Throughout each observation interval, the squared excursion of the kinetic energy from
the sampled endpoint grows at most linearly in the interval number. -/
lemma critical_within_cycle {P : ℝ} (hP : 0 < P) :
    ∃ a b : ℝ, ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (n * P) ((n + 1) * P) →
      (kinetic (p.u t) - kinetic (p.u (n * P))) ^ 2 ≤ a + b * n := by
  obtain ⟨A, D, herr⟩ := critical_work_kinetic_error p hax hB hν hcrit hc hs
  let v := |Ω| * (fieldSize B * mass p 0)
  have hN : 0 ≤ mass p 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ v := by dsimp [v, fieldSize]; positivity
  refine ⟨3 * (2 * A + |D| * P + (v * P)^2) / 4, 3 * |D| * P / 2, ?_⟩
  intro n t ht
  let s : ℝ := n * P
  let e r := circularWork p Ω r - 2 * (kinetic (p.u r) - kinetic (p.u 0))
  let w := circularWork p Ω t - circularWork p Ω s
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have ht₀ := hs₀.trans ht.1
  have hw : |w| ≤ v * P := (abs_work_increment_le p hB hs₀ ht.1).trans
    (mul_le_mul_of_nonneg_left (by dsimp [s]; linarith [ht.2]) hv)
  have hw₂ := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hw)).mpr hw
  rw [sq_abs] at hw₂
  have htD : D * t ≤ |D| * ((n + 1) * P) :=
    mul_le_mul (le_abs_self D) ht.2 ht₀ (abs_nonneg _)
  have hsD := mul_le_mul_of_nonneg_right (le_abs_self D) hs₀
  have hsum : (w - e t + e s)^2 ≤ 3 * (w^2 + (e t)^2 + (e s)^2) := by
    nlinarith only [sq_nonneg (w + e t), sq_nonneg (w - e s), sq_nonneg (e t + e s)]
  have hid : w - e t + e s = 2 * (kinetic (p.u t) - kinetic (p.u s)) := by dsimp [w, e]; ring
  rw [hid] at hsum
  have he₁ : (e t)^2 ≤ A + D * t := herr t ht₀
  have he₂ : (e s)^2 ≤ A + D * s := herr s hs₀
  dsimp only [s] at *
  linarith only [hsum, hw₂, he₁, he₂, htD, hsD]

/-- For a critical circular drive, sampling at any fixed positive spacing determines the
continuous-time kinetic heating rate. No bound on the within-cycle kinetic power is assumed. -/
lemma critical_rate_all_times {P r : ℝ} (hP : 0 < P)
    (hr : Tendsto (fun n : ℕ => (kinetic (p.u (n * P)) - kinetic (p.u 0)) / (n * P))
      atTop (𝓝 r)) :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 r) := by
  let n (t : ℝ) := ⌊t / P⌋₊
  let f (t : ℝ) := kinetic (p.u t) - kinetic (p.u (n t * P))
  obtain ⟨a, b, hab⟩ := critical_within_cycle p hax hB hν hcrit hc hs hP
  have hsub : Tendsto (fun t : ℝ => f t / t) atTop (𝓝 0) := by
    apply sublinear_of_sq_le_affine (A := a) (D := |b| / P) tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hn : (n t : ℝ) ≤ t / P := Nat.floor_le (div_nonneg ht hP.le)
    have hu : t / P < n t + 1 := Nat.lt_floor_add_one _
    have he := hab (n t) t ⟨(le_div_iff₀ hP).mp hn, ((div_lt_iff₀ hP).mp hu).le⟩
    have hb := mul_le_mul (le_abs_self b) hn (Nat.cast_nonneg _) (abs_nonneg b)
    dsimp only [f, id_eq]
    linarith only [he, hb, show |b| / P * t = |b| * (t / P) by ring]
  have hfloor := (floor_rate hP hr).comp (Tendsto.atTop_div_const hP tendsto_id)
  have hbase : Tendsto (fun t : ℝ => (kinetic (p.u (n t * P)) - kinetic (p.u 0)) / t)
      atTop (𝓝 r) := by simpa [Function.comp_def, n, hP.ne'] using hfloor
  convert hbase.add hsub using 1
  · funext t
    dsimp [f]
    ring
  · simp

/-- After subtracting the kinetic and transverse trap gains, the remainder of the supplied
work is uniformly bounded. The bound accounts for the axial spin and the magnetic kinetic energy. -/
lemma critical_remaining_work_bounded :
    ∃ C : ℝ, ∀ t ≥ 0, |circularWork p Ω t - (kinetic (p.u t) - kinetic (p.u 0)) -
      Ω ^ 2 * (transverseMoment (p.orbital t) - transverseMoment (p.orbital 0))| ≤ C := by
  let Q := jacobi p Ω 0 + mass p 0 * (fieldSize B + |Ω|)
  let S := |Ω| * mass p 0
  have hq t (ht : 0 ≤ t) : |magneticKinetic Ω (p.orbital t)| ≤ Q := by
    rw [abs_of_nonneg (magneticKinetic_nonneg ..)]
    exact critical_magneticKinetic_le p hax hB hν hcrit hc hs ht
  have hm t (ht : 0 ≤ t) : |Ω * magnetization p t 2| ≤ S := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (mag_bound p ht 2) (abs_nonneg Ω)
  refine ⟨2 * (S + Q), ?_⟩
  intro t ht
  have hJ := jacobi_conserved p hax hB hν hc hs ht
  unfold jacobi at hJ
  have hid : circularWork p Ω t - (kinetic (p.u t) - kinetic (p.u 0)) -
      Ω ^ 2 * (transverseMoment (p.orbital t) - transverseMoment (p.orbital 0)) =
      (Ω * magnetization p t 2 - Ω * magnetization p 0 2) -
        (magneticKinetic Ω (p.orbital t) - magneticKinetic Ω (p.orbital 0)) := by
    rw [circularWork_eq p hB ht, magneticKinetic_eq p ht, magneticKinetic_eq p le_rfl]
    linarith
  rw [hid]
  calc
    _ ≤ _ := abs_sub ..
    _ ≤ (S + S) + (Q + Q) := add_le_add
      ((abs_sub ..).trans (add_le_add (hm t ht) (hm 0 le_rfl)))
      ((abs_sub ..).trans (add_le_add (hq t ht) (hq 0 le_rfl)))
    _ = _ := by ring

/-- Whenever the mean input power has a finite limit, precisely half goes into the physical
kinetic energy and half into the transverse trap, on the same critical nonlinear orbit. -/
lemma critical_energy_partition {w : ℝ}
    (hw : Tendsto (fun t : ℝ => circularWork p Ω t / t) atTop (𝓝 w)) :
    Tendsto (fun t : ℝ => (kinetic (p.u t) - kinetic (p.u 0)) / t) atTop (𝓝 (w / 2)) ∧
      Tendsto (fun t : ℝ => Ω ^ 2 * (transverseMoment (p.orbital t) -
        transverseMoment (p.orbital 0)) / t) atTop (𝓝 (w / 2)) := by
  have hk := (critical_heating_rate_iff_work p hax hB hν hcrit hc hs w).mpr hw
  refine ⟨hk, ?_⟩
  let rest t := circularWork p Ω t - (kinetic (p.u t) - kinetic (p.u 0)) -
    Ω ^ 2 * (transverseMoment (p.orbital t) - transverseMoment (p.orbital 0))
  obtain ⟨C, hC⟩ := critical_remaining_work_bounded p hax hB hν hcrit hc hs
  have hr : Tendsto (fun t : ℝ => rest t / t) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := -C) (B := C) _ _ tendsto_id
    · exact (eventually_ge_atTop 0).mono fun t ht => neg_le_of_abs_le (hC t ht)
    · exact (eventually_ge_atTop 0).mono fun t ht => (le_abs_self _).trans (hC t ht)
  convert (hw.sub hk).sub hr using 1
  · funext t
    dsimp [rest]
    ring
  · congr 1
    ring

end ColdAtoms.DipolarCircularHeating
