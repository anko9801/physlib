/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.FunctionalHyperplane
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.DipolarReturnTorque
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Generic forcing obstructions in the space of continuous periodic fields

## i. Overview

For a prescribed spin signal, its axial angular impulse is a continuous linear functional
on the Banach space of periodic fields. A nonzero functional excludes an open dense set of
fields from continuation through that signal. The same criterion applies in a constrained
waveform subspace.

## ii. Key results

- `generic_obstruction` identifies the exceptional hyperplane from one detecting waveform.
- `dense_simultaneous_obstruction` treats countably many prescribed backgrounds.
- `all_zeroMean_iff` characterizes signals invisible to every zero-mean drive.

## iii. Table of contents

- A. The impulse functional
- B. Exceptional waveforms
- C. Zero-mean forcing

## iv. References

None.
-/

@[expose] public noncomputable section

namespace ColdAtoms.DipolarTorqueWaveforms

open DipolarEuclidean DipolarTensor DipolarMixedHeating DipolarKineticHeating DipolarReturnTorque
open MeasureTheory Set Filter Matrix
open scoped Topology

variable {P : ℝ} [Fact (0 < P)]

/-- All continuous magnetic waveforms of period `P`, with the uniform norm. -/
abbrev Waveform (P : ℝ) := C(AddCircle P, Cartesian)

/-- Evaluate a waveform in laboratory time. -/
def atTime (B : Waveform P) (t : ℝ) : Cartesian := B (t : AddCircle P)

omit [Fact (0 < P)] in
lemma continuous_atTime (B : Waveform P) : Continuous (atTime B) :=
  B.continuous.comp (AddCircle.continuous_mk' P)

omit [Fact (0 < P)] in
lemma periodic_atTime (B : Waveform P) : Function.Periodic (atTime B) P := by
  intro x
  simp [atTime]

/-! ## A. The impulse functional -/

omit [Fact (0 < P)] in
private lemma integrable_torque (M B : Waveform P) :
    IntervalIntegrable (fun t => axialTorque (atTime B t) (atTime M t)) volume 0 P := by
  apply Continuous.intervalIntegrable
  unfold axialTorque
  have hb := continuous_atTime B
  have hm := continuous_atTime M
  fun_prop

/-- Angular impulse of a prescribed magnetization signal, linear in the field. -/
def impulse (M : Waveform P) : Waveform P →L[ℝ] ℝ := by
  let L : Waveform P →ₗ[ℝ] ℝ :=
    { toFun := fun B => ∫ t in 0..P, axialTorque (atTime B t) (atTime M t)
      map_add' := fun B D => by
        rw [← intervalIntegral.integral_add (integrable_torque M B) (integrable_torque M D)]
        apply intervalIntegral.integral_congr
        intro t _
        simp [atTime, axialTorque, add_mul]
        ring
      map_smul' := fun r B => by
        change _ = r * _
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        simp [atTime, axialTorque, mul_sub, mul_assoc] }
  apply L.mkContinuous (2 * ‖M‖ * P)
  intro B
  change ‖∫ t in 0..P, axialTorque (atTime B t) (atTime M t)‖ ≤ _
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ‖M‖ * ‖B‖) _).trans
  · rw [sub_zero, abs_of_nonneg (Fact.out : 0 < P).le]
    ring_nf
    rfl
  · intro t _
    have hb i := (norm_le_pi_norm (B (t : AddCircle P)) i).trans (B.norm_coe_le_norm _)
    have hm i := (norm_le_pi_norm (M (t : AddCircle P)) i).trans (M.norm_coe_le_norm _)
    change |B _ 0 * M _ 1 - B _ 1 * M _ 0| ≤ _
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, show 2 * ‖M‖ * ‖B‖ = ‖B‖ * ‖M‖ + ‖B‖ * ‖M‖ by ring]
    exact add_le_add (mul_le_mul (hb _) (hm _) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (hb _) (hm _) (abs_nonneg _) (norm_nonneg _))

@[simp]
lemma impulse_apply (M B : Waveform P) :
    impulse M B = ∫ t in 0..P, axialTorque (atTime B t) (atTime M t) := rfl

/-! ## B. Exceptional waveforms -/

/-- Inside any linear subspace of waveforms, a single nonzero probe certifies a closed
exceptional hyperplane. Its complement is open and dense in the subspace topology. -/
lemma generic_obstruction (M : Waveform P) (S : Submodule ℝ (Waveform P))
    (hw : ∃ B : S, impulse M B ≠ 0) :
    let L := (impulse M).comp S.subtypeL
    IsClosed (LinearMap.ker L.toLinearMap : Set S) ∧
      Module.finrank ℝ (S ⧸ LinearMap.ker L.toLinearMap) = 1 ∧
      IsOpen {B : S | impulse M B ≠ 0} ∧ Dense {B : S | impulse M B ≠ 0} := by
  exact ((impulse M).comp S.subtypeL).ker_hyperplane_of_exists hw

/-- In a Baire subspace of fields, a dense set of drives detects every member of a
countable family of spin signals simultaneously if each signal has a probe in the subspace. -/
lemma dense_simultaneous_obstruction {ι : Type*} [Countable ι] (M : ι → Waveform P)
    (S : Submodule ℝ (Waveform P)) [BaireSpace S] (hw : ∀ i, ∃ B : S, impulse (M i) B ≠ 0) :
    Dense {B : S | ∀ i, impulse (M i) B ≠ 0} :=
  ContinuousLinearMap.dense_forall_apply_ne_zero (fun i => (impulse (M i)).comp S.subtypeL) hw

/-- A transverse magnetization at even one observation time detects some periodic field. -/
lemma exists_probe (M : Waveform P) {t : ℝ} (ht : t ∈ Icc 0 P)
    (hm : atTime M t 0 ≠ 0 ∨ atTime M t 1 ≠ 0) : ∃ B : Waveform P, impulse M B ≠ 0 := by
  let B : Waveform P := ⟨fun q => ![M q 1, -M q 0, 0], by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop⟩
  refine ⟨B, ne_of_gt ?_⟩
  have he (s : ℝ) : axialTorque (atTime B s) (atTime M s) =
      (atTime M s 1) ^ 2 + (atTime M s 0) ^ 2 := by simp [atTime, axialTorque, B]; ring
  simp only [impulse_apply, he]
  apply intervalIntegral.integral_pos (Fact.out : 0 < P)
  · have h := continuous_atTime M
    fun_prop
  · intro s _
    positivity
  · exact ⟨t, ht, by rcases hm with h | h <;> positivity⟩

/-! ## C. Zero-mean forcing -/

/-- Periodic drives with no dc component in any Cartesian direction. -/
def zeroMean (P : ℝ) : Submodule ℝ (Waveform P) where
  carrier := {B | ∀ i, (∫ t in 0..P, atTime B t i) = 0}
  zero_mem' := by simp [atTime]
  add_mem' {B D} hB hD i := by
    have hb : IntervalIntegrable (fun t => atTime B t i) volume 0 P :=
      ((continuous_apply i).comp (continuous_atTime B)).intervalIntegrable 0 P
    have hd : IntervalIntegrable (fun t => atTime D t i) volume 0 P :=
      ((continuous_apply i).comp (continuous_atTime D)).intervalIntegrable 0 P
    change (∫ t in 0..P, atTime B t i + atTime D t i) = 0
    rw [intervalIntegral.integral_add hb hd, hB i, hD i, add_zero]
  smul_mem' r B hB i := by
    change (∫ t in 0..P, r * atTime B t i) = 0
    rw [intervalIntegral.integral_const_mul, hB i, mul_zero]

omit [Fact (0 < P)] in
lemma isClosed_zeroMean : IsClosed (zeroMean P : Set (Waveform P)) := by
  change IsClosed {B : Waveform P | ∀ i, (∫ t in 0..P, atTime B t i) = 0}
  simp only [← Set.iInter_ofPred]
  apply isClosed_iInter
  intro i
  apply isClosed_eq _ continuous_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun q : Waveform P × ℝ => q.1 (q.2 : AddCircle P) i)
  exact (continuous_apply i).comp (continuous_eval.comp
    (continuous_fst.prodMk ((AddCircle.continuous_mk' P).comp continuous_snd)))

instance : CompleteSpace (zeroMean P) := isClosed_zeroMean.completeSpace_coe

private def centered (f : C(AddCircle P, ℝ)) : C(AddCircle P, ℝ) :=
  f - ContinuousMap.const _ ((∫ t in 0..P, f (t : AddCircle P)) / P)

private lemma centered_integral (f : C(AddCircle P, ℝ)) :
    (∫ t in 0..P, centered f (t : AddCircle P)) = 0 := by
  have hc : Continuous (fun t : ℝ => f (t : AddCircle P)) :=
    f.continuous.comp (AddCircle.continuous_mk' P)
  simp only [centered, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 P) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [(Fact.out : 0 < P).ne']
  ring

private lemma centered_pair_pos (f : C(AddCircle P, ℝ)) {t : ℝ} (ht : t ∈ Icc 0 P)
    (hd : f (t : AddCircle P) ≠ f (0 : AddCircle P)) :
    0 < ∫ s in 0..P, centered f (s : AddCircle P) * f (s : AddCircle P) := by
  let a := (∫ s in 0..P, f (s : AddCircle P)) / P
  let g := fun s : ℝ => centered f (s : AddCircle P)
  have hg : Continuous g := (centered f).continuous.comp (AddCircle.continuous_mk' P)
  have he (s : ℝ) : g s * f (s : AddCircle P) = (g s) ^ 2 + g s * a := by
    change (f _ - a) * f _ = (f _ - a) ^ 2 + (f _ - a) * a
    ring
  have hne : ∃ s ∈ Icc 0 P, g s ≠ 0 := by
    by_contra! hz
    have h₁ := hz t ht
    have h₂ := hz 0 ⟨le_rfl, (Fact.out : 0 < P).le⟩
    apply hd
    simpa [g, centered, sub_eq_zero] using (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂).symm
  change 0 < ∫ s in 0..P, g s * f (s : AddCircle P)
  simp only [he]
  have hs : IntervalIntegrable (fun s => (g s) ^ 2) volume 0 P := (hg.pow 2).intervalIntegrable ..
  rw [intervalIntegral.integral_add hs
    ((hg.mul_const a).intervalIntegrable 0 P), intervalIntegral.integral_mul_const]
  rw [show (∫ s in 0..P, g s) = 0 from centered_integral f, zero_mul, add_zero]
  obtain ⟨s, hs, h⟩ := hne
  exact intervalIntegral.integral_pos Fact.out (hg.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    ⟨s, hs, sq_pos_of_ne_zero h⟩

/-- In zero-mean forcing, a time-varying transverse magnetization detects a waveform with
nonzero impulse even when its period average vanishes. -/
lemma exists_zeroMean_probe (M : Waveform P) {t : ℝ} (ht : t ∈ Icc 0 P)
    (hm : atTime M t 0 ≠ atTime M 0 0 ∨ atTime M t 1 ≠ atTime M 0 1) :
    ∃ B : zeroMean P, impulse M B ≠ 0 := by
  let f (i : Spin) : C(AddCircle P, ℝ) := ⟨fun q => M q i, (continuous_apply i).comp M.continuous⟩
  let B (i j : Spin) : Waveform P := ⟨fun q => Pi.single j (centered (f i) q), by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · subst k; simpa using (centered (f i)).continuous
    · simpa [Pi.single_apply, h] using
        (continuous_const : Continuous (fun _ : AddCircle P => (0 : ℝ)))⟩
  have hzero (i j : Spin) : B i j ∈ zeroMean P := by
    intro k
    by_cases hk : k = j
    · subst k; simpa [atTime, B] using centered_integral (f i)
    · simp [atTime, B, hk]
  rcases hm with h | h
  · refine ⟨⟨B 0 1, hzero 0 1⟩, ne_of_lt ?_⟩
    have hp := centered_pair_pos (f 0) ht (by simpa [f, atTime] using h)
    simpa [impulse_apply, axialTorque, atTime, B, f, Pi.single_apply, neg_mul] using
      neg_neg_of_pos hp
  · refine ⟨⟨B 1 0, hzero 1 0⟩, ne_of_gt ?_⟩
    have hp := centered_pair_pos (f 1) ht (by simpa [f, atTime] using h)
    simpa [impulse_apply, axialTorque, atTime, B, f, Pi.single_apply] using hp

/-- All zero-mean drives annihilate the impulse exactly when the transverse spin is constant.
In the other case the exceptional set inside zero-mean forcing is a proper hyperplane. -/
lemma all_zeroMean_iff (M : Waveform P) :
    (∀ B : zeroMean P, impulse M B = 0) ↔
      ∀ t ∈ Icc 0 P, atTime M t 0 = atTime M 0 0 ∧ atTime M t 1 = atTime M 0 1 := by
  constructor
  · intro hall t ht
    by_contra! hn
    have hd : atTime M t 0 ≠ atTime M 0 0 ∨ atTime M t 1 ≠ atTime M 0 1 := by tauto
    obtain ⟨B, hb⟩ := exists_zeroMean_probe M ht hd
    exact hb (hall B)
  · intro hm B
    have hb := B.property
    change ∀ i, (∫ t in 0..P, atTime (B : Waveform P) t i) = 0 at hb
    have hi (i : Spin) : IntervalIntegrable (fun t => atTime (B : Waveform P) t i) volume 0 P :=
      ((continuous_apply i).comp (continuous_atTime _)).intervalIntegrable 0 P
    rw [impulse_apply]
    calc
      _ = ∫ t in 0..P, (atTime (B : Waveform P) t 0 * atTime M 0 1 -
          atTime (B : Waveform P) t 1 * atTime M 0 0) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (Fact.out : 0 < P).le] at ht
        simp only [axialTorque, (hm t ht).1, (hm t ht).2]
      _ = 0 := by rw [intervalIntegral.integral_sub ((hi _).mul_const _) ((hi _).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hb, hb]; ring

/-- A dense subset of zero-mean fields simultaneously detects any countable list of spin
signals, each with some transverse variation during the period. -/
lemma dense_zeroMean_obstruction {ι : Type*} [Countable ι] (M : ι → Waveform P)
    (h : ∀ i, ∃ t ∈ Icc 0 P, atTime (M i) t 0 ≠ atTime (M i) 0 0 ∨
      atTime (M i) t 1 ≠ atTime (M i) 0 1) :
    Dense {B : zeroMean P | ∀ i, impulse (M i) B ≠ 0} := by
  apply dense_simultaneous_obstruction
  intro i
  obtain ⟨t, ht, hm⟩ := h i
  exact exists_zeroMean_probe _ ht hm

/-- A field outside the impulse kernel cannot produce returning condensates approaching
the prescribed spinor background. The state may carry an arbitrary spatial spin texture. -/
lemma no_branch_of_impulse_ne {M B : Waveform P} (hne : impulse M B ≠ 0)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {d : ι → Drive}
    (p : ∀ j, Trajectory (d j)) {r : ι → ℝ}
    (hdrive : ∀ j t, (d j).zeeman t = r j • atTime B t)
    (hreg : ∀ᶠ j in l, (d j).trap 1 = (d j).trap 0 ∧ 0 < (d j).trap 0 ∧
      0 ≤ (d j).densityContact ∧
      0 ≤ (d j).densityContact + ((d j).spinContact + floorCoupling (d j).dipole))
    (hret : ∀ᶠ j in l, r j ≠ 0 ∧ ReturnsAt (p j) P)
    (u : ℝ → Spin → DipolarBogoliubovGenerator.Amp)
    (hm : ∀ t ∈ Icc 0 P, ∀ i, realExpectation (DipolarSpinor.spinOne i) (u t) = atTime M t i) :
    ¬ ConvergesModuloPhase l p P u := by
  intro hlim
  have he := limit_impulse_zero p (Fact.out : 0 < P).le (continuous_atTime B) hdrive hreg hret hlim
  apply hne
  rw [impulse_apply]
  apply Eq.trans _ he
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (Fact.out : 0 < P).le] at ht
  exact congrArg (axialTorque (atTime B t)) (funext (hm t ht)).symm

end ColdAtoms.DipolarTorqueWaveforms
