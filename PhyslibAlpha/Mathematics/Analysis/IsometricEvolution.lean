/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhyslibAlpha.Mathematics.Analysis.TangentInvariance
import Mathlib.Tactic.Ring

/-!
# Bounded perturbations of strongly continuous isometric groups

A bounded real-linear perturbation defines a unique mild evolution on a Banach space.

## i. Overview

Conjugating the perturbation by the free group gives a time-dependent ordinary differential
equation with a uniform Lipschitz bound. Its solutions give global forward mild trajectories.

## ii. Key results

- `IsometricEvolution.propagator_add` gives the semigroup law for the bounded propagators.
- `IsometricEvolution.map_orbit` identifies the trajectories under a bounded intertwiner.
- `IsometricEvolution.norm_propagator_le` gives the exponential operator norm estimate.

## iii. Table of contents

- A. Existence and uniqueness
- B. Time translation and intertwining
- C. Closed invariant sets

## iv. References

None.
-/

public noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal

/-! ## A. Existence and uniqueness -/

/-- A jointly continuous group of linear isometries of a Banach space. -/
structure IsometricGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The free group. -/
  free : ℝ → E →L[ℝ] E
  /-- Each free map preserves the norm. -/
  free_norm : ∀ t a, ‖free t a‖ = ‖a‖
  /-- The time-zero map is the identity. -/
  free_zero : ∀ a, free 0 a = a
  /-- Time-addition law. -/
  free_add : ∀ s t a, free s (free t a) = free (s + t) a
  /-- Joint strong continuity. -/
  free_joint : Continuous (fun z : ℝ × E => free z.1 z.2)

/-- Independent copies of an isometric group indexed by a finite type, with the
supremum norm. -/
@[expose] def IsometricGroup.pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : IsometricGroup E) (ι : Type*) [Fintype ι] : IsometricGroup (ι → E) where
  free t := ContinuousLinearMap.pi fun i => g.free t ∘L ContinuousLinearMap.proj i
  free_norm t x := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa [g.free_norm] using norm_le_pi_norm x i
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      simpa [g.free_norm] using
        norm_le_pi_norm (fun j => g.free t (x j)) i
  free_zero x := funext fun i => g.free_zero (x i)
  free_add s t x := funext fun i => g.free_add s t (x i)
  free_joint := continuous_pi fun i => g.free_joint.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

/-- An isometric free group and a bounded perturbation on a Banach space. -/
structure IsometricEvolution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    extends IsometricGroup E where
  /-- The bounded perturbation. -/
  generator : E →L[ℝ] E

namespace IsometricEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The bounded generator in the interaction picture. -/
private def rotating (p : IsometricEvolution E) (t : ℝ) : E →L[ℝ] E :=
  p.free (-t) ∘L p.generator ∘L p.free t

omit [CompleteSpace E] in
private lemma rotating_joint (p : IsometricEvolution E) :
    Continuous (fun z : ℝ × E => rotating p z.1 z.2) := by
  have h : Continuous (fun z : ℝ × E => p.generator (p.free z.1 z.2)) :=
    (p.generator).continuous.comp (p.free_joint)
  have hpair : Continuous (fun z : ℝ × E => (-z.1, p.generator (p.free z.1 z.2))) :=
    continuous_fst.neg.prodMk h
  exact (p.free_joint).comp hpair

omit [CompleteSpace E] in
private lemma norm_rotating_le (p : IsometricEvolution E) (t : ℝ) (a : E) :
    ‖rotating p t a‖ ≤ ‖p.generator‖ * ‖a‖ := by
  change ‖p.free (-t) (p.generator (p.free t a))‖ ≤ _
  rw [p.free_norm, ← p.free_norm t a]
  exact (p.generator).le_opNorm _

omit [CompleteSpace E] in
private lemma rotating_lipschitz (p : IsometricEvolution E) (t : ℝ) :
    LipschitzWith ‖p.generator‖₊ (rotating p t) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact norm_rotating_le p t (a - b)

/-- A continuous solution of the variation-of-constants equation on a set of times. -/
@[expose] def IsMildOn (p : IsometricEvolution E) (a : E) (S : Set ℝ) (u : ℝ → E) : Prop :=
  ContinuousOn u S ∧ ∀ t ∈ S,
    u t = p.free t a + ∫ s in 0..t, p.free (t - s) (p.generator (u s))

omit [CompleteSpace E] in
private lemma rotating_integrand_continuous (p : IsometricEvolution E) {S : Set ℝ} {v : ℝ → E}
    (h : ContinuousOn v S) : ContinuousOn (fun s => rotating p s (v s)) S := by
  have hpair : ContinuousOn (fun s : ℝ => (s, v s)) S := continuousOn_id.prodMk h
  exact (rotating_joint p).comp_continuousOn' hpair

omit [CompleteSpace E] in
private lemma free_along_continuous (p : IsometricEvolution E) (t : ℝ) {S : Set ℝ} {u : ℝ → E}
    (h : ContinuousOn u S) :
    ContinuousOn (fun s => p.free (t - s) (p.generator (u s))) S := by
  have htime : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
  have hu : ContinuousOn (fun s : ℝ => p.generator (u s)) S :=
    (p.generator).continuous.comp_continuousOn' h
  have hpair : ContinuousOn (fun s : ℝ => (t - s, p.generator (u s))) S :=
    htime.continuousOn.prodMk hu
  exact (p.free_joint).comp_continuousOn' hpair

omit [CompleteSpace E] in
private lemma free_continuousOn (p : IsometricEvolution E) {f : ℝ → ℝ} {S : Set ℝ} {v : ℝ → E}
    (hf : ContinuousOn f S) (hv : ContinuousOn v S) :
    ContinuousOn (fun t => p.free (f t) (v t)) S := by
  have hpair : ContinuousOn (fun t => (f t, v t)) S := hf.prodMk hv
  exact p.free_joint.comp_continuousOn' hpair

private lemma mild_of_picard {p : IsometricEvolution E} {a : E} {S : Set ℝ} {v : ℝ → E}
    (hS : ∀ t ∈ S, uIcc 0 t ⊆ S) (hv : ContinuousOn v S)
    (he : ∀ t ∈ S, v t = a + ∫ s in 0..t, rotating p s (v s)) :
    IsMildOn p a S (fun t => p.free t (v t)) := by
  refine ⟨free_continuousOn p continuousOn_id hv, ?_⟩
  intro t ht
  have hi : IntervalIntegrable (fun s => rotating p s (v s)) volume 0 t :=
    ((rotating_integrand_continuous p hv).mono (hS t ht)).intervalIntegrable
  calc
    p.free t (v t) = p.free t (a + ∫ s in 0..t, rotating p s (v s)) :=
      congrArg (p.free t) (he t ht)
    _ = _ := by
      rw [map_add, ← (p.free t).intervalIntegral_comp_comm hi]
      refine congrArg (p.free t a + ·) ?_
      exact intervalIntegral.integral_congr fun s _ => by
        change p.free t (p.free (-s) (p.generator (p.free s (v s)))) = _
        rw [p.free_add, sub_eq_add_neg]

private lemma picard_of_mild {p : IsometricEvolution E} {a : E} {S : Set ℝ} {u : ℝ → E}
    (hS : ∀ t ∈ S, uIcc 0 t ⊆ S) (hu : IsMildOn p a S u) :
    let v := fun s => p.free (-s) (u s)
    ContinuousOn v S ∧ ∀ t ∈ S, v t = a + ∫ s in 0..t, rotating p s (v s) := by
  refine ⟨free_continuousOn p continuous_id.neg.continuousOn hu.1, fun t ht => ?_⟩
  have hi : IntervalIntegrable (fun s => p.free (t - s) (p.generator (u s))) volume 0 t :=
    ((free_along_continuous p t hu.1).mono (hS t ht)).intervalIntegrable
  calc
    p.free (-t) (u t) = p.free (-t)
        (p.free t a + ∫ s in 0..t, p.free (t - s) (p.generator (u s))) :=
      congrArg (p.free (-t)) (hu.2 t ht)
    _ = _ := by
      rw [map_add, p.free_add, neg_add_cancel, p.free_zero,
        ← (p.free (-t)).intervalIntegral_comp_comm hi]
      refine congrArg (a + ·) ?_
      refine intervalIntegral.integral_congr fun s _ => ?_
      change p.free (-t) (p.free (t - s) (p.generator (u s))) =
        p.free (-s) (p.generator (p.free s (p.free (-s) (u s))))
      rw [p.free_add, p.free_add, add_neg_cancel, p.free_zero, show -t + (t - s) = -s by ring]

private lemma picard_deriv {p : IsometricEvolution E} {a : E} {l T : ℝ} {v : ℝ → E}
    (h₀ : (0 : ℝ) ∈ Icc l T) (hv : ContinuousOn v (Icc l T))
    (he : ∀ t ∈ Icc l T, v t = a + ∫ s in 0..t, rotating p s (v s)) :
    ∀ t ∈ Icc l T, HasDerivWithinAt v (rotating p t (v t)) (Icc l T) t := by
  intro t ht
  have h := ODE.hasDerivWithinAt_picard_Icc h₀
    (f := fun t a => rotating p t a) (u := univ) (rotating_joint p).continuousOn hv
    (fun _ _ => mem_univ _) a ht
  exact h.congr_of_mem (fun x hx => he x hx) ht

/-- A common local existence time independent of the initial value and starting time. -/
private def localStep (p : IsometricEvolution E) : ℝ :=
  1 / (2 * (‖p.generator‖ + 1))

omit [CompleteSpace E] in
private lemma localStep_pos (p : IsometricEvolution E) : 0 < localStep p := by
  unfold localStep
  positivity

private lemma shifted_exists (p : IsometricEvolution E) (a : E) (τ : ℝ) :
    ∃ v : ℝ → E, ContinuousOn v (Icc (-localStep p) (localStep p)) ∧
      (∀ t ∈ Icc (-localStep p) (localStep p),
        v t = a + ∫ s in 0..t, rotating p (τ + s) (v s)) := by
  let K := ‖p.generator‖₊
  let r := ‖a‖₊
  let A : ℝ≥0 := 2 * (r + 1)
  let T := localStep p
  have hT : 0 < T := localStep_pos p
  let t₀ : Icc (-T) T := ⟨0, ⟨by linarith, hT.le⟩⟩
  have h : IsPicardLindelof (fun t : ℝ => (rotating p (τ + t) : E → E))
      t₀ (0 : E) A r (K * A) K := by
    constructor
    · exact fun t _ => (rotating_lipschitz p (τ + t)).lipschitzOnWith
    · exact fun x _ => ((rotating_joint p).comp
        ((continuous_const.add continuous_id).prodMk continuous_const)).continuousOn
    · intro t _ x hx
      change ‖rotating p (τ + t) x‖ ≤ (K : ℝ) * (A : ℝ)
      exact (norm_rotating_le p (τ + t) x).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) K.2)
    · change (K : ℝ) * (A : ℝ) * max (T - 0) (0 - -T) ≤ (A : ℝ) - r
      simp only [sub_zero, sub_neg_eq_add, zero_add, max_self]
      have hb : (K : ℝ) * T ≤ 1 / 2 := by
        change (K : ℝ) * (1 / (2 * ((K : ℝ) + 1))) ≤ 1 / 2
        rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
        linarith
      calc
        (K : ℝ) * (A : ℝ) * T = (A : ℝ) * ((K : ℝ) * T) := by ring
        _ ≤ (A : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hb A.2
        _ ≤ (A : ℝ) - r := by
          simp only [A, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_one]
          linarith
  have ha : a ∈ closedBall (0 : E) r := by simp [r]
  obtain ⟨v, hv⟩ := ODE.FunSpace.exists_isFixedPt_next h ha
  refine ⟨v.compProj, v.continuous_compProj.continuousOn, fun t ht => ?_⟩
  exact (v.compProj_of_mem ht).trans ((ODE.FunSpace.isFixedPt_next_iff h ha).mp hv ⟨t, ht⟩)

/-- Local existence and uniqueness on a two-sided interval around zero. -/
lemma exists_unique_local (p : IsometricEvolution E) (a : E) :
    ∃ T > 0, ∃ u : ℝ → E, IsMildOn p a (Icc (-T) T) u ∧
      ∀ w, IsMildOn p a (Icc (-T) T) w → EqOn u w (Icc (-T) T) := by
  let T := localStep p
  have hT : 0 < T := localStep_pos p
  obtain ⟨v, hv, he₀⟩ := shifted_exists p a 0
  have he : ∀ t ∈ Icc (-T) T, v t = a + ∫ s in 0..t, rotating p s (v s) := by
    simpa only [zero_add] using he₀
  have h₀ : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hS (t : ℝ) (ht : t ∈ Icc (-T) T) : uIcc 0 t ⊆ Icc (-T) T := uIcc_subset_Icc h₀ ht
  refine ⟨T, hT, _, mild_of_picard hS hv he, fun w hw => ?_⟩
  obtain ⟨hwc, hwe⟩ := picard_of_mild hS hw
  let z := fun s => p.free (-s) (w s)
  have hinit : v 0 = z 0 := by
    have h₁ : v 0 = a := by simpa only [intervalIntegral.integral_same, add_zero] using he 0 h₀
    have h₂ : z 0 = a := by simpa only [intervalIntegral.integral_same, add_zero] using hwe 0 h₀
    exact h₁.trans h₂.symm
  have hv' := picard_deriv h₀ hv he
  have hz' := picard_deriv h₀ hwc hwe
  have ho : EqOn v z (Ioo (-T) T) :=
    ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun t _ => (rotating_lipschitz p t).lipschitzOnWith)
      (show (0 : ℝ) ∈ Ioo (-T) T from ⟨by linarith, hT⟩)
      (fun t ht => ⟨(hv' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2), trivial⟩)
      (fun t ht => ⟨(hz' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2), trivial⟩)
      hinit
  have hc : EqOn v z (Icc (-T) T) :=
    ho.of_subset_closure hv hwc Ioo_subset_Icc_self
      (by rw [closure_Ioo (show -T ≠ T by linarith)])
  intro t ht
  change p.free t (v t) = w t
  rw [hc ht]
  change p.free t (p.free (-t) (w t)) = w t
  rw [p.free_add, add_neg_cancel, p.free_zero]


/-- An integral solution in the interaction picture. -/
private def PicardOn (p : IsometricEvolution E) (a : E) (S : Set ℝ) (v : ℝ → E) : Prop :=
  ContinuousOn v S ∧ ∀ t ∈ S, v t = a + ∫ s in 0..t, rotating p s (v s)

omit [CompleteSpace E] in
private lemma PicardOn.mono {p : IsometricEvolution E} {a : E} {S S' : Set ℝ}
    {v : ℝ → E} (hv : PicardOn p a S v) (hS : S' ⊆ S) : PicardOn p a S' v :=
  ⟨hv.1.mono hS, fun t ht => hv.2 t (hS ht)⟩

private lemma nhdsWithin_Icc_mem {t T : ℝ} (ht : t < T) :
    Icc 0 T ∈ 𝓝[Ici (0 : ℝ)] t := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r h₁ h₂
  exact ⟨h₁, h₂.le⟩

omit [CompleteSpace E] in
private lemma rightDeriv_of_Icc {T t : ℝ} {v : ℝ → E} {d : E}
    (ht : t ∈ Ico 0 T) (hd : HasDerivWithinAt v d (Icc 0 T) t) :
    HasDerivWithinAt v d (Ici t) t :=
  hd.mono_of_mem_nhdsWithin
    (nhdsWithin_mono t (Ici_subset_Ici.mpr ht.1) (nhdsWithin_Icc_mem ht.2))

private lemma PicardOn.eqOn {p : IsometricEvolution E} {a : E} {T : ℝ} {v w : ℝ → E}
    (hT : 0 ≤ T) (hv : PicardOn p a (Icc 0 T) v) (hw : PicardOn p a (Icc 0 T) w) :
    EqOn v w (Icc 0 T) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hinit : v 0 = w 0 := by
    simp only [hv.2 0 h₀, hw.2 0 h₀, intervalIntegral.integral_same, add_zero]
  exact ODE_solution_unique (rotating_lipschitz p) hv.1
    (fun t ht => rightDeriv_of_Icc ht (picard_deriv h₀ hv.1 hv.2 t (Ico_subset_Icc_self ht)))
    hw.1
    (fun t ht => rightDeriv_of_Icc ht (picard_deriv h₀ hw.1 hw.2 t (Ico_subset_Icc_self ht)))
    hinit

private lemma extend_picard (p : IsometricEvolution E) (a : E) {τ : ℝ} {v : ℝ → E}
    (hτ : 0 ≤ τ) (hv : PicardOn p a (Icc 0 τ) v) :
    ∃ u, PicardOn p a (Icc 0 (τ + localStep p)) u := by
  classical
  let T := localStep p
  have hT : 0 < T := localStep_pos p
  obtain ⟨w, hwc, hwe⟩ := shifted_exists p (v τ) τ
  have hz : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hw₀ : w 0 = v τ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hwe 0 hz
  let u := (Iic τ).piecewise v (fun t => w (t - τ))
  have hleft : EqOn u v (Icc 0 τ) := fun t ht => piecewise_eq_of_mem _ _ _ ht.2
  have hright : EqOn u (fun t => w (t - τ)) (Icc τ (τ + T)) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simpa only [sub_self, hw₀] using hleft (show τ ∈ Icc 0 τ from ⟨hτ, le_rfl⟩)
    · exact piecewise_eq_of_notMem _ _ _ (not_le_of_gt h)
  have htshift (t : ℝ) (ht : t ∈ Icc τ (τ + T)) : t - τ ∈ Icc (-T) T :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hunion : Icc 0 (τ + T) = Icc 0 τ ∪ Icc τ (τ + T) :=
    (Icc_union_Icc_eq_Icc hτ (le_add_of_nonneg_right hT.le)).symm
  have huc : ContinuousOn u (Icc 0 (τ + T)) := by
    rw [hunion, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨hv.1.congr hleft, ?_⟩
    have hw' : ContinuousOn (fun t => w (t - τ)) (Icc τ (τ + T)) :=
      hwc.comp ((continuous_id.sub continuous_const).continuousOn) htshift
    exact hw'.congr hright
  refine ⟨u, huc, ?_⟩
  intro t ht
  change t ∈ Icc 0 (τ + T) at ht
  have h₀ : (0 : ℝ) ∈ Icc 0 (τ + T) := ⟨le_rfl, by linarith⟩
  have hτ' : τ ∈ Icc 0 (τ + T) := ⟨hτ, by linarith⟩
  have hleft_int (r : ℝ) (hr : r ∈ Icc 0 τ) :
      (∫ s in 0..r, rotating p s (v s)) = ∫ s in 0..r, rotating p s (u s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact congrArg (rotating p s) (hleft (uIcc_subset_Icc ⟨le_rfl, hτ⟩ hr hs)).symm
  have ht_cases : t ∈ Icc 0 τ ∨ t ∈ Icc τ (τ + T) := by
    simpa only [hunion, mem_union] using ht
  rcases ht_cases with ht' | ht'
  · rw [hleft ht', hv.2 t ht', hleft_int t ht']
  · have hseg : uIcc τ t ⊆ Icc τ (τ + T) := uIcc_subset_Icc ⟨le_rfl, hτ'.2⟩ ht'
    have hright_int : (∫ s in τ..t, rotating p s (w (s - τ))) =
        ∫ s in τ..t, rotating p s (u s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact congrArg (rotating p s) (hright (hseg hs)).symm
    have hshift : (∫ s in 0..t - τ, rotating p (τ + s) (w s)) =
        ∫ s in τ..t, rotating p s (w (s - τ)) := by
      simpa only [add_zero, add_sub_cancel_left, add_sub_cancel] using
        (intervalIntegral.integral_comp_add_left
          (f := fun s => rotating p s (w (s - τ))) (a := 0) (b := t - τ) τ)
    let f := fun s => rotating p s (u s)
    have hf := rotating_integrand_continuous p huc
    have hi₁ : IntervalIntegrable f volume 0 τ :=
      (hf.mono (uIcc_subset_Icc h₀ hτ')).intervalIntegrable
    have hi₂ : IntervalIntegrable f volume τ t :=
      (hf.mono (uIcc_subset_Icc hτ' ht)).intervalIntegrable
    calc
      u t = w (t - τ) := hright ht'
      _ = (a + ∫ s in 0..τ, f s) + ∫ s in τ..t, f s := by
        rw [hwe (t - τ) (htshift t ht'), hshift, hright_int, hv.2 τ ⟨hτ, le_rfl⟩,
          hleft_int τ ⟨hτ, le_rfl⟩]
      _ = a + ∫ s in 0..t, f s := by
        rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]

private lemma exists_picard_bounded (p : IsometricEvolution E) (a : E) (T : ℝ) :
    ∃ u, PicardOn p a (Icc 0 T) u := by
  have hstep := localStep_pos p
  have hn (n : ℕ) : ∃ u, PicardOn p a (Icc 0 ((n : ℝ) * localStep p)) u := by
    induction n with
    | zero =>
      refine ⟨fun _ => a, continuousOn_const, fun t ht => ?_⟩
      have ht₀ : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      simp [ht₀]
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := extend_picard p a (by positivity : 0 ≤ (n : ℝ) * localStep p) hu
      exact ⟨v, by simpa only [Nat.cast_succ, add_mul, one_mul] using hv⟩
  obtain ⟨n, hnT⟩ := exists_nat_gt (T / localStep p)
  obtain ⟨v, hv⟩ := hn n
  have hTN := (div_lt_iff₀ hstep).1 hnT
  exact ⟨v, hv.mono (Icc_subset_Icc_right hTN.le)⟩

private lemma exists_picard_forward (p : IsometricEvolution E) (a : E) :
    ∃ u, PicardOn p a (Ici 0) u := by
  choose v hv using exists_picard_bounded p a
  let u := fun t : ℝ => v (t + 1) t
  have hu (T : ℝ) : EqOn u (v T) (Icc 0 T) := by
    intro t ht
    exact ((hv (t + 1)).mono (Icc_subset_Icc_right (by linarith : t ≤ t + 1))).eqOn
      ht.1 ((hv T).mono (Icc_subset_Icc_right ht.2)) ⟨ht.1, le_rfl⟩
  refine ⟨u, ⟨?_, fun t ht => ?_⟩⟩
  · intro t ht
    have htl : t < t + 1 := by linarith
    have htt : t ∈ Icc 0 (t + 1) := ⟨ht, htl.le⟩
    have hmem := nhdsWithin_Icc_mem (t := t) htl
    have hcont := (hv (t + 1)).1 t htt
    exact (hcont.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      ((hu (t + 1)).eventuallyEq_of_mem hmem) ((hu (t + 1)) htt)
  · have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
    rw [hu t htt, (hv t).2 t htt]
    refine congrArg (a + ·) (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le ht] at hs
    exact congrArg (rotating p s) (hu t hs).symm

/-- Every initial value has a unique forward mild trajectory. -/
lemma exists_unique_forward (p : IsometricEvolution E) (a : E) :
    ∃ u, IsMildOn p a (Ici 0) u ∧ ∀ w, IsMildOn p a (Ici 0) w → EqOn u w (Ici 0) := by
  obtain ⟨v, hv⟩ := exists_picard_forward p a
  have hS (t : ℝ) (ht : t ∈ Ici 0) : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  refine ⟨_, mild_of_picard hS hv.1 hv.2, fun w hw t ht => ?_⟩
  have hz : PicardOn p a (Ici 0) (fun s => p.free (-s) (w s)) := picard_of_mild hS hw
  have he := (hv.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).eqOn ht
    (hz.mono Icc_subset_Ici_self) (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  change p.free t (v t) = w t
  calc
    _ = p.free t (p.free (-t) (w t)) := congrArg (p.free t) he
    _ = w t := by rw [p.free_add, add_neg_cancel, p.free_zero]

/-! ## B. Time translation and intertwining -/

variable {p : IsometricEvolution E} {a : E} {u : ℝ → E}

omit [CompleteSpace E] in
private lemma integrable_segment (hu : p.IsMildOn a (Ici 0) u) (r : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun v => p.free (r - v) (p.generator (u v))) volume s t :=
  ((free_along_continuous p r hu.1).mono
    (fun _ (hx : _ ∈ uIcc s t) => (le_min hs ht).trans hx.1)).intervalIntegrable

/-- Restarting a forward mild trajectory at any nonnegative time gives a mild trajectory. -/
lemma IsMildOn.shift (hu : p.IsMildOn a (Ici 0) u) {s : ℝ} (hs : 0 ≤ s) :
    p.IsMildOn (u s) (Ici 0) (fun t => u (s + t)) := by
  refine ⟨hu.1.comp (continuous_const.add continuous_id).continuousOn
    (fun _ ht => add_nonneg hs ht), fun t ht => ?_⟩
  let f := fun r => p.free (s + t - r) (p.generator (u r))
  have hst := add_nonneg hs ht
  have hfirst : p.free t (u s) = p.free (s + t) a + ∫ r in 0..s, f r := by
    rw [hu.2 s hs, map_add, p.free_add, add_comm t s,
      ← (p.free t).intervalIntegral_comp_comm (integrable_segment hu s le_rfl hs)]
    congr 1
    exact intervalIntegral.integral_congr fun r _ => by
      dsimp [f]
      rw [p.free_add]
      ring_nf
  have hlast : (∫ r in 0..t, p.free (t - r) (p.generator (u (s + r)))) =
      ∫ r in s..s + t, f r := by
    simpa [f, add_sub_add_left_eq_sub] using
      (intervalIntegral.integral_comp_add_left (f := f) (a := 0) (b := t) s)
  dsimp only
  rw [hu.2 (s + t) hst, hfirst, hlast, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (integrable_segment hu _ le_rfl hs)
      (integrable_segment hu _ hs hst)]

/-- Growth estimate for every forward mild solution in terms of the bounded perturbation. -/
lemma IsMildOn.norm_le (hu : p.IsMildOn a (Ici 0) u) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ≤ ‖a‖ * Real.exp (‖p.generator‖ * t) := by
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hend : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have h := picard_of_mild (fun r hr _ hx => (le_min le_rfl hr).trans hx.1) hu
  let v := fun r => p.free (-r) (u r)
  have hv : PicardOn p a (Icc 0 t) v :=
    PicardOn.mono (show PicardOn p a (Ici 0) v from h) Icc_subset_Ici_self
  have hinit : v 0 = a := by simpa using hv.2 0 hzero
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le hv.1
    (fun r hr => rightDeriv_of_Icc hr (picard_deriv hzero hv.1 hv.2 r (Ico_subset_Icc_self hr)))
    (le_of_eq (congrArg norm hinit))
    (fun r _ => (norm_rotating_le p r (v r)).trans_eq (add_zero _).symm) t hend
  simpa [v, p.free_norm, gronwallBound_ε0] using hb

/-- A skew perturbation preserves the Hilbert norm of every mild trajectory, including
initial data outside the operator domain of the free generator. -/
lemma IsMildOn.norm_eq_of_skew {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {q : IsometricEvolution G} {b : G} {w : ℝ → G}
    (hw : q.IsMildOn b (Ici 0) w) (hskew : ∀ x, inner ℝ x (q.generator x) = 0)
    {t : ℝ} (ht : 0 ≤ t) : ‖w t‖ = ‖b‖ := by
  let v := fun r => q.free (-r) (w r)
  have hz : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hv : PicardOn q b (Icc 0 t) v := PicardOn.mono
    (picard_of_mild (fun r hr _ hx => (le_min le_rfl hr).trans hx.1) hw) Icc_subset_Ici_self
  have hinit : v 0 = b := by simpa using hv.2 0 hz
  have hinner (s : ℝ) (x y : G) : inner ℝ (q.free s x) (q.free s y) = inner ℝ x y :=
    (show G →ₗᵢ[ℝ] G from ⟨(q.free s).toLinearMap, q.free_norm s⟩).inner_map_map x y
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivWithinAt (fun s => ‖v s‖ ^ 2) 0 (Ioi r) r := by
    have h := (picard_deriv hz hv.1 hv.2 r (Ioo_subset_Icc_self hr)).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
    apply h.norm_sq.hasDerivWithinAt.congr_deriv
    change 2 * inner ℝ (q.free (-r) (w r))
      (q.free (-r) (q.generator (q.free r (q.free (-r) (w r))))) = 0
    rw [hinner, q.free_add, add_neg_cancel, q.free_zero, hskew, mul_zero]
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (hv.1.norm.pow 2) hd intervalIntegrable_const
  simp only [Pi.pow_apply, intervalIntegral.integral_zero] at he
  rw [hinit] at he
  simp only [v, q.free_norm] at he
  nlinarith [norm_nonneg (w t), norm_nonneg b]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A bounded map intertwining both the free groups and the perturbations maps mild solutions
between the two spaces. -/
lemma IsMildOn.map {q : IsometricEvolution F} (hu : p.IsMildOn a (Ici 0) u) (L : E →L[ℝ] F)
    (hf : ∀ t x, L (p.free t x) = q.free t (L x))
    (hg : ∀ x, L (p.generator x) = q.generator (L x)) :
    q.IsMildOn (L a) (Ici 0) (fun t => L (u t)) := by
  refine ⟨L.continuous.comp_continuousOn' hu.1, fun t ht => ?_⟩
  dsimp only
  rw [hu.2 t ht, map_add, hf, ← L.intervalIntegral_comp_comm (integrable_segment hu t le_rfl ht)]
  simp only [hf, hg]

/-- An observable invariant under free transport and annihilating the perturbation is conserved. -/
lemma IsMildOn.conserved (hu : p.IsMildOn a (Ici 0) u) (L : E →L[ℝ] F)
    (hf : ∀ t x, L (p.free t x) = L x) (hg : ∀ x, L (p.generator x) = 0)
    {t : ℝ} (ht : 0 ≤ t) : L (u t) = L a := by
  rw [hu.2 t ht, map_add, ← L.intervalIntegral_comp_comm (integrable_segment hu t le_rfl ht)]
  simp [hf, hg]

/-- A representative of the unique trajectory on the nonnegative time axis. -/
def orbit (p : IsometricEvolution E) (a : E) : ℝ → E := (p.exists_unique_forward a).choose

lemma isMildOn_orbit (p : IsometricEvolution E) (a : E) : p.IsMildOn a (Ici 0) (p.orbit a) :=
  (p.exists_unique_forward a).choose_spec.1

lemma eqOn_orbit (hu : p.IsMildOn a (Ici 0) u) : EqOn (p.orbit a) u (Ici 0) :=
  (p.exists_unique_forward a).choose_spec.2 u hu

@[simp] lemma orbit_zero (p : IsometricEvolution E) (a : E) : p.orbit a 0 = a := by
  simpa [p.free_zero] using (p.isMildOn_orbit a).2 0 le_rfl

/-- Composition law for the forward evolution. -/
lemma orbit_add (p : IsometricEvolution E) (a : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    p.orbit a (s + t) = p.orbit (p.orbit a s) t :=
  (eqOn_orbit ((p.isMildOn_orbit a).shift hs) ht).symm

/-- The two global evolutions agree under every bounded intertwiner. -/
lemma map_orbit {q : IsometricEvolution F} (L : E →L[ℝ] F)
    (hf : ∀ t x, L (p.free t x) = q.free t (L x))
    (hg : ∀ x, L (p.generator x) = q.generator (L x)) {t : ℝ} (ht : 0 ≤ t) :
    L (p.orbit a t) = q.orbit (L a) t :=
  (eqOn_orbit ((p.isMildOn_orbit a).map L hf hg) ht).symm

/-- At each nonnegative time, propagation is a bounded linear operator on initial values. -/
@[expose] def propagator (p : IsometricEvolution E) (t : ℝ≥0) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun a => p.orbit a t
      map_add' := by
        intro x y
        apply eqOn_orbit (u := fun s => p.orbit x s + p.orbit y s) _ t.2
        have hx := p.isMildOn_orbit x
        have hy := p.isMildOn_orbit y
        refine ⟨hx.1.add hy.1, fun s hs => ?_⟩
        dsimp only
        rw [hx.2 s hs, hy.2 s hs]
        simp only [map_add]
        rw [intervalIntegral.integral_add (integrable_segment hx s le_rfl hs)
          (integrable_segment hy s le_rfl hs)]
        abel
      map_smul' := by
        intro c x
        apply eqOn_orbit (u := fun s => c • p.orbit x s) _ t.2
        have hx := p.isMildOn_orbit x
        refine ⟨continuousOn_const.smul hx.1, fun s hs => ?_⟩
        dsimp only
        rw [hx.2 s hs]
        simp only [map_smul, smul_add, intervalIntegral.integral_smul] }
    (Real.exp (‖p.generator‖ * t)) (fun x => by
      change ‖p.orbit x t‖ ≤ _
      simpa [mul_comm] using (p.isMildOn_orbit x).norm_le t.2)

@[simp] lemma propagator_apply (p : IsometricEvolution E) (t : ℝ≥0) (a : E) :
    p.propagator t a = p.orbit a t := rfl

@[simp] lemma propagator_zero (p : IsometricEvolution E) :
    p.propagator 0 = ContinuousLinearMap.id ℝ E := by ext; simp

lemma propagator_add (p : IsometricEvolution E) (s t : ℝ≥0) :
    p.propagator (s + t) = p.propagator s ∘L p.propagator t := by
  ext a
  simpa [add_comm s t] using p.orbit_add a t.2 s.2

lemma continuous_propagator_apply (p : IsometricEvolution E) (a : E) :
    Continuous (fun t : ℝ≥0 => p.propagator t a) :=
  (p.isMildOn_orbit a).1.comp_continuous continuous_subtype_val (fun t => t.2)

lemma norm_propagator_le (p : IsometricEvolution E) (t : ℝ≥0) :
    ‖p.propagator t‖ ≤ Real.exp (‖p.generator‖ * t) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun a => by
    simpa [mul_comm] using (p.isMildOn_orbit a).norm_le t.2


/-! ## C. Closed invariant sets -/

omit [CompleteSpace E] in
private lemma norm_quadratic_step_le {D Q : E →L[ℝ] E} {M N h : ℝ}
    (hd : ∀ x, ‖D x‖ ≤ M * ‖x‖) (hq : ∀ x, ‖Q x‖ ≤ N * ‖x‖) (hN : 0 ≤ N)
    (hh : 0 ≤ h) (h₁ : h ≤ 1) (x : E) :
    ‖x + h • D x + h ^ 2 • Q x‖ ≤ (1 + h * (M + N)) * ‖x‖ := by
  have he := norm_add_le (x + h • D x) (h ^ 2 • Q x)
  have hj := norm_add_le x (h • D x)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, abs_of_nonneg (sq_nonneg h)] at he hj
  have h₃ := mul_le_mul_of_nonneg_right (show h ^ 2 ≤ h by nlinarith)
    (mul_nonneg hN (norm_nonneg x))
  linarith only [he, hj, h₃, mul_le_mul_of_nonneg_left (hd x) hh,
    mul_le_mul_of_nonneg_left (hq x) (sq_nonneg h)]

/-- A quadratic correction to the explicit Euler step suffices to certify invariance under
a bounded perturbation of a strongly continuous isometric group. -/
lemma orbit_mem_of_quadratic_step (p : IsometricEvolution E) {K : Set E} (hK : IsClosed K)
    (hf : ∀ t, MapsTo (p.free t) K K) (Q : E →L[ℝ] E)
    (hq : ∀ h : ℝ, 0 ≤ h → MapsTo (fun x => x + h • p.generator x + h ^ 2 • Q x) K K)
    {a : E} (ha : a ∈ K) {T : ℝ} (hT : 0 ≤ T) : p.orbit a T ∈ K := by
  let v := fun r => p.free (-r) (p.orbit a r)
  have hu := p.isMildOn_orbit a
  have hc := picard_of_mild (fun r hr _ hx => (le_min le_rfl hr).trans hx.1) hu
  have hv : PicardOn p a (Icc 0 T) v :=
    PicardOn.mono (show PicardOn p a (Ici 0) v from hc) Icc_subset_Ici_self
  let B := fun r => p.free (-r) ∘L Q ∘L p.free r
  let step := fun r s => ContinuousLinearMap.id ℝ E + (s - r) • rotating p r + (s - r)^2 • B r
  have hstep (r s : ℝ) (x : E) : step r s x =
      x + (s - r) • rotating p r x + (s - r)^2 • B r x := rfl
  have hvK : v T ∈ K := by
    apply mem_of_tangent_steps hK (L := ‖p.generator‖ + ‖Q‖) (by positivity) hv.1
      (by simpa [v, p.free_zero] using ha) (fun r s => step r s)
      (by intro r _; simp [hstep])
    · intro r hr
      have hv' := (rightDeriv_of_Icc hr (picard_deriv ⟨le_rfl, hT⟩ hv.1 hv.2 r
        (Ico_subset_Icc_self hr))).mono Ioi_subset_Ici_self
      have hh := (hasDerivAt_id r).sub_const r
      have hd := ((hasDerivAt_const r (v r)).add (hh.smul_const (rotating p r (v r)))).add
        ((hh.pow 2).smul_const (B r (v r)))
      simpa [hstep, Pi.sub_def, Pi.add_def] using hv'.sub hd.hasDerivWithinAt
    · intro r _
      have hnear := (eventually_lt_nhds (show r < r + 1 by linarith)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi r))
      filter_upwards [self_mem_nhdsWithin, hnear] with s hs hs'
      have hh : 0 ≤ s - r := sub_nonneg.mpr (le_of_lt hs)
      have hh' : s - r ≤ 1 := by linarith
      constructor
      · intro x hx
        have hm := hf (-r) (hq (s - r) hh (hf r hx))
        simpa [hstep, rotating, B, map_add, map_smul, p.free_add, p.free_zero] using hm
      · intro x y
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, hstep]
        exact norm_quadratic_step_le (norm_rotating_le p r)
          (fun z => by simpa [B, p.free_norm] using Q.le_opNorm (p.free r z)) (norm_nonneg Q)
          hh hh' (x - y)
    · exact ⟨hT, le_rfl⟩
  simpa [v, p.free_add, p.free_zero] using hf T hvK

/-- Independent copies of an evolution indexed by a finite type, with the supremum norm. -/
@[expose] def pi (p : IsometricEvolution E) (ι : Type*) [Fintype ι] :
    IsometricEvolution (ι → E) where
  toIsometricGroup := p.toIsometricGroup.pi ι
  generator := ContinuousLinearMap.pi fun i => p.generator ∘L ContinuousLinearMap.proj i

omit [CompleteSpace E] in
@[simp] lemma pi_free_apply (p : IsometricEvolution E) {ι : Type*} [Fintype ι]
    (t : ℝ) (x : ι → E) (i : ι) : (p.pi ι).free t x i = p.free t (x i) := rfl

omit [CompleteSpace E] in
@[simp] lemma pi_generator_apply (p : IsometricEvolution E) {ι : Type*} [Fintype ι]
    (x : ι → E) (i : ι) : (p.pi ι).generator x i = p.generator (x i) := rfl

lemma pi_orbit_apply (p : IsometricEvolution E) {ι : Type*} [Fintype ι] (x : ι → E)
    {t : ℝ} (ht : 0 ≤ t) (i : ι) : (p.pi ι).orbit x t i = p.orbit (x i) t :=
  map_orbit (p := p.pi ι) (q := p) (ContinuousLinearMap.proj i)
    (fun _ _ => rfl) (fun _ => rfl) ht


end IsometricEvolution
