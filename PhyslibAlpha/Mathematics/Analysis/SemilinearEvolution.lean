/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Semilinear evolution equations with locally Lipschitz nonlinearity

An isometric group perturbed by a nonlinearity that is Lipschitz on bounded sets defines a
locally well-posed mild evolution, global whenever the norm stays bounded.

## i. Overview

The equation is written in Duhamel form
`u(t) = U(t) a + ∫₀ᵗ U(t - s) N(u(s)) ds`, where `U` is a jointly continuous group of linear
isometries and `N` is Lipschitz on every closed ball. This is the abstract form of the
nonlinear Schrödinger (Gross–Pitaevskii) equation `i ∂ₜ u = H u + F(u)` with `N = -i F`.

In the interaction picture `v(t) = U(-t) u(t)` the equation becomes the ordinary integral
equation `v(t) = a + ∫₀ᵗ U(-s) N(U(s) v(s)) ds`, whose vector field is Lipschitz on balls
uniformly in time because `U(s)` preserves norms. The Picard–Lindelöf theorem gives a solution
on a time interval whose length depends only on a bound for the initial norm. Gronwall's
inequality gives uniqueness and Lipschitz dependence on the initial value.

Restarting at the end of the interval extends the solution as long as its norm stays bounded,
so an a priori bound yields a global solution. In a real inner product space, a nonlinearity
orthogonal to its argument conserves the norm (the particle number), which is such a bound.

## ii. Key results

- `IsometricGroup` : a jointly continuous group of linear isometries, the free evolution.
- `IsometricGroup.ofContinuous` : joint continuity from strong continuity.
- `SemilinearEvolution.IsMildOn.eqOn` : mild solutions with the same initial value agree.
- `SemilinearEvolution.exists_unique_local` : local existence and uniqueness.
- `SemilinearEvolution.IsMildOn.dist_le` : Lipschitz dependence on the initial value.
- `SemilinearEvolution.IsMildOn.map` : intertwining maps carry mild solutions.
- `SemilinearEvolution.exists_unique_forward_of_bound` : an a priori bound gives a global
  solution.
- `SemilinearEvolution.IsMildOn.norm_eq_of_skew` : conservation of the norm.
- `SemilinearEvolution.IsMildOn.hasDerivAt_map` : mild solutions are differentiable in a
  weaker space.
- `SemilinearEvolution.IsMildOn.energy_eq` : conservation of a Hamiltonian functional.
- `SemilinearEvolution.exists_unique_forward_of_skew` : global well-posedness under norm
  conservation.

## iii. Table of contents

- A. The equation and the interaction picture
- B. Local existence and uniqueness
- C. Continuous dependence on the initial value
- D. Extension under an a priori bound
- E. Conservation of the norm and global well-posedness
- F. Conservation of a Hamiltonian

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003),
  Section 4.10.
* I. Segal, *Non-linear semi-groups*, Ann. of Math. 78 (1963), 339–364.
-/

public noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal

/-! ## A. The equation and the interaction picture -/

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

namespace IsometricGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An isometric group from isometric maps with the group law and only strong continuity
`t ↦ free t a`. Joint continuity follows because the maps are uniformly Lipschitz. -/
@[expose] def ofContinuous (free : ℝ → E →L[ℝ] E) (free_norm : ∀ t a, ‖free t a‖ = ‖a‖)
    (free_zero : ∀ a, free 0 a = a) (free_add : ∀ s t a, free s (free t a) = free (s + t) a)
    (hc : ∀ a, Continuous fun t => free t a) : IsometricGroup E where
  free := free
  free_norm := free_norm
  free_zero := free_zero
  free_add := free_add
  free_joint := continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun t => (AddMonoidHomClass.isometry_of_norm (free t) (free_norm t)).lipschitzWith) hc

lemma continuous_free_apply (g : IsometricGroup E) (a : E) : Continuous fun t => g.free t a :=
  g.free_joint.comp (continuous_id.prodMk continuous_const)

end IsometricGroup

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

/-- An isometric free group with a nonlinearity that is Lipschitz on every closed ball. -/
structure SemilinearEvolution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    extends IsometricGroup E where
  /-- The nonlinearity, including the factor `-i` of the Schrödinger equation. -/
  nonlinearity : E → E
  /-- A Lipschitz constant of the nonlinearity on the closed ball of each radius. -/
  lipschitzBound : ℝ≥0 → ℝ≥0
  /-- The nonlinearity is Lipschitz on each closed ball centred at the origin. -/
  lipschitzOn : ∀ R : ℝ≥0, LipschitzOnWith (lipschitzBound R) nonlinearity
    (closedBall 0 R)

namespace SemilinearEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous solution of the Duhamel equation on a set of times. -/
@[expose] def IsMildOn (p : SemilinearEvolution E) (a : E) (S : Set ℝ) (u : ℝ → E) : Prop :=
  ContinuousOn u S ∧ ∀ t ∈ S,
    u t = p.free t a + ∫ s in 0..t, p.free (t - s) (p.nonlinearity (u s))

lemma continuous_nonlinearity (p : SemilinearEvolution E) : Continuous p.nonlinearity := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hx : closedBall (0 : E) (‖x‖₊ + 1 : ℝ≥0) ∈ 𝓝 x := closedBall_mem_nhds_of_mem
    (by simp)
  exact ((p.lipschitzOn (‖x‖₊ + 1)).continuousOn x (mem_of_mem_nhds hx)).continuousAt hx

/-- A bound for the nonlinearity on the closed ball of radius `R`. -/
def normBound (p : SemilinearEvolution E) (R : ℝ≥0) : ℝ≥0 :=
  ‖p.nonlinearity 0‖₊ + p.lipschitzBound R * R

lemma norm_nonlinearity_le (p : SemilinearEvolution E) {R : ℝ≥0} {x : E} (hx : ‖x‖ ≤ R) :
    ‖p.nonlinearity x‖ ≤ p.normBound R := by
  have h := (p.lipschitzOn R).norm_sub_le (by simpa using hx)
    (show (0 : E) ∈ closedBall 0 R by simp)
  simp only [sub_zero] at h
  have h' : ‖p.nonlinearity x‖ ≤ ‖p.nonlinearity 0‖ + p.lipschitzBound R * ‖x‖ := by
    linarith [norm_sub_norm_le (p.nonlinearity x) (p.nonlinearity 0)]
  calc ‖p.nonlinearity x‖ ≤ ‖p.nonlinearity 0‖ + p.lipschitzBound R * ‖x‖ := h'
    _ ≤ ‖p.nonlinearity 0‖ + p.lipschitzBound R * R := by gcongr
    _ = p.normBound R := by simp [normBound]

/-- The nonlinearity in the interaction picture. -/
private def rotating (p : SemilinearEvolution E) (t : ℝ) (a : E) : E :=
  p.free (-t) (p.nonlinearity (p.free t a))

private lemma rotating_joint (p : SemilinearEvolution E) :
    Continuous (fun z : ℝ × E => rotating p z.1 z.2) := by
  have h : Continuous (fun z : ℝ × E => p.nonlinearity (p.free z.1 z.2)) :=
    p.continuous_nonlinearity.comp p.free_joint
  exact p.free_joint.comp (continuous_fst.neg.prodMk h)

private lemma rotating_lipschitzOn (p : SemilinearEvolution E) (t : ℝ) (R : ℝ≥0) :
    LipschitzOnWith (p.lipschitzBound R) (rotating p t) (closedBall 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : p.free t x ∈ closedBall (0 : E) R := by simpa [p.free_norm] using hx
  have hy' : p.free t y ∈ closedBall (0 : E) R := by simpa [p.free_norm] using hy
  have h := (p.lipschitzOn R).dist_le_mul _ hx' _ hy'
  simp only [rotating, dist_eq_norm, ← map_sub, p.free_norm] at h ⊢
  exact h

private lemma norm_rotating_le (p : SemilinearEvolution E) (t : ℝ) {R : ℝ≥0} {x : E}
    (hx : ‖x‖ ≤ R) : ‖rotating p t x‖ ≤ p.normBound R := by
  simp only [rotating, p.free_norm]
  exact p.norm_nonlinearity_le (by rwa [p.free_norm])

private lemma rotating_integrand_continuous (p : SemilinearEvolution E) {S : Set ℝ}
    {v : ℝ → E} (h : ContinuousOn v S) : ContinuousOn (fun s => rotating p s (v s)) S :=
  (rotating_joint p).comp_continuousOn' (continuousOn_id.prodMk h)

private lemma free_along_continuous (p : SemilinearEvolution E) (t : ℝ) {S : Set ℝ}
    {u : ℝ → E} (h : ContinuousOn u S) :
    ContinuousOn (fun s => p.free (t - s) (p.nonlinearity (u s))) S := by
  have hu : ContinuousOn (fun s : ℝ => p.nonlinearity (u s)) S :=
    p.continuous_nonlinearity.comp_continuousOn' h
  exact p.free_joint.comp_continuousOn'
    ((continuous_const.sub continuous_id).continuousOn.prodMk hu)

private lemma free_continuousOn (p : SemilinearEvolution E) {f : ℝ → ℝ} {S : Set ℝ}
    {v : ℝ → E} (hf : ContinuousOn f S) (hv : ContinuousOn v S) :
    ContinuousOn (fun t => p.free (f t) (v t)) S :=
  p.free_joint.comp_continuousOn' (hf.prodMk hv)

/-- An integral solution in the interaction picture. -/
private def PicardOn (p : SemilinearEvolution E) (a : E) (S : Set ℝ) (v : ℝ → E) : Prop :=
  ContinuousOn v S ∧ ∀ t ∈ S, v t = a + ∫ s in 0..t, rotating p s (v s)

private lemma PicardOn.mono {p : SemilinearEvolution E} {a : E} {S S' : Set ℝ}
    {v : ℝ → E} (hv : PicardOn p a S v) (hS : S' ⊆ S) : PicardOn p a S' v :=
  ⟨hv.1.mono hS, fun t ht => hv.2 t (hS ht)⟩

variable [CompleteSpace E]

private lemma mild_of_picard {p : SemilinearEvolution E} {a : E} {S : Set ℝ} {v : ℝ → E}
    (hS : ∀ t ∈ S, uIcc 0 t ⊆ S) (hv : PicardOn p a S v) :
    IsMildOn p a S (fun t => p.free t (v t)) := by
  refine ⟨free_continuousOn p continuousOn_id hv.1, fun t ht => ?_⟩
  have hi : IntervalIntegrable (fun s => rotating p s (v s)) volume 0 t :=
    ((rotating_integrand_continuous p hv.1).mono (hS t ht)).intervalIntegrable (μ := volume)
  change p.free t (v t) = _
  rw [hv.2 t ht, map_add, ← (p.free t).intervalIntegral_comp_comm hi]
  refine congrArg (p.free t a + ·) (intervalIntegral.integral_congr fun s _ => ?_)
  change p.free t (p.free (-s) (p.nonlinearity (p.free s (v s)))) = _
  rw [p.free_add, sub_eq_add_neg]

private lemma picard_of_mild {p : SemilinearEvolution E} {a : E} {S : Set ℝ} {u : ℝ → E}
    (hS : ∀ t ∈ S, uIcc 0 t ⊆ S) (hu : IsMildOn p a S u) :
    PicardOn p a S (fun s => p.free (-s) (u s)) := by
  refine ⟨free_continuousOn p continuous_id.neg.continuousOn hu.1, fun t ht => ?_⟩
  have hi : IntervalIntegrable (fun s => p.free (t - s) (p.nonlinearity (u s))) volume 0 t :=
    ((free_along_continuous p t hu.1).mono (hS t ht)).intervalIntegrable (μ := volume)
  change p.free (-t) (u t) = _
  rw [hu.2 t ht, map_add, p.free_add, neg_add_cancel, p.free_zero,
    ← (p.free (-t)).intervalIntegral_comp_comm hi]
  refine congrArg (a + ·) (intervalIntegral.integral_congr fun s _ => ?_)
  change p.free (-t) (p.free (t - s) (p.nonlinearity (u s))) =
    p.free (-s) (p.nonlinearity (p.free s (p.free (-s) (u s))))
  rw [p.free_add, p.free_add, add_neg_cancel, p.free_zero, show -t + (t - s) = -s by ring]

private lemma picard_deriv {p : SemilinearEvolution E} {a : E} {l T : ℝ} {v : ℝ → E}
    (h₀ : (0 : ℝ) ∈ Icc l T) (hv : PicardOn p a (Icc l T) v) :
    ∀ t ∈ Icc l T, HasDerivWithinAt v (rotating p t (v t)) (Icc l T) t := by
  intro t ht
  have h := ODE.hasDerivWithinAt_picard_Icc h₀
    (f := fun t a => rotating p t a) (u := univ) (rotating_joint p).continuousOn hv.1
    (fun _ _ => mem_univ _) a ht
  exact h.congr_of_mem (fun x hx => hv.2 x hx) ht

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

private lemma picard_rightDeriv {p : SemilinearEvolution E} {a : E} {T : ℝ} {v : ℝ → E}
    (hT : 0 ≤ T) (hv : PicardOn p a (Icc 0 T) v) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt v (rotating p t (v t)) (Ici t) t := fun t ht =>
  rightDeriv_of_Icc ht (picard_deriv ⟨le_rfl, hT⟩ hv t (Ico_subset_Icc_self ht))

private lemma uIcc_subset_Icc_zero {T : ℝ} : ∀ t ∈ Icc 0 T, uIcc 0 t ⊆ Icc 0 T :=
  fun _ ht => uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht

private lemma uIcc_subset_Ici_zero : ∀ t ∈ Ici (0 : ℝ), uIcc 0 t ⊆ Ici 0 := by
  intro t ht
  rw [uIcc_of_le ht]
  exact Icc_subset_Ici_self

/-! ## B. Local existence and uniqueness -/

/-- The radius of the ball used for data of norm at most `R`. -/
private def ballRadius (R : ℝ≥0) : ℝ≥0 := 2 * R + 2

/-- The existence time for initial data of norm at most `R`. -/
def localTime (p : SemilinearEvolution E) (R : ℝ≥0) : ℝ :=
  1 / (p.normBound (ballRadius R) + 1)

omit [CompleteSpace E] in
lemma localTime_pos (p : SemilinearEvolution E) (R : ℝ≥0) : 0 < p.localTime R := by
  unfold localTime
  positivity

private lemma shifted_exists (p : SemilinearEvolution E) {R : ℝ≥0} {a : E} (ha : ‖a‖ ≤ R)
    (τ : ℝ) : ∃ v : ℝ → E, ContinuousOn v (Icc (-p.localTime R) (p.localTime R)) ∧
      ∀ t ∈ Icc (-p.localTime R) (p.localTime R),
        v t = a + ∫ s in 0..t, rotating p (τ + s) (v s) := by
  let A := ballRadius R
  let T := p.localTime R
  have hT : 0 < T := p.localTime_pos R
  let t₀ : Icc (-T) T := ⟨0, ⟨by linarith, hT.le⟩⟩
  have h : IsPicardLindelof (fun t : ℝ => rotating p (τ + t)) t₀ (0 : E) A R
      (p.normBound A) (p.lipschitzBound A) := by
    constructor
    · exact fun t _ => rotating_lipschitzOn p (τ + t) A
    · exact fun x _ => ((rotating_joint p).comp
        ((continuous_const.add continuous_id).prodMk continuous_const)).continuousOn
    · intro t _ x hx
      exact norm_rotating_le p (τ + t) (mem_closedBall_zero_iff.mp hx)
    · change (p.normBound A : ℝ) * max (T - 0) (0 - -T) ≤ (A : ℝ) - R
      simp only [sub_zero, sub_neg_eq_add, zero_add, max_self]
      have hb : (p.normBound A : ℝ) * T ≤ 1 := by
        change (p.normBound A : ℝ) * (1 / ((p.normBound A : ℝ) + 1)) ≤ 1
        rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
        linarith
      refine hb.trans ?_
      simp only [A, ballRadius, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
      linarith [NNReal.coe_nonneg R]
  have ha' : a ∈ closedBall (0 : E) R := by simpa using ha
  obtain ⟨v, hv⟩ := ODE.FunSpace.exists_isFixedPt_next h ha'
  refine ⟨v.compProj, v.continuous_compProj.continuousOn, fun t ht => ?_⟩
  exact (v.compProj_of_mem ht).trans ((ODE.FunSpace.isFixedPt_next_iff h ha').mp hv ⟨t, ht⟩)

private lemma PicardOn.eqOn {p : SemilinearEvolution E} {a : E} {T : ℝ} {v w : ℝ → E}
    (hT : 0 ≤ T) (hv : PicardOn p a (Icc 0 T) v) (hw : PicardOn p a (Icc 0 T) w) :
    EqOn v w (Icc 0 T) := by
  obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.1
  let R : ℝ≥0 := ⟨max (max Cv Cw) 0, le_max_right _ _⟩
  have hmem {u : ℝ → E} {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) (hCR : C ≤ R) :
      ∀ t ∈ Ico 0 T, u t ∈ closedBall (0 : E) R := fun t ht =>
    mem_closedBall_zero_iff.2 ((hC t (Ico_subset_Icc_self ht)).trans hCR)
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hinit : v 0 = w 0 := by
    simp only [hv.2 0 h₀, hw.2 0 h₀, intervalIntegral.integral_same, add_zero]
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => closedBall (0 : E) R)
    (fun t _ => rotating_lipschitzOn p t R) hv.1 (picard_rightDeriv hT hv)
    (hmem hCv ((le_max_left _ _).trans (le_max_left _ _))) hw.1 (picard_rightDeriv hT hw)
    (hmem hCw ((le_max_right _ _).trans (le_max_left _ _))) hinit

/-- Two mild solutions with the same initial value agree on their common time interval. -/
lemma IsMildOn.eqOn {p : SemilinearEvolution E} {a : E} {T : ℝ} {u w : ℝ → E} (hT : 0 ≤ T)
    (hu : p.IsMildOn a (Icc 0 T) u) (hw : p.IsMildOn a (Icc 0 T) w) :
    EqOn u w (Icc 0 T) := by
  intro t ht
  have he := (picard_of_mild uIcc_subset_Icc_zero hu).eqOn hT
    (picard_of_mild uIcc_subset_Icc_zero hw) ht
  simpa [p.free_add, p.free_zero] using congrArg (p.free t) he

/-- **Interaction picture.** Along a mild solution, `v(t) = U(-t) u(t)` is differentiable with
derivative `U(-t) N(u(t))`. -/
lemma IsMildOn.hasDerivWithinAt_interaction {p : SemilinearEvolution E} {a : E} {T : ℝ}
    {u : ℝ → E} (hu : p.IsMildOn a (Icc 0 T) u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => p.free (-s) (u s)) (p.free (-t) (p.nonlinearity (u t)))
      (Icc 0 T) t := by
  have h := picard_deriv ⟨le_rfl, ht.1.trans ht.2⟩ (picard_of_mild uIcc_subset_Icc_zero hu) t ht
  simpa only [rotating, p.free_add, add_neg_cancel, p.free_zero] using h

private lemma extend_picard (p : SemilinearEvolution E) {a : E} {τ : ℝ} {v : ℝ → E}
    {R : ℝ≥0} (hτ : 0 ≤ τ) (hv : PicardOn p a (Icc 0 τ) v) (hR : ‖v τ‖ ≤ R) :
    ∃ u, PicardOn p a (Icc 0 (τ + p.localTime R)) u := by
  classical
  let T := p.localTime R
  have hT : 0 < T := p.localTime_pos R
  obtain ⟨w, hwc, hwe⟩ := shifted_exists p hR τ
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
    exact (hwc.comp ((continuous_id.sub continuous_const).continuousOn) htshift).congr hright
  refine ⟨u, huc, fun t ht => ?_⟩
  have h₀ : (0 : ℝ) ∈ Icc 0 (τ + T) := ⟨le_rfl, by linarith⟩
  have hτ' : τ ∈ Icc 0 (τ + T) := ⟨hτ, by linarith⟩
  have hleft_int (r : ℝ) (hr : r ∈ Icc 0 τ) :
      (∫ s in 0..r, rotating p s (v s)) = ∫ s in 0..r, rotating p s (u s) :=
    intervalIntegral.integral_congr fun s hs =>
      congrArg (rotating p s) (hleft (uIcc_subset_Icc ⟨le_rfl, hτ⟩ hr hs)).symm
  rcases (show t ∈ Icc 0 τ ∪ Icc τ (τ + T) by rwa [← hunion]) with ht' | ht'
  · rw [hleft ht', hv.2 t ht', hleft_int t ht']
  · have hseg : uIcc τ t ⊆ Icc τ (τ + T) := uIcc_subset_Icc ⟨le_rfl, hτ'.2⟩ ht'
    have hright_int : (∫ s in τ..t, rotating p s (w (s - τ))) =
        ∫ s in τ..t, rotating p s (u s) :=
      intervalIntegral.integral_congr fun s hs =>
        congrArg (rotating p s) (hright (hseg hs)).symm
    have hshift : (∫ s in 0..t - τ, rotating p (τ + s) (w s)) =
        ∫ s in τ..t, rotating p s (w (s - τ)) := by
      simpa only [add_zero, add_sub_cancel_left, add_sub_cancel] using
        (intervalIntegral.integral_comp_add_left
          (f := fun s => rotating p s (w (s - τ))) (a := 0) (b := t - τ) τ)
    have hf := rotating_integrand_continuous p huc
    have hi₁ : IntervalIntegrable (fun s => rotating p s (u s)) volume 0 τ :=
      (hf.mono (uIcc_subset_Icc h₀ hτ')).intervalIntegrable
    have hi₂ : IntervalIntegrable (fun s => rotating p s (u s)) volume τ t :=
      (hf.mono (uIcc_subset_Icc hτ' ht)).intervalIntegrable
    rw [show u t = w (t - τ) from hright ht', hwe (t - τ) (htshift t ht'), hshift, hright_int,
      hv.2 τ ⟨hτ, le_rfl⟩,
      hleft_int τ ⟨hτ, le_rfl⟩, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]

omit [CompleteSpace E] in
private lemma picardOn_zero (p : SemilinearEvolution E) (a : E) :
    PicardOn p a (Icc 0 0) (fun _ => a) := by
  refine ⟨continuousOn_const, fun t ht => ?_⟩
  have ht₀ : t = 0 := le_antisymm ht.2 ht.1
  simp [ht₀]

/-- Data of norm at most `R` have a mild solution on `[0, localTime R]`. -/
lemma exists_mild_of_norm_le (p : SemilinearEvolution E) {R : ℝ≥0} {a : E} (ha : ‖a‖ ≤ R) :
    ∃ u, p.IsMildOn a (Icc 0 (p.localTime R)) u := by
  obtain ⟨v, hv⟩ := extend_picard p le_rfl (picardOn_zero p a) ha
  rw [zero_add] at hv
  exact ⟨_, mild_of_picard uIcc_subset_Icc_zero hv⟩

/-- **Local well-posedness.** Every initial value has a unique mild solution on a time
interval whose length depends only on a bound for its norm. -/
theorem exists_unique_local (p : SemilinearEvolution E) (a : E) :
    ∃ T > 0, ∃ u, p.IsMildOn a (Icc 0 T) u ∧
      ∀ w, p.IsMildOn a (Icc 0 T) w → EqOn u w (Icc 0 T) := by
  obtain ⟨u, hu⟩ := p.exists_mild_of_norm_le (R := ‖a‖₊) le_rfl
  have hT := p.localTime_pos ‖a‖₊
  exact ⟨_, hT, u, hu, fun w hw => hu.eqOn hT.le hw⟩

/-! ## C. Continuous dependence on the initial value -/

/-- **Lipschitz dependence on the initial value.** Two mild solutions staying in the ball of
radius `R` separate at most exponentially, with rate the Lipschitz constant on that ball. -/
lemma IsMildOn.dist_le {p : SemilinearEvolution E} {a b : E} {T : ℝ} {u w : ℝ → E}
    (hT : 0 ≤ T) (hu : p.IsMildOn a (Icc 0 T) u) (hw : p.IsMildOn b (Icc 0 T) w) {R : ℝ≥0}
    (huR : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R) (hwR : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R) :
    ∀ t ∈ Icc 0 T, dist (u t) (w t) ≤ dist a b * Real.exp (p.lipschitzBound R * t) := by
  intro t ht
  have hv := picard_of_mild uIcc_subset_Icc_zero hu
  have hv' := picard_of_mild uIcc_subset_Icc_zero hw
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hmem {f : ℝ → E} (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ R) :
      ∀ s ∈ Ico 0 T, p.free (-s) (f s) ∈ closedBall (0 : E) R := fun s hs => by
    simpa [p.free_norm] using hf s (Ico_subset_Icc_self hs)
  have hu0 : u 0 = a := by simpa [p.free_zero] using hu.2 0 h₀
  have hw0 : w 0 = b := by simpa [p.free_zero] using hw.2 0 h₀
  have hinit : dist (p.free (-0) (u 0)) (p.free (-0) (w 0)) ≤ dist a b := by
    simp [p.free_zero, hu0, hw0]
  have h := dist_le_of_trajectories_ODE_of_mem (s := fun _ => closedBall (0 : E) R)
    (fun s _ => rotating_lipschitzOn p s R) hv.1 (picard_rightDeriv hT hv) (hmem huR)
    hv'.1 (picard_rightDeriv hT hv') (hmem hwR) hinit t ht
  have hd : dist (u t) (w t) = dist (p.free (-t) (u t)) (p.free (-t) (w t)) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, p.free_norm]
  simpa [hd] using h

/-! ## D. Extension under an a priori bound -/

private lemma exists_picard_bounded (p : SemilinearEvolution E) (a : E) {R : ℝ≥0}
    (hbound : ∀ τ ≥ 0, ∀ u, p.IsMildOn a (Icc 0 τ) u → ‖u τ‖ ≤ R) (T : ℝ) :
    ∃ v, PicardOn p a (Icc 0 T) v := by
  have hstep := p.localTime_pos R
  have hn (n : ℕ) : ∃ v, PicardOn p a (Icc 0 ((n : ℝ) * p.localTime R)) v := by
    induction n with
    | zero => exact ⟨_, by simpa using picardOn_zero p a⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      have hτ : 0 ≤ (n : ℝ) * p.localTime R := by positivity
      have hR : ‖v ((n : ℝ) * p.localTime R)‖ ≤ R := by
        simpa [p.free_norm] using hbound _ hτ _ (mild_of_picard uIcc_subset_Icc_zero hv)
      obtain ⟨w, hw⟩ := extend_picard p hτ hv hR
      exact ⟨w, by simpa only [Nat.cast_succ, add_mul, one_mul] using hw⟩
  obtain ⟨n, hnT⟩ := exists_nat_gt (T / p.localTime R)
  obtain ⟨v, hv⟩ := hn n
  exact ⟨v, hv.mono (Icc_subset_Icc_right ((div_lt_iff₀ hstep).1 hnT).le)⟩

/-- **Global existence under an a priori bound.** If every mild solution stays in a fixed
ball, the solution exists and is unique for all nonnegative times. -/
lemma exists_unique_forward_of_bound (p : SemilinearEvolution E) (a : E) {R : ℝ≥0}
    (hbound : ∀ τ ≥ 0, ∀ u, p.IsMildOn a (Icc 0 τ) u → ‖u τ‖ ≤ R) :
    ∃ u, p.IsMildOn a (Ici 0) u ∧ ∀ w, p.IsMildOn a (Ici 0) w → EqOn u w (Ici 0) := by
  choose v hv using exists_picard_bounded p a hbound
  let z := fun t : ℝ => v (t + 1) t
  have hz (T : ℝ) : EqOn z (v T) (Icc 0 T) := fun t ht =>
    ((hv (t + 1)).mono (Icc_subset_Icc_right (by linarith : t ≤ t + 1))).eqOn ht.1
      ((hv T).mono (Icc_subset_Icc_right ht.2)) ⟨ht.1, le_rfl⟩
  have hzp : PicardOn p a (Ici 0) z := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have htl : t < t + 1 := by linarith
      have htt : t ∈ Icc 0 (t + 1) := ⟨ht, htl.le⟩
      have hmem := nhdsWithin_Icc_mem htl
      exact (((hv (t + 1)).1 t htt).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        ((hz (t + 1)).eventuallyEq_of_mem hmem) ((hz (t + 1)) htt)
    · have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
      rw [hz t htt, (hv t).2 t htt]
      refine congrArg (a + ·) (intervalIntegral.integral_congr fun s hs => ?_)
      rw [uIcc_of_le ht] at hs
      exact congrArg (rotating p s) (hz t hs).symm
  refine ⟨_, mild_of_picard uIcc_subset_Ici_zero hzp, fun w hw t ht => ?_⟩
  have hmono {f : ℝ → E} (hf : p.IsMildOn a (Ici 0) f) : p.IsMildOn a (Icc 0 t) f :=
    ⟨hf.1.mono Icc_subset_Ici_self, fun s hs => hf.2 s hs.1⟩
  exact (hmono (mild_of_picard uIcc_subset_Ici_zero hzp)).eqOn ht (hmono hw) ⟨ht, le_rfl⟩

private lemma exists_picard_of_bound_on (p : SemilinearEvolution E) (a : E) {R : ℝ≥0} {T' : ℝ}
    (hbound : ∀ τ ∈ Icc 0 T', ∀ u, p.IsMildOn a (Icc 0 τ) u → ‖u τ‖ ≤ R) {T : ℝ}
    (hT : T ≤ T') : ∃ v, PicardOn p a (Icc 0 T) v := by
  have hstep := p.localTime_pos R
  have hn (n : ℕ) : (n : ℝ) * p.localTime R ≤ T' + p.localTime R →
      ∃ v, PicardOn p a (Icc 0 ((n : ℝ) * p.localTime R)) v := by
    induction n with
    | zero => exact fun _ => ⟨_, by simpa using picardOn_zero p a⟩
    | succ n ih =>
      intro hle
      have hle' : (n : ℝ) * p.localTime R ≤ T' := by
        push_cast at hle; linarith
      have hτ : 0 ≤ (n : ℝ) * p.localTime R := by positivity
      obtain ⟨v, hv⟩ := ih (by linarith)
      have hR : ‖v ((n : ℝ) * p.localTime R)‖ ≤ R := by
        simpa [p.free_norm] using hbound _ ⟨hτ, hle'⟩ _ (mild_of_picard uIcc_subset_Icc_zero hv)
      obtain ⟨w, hw⟩ := extend_picard p hτ hv hR
      exact ⟨w, by simpa only [Nat.cast_succ, add_mul, one_mul] using hw⟩
  rcases lt_or_ge T 0 with hT0 | hT0
  · refine ⟨fun _ => a, ?_⟩
    rw [Icc_eq_empty (by linarith)]
    exact ⟨continuousOn_empty _, fun t ht => ht.elim⟩
  set n := ⌈T / p.localTime R⌉₊
  have h1 : T ≤ (n : ℝ) * p.localTime R := (div_le_iff₀ hstep).1 (Nat.le_ceil _)
  have h2 : (n : ℝ) * p.localTime R ≤ T' + p.localTime R := by
    have := Nat.ceil_lt_add_one (div_nonneg hT0 hstep.le)
    have h3 : (n : ℝ) * p.localTime R < (T / p.localTime R + 1) * p.localTime R :=
      mul_lt_mul_of_pos_right this hstep
    rw [add_mul, div_mul_cancel₀ _ hstep.ne', one_mul] at h3
    linarith
  obtain ⟨v, hv⟩ := hn n h2
  exact ⟨v, hv.mono (Icc_subset_Icc_right h1)⟩

/-- **Global existence under a priori bounds on bounded intervals.** If on each bounded time
interval every mild solution stays in a ball, whose radius may grow with the interval, the
solution exists and is unique for all nonnegative times. -/
lemma exists_unique_forward_of_bound_on (p : SemilinearEvolution E) (a : E)
    (hbound : ∀ T', ∃ R : ℝ≥0, ∀ τ ∈ Icc 0 T', ∀ u, p.IsMildOn a (Icc 0 τ) u → ‖u τ‖ ≤ R) :
    ∃ u, p.IsMildOn a (Ici 0) u ∧ ∀ w, p.IsMildOn a (Ici 0) w → EqOn u w (Ici 0) := by
  have hex (T : ℝ) : ∃ v, PicardOn p a (Icc 0 T) v := by
    obtain ⟨R, hR⟩ := hbound T
    exact exists_picard_of_bound_on p a hR le_rfl
  choose v hv using hex
  let z := fun t : ℝ => v (t + 1) t
  have hz (T : ℝ) : EqOn z (v T) (Icc 0 T) := fun t ht =>
    ((hv (t + 1)).mono (Icc_subset_Icc_right (by linarith : t ≤ t + 1))).eqOn ht.1
      ((hv T).mono (Icc_subset_Icc_right ht.2)) ⟨ht.1, le_rfl⟩
  have hzp : PicardOn p a (Ici 0) z := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have htl : t < t + 1 := by linarith
      have htt : t ∈ Icc 0 (t + 1) := ⟨ht, htl.le⟩
      have hmem := nhdsWithin_Icc_mem htl
      exact (((hv (t + 1)).1 t htt).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        ((hz (t + 1)).eventuallyEq_of_mem hmem) ((hz (t + 1)) htt)
    · have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
      rw [hz t htt, (hv t).2 t htt]
      refine congrArg (a + ·) (intervalIntegral.integral_congr fun s hs => ?_)
      rw [uIcc_of_le ht] at hs
      exact congrArg (rotating p s) (hz t hs).symm
  refine ⟨_, mild_of_picard uIcc_subset_Ici_zero hzp, fun w hw t ht => ?_⟩
  have hmono {f : ℝ → E} (hf : p.IsMildOn a (Ici 0) f) : p.IsMildOn a (Icc 0 t) f :=
    ⟨hf.1.mono Icc_subset_Ici_self, fun s hs => hf.2 s hs.1⟩
  exact (hmono (mild_of_picard uIcc_subset_Ici_zero hzp)).eqOn ht (hmono hw) ⟨ht, le_rfl⟩

/-- **Gronwall's bound.** If the nonlinearity grows at most linearly along a mild solution,
`‖N(u(s))‖ ≤ K ‖u(s)‖`, the solution grows at most exponentially. -/
lemma IsMildOn.norm_le_exp {p : SemilinearEvolution E} {a : E} {T : ℝ} {u : ℝ → E}
    (hT : 0 ≤ T) (hu : p.IsMildOn a (Icc 0 T) u) {K : ℝ}
    (hK : ∀ s ∈ Icc 0 T, ‖p.nonlinearity (u s)‖ ≤ K * ‖u s‖) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ ‖a‖ * Real.exp (K * t) := by
  intro t ht
  have hv := picard_of_mild uIcc_subset_Icc_zero hu
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hu0 : u 0 = a := by simpa [p.free_zero] using hu.2 0 h0
  have hback (s : ℝ) : p.free s (p.free (-s) (u s)) = u s := by
    rw [p.free_add, add_neg_cancel, p.free_zero]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0) (δ := ‖a‖) (K := K)
    hv.1 (picard_rightDeriv hT hv)
    (by simp only [neg_zero, p.free_zero, hu0, le_refl]) (fun s hs => by
      simp only [rotating, p.free_norm, add_zero, hback]
      simpa [p.free_norm] using hK s (Ico_subset_Icc_self hs)) t ht
  rw [gronwallBound_ε0, sub_zero] at h
  simpa [p.free_norm] using h

/-- **Transport along an intertwining map.** A bounded linear map that intertwines the free
groups and the nonlinearities of two evolutions maps mild solutions to mild solutions. -/
lemma IsMildOn.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : SemilinearEvolution E} {q : SemilinearEvolution F} (L : E →L[ℝ] F)
    (hfree : ∀ t a, L (p.free t a) = q.free t (L a))
    (hN : ∀ a, L (p.nonlinearity a) = q.nonlinearity (L a)) {a : E} {S : Set ℝ}
    (hS : ∀ t ∈ S, uIcc 0 t ⊆ S) {u : ℝ → E} (hu : p.IsMildOn a S u) :
    q.IsMildOn (L a) S (fun t => L (u t)) := by
  refine ⟨L.continuous.comp_continuousOn hu.1, fun t ht => ?_⟩
  have hint := ((free_along_continuous p t hu.1).mono (hS t ht)).intervalIntegrable (μ := volume)
  simp only
  rw [hu.2 t ht, map_add, hfree, ← L.intervalIntegral_comp_comm hint]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hfree, hN]

/-! ## E. Conservation of the norm and global well-posedness -/

section Hilbert

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Conservation of a quadratic quantity.** Let `J` be a bounded map into a Hilbert space such
that `⟪J x, J y⟫` is invariant under the free group and `⟪J x, J N(x)⟫ = 0`. Then `‖J u(t)‖` is
conserved along every mild solution. With `J` the identity this is conservation of the norm; with
`J` an embedding into a weaker norm it is conservation of the particle number in that norm. -/
lemma IsMildOn.norm_map_eq_of_skew {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : SemilinearEvolution E} {a : E} {T : ℝ} {u : ℝ → E} (hu : p.IsMildOn a (Icc 0 T) u)
    (J : E →L[ℝ] H)
    (hJ : ∀ s x y, inner ℝ (J (p.free s x)) (J (p.free s y)) = inner ℝ (J x) (J y))
    (hskew : ∀ x, inner ℝ (J x) (J (p.nonlinearity x)) = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖J (u t)‖ = ‖J a‖ := by
  let v := fun r => p.free (-r) (u r)
  have hz : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have hv : PicardOn p a (Icc 0 t) v :=
    (picard_of_mild uIcc_subset_Icc_zero hu).mono (Icc_subset_Icc_right ht.2)
  have hinit : v 0 = a := by simpa using hv.2 0 hz
  have hnorm (s : ℝ) (x : E) : ‖J (p.free s x)‖ = ‖J x‖ := by
    have h := hJ s x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivWithinAt (fun s => ‖J (v s)‖ ^ 2) 0 (Ioi r) r := by
    have h := (picard_deriv hz hv r (Ioo_subset_Icc_self hr)).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
    apply (J.hasFDerivAt.comp_hasDerivAt r h).norm_sq.hasDerivWithinAt.congr_deriv
    change 2 * inner ℝ (J (p.free (-r) (u r)))
      (J (p.free (-r) (p.nonlinearity (p.free r (p.free (-r) (u r)))))) = 0
    rw [hJ, p.free_add, add_neg_cancel, p.free_zero, hskew, mul_zero]
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    ((J.continuous.comp_continuousOn hv.1).norm.pow 2) hd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Pi.pow_apply, Function.comp_apply, hinit] at he
  simp only [v, hnorm] at he
  nlinarith [norm_nonneg (J (u t)), norm_nonneg (J a)]

/-- **Conservation of the norm.** A nonlinearity orthogonal to its argument preserves the
norm of every mild solution, including data outside the domain of the free generator. -/
lemma IsMildOn.norm_eq_of_skew {q : SemilinearEvolution G} {b : G} {T : ℝ} {w : ℝ → G}
    (hw : q.IsMildOn b (Icc 0 T) w) (hskew : ∀ x, inner ℝ x (q.nonlinearity x) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖w t‖ = ‖b‖ :=
  hw.norm_map_eq_of_skew (ContinuousLinearMap.id ℝ G)
    (fun s x y => (show G →ₗᵢ[ℝ] G from ⟨(q.free s).toLinearMap, q.free_norm s⟩).inner_map_map
      x y) hskew ht

/-- **Global well-posedness.** A nonlinearity orthogonal to its argument gives, for every
initial value, a unique mild solution for all nonnegative times, and it conserves the norm. -/
theorem exists_unique_forward_of_skew (q : SemilinearEvolution G)
    (hskew : ∀ x, inner ℝ x (q.nonlinearity x) = 0) (b : G) :
    ∃ w, q.IsMildOn b (Ici 0) w ∧ (∀ t ≥ 0, ‖w t‖ = ‖b‖) ∧
      ∀ w', q.IsMildOn b (Ici 0) w' → EqOn w w' (Ici 0) := by
  obtain ⟨w, hw, huniq⟩ := q.exists_unique_forward_of_bound b (R := ‖b‖₊)
    fun τ hτ u hu => (hu.norm_eq_of_skew hskew ⟨hτ, le_rfl⟩).le
  refine ⟨w, hw, fun t ht => ?_, huniq⟩
  exact IsMildOn.norm_eq_of_skew (T := t) ⟨hw.1.mono Icc_subset_Ici_self,
    fun s hs => hw.2 s hs.1⟩ hskew ⟨ht, le_rfl⟩

/-- **Continuous dependence for norm-conserving equations.** Global solutions depend
Lipschitz-continuously on the initial value, with the Lipschitz constant of the nonlinearity on
the ball containing both initial values. -/
lemma IsMildOn.dist_le_of_skew {q : SemilinearEvolution G}
    (hskew : ∀ x, inner ℝ x (q.nonlinearity x) = 0) {a b : G} {u w : ℝ → G}
    (hu : q.IsMildOn a (Ici 0) u) (hw : q.IsMildOn b (Ici 0) w) {t : ℝ} (ht : 0 ≤ t) :
    dist (u t) (w t) ≤ dist a b * Real.exp (q.lipschitzBound (max ‖a‖₊ ‖b‖₊) * t) := by
  have hmono {c : G} {f : ℝ → G} (hf : q.IsMildOn c (Ici 0) f) : q.IsMildOn c (Icc 0 t) f :=
    ⟨hf.1.mono Icc_subset_Ici_self, fun s hs => hf.2 s hs.1⟩
  refine (hmono hu).dist_le ht (hmono hw) (fun s hs => ?_) (fun s hs => ?_) t ⟨ht, le_rfl⟩
  · rw [(hmono hu).norm_eq_of_skew hskew hs]
    exact le_trans (by simp) (NNReal.coe_le_coe.2 (le_max_left _ _))
  · rw [(hmono hw).norm_eq_of_skew hskew hs]
    exact le_trans (by simp) (NNReal.coe_le_coe.2 (le_max_right _ _))

end Hilbert

/-! ## F. Conservation of a Hamiltonian -/

section Hamiltonian

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace E] in
/-- Uniformly bounded operators converging strongly, applied to converging vectors, converge. -/
lemma tendsto_apply_of_norm_le' {ι : Type*} {l : Filter ι} {U : ι → E →L[ℝ] Y}
    {U₀ : E →L[ℝ] Y} {z : ι → E} {z₀ : E} {C : ℝ} (hU : ∀ i, ‖U i‖ ≤ C)
    (hUz : Tendsto (fun i => U i z₀) l (𝓝 (U₀ z₀))) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => U i (z i)) l (𝓝 (U₀ z₀)) := by
  have hC : Tendsto (fun i => C * ‖z i - z₀‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hz).const_mul C
  have h : Tendsto (fun i => U i (z i - z₀)) l (𝓝 0) :=
    squeeze_zero_norm (fun i => (U i).le_of_opNorm_le (hU i) _) hC
  simpa using h.add hUz

omit [CompleteSpace E] in
/-- **Product rule** for a uniformly bounded, strongly continuous family of operators applied
to a differentiable curve. -/
lemma hasDerivAt_apply_of_norm_le' {U : ℝ → E →L[ℝ] Y} {y : ℝ → E} {y' : E} {d : Y} {s C : ℝ}
    (hU : ∀ r, ‖U r‖ ≤ C) (hUc : ∀ v, Continuous fun r => U r v) (hy : HasDerivAt y y' s)
    (hd : HasDerivAt (fun r => U r (y s)) d s) :
    HasDerivAt (fun r => U r (y r)) (U s y' + d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hy hd ⊢
  have hs : Tendsto (fun t : ℝ => s + t) (𝓝[≠] 0) (𝓝 s) := by
    have h : Tendsto (fun t : ℝ => s + t) (𝓝 0) (𝓝 (s + 0)) := tendsto_const_nhds.add tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  have h1 := tendsto_apply_of_norm_le' (fun t => hU (s + t)) ((hUc y').tendsto s |>.comp hs) hy
  refine (h1.add hd).congr fun t => ?_
  simp only [map_sub, smul_sub, ContinuousLinearMap.map_smul_of_tower]
  abel

/-- **Differentiability in a weaker space.** If the free flow becomes differentiable after the
embedding `J`, `d/dt J U(t) x = B U(t) x`, then so does every mild solution in the interior of
its interval, with derivative `B u + J N(u)`. -/
lemma IsMildOn.hasDerivAt_map {p : SemilinearEvolution E} {a : E} {T : ℝ} {u : ℝ → E}
    (hu : p.IsMildOn a (Icc 0 T) u) (J B : E →L[ℝ] Y)
    (hJB : ∀ t x, HasDerivAt (fun r => J (p.free r x)) (B (p.free t x)) t) {r : ℝ}
    (hr : r ∈ Ioo 0 T) :
    HasDerivAt (fun s => J (u s)) (B (u r) + J (p.nonlinearity (u r))) r := by
  let v := fun s => p.free (-s) (u s)
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hr.1.le.trans hr.2.le⟩
  have hv : PicardOn p a (Icc 0 T) v := picard_of_mild uIcc_subset_Icc_zero hu
  have huv (s : ℝ) : u s = p.free s (v s) := by
    simp only [v, p.free_add, add_neg_cancel, p.free_zero]
  have hU : ∀ s, ‖J ∘L (p.free s)‖ ≤ ‖J‖ := fun s =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [p.free_norm]))
  have hUc : ∀ x, Continuous fun s => (J ∘L p.free s) x := fun x =>
    J.continuous.comp (p.free_joint.comp (continuous_id.prodMk continuous_const))
  have h := (picard_deriv hz hv r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hJ := hasDerivAt_apply_of_norm_le' hU hUc h (hJB r (v r))
  have hc : ∀ x, p.free r (p.free (-r) x) = x := fun x => by
    rw [p.free_add, add_neg_cancel, p.free_zero]
  have hfun : (fun s => J (u s)) = fun s => (J ∘L p.free s) (v s) := by
    funext s
    rw [huv s]
    rfl
  rw [hfun]
  convert hJ using 1
  change _ = J (p.free r (p.free (-r) (p.nonlinearity (p.free r (v r))))) + B (p.free r (v r))
  rw [hc, ← huv, add_comm]

/-- **Conservation of a Hamiltonian.** Let `J` embed the state space into a weaker space `Y`
where the free flow is differentiable, `d/dt J U(t) x = B U(t) x`, and let `𝓔` be differentiable
on `Y`. If the Hamiltonian identity `D𝓔(J x)(B x + J N(x)) = 0` holds, then `𝓔(J u(t))` is
conserved along every mild solution. -/
lemma IsMildOn.energy_eq {p : SemilinearEvolution E} {a : E} {T : ℝ} {u : ℝ → E}
    (hu : p.IsMildOn a (Icc 0 T) u) (J B : E →L[ℝ] Y)
    (hJB : ∀ t x, HasDerivAt (fun r => J (p.free r x)) (B (p.free t x)) t)
    (𝓔 : Y → ℝ) (D : Y → Y →L[ℝ] ℝ) (hD : ∀ y, HasFDerivAt 𝓔 (D y) y)
    (hham : ∀ x, D (J x) (B x + J (p.nonlinearity x)) = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    𝓔 (J (u t)) = 𝓔 (J a) := by
  let v := fun r => p.free (-r) (u r)
  have hz : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have hv : PicardOn p a (Icc 0 t) v :=
    (picard_of_mild uIcc_subset_Icc_zero hu).mono (Icc_subset_Icc_right ht.2)
  have hinit : v 0 = a := by simpa using hv.2 0 hz
  have huv (r : ℝ) : u r = p.free r (v r) := by
    simp only [v, p.free_add, add_neg_cancel, p.free_zero]
  have hU : ∀ r, ‖J ∘L (p.free r)‖ ≤ ‖J‖ := fun r =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [p.free_norm]))
  have hUc : ∀ x, Continuous fun r => (J ∘L p.free r) x := fun x =>
    J.continuous.comp (p.free_joint.comp (continuous_id.prodMk continuous_const))
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivWithinAt (fun s => 𝓔 (J (p.free s (v s)))) 0 (Ioi r) r := by
    have h := (picard_deriv hz hv r (Ioo_subset_Icc_self hr)).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
    have hJ := hasDerivAt_apply_of_norm_le' hU hUc h (hJB r (v r))
    have hE := (hD _).comp_hasDerivAt r hJ
    apply hE.hasDerivWithinAt.congr_deriv
    change D (J (p.free r (v r))) (J (p.free r (p.free (-r) (p.nonlinearity
      (p.free r (v r))))) + B (p.free r (v r))) = 0
    have hc : ∀ x, p.free r (p.free (-r) x) = x := fun x => by
      rw [p.free_add, add_neg_cancel, p.free_zero]
    simp only [hc]
    rw [add_comm]
    exact hham _
  have hcont : ContinuousOn (fun s => 𝓔 (J (p.free s (v s)))) (Icc 0 t) := by
    have hE : Continuous 𝓔 := continuous_iff_continuousAt.2 fun y => (hD y).continuousAt
    exact hE.comp_continuousOn (J.continuous.comp_continuousOn
      (p.free_joint.comp_continuousOn (continuousOn_id.prodMk hv.1)))
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hd
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, hinit, p.free_zero] at he
  rw [huv t]
  linarith

end Hamiltonian

end SemilinearEvolution
