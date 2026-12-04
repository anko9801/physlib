/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.Mathematics.Analysis.SemilinearEvolution
public import PhyslibAlpha.Mathematics.Analysis.TangentInvariance
import Mathlib.Tactic.Ring

/-!
# Bounded perturbations of strongly continuous isometric groups

A bounded real-linear perturbation defines a unique mild evolution on a Banach space.

## i. Overview

A bounded linear perturbation is a nonlinearity that is Lipschitz on all of the space, so the
evolution is the special case `IsometricEvolution.toSemilinear` of a semilinear evolution. Local
existence, uniqueness and the Gronwall bound come from `SemilinearEvolution`. The Gronwall bound
`‖u(t)‖ ≤ ‖a‖ e^{‖G‖ t}` is an a priori bound on every bounded time interval, so the solutions are
global, and linearity of the equation makes the evolution a family of bounded propagators.

## ii. Key results

- `IsometricEvolution.exists_unique_forward` gives global existence and uniqueness.
- `IsometricEvolution.propagator_add` gives the semigroup law for the bounded propagators.
- `IsometricEvolution.map_orbit` identifies the trajectories under a bounded intertwiner.
- `IsometricEvolution.norm_propagator_le` gives the exponential operator norm estimate.

## iii. Table of contents

- A. Existence and uniqueness
- B. Time translation and intertwining
- C. Closed invariant sets

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003),
  Section 4.10.
-/

public noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal

/-! ## A. Existence and uniqueness -/

/-- An isometric free group and a bounded perturbation on a Banach space. -/
structure IsometricEvolution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    extends IsometricGroup E where
  /-- The bounded perturbation. -/
  generator : E →L[ℝ] E

namespace IsometricEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The evolution as a semilinear evolution whose nonlinearity is globally Lipschitz. -/
@[expose] def toSemilinear (p : IsometricEvolution E) : SemilinearEvolution E where
  toIsometricGroup := p.toIsometricGroup
  nonlinearity := p.generator
  lipschitzBound _ := ‖p.generator‖₊
  lipschitzOn _ := p.generator.lipschitzWith.lipschitzOnWith

/-- A continuous solution of the variation-of-constants equation on a set of times. -/
@[expose] def IsMildOn (p : IsometricEvolution E) (a : E) (S : Set ℝ) (u : ℝ → E) : Prop :=
  ContinuousOn u S ∧ ∀ t ∈ S,
    u t = p.free t a + ∫ s in 0..t, p.free (t - s) (p.generator (u s))

omit [CompleteSpace E] in
lemma isMildOn_iff {p : IsometricEvolution E} {a : E} {S : Set ℝ} {u : ℝ → E} :
    p.IsMildOn a S u ↔ p.toSemilinear.IsMildOn a S u := Iff.rfl

omit [CompleteSpace E] in
private lemma IsMildOn.restrict {p : IsometricEvolution E} {a : E} {u : ℝ → E}
    (hu : p.IsMildOn a (Ici 0) u) (T : ℝ) : p.toSemilinear.IsMildOn a (Icc 0 T) u :=
  ⟨hu.1.mono Icc_subset_Ici_self, fun s hs => hu.2 s hs.1⟩

/-- **Gronwall's bound** for a mild solution on a bounded interval. -/
private lemma norm_le_of_isMildOn_Icc {p : IsometricEvolution E} {a : E} {T : ℝ} {u : ℝ → E}
    (hu : p.toSemilinear.IsMildOn a (Icc 0 T) u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u t‖ ≤ ‖a‖ * Real.exp (‖p.generator‖ * t) :=
  hu.norm_le_exp (ht.1.trans ht.2) (fun s _ => p.generator.le_opNorm (u s)) t ht

/-- Every initial value has a unique forward mild trajectory. -/
lemma exists_unique_forward (p : IsometricEvolution E) (a : E) :
    ∃ u, IsMildOn p a (Ici 0) u ∧ ∀ w, IsMildOn p a (Ici 0) w → EqOn u w (Ici 0) := by
  refine p.toSemilinear.exists_unique_forward_of_bound_on a fun T' => ?_
  refine ⟨⟨‖a‖ * Real.exp (‖p.generator‖ * T'), by positivity⟩, fun τ hτ u hu => ?_⟩
  refine (norm_le_of_isMildOn_Icc hu ⟨hτ.1, le_rfl⟩).trans ?_
  change _ ≤ ‖a‖ * Real.exp (‖p.generator‖ * T')
  gcongr
  exact hτ.2

/-! ## B. Time translation and intertwining -/

variable {p : IsometricEvolution E} {a : E} {u : ℝ → E}

omit [CompleteSpace E] in
private lemma integrable_segment (hu : p.IsMildOn a (Ici 0) u) (r : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun v => p.free (r - v) (p.generator (u v))) volume s t :=
  ((p.free_joint.comp_continuousOn' ((continuous_const.sub continuous_id).continuousOn.prodMk
    (p.generator.continuous.comp_continuousOn' hu.1))).mono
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
    ‖u t‖ ≤ ‖a‖ * Real.exp (‖p.generator‖ * t) :=
  norm_le_of_isMildOn_Icc (hu.restrict t) ⟨ht, le_rfl⟩

/-- A skew perturbation preserves the Hilbert norm of every mild trajectory, including
initial data outside the operator domain of the free generator. -/
lemma IsMildOn.norm_eq_of_skew {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {q : IsometricEvolution G} {b : G} {w : ℝ → G}
    (hw : q.IsMildOn b (Ici 0) w) (hskew : ∀ x, inner ℝ x (q.generator x) = 0)
    {t : ℝ} (ht : 0 ≤ t) : ‖w t‖ = ‖b‖ :=
  SemilinearEvolution.IsMildOn.norm_eq_of_skew (q := q.toSemilinear) (hw.restrict t) hskew
    ⟨ht, le_rfl⟩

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

lemma norm_propagator_le (p : IsometricEvolution E) (t : ℝ≥0) :
    ‖p.propagator t‖ ≤ Real.exp (‖p.generator‖ * t) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun a => by
    simpa [mul_comm] using (p.isMildOn_orbit a).norm_le t.2

/-! ## C. Closed invariant sets -/

/-- The bounded generator in the interaction picture. -/
private def rotating (p : IsometricEvolution E) (t : ℝ) : E →L[ℝ] E :=
  p.free (-t) ∘L p.generator ∘L p.free t

omit [CompleteSpace E] in
private lemma norm_rotating_le (p : IsometricEvolution E) (t : ℝ) (a : E) :
    ‖rotating p t a‖ ≤ ‖p.generator‖ * ‖a‖ := by
  change ‖p.free (-t) (p.generator (p.free t a))‖ ≤ _
  rw [p.free_norm, ← p.free_norm t a]
  exact (p.generator).le_opNorm _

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
  have hu := (p.isMildOn_orbit a).restrict T
  have hvc : ContinuousOn v (Icc 0 T) :=
    p.free_joint.comp_continuousOn' (continuous_neg.continuousOn.prodMk hu.1)
  let B := fun r => p.free (-r) ∘L Q ∘L p.free r
  let step := fun r s => ContinuousLinearMap.id ℝ E + (s - r) • rotating p r + (s - r)^2 • B r
  have hstep (r s : ℝ) (x : E) : step r s x =
      x + (s - r) • rotating p r x + (s - r)^2 • B r x := rfl
  have hvK : v T ∈ K := by
    apply mem_of_tangent_steps hK (L := ‖p.generator‖ + ‖Q‖) (by positivity) hvc
      (by simpa [v, p.free_zero] using ha) (fun r s => step r s)
      (by intro r _; simp [hstep])
    · intro r hr
      have hmem : Icc 0 T ∈ 𝓝[Ioi r] r := mem_nhdsWithin.2
        ⟨Iio T, isOpen_Iio, hr.2, fun x hx => ⟨hr.1.trans hx.2.le, hx.1.le⟩⟩
      have hrot : rotating p r (v r) = p.free (-r) (p.generator (p.orbit a r)) := by
        simp only [rotating, v, ContinuousLinearMap.comp_apply, p.free_add, add_neg_cancel,
          p.free_zero]
      have hv' : HasDerivWithinAt v (rotating p r (v r)) (Ioi r) r := by
        rw [hrot]
        exact (hu.hasDerivWithinAt_interaction (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
          hmem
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
