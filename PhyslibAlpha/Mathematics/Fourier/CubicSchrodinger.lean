/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PhyslibAlpha.Mathematics.Fourier.StrichartzRetarded

/-!
# L² well-posedness of the cubic Schrödinger equation on the line

On the line, the cubic Schrödinger equation `∂ₜu = iΔu + κ|u|²u` (the one-dimensional
Gross–Pitaevskii equation `i∂ₜψ = -Δψ + g|ψ|²ψ` for `κ = -ig`) has, for every initial datum
`u₀ ∈ L²(ℝ)`, a unique solution of the Duhamel equation
`u(t) = e^{itΔ}u₀ + κ∫_0^t e^{i(t-s)Δ}|u|²u(s) ds` on `[0, T]` in a ball of `L⁸_t L⁴_x`, and the
existence time `T` depends only on `‖u₀‖₂`. This is the first application of the Strichartz
estimates to a nonlinear problem.

## i. Overview

The pair `(8, 4)` is admissible on the line, with dual exponents `(8/7, 4/3)`. By the
homogeneous and retarded Strichartz estimates the Duhamel map `Φ` satisfies
`‖Φu‖_{L⁸L⁴} ≤ C‖u₀‖₂ + K|κ| ‖1_{[0,T]}|u|²u‖_{L^{8/7}L^{4/3}}`. Hölder's inequality in space
(`1/(4/3) = 1/2 + 1/4`) and in time (`7/8 = 3/8 + 1/2`) gives
`‖1_{[0,T]}|u|²u‖_{L^{8/7}L^{4/3}} ≤ √T ‖u‖³_{L⁸L⁴}`, and the same argument with
`||a|²a - |b|²b| ≤ 2(|a|² + |b|²)|a - b|` gives the Lipschitz bound. With `R = 2C‖u₀‖₂` and
`K|κ|√T R² ≤ 1/8`, `Φ` maps the ball of radius `R` into itself and is a contraction there.

The Strichartz estimates produce `L²`-valued curves `t ↦ e^{itΔ}u₀ + ∫_{s<t} …`, which are
continuous in time. Such a curve is lifted to an `L⁴`-valued function by taking the `L⁴`
representative where it exists. The lift is strongly measurable because the `L⁴` distance to a
fixed function is lower semicontinuous on `L²`.

## ii. Key results

- `CubicSchrodinger.exists_unique_solution` : existence and uniqueness of the solution of the
  Duhamel equation in the ball of radius `2C‖u₀‖₂` of `L⁸_t L⁴_x`, on a time interval whose length
  depends only on `‖u₀‖₂`.
- `CubicSchrodinger.norm_flow_le`, `CubicSchrodinger.norm_flow_sub_le` : the bounds of the Duhamel
  map.
- `CubicSchrodinger.norm_cubeT_le`, `CubicSchrodinger.norm_cubeT_sub_le` : the space-time Hölder
  bounds of the cubic nonlinearity.
- `CubicSchrodinger.continuous_duhamel` : the retarded Duhamel term is continuous in time.

## iii. Table of contents

- A. Lifting `L²` functions to `L^s`
- B. Continuity of the Duhamel term
- C. Exponents and cubic Hölder bounds
- D. The cubic nonlinearity
- E. The truncated nonlinearity in space-time
- F. The Strichartz estimates on the line
- G. The Duhamel map
- H. Local well-posedness

## iv. References

* Y. Tsutsumi, *L²-solutions for nonlinear Schrödinger equations and nonlinear groups*,
  Funkcial. Ekvac. 30 (1987).
* T. Cazenave, *Semilinear Schrödinger Equations*, AMS (2003), Section 4.6.
-/

@[expose] public noncomputable section

namespace CubicSchrodinger

open MeasureTheory Set Filter Topology Dispersive Strichartz
open scoped ENNReal

/-! ## A. Lifting `L²` functions to `L^s` -/

section Lift

/-- A map into a second-countable space is measurable as soon as the preimages of balls are. -/
lemma measurable_of_ball {α Y : Type*} [MeasurableSpace α] [MetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {f : α → Y}
    (h : ∀ y ε, MeasurableSet (f ⁻¹' Metric.ball y ε)) : Measurable f := by
  refine measurable_of_isOpen fun U hU => ?_
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable
    {B | ∃ y ε, B = Metric.ball y ε ∧ B ⊆ U} fun B ⟨y, ε, hB, _⟩ => hB ▸ Metric.isOpen_ball
  have hU' : U = ⋃₀ T := by
    rw [hTU]
    refine Subset.antisymm (fun x hx => ?_) (sUnion_subset fun B ⟨_, _, _, hBU⟩ => hBU)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    exact ⟨_, ⟨x, ε, rfl, hball⟩, Metric.mem_ball_self hε⟩
  rw [hU', preimage_sUnion]
  refine MeasurableSet.biUnion hTc fun B hB => ?_
  obtain ⟨y, ε, rfl, _⟩ := hTS hB
  exact h y ε

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

/-- The distance in `L^s` to a fixed function is lower semicontinuous on `L²`. -/
lemma lowerSemicontinuous_eLpNorm_sub {g : E → ℂ} (hg : AEStronglyMeasurable g)
    (s : ℝ≥0∞) :
    LowerSemicontinuous fun v : L2E => eLpNorm (⇑v - g) s volume := by
  intro v c hc
  by_contra h
  rw [Filter.not_eventually] at h
  obtain ⟨u, hu, hle⟩ := exists_seq_forall_of_frequently h
  have hm : TendstoInMeasure volume (fun n => ⇑(u n) - g) atTop (⇑v - g) := by
    intro ε hε
    simpa only [Pi.sub_apply, edist_sub_right] using tendstoInMeasure_of_tendsto_Lp hu ε hε
  have := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun n => not_lt.1 (hle n)) hm
    fun n => (Lp.aestronglyMeasurable _).sub hg
  exact absurd hc (not_lt.2 this)

variable (s : ℝ≥0∞) [Fact (1 ≤ s)]

open Classical in
/-- The `L^s` representative of an `L²` function, and `0` if it is not in `L^s`. -/
def liftLp (v : L2E) : Lp ℂ s (volume : Measure E) :=
  if h : MemLp v s volume then h.toLp v else 0

variable {s}

omit [Fact (1 ≤ s)] in
lemma top_of_not_memLp {f : E → ℂ} (h : ¬MemLp f s volume) : eLpNorm f s volume = ⊤ :=
  not_lt_top_iff.1 h

omit [Fact (1 ≤ s)] in
lemma liftLp_of_memLp {v : L2E} (h : MemLp v s volume) : liftLp s v = h.toLp v := by
  simp only [liftLp, h, ↓reduceDIte]

omit [Fact (1 ≤ s)] in
lemma liftLp_of_not_memLp {v : L2E} (h : ¬MemLp v s volume) : liftLp s v = 0 := by
  simp only [liftLp, h, ↓reduceDIte]

lemma enorm_liftLp {v : L2E} (h : MemLp v s volume) : ‖liftLp s v‖ₑ = eLpNorm v s volume := by
  rw [liftLp_of_memLp h, Lp.eNorm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp h)]

lemma enorm_liftLp_le (v : L2E) : ‖liftLp s v‖ₑ ≤ eLpNorm v s volume := by
  by_cases h : MemLp v s volume
  · rw [enorm_liftLp h]
  · rw [liftLp_of_not_memLp h, eNorm_zero]
    exact bot_le

lemma enorm_liftLp_sub_le (v w : L2E) :
    ‖liftLp s v - liftLp s w‖ₑ ≤ eLpNorm (⇑(v - w)) s volume := by
  have hvw : eLpNorm (⇑(v - w)) s volume = eLpNorm (⇑v - ⇑w) s volume :=
    eLpNorm_congr_ae (Lp.coeFn_sub v w)
  by_cases hv : MemLp v s volume <;> by_cases hw : MemLp w s volume
  · rw [liftLp_of_memLp hv, liftLp_of_memLp hw, ← MemLp.toLp_sub, Lp.eNorm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp _), hvw]
  · suffices h : ¬MemLp (⇑v - ⇑w) s volume by
      rw [hvw, top_of_not_memLp h]
      exact le_top
    intro h
    exact hw ((hv.sub h).ae_eq (ae_of_all _ fun x => by simp))
  · suffices h : ¬MemLp (⇑v - ⇑w) s volume by
      rw [hvw, top_of_not_memLp h]
      exact le_top
    intro h
    exact hv ((h.add hw).ae_eq (ae_of_all _ fun x => by simp))
  · rw [liftLp_of_not_memLp hv, liftLp_of_not_memLp hw, sub_zero, eNorm_zero]
    exact bot_le

/-- The lift of a continuous `L²`-valued curve is strongly measurable in `L^s`. -/
lemma stronglyMeasurable_liftLp (hs : s ≠ ⊤) {U : ℝ → L2E} (hU : Continuous U) :
    StronglyMeasurable fun t => liftLp s (U t) := by
  let _ : MeasurableSpace (Lp ℂ s (volume : Measure E)) := borel _
  have _ : BorelSpace (Lp ℂ s (volume : Measure E)) := ⟨rfl⟩
  have _ : Fact (s ≠ ⊤) := ⟨hs⟩
  have hsub : ∀ g : E → ℂ, AEStronglyMeasurable g →
      Measurable fun t => eLpNorm (⇑(U t) - g) s volume := fun g hg =>
    ((lowerSemicontinuous_eLpNorm_sub hg s).comp hU).measurable
  have hmem : MeasurableSet {t | MemLp (U t) s volume} := by
    have : {t | MemLp (U t) s volume} = (fun t => eLpNorm (⇑(U t) - 0) s volume) ⁻¹' Iio ⊤ := by
      ext t
      simp only [mem_ofPred_eq, mem_preimage, mem_Iio, sub_zero]
      exact Iff.rfl
    rw [this]
    exact hsub 0 aestronglyMeasurable_const measurableSet_Iio
  refine Measurable.stronglyMeasurable (measurable_of_ball fun g ε => ?_)
  have : (fun t => liftLp s (U t)) ⁻¹' Metric.ball g ε =
      ({t | MemLp (U t) s volume} ∩
        (fun t => eLpNorm (⇑(U t) - ⇑g) s volume) ⁻¹' Iio (ENNReal.ofReal ε)) ∪
      ({t | MemLp (U t) s volume}ᶜ ∩ {_t | ‖g‖ < ε}) := by
    ext t
    simp only [mem_preimage, Metric.mem_ball, mem_union, mem_inter_iff, mem_ofPred_eq, mem_Iio,
      mem_compl_iff]
    by_cases h : MemLp (U t) s volume
    · have hd : dist (liftLp s (U t)) g = (eLpNorm (⇑(U t) - ⇑g) s volume).toReal := by
        rw [liftLp_of_memLp h, dist_eq_norm, Lp.norm_def,
          eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
            (EventuallyEq.sub (MemLp.coeFn_toLp h) EventuallyEq.rfl))]
      have hfin : eLpNorm (⇑(U t) - ⇑g) s volume ≠ ⊤ := (h.sub (Lp.memLp g)).ne
      simp only [h, true_and, not_true_eq_false, false_and, or_false, hd]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).symm
    · simp only [h, false_and, not_false_eq_true, true_and, false_or, liftLp_of_not_memLp h,
        dist_zero_left]
  rw [this]
  exact (hmem.inter (hsub _ (Lp.aestronglyMeasurable g) measurableSet_Iio)).union
    (hmem.compl.inter (MeasurableSet.const _))

end Lift

/-! ## B. Continuity of the Duhamel term -/

section Continuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma norm_restrictLp_Iio_sub (hp : p ≠ ⊤) (F : Lp X p (volume : Measure ℝ)) {s t : ℝ}
    (hst : s ≤ t) :
    ‖restrictLp (Iio t) measurableSet_Iio F - restrictLp (Iio s) measurableSet_Iio F‖ =
      (massFun F t - massFun F s) ^ (1 / p.toReal) := by
  have hd : Disjoint (Iio s) (Ico s t) := disjoint_left.2 fun x h1 h2 => (not_le.2 h1) h2.1
  rw [restrictLp_congr (Iio_union_Ico_eq_Iio hst).symm measurableSet_Iio
      (measurableSet_Iio.union measurableSet_Ico),
    restrictLp_union measurableSet_Iio measurableSet_Ico hd, add_sub_cancel_left,
    norm_restrictLp hp, massFun_sub hp F hst]

lemma continuous_restrictLp_Iio (hp : p ≠ ⊤) (F : Lp X p (volume : Measure ℝ)) :
    Continuous fun t => restrictLp (Iio t) measurableSet_Iio F := by
  have hp0 : 0 < 1 / p.toReal := by have := one_le_toReal hp (p := p); positivity
  have hm := continuous_massFun hp F
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun s => |massFun F s - massFun F t| ^ (1 / p.toReal)) (𝓝 t) (𝓝 0) := by
    have := (((hm.sub (continuous_const (y := massFun F t))).abs.rpow_const
      fun _ => Or.inr hp0.le).tendsto t)
    simp only [Pi.sub_apply, sub_self, abs_zero, Real.zero_rpow hp0.ne'] at this
    exact this
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => le_of_eq ?_) hg
  rcases le_total s t with hst | hst
  · rw [← norm_neg, neg_sub, norm_restrictLp_Iio_sub hp F hst, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (monotone_massFun hp F hst))]
  · rw [norm_restrictLp_Iio_sub hp F hst, abs_of_nonneg (sub_nonneg.2 (monotone_massFun hp F hst))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

lemma continuous_schrodinger_comp {x : ℝ → L2E} (hx : Continuous x) :
    Continuous fun t => schrodinger t (x t) :=
  (L2.phaseGroup (Lp.fourierTransformₗᵢ E ℂ) measurable_dispersion).free_joint.comp
    (continuous_id.prodMk hx)

variable {ρ P : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ P)]

/-- The retarded Duhamel term is continuous in time. -/
lemma continuous_duhamel (hP : P ≠ ⊤)
    (F : Lp (Lp ℂ ρ (volume : Measure E)) P (volume : Measure ℝ)) :
    Continuous fun t => duhamel ρ P t F :=
  continuous_schrodinger_comp ((adjoint ρ P).continuous.comp (continuous_restrictLp_Iio hP F))

end Continuity

/-! ## C. Exponents and cubic Hölder bounds -/

section Holder

instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

instance fact_one_le_eight : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩

instance fact_one_le_four_thirds : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num⟩

instance fact_one_le_eight_sevenths : Fact (1 ≤ (8 / 7 : ℝ≥0∞)) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num⟩

lemma holderTriple_aux {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : p.toReal⁻¹ + q.toReal⁻¹ = r.toReal⁻¹) :
    ENNReal.HolderTriple p q r := by
  refine ⟨?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simpa using hr),
    ENNReal.toReal_add (by simpa using hp) (by simpa using hq), ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_inv, h]

instance holderTriple_space : ENNReal.HolderTriple 2 4 (4 / 3) :=
  holderTriple_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num [ENNReal.toReal_div])

instance holderTriple_time : ENNReal.HolderTriple 4 8 (8 / 3) :=
  holderTriple_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num [ENNReal.toReal_div])

variable {α V W : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]
  [NormedAddCommGroup W]

/-- If `‖c‖ = ‖a‖³` pointwise, then `‖c‖_r = ‖a‖_q³` for `3r = q`. -/
lemma eLpNorm_eq_of_cube {a : α → V} {c : α → W} (ha : AEStronglyMeasurable a μ)
    (hc : AEStronglyMeasurable c μ) (h : ∀ᵐ x ∂μ, ‖c x‖ = ‖a x‖ ^ 3) {q r : ℝ≥0∞}
    (hqr : r * ENNReal.ofReal 3 = q) : eLpNorm c r μ = eLpNorm a q μ ^ (3 : ℝ) := by
  rw [← hqr, ← eLpNorm_norm_rpow a ha (by norm_num : (0 : ℝ) < 3)]
  refine eLpNorm_congr_norm_ae hc (ha.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [h] with x hx
  rw [hx, Real.norm_of_nonneg (by positivity)]
  norm_cast

/-- The Hölder bound for a difference of cubes: if
`‖c - d‖ ≤ 2(‖a‖² + ‖b‖²)‖a - b‖` pointwise, then
`‖c - d‖_r ≤ 2(‖a‖_q² + ‖b‖_q²)‖a - b‖_q` for `1/r = 1/p + 1/q` and `2p = q`. -/
lemma eLpNorm_sub_le_of_cube {a b : α → V} {c d : α → W} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hc : AEStronglyMeasurable c μ)
    (hd : AEStronglyMeasurable d μ)
    (h : ∀ᵐ x ∂μ, ‖c x - d x‖ ≤ 2 * (‖a x‖ ^ 2 + ‖b x‖ ^ 2) * ‖a x - b x‖)
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] (hp : 1 ≤ p) (hpq : p * ENNReal.ofReal 2 = q) :
    eLpNorm (c - d) r μ ≤
      2 * (eLpNorm a q μ ^ (2 : ℝ) + eLpNorm b q μ ^ (2 : ℝ)) * eLpNorm (a - b) q μ := by
  set φ : α → ℝ := fun x => (2 : ℝ) * (‖a x‖ ^ (2 : ℝ) + ‖b x‖ ^ (2 : ℝ)) with hφ
  have hA : AEStronglyMeasurable (fun x => ‖a x‖ ^ (2 : ℝ)) μ :=
    (ha.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hB : AEStronglyMeasurable (fun x => ‖b x‖ ^ (2 : ℝ)) μ :=
    (hb.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hφm : AEStronglyMeasurable φ μ := (hA.add hB).const_mul _
  have h1 : eLpNorm (c - d) r μ ≤ eLpNorm (φ • fun x => ‖a x - b x‖) r μ := by
    refine eLpNorm_mono_ae (hc.sub hd) ?_
    filter_upwards [h] with x hx
    rw [Pi.smul_apply', smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (norm_nonneg _))]
    simpa only [hφ, Real.rpow_two, Pi.sub_apply] using hx
  have h2 := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) hφm
    (ha.sub hb).norm (f := fun x => ‖a x - b x‖)
  have h3 : eLpNorm φ p μ ≤ 2 * (eLpNorm a q μ ^ (2 : ℝ) + eLpNorm b q μ ^ (2 : ℝ)) := by
    have : φ = (2 : ℝ) • ((fun x => ‖a x‖ ^ (2 : ℝ)) + fun x => ‖b x‖ ^ (2 : ℝ)) := rfl
    rw [this, eLpNorm_const_smul, ← hpq, ← eLpNorm_norm_rpow a ha (by norm_num),
      ← eLpNorm_norm_rpow b hb (by norm_num)]
    rw [show ‖(2 : ℝ)‖ₑ = 2 by rw [← ofReal_norm, Real.norm_two, ENNReal.ofReal_ofNat]]
    exact mul_le_mul_right (eLpNorm_add_le hp) _
  have h4 : eLpNorm (fun x => ‖a x - b x‖) q μ = eLpNorm (a - b) q μ :=
    eLpNorm_norm (a - b) (ha.sub hb)
  calc eLpNorm (c - d) r μ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := by rw [h4]; exact mul_le_mul_left h3 _

/-- On a time interval of length `T`, `‖f‖_{L^{8/7}} ≤ ‖f‖_{L^{8/3}} T^{1/2}`. -/
lemma eLpNorm_indicator_Icc_le {f : ℝ → W} (hf : AEStronglyMeasurable f) (T : ℝ) :
    eLpNorm ((Icc 0 T).indicator f) (8 / 7) volume ≤
      eLpNorm f (8 / 3) volume * ENNReal.ofReal T ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
  have hle : (8 / 7 : ℝ≥0∞) ≤ 8 / 3 := ENNReal.div_le_div_left (by norm_num) _
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle hf.restrict).trans ?_
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    show 1 / (8 / 7 : ℝ≥0∞).toReal - 1 / (8 / 3 : ℝ≥0∞).toReal = 1 / 2 by
      norm_num [ENNReal.toReal_div]]
  exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _

end Holder

/-! ## D. The cubic nonlinearity -/

section Cube

/-- The cubic nonlinearity `|z|²z`. -/
def cube (z : ℂ) : ℂ := (‖z‖ ^ 2 : ℝ) • z

lemma norm_cube (z : ℂ) : ‖cube z‖ = ‖z‖ ^ 3 := by
  rw [cube, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

lemma continuous_cube : Continuous cube := by
  unfold cube
  fun_prop

lemma norm_cube_sub_le (a b : ℂ) : ‖cube a - cube b‖ ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖a - b‖ := by
  have h1 : cube a - cube b = (‖a‖ ^ 2 : ℝ) • (a - b) + (‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) • b := by
    simp only [cube, smul_sub, sub_smul]
    abel
  have h2 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)
  have hx := norm_nonneg (a - b)
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  calc ‖cube a - cube b‖ ≤ ‖a‖ ^ 2 * ‖a - b‖ + |‖a‖ ^ 2 - ‖b‖ ^ 2| * ‖b‖ := by
        rw [h1]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    _ ≤ ‖a‖ ^ 2 * ‖a - b‖ + ‖a - b‖ * (‖a‖ + ‖b‖) * ‖b‖ := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_nonneg hx (sq_nonneg (‖a‖ - ‖b‖))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L4" => Lp ℂ 4 (volume : Measure E)
local notation "L43" => Lp ℂ (4 / 3) (volume : Measure E)

lemma eLpNorm_cube (v : L4) :
    eLpNorm (fun x => cube (v x)) (4 / 3) volume = eLpNorm v 4 volume ^ (3 : ℝ) :=
  eLpNorm_eq_of_cube (Lp.aestronglyMeasurable v)
    (continuous_cube.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
    (ae_of_all _ fun x => norm_cube _)
    (by rw [ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel] <;> norm_num)

lemma memLp_cube (v : L4) : MemLp (fun x => cube (v x)) (4 / 3) volume := by
  rw [MemLp, eLpNorm_cube]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top v)

/-- The cubic nonlinearity as a map `L⁴ → L^{4/3}`. -/
def cubeLp (v : L4) : L43 := (memLp_cube v).toLp _

lemma coeFn_cubeLp (v : L4) : ⇑(cubeLp v) =ᵐ[volume] fun x => cube (v x) :=
  MemLp.coeFn_toLp _

lemma enorm_cubeLp (v : L4) : ‖cubeLp v‖ₑ = ‖v‖ₑ ^ (3 : ℝ) := by
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (coeFn_cubeLp v), eLpNorm_cube]

lemma norm_cubeLp (v : L4) : ‖cubeLp v‖ = ‖v‖ ^ 3 := by
  rw [← toReal_eNorm, enorm_cubeLp, ← ENNReal.toReal_rpow, toReal_eNorm]
  norm_cast

lemma enorm_cubeLp_sub_le (v w : L4) :
    ‖cubeLp v - cubeLp w‖ₑ ≤ 2 * (‖v‖ₑ ^ (2 : ℝ) + ‖w‖ₑ ^ (2 : ℝ)) * ‖v - w‖ₑ := by
  have hv := Lp.aestronglyMeasurable v
  have hw := Lp.aestronglyMeasurable w
  rw [Lp.eNorm_def, Lp.eNorm_def, Lp.eNorm_def, Lp.eNorm_def,
    eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((coeFn_cubeLp v).sub (coeFn_cubeLp w))),
    eLpNorm_congr_ae (Lp.coeFn_sub v w)]
  exact eLpNorm_sub_le_of_cube (p := 2) hv hw
    (continuous_cube.comp_aestronglyMeasurable hv) (continuous_cube.comp_aestronglyMeasurable hw)
    (ae_of_all _ fun x => norm_cube_sub_le _ _)
    (by norm_num) (by rw [ENNReal.ofReal_ofNat]; norm_num)

lemma norm_cubeLp_sub_le (v w : L4) :
    ‖cubeLp v - cubeLp w‖ ≤ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) * ‖v - w‖ := by
  have h := enorm_cubeLp_sub_le v w
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ← ENNReal.ofReal_add
      (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul
      (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simpa only [Real.rpow_two] using h

lemma continuous_cubeLp : Continuous (cubeLp (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun w : L4 => 2 * (‖w‖ ^ 2 + ‖v‖ ^ 2) * ‖w - v‖) (𝓝 v) (𝓝 0) := by
    have : Continuous fun w : L4 => 2 * (‖w‖ ^ 2 + ‖v‖ ^ 2) * ‖w - v‖ := by fun_prop
    simpa using this.tendsto v
  exact squeeze_zero (fun w => norm_nonneg _) (fun w => norm_cubeLp_sub_le w v) hg

end Cube

/-! ## E. The truncated nonlinearity in space-time -/

section Truncated

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "Y" => Lp (Lp ℂ 4 (volume : Measure E)) 8 (volume : Measure ℝ)
local notation "Z" => Lp (Lp ℂ (4 / 3) (volume : Measure E)) (8 / 7) (volume : Measure ℝ)

lemma aestronglyMeasurable_cubeLp_comp (u : Y) :
    AEStronglyMeasurable (fun t => cubeLp (u t)) volume :=
  continuous_cubeLp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)

lemma eLpNorm_cubeLp_comp (u : Y) :
    eLpNorm (fun t => cubeLp (u t)) (8 / 3) volume = ‖u‖ₑ ^ (3 : ℝ) := by
  rw [Lp.eNorm_def]
  exact eLpNorm_eq_of_cube (Lp.aestronglyMeasurable u) (aestronglyMeasurable_cubeLp_comp u)
    (ae_of_all _ fun t => norm_cubeLp _)
    (by rw [ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel] <;> norm_num)

lemma memLp_cubeT (T : ℝ) (u : Y) :
    MemLp ((Icc 0 T).indicator fun t => cubeLp (u t)) (8 / 7) volume := by
  rw [MemLp]
  refine (eLpNorm_indicator_Icc_le (aestronglyMeasurable_cubeLp_comp u) T).trans_lt ?_
  rw [eLpNorm_cubeLp_comp]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

/-- The nonlinearity `|u|²u` on the time interval `[0, T]`, as an element of
`L^{8/7}_t L^{4/3}_x`. -/
def cubeT (T : ℝ) (u : Y) : Z := (memLp_cubeT T u).toLp _

lemma coeFn_cubeT (T : ℝ) (u : Y) :
    ⇑(cubeT T u) =ᵐ[volume] (Icc 0 T).indicator fun t => cubeLp (u t) :=
  MemLp.coeFn_toLp _

lemma enorm_cubeT_le (T : ℝ) (u : Y) :
    ‖cubeT T u‖ₑ ≤ ‖u‖ₑ ^ (3 : ℝ) * ENNReal.ofReal T ^ (1 / 2 : ℝ) := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_cubeT T u), ← eLpNorm_cubeLp_comp]
  exact eLpNorm_indicator_Icc_le (aestronglyMeasurable_cubeLp_comp u) T

lemma enorm_cubeT_sub_le (T : ℝ) (u w : Y) :
    ‖cubeT T u - cubeT T w‖ₑ ≤
      2 * (‖u‖ₑ ^ (2 : ℝ) + ‖w‖ₑ ^ (2 : ℝ)) * ‖u - w‖ₑ * ENNReal.ofReal T ^ (1 / 2 : ℝ) := by
  have hae : ⇑(cubeT T u - cubeT T w) =ᵐ[volume]
      (Icc 0 T).indicator fun t => cubeLp (u t) - cubeLp (w t) := by
    filter_upwards [Lp.coeFn_sub (cubeT T u) (cubeT T w), coeFn_cubeT T u, coeFn_cubeT T w]
      with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases ht : t ∈ Icc 0 T
    · simp only [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, sub_zero]
  rw [Lp.eNorm_def, eLpNorm_congr_ae hae]
  refine (eLpNorm_indicator_Icc_le ((aestronglyMeasurable_cubeLp_comp u).sub
    (aestronglyMeasurable_cubeLp_comp w)) T).trans (mul_le_mul_left ?_ _)
  rw [Lp.eNorm_def, Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub u w)]
  exact eLpNorm_sub_le_of_cube (p := 4) (c := fun t => cubeLp (u t))
    (d := fun t => cubeLp (w t)) (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable w)
    (aestronglyMeasurable_cubeLp_comp u) (aestronglyMeasurable_cubeLp_comp w)
    (ae_of_all _ fun t => norm_cubeLp_sub_le _ _) (by norm_num)
    (by rw [ENNReal.ofReal_ofNat]; norm_num)

lemma norm_le_of_enorm_le {X : Type*} [NormedAddCommGroup X] {x : X} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖x‖ₑ ≤ ENNReal.ofReal c) : ‖x‖ ≤ c := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_le_of_le_ofReal hc h

lemma ofReal_sqrt {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal T ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt T) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hT (by norm_num), Real.sqrt_eq_rpow, one_div]

lemma norm_cubeT_le {T : ℝ} (hT : 0 ≤ T) (u : Y) : ‖cubeT T u‖ ≤ ‖u‖ ^ 3 * Real.sqrt T := by
  refine norm_le_of_enorm_le (by positivity) ((enorm_cubeT_le T u).trans (le_of_eq ?_))
  rw [ofReal_sqrt hT, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  norm_cast

lemma norm_cubeT_sub_le {T : ℝ} (hT : 0 ≤ T) (u w : Y) :
    ‖cubeT T u - cubeT T w‖ ≤ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) * ‖u - w‖ * Real.sqrt T := by
  refine norm_le_of_enorm_le (by positivity) ((enorm_cubeT_sub_le T u w).trans (le_of_eq ?_))
  rw [ofReal_sqrt hT, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  simp only [Real.rpow_two]

end Truncated

/-! ## F. The Strichartz estimates on the line -/

section Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [hE : Fact (Module.finrank ℝ E = 1)]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)
local notation "Z" => Lp (Lp ℂ (4 / 3) (volume : Measure E)) (8 / 7) (volume : Measure ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hE in
lemma admissible : (Module.finrank ℝ E : ℝ) / 2 * (2 / (4 / 3 : ℝ) - 1) = 2 - 2 / (8 / 7 : ℝ) := by
  rw [hE.out]
  norm_num

/-- The constant of the homogeneous estimate `L²_x → L⁸_t L⁴_x`. -/
abbrev freeConst : ℝ := adjointConstReal (8 / 7)

/-- The constant of the retarded estimate `L^{8/7}_t L^{4/3}_x → L⁸_t L⁴_x`. -/
abbrev duhamelConst : ℝ := retardedConst 8 (8 / 7)

lemma freeConst_nonneg : 0 ≤ freeConst := Real.sqrt_nonneg _

lemma duhamelConst_nonneg : 0 ≤ duhamelConst :=
  div_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by norm_num)))

lemma eLpNorm_le_ofReal_of_lintegral {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ t, g t ^ (8 : ℝ) ≤ ENNReal.ofReal (c ^ (8 : ℝ))) :
    eLpNorm g 8 volume ≤ ENNReal.ofReal c := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
  calc (∫⁻ t, g t ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤ ENNReal.ofReal (c ^ (8 : ℝ)) ^ (1 / 8 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal c := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hc]
        norm_num

omit hE in
lemma measurable_eLpNorm_comp {U : ℝ → L2E} (hU : Continuous U) (s : ℝ≥0∞) :
    Measurable fun t => eLpNorm (U t) s volume :=
  ((lowerSemicontinuous_eLpNorm s).comp hU).measurable

include hE in
/-- The homogeneous Strichartz estimate `‖e^{itΔ}u₀‖_{L⁸_t L⁴_x} ≤ C‖u₀‖₂` on the line. -/
lemma eLpNorm_schrodinger_le (u₀ : L2E) :
    eLpNorm (fun t => eLpNorm (schrodinger t u₀) 4 volume) 8 volume ≤
      ENNReal.ofReal (freeConst * ‖u₀‖) := by
  refine eLpNorm_le_ofReal_of_lintegral
    (measurable_eLpNorm_comp (continuous_schrodinger u₀) 4).aemeasurable
    (mul_nonneg freeConst_nonneg (norm_nonneg _)) ?_
  have h := lintegral_eLpNorm_schrodinger_rpow_le (ρ := 4 / 3) (r := 4) (q := 8) (P := 8 / 7)
    (by rw [Real.holderConjugate_iff]; norm_num) (by norm_num) (by norm_num)
    (by rw [Real.holderConjugate_iff]; norm_num) (by norm_num) (by norm_num) admissible u₀
  rwa [ENNReal.ofReal_ofNat] at h

include hE in
/-- The retarded Strichartz estimate
`‖∫_{s<t} e^{i(t-s)Δ}F(s) ds‖_{L⁸_t L⁴_x} ≤ K‖F‖_{L^{8/7}_t L^{4/3}_x}` on the line. -/
lemma eLpNorm_duhamel_le (F : Z) :
    eLpNorm (fun t => eLpNorm (duhamel (4 / 3) (8 / 7) t F) 4 volume) 8 volume ≤
      ENNReal.ofReal (duhamelConst * ‖F‖) := by
  have h43 : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by norm_num [ENNReal.toReal_div]
  have h87 : (8 / 7 : ℝ≥0∞).toReal = 8 / 7 := by norm_num [ENNReal.toReal_div]
  refine eLpNorm_le_ofReal_of_lintegral
    (measurable_eLpNorm_comp (continuous_duhamel (by finiteness) F) 4).aemeasurable
    (mul_nonneg duhamelConst_nonneg (norm_nonneg _)) ?_
  have h := lintegral_eLpNorm_duhamel_rpow_le (r := 4) (q := 8)
    (by rw [h43, Real.holderConjugate_iff]; norm_num) (by rw [h43]; norm_num)
    (by rw [h43]; norm_num) (by rw [h87, Real.holderConjugate_iff]; norm_num)
    (by rw [h87]; norm_num) (by rw [h87]; norm_num) (by rw [h43, h87]; exact admissible) F
  rwa [ENNReal.ofReal_ofNat, h87] at h

end Line

/-! ## G. The Duhamel map -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [hE : Fact (Module.finrank ℝ E = 1)]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)
local notation "Y" => Lp (Lp ℂ 4 (volume : Measure E)) 8 (volume : Measure ℝ)

variable (κ : ℂ) (u₀ : Lp ℂ 2 (volume : Measure E)) (T : ℝ)

/-- The right-hand side of the Duhamel formula `e^{itΔ}u₀ + κ∫_0^{min(t,T)} e^{i(t-s)Δ}|u|²u ds`,
as a continuous curve in `L²`. -/
def curve (u : Y) (t : ℝ) : L2E := schrodinger t u₀ + duhamel (4 / 3) (8 / 7) t (κ • cubeT T u)

omit hE in
lemma duhamel_sub (t : ℝ)
    (F G : Lp (Lp ℂ (4 / 3) (volume : Measure E)) (8 / 7) (volume : Measure ℝ)) :
    duhamel (4 / 3) (8 / 7) t F - duhamel (4 / 3) (8 / 7) t G =
      duhamel (4 / 3) (8 / 7) t (F - G) := by
  simp only [duhamel, map_sub]

omit hE in
lemma continuous_curve (u : Y) : Continuous (curve κ u₀ T u) :=
  (continuous_schrodinger u₀).add (continuous_duhamel (by finiteness) _)

omit hE in
lemma stronglyMeasurable_liftLp_curve (u : Y) :
    StronglyMeasurable fun t => liftLp 4 (curve κ u₀ T u t) :=
  stronglyMeasurable_liftLp (by norm_num) (continuous_curve κ u₀ T u)

include hE in
lemma eLpNorm_liftLp_curve_le (u : Y) :
    eLpNorm (fun t => liftLp 4 (curve κ u₀ T u t)) 8 volume ≤
      ENNReal.ofReal (freeConst * ‖u₀‖) + ENNReal.ofReal (duhamelConst * ‖κ • cubeT T u‖) := by
  set a : ℝ → ℝ≥0∞ := fun t => eLpNorm (schrodinger t u₀) 4 volume
  set b : ℝ → ℝ≥0∞ := fun t => eLpNorm (duhamel (4 / 3) (8 / 7) t (κ • cubeT T u)) 4 volume
  have hpt : ∀ t, ‖liftLp 4 (curve κ u₀ T u t)‖ₑ ≤ ‖(a + b) t‖ₑ := fun t => by
    rw [eNorm_eq_self]
    refine (enorm_liftLp_le _).trans ?_
    rw [curve, eLpNorm_congr_ae (Lp.coeFn_add _ _)]
    exact eLpNorm_add_le (by norm_num)
  calc eLpNorm (fun t => liftLp 4 (curve κ u₀ T u t)) 8 volume ≤ eLpNorm (a + b) 8 volume :=
        eLpNorm_mono_eNorm (stronglyMeasurable_liftLp_curve κ u₀ T u).aestronglyMeasurable hpt
    _ ≤ eLpNorm a 8 volume + eLpNorm b 8 volume := eLpNorm_add_le (by norm_num)
    _ ≤ _ := add_le_add (eLpNorm_schrodinger_le u₀) (eLpNorm_duhamel_le _)

include hE in
lemma memLp_flow (u : Y) :
    MemLp ((Icc 0 T).indicator fun t => liftLp 4 (curve κ u₀ T u t)) 8 volume := by
  rw [MemLp]
  refine (eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet).trans_lt
    ((eLpNorm_liftLp_curve_le κ u₀ T u).trans_lt ?_)
  finiteness

/-- The Duhamel map `u ↦ 1_{[0,T]}(t) (e^{itΔ}u₀ + κ∫_0^t e^{i(t-s)Δ}|u|²u(s) ds)` on
`L⁸_t L⁴_x`. Its fixed points are the solutions of the cubic Schrödinger equation
`i∂ₜu = -Δu + iκ|u|²u` on `[0, T]` in Duhamel form. -/
def flow (u : Y) : Y := (memLp_flow κ u₀ T u).toLp _

lemma coeFn_flow (u : Y) :
    ⇑(flow κ u₀ T u) =ᵐ[volume] (Icc 0 T).indicator fun t => liftLp 4 (curve κ u₀ T u t) :=
  MemLp.coeFn_toLp _

lemma enorm_flow_le (u : Y) :
    ‖flow κ u₀ T u‖ₑ ≤
      ENNReal.ofReal (freeConst * ‖u₀‖) + ENNReal.ofReal (duhamelConst * ‖κ • cubeT T u‖) := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_flow κ u₀ T u)]
  exact (eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet).trans
    (eLpNorm_liftLp_curve_le κ u₀ T u)

lemma enorm_flow_sub_le (u w : Y) :
    ‖flow κ u₀ T u - flow κ u₀ T w‖ₑ ≤
      ENNReal.ofReal (duhamelConst * ‖κ • (cubeT T u - cubeT T w)‖) := by
  have hae : ⇑(flow κ u₀ T u - flow κ u₀ T w) =ᵐ[volume] (Icc 0 T).indicator
      fun t => liftLp 4 (curve κ u₀ T u t) - liftLp 4 (curve κ u₀ T w t) := by
    filter_upwards [Lp.coeFn_sub (flow κ u₀ T u) (flow κ u₀ T w), coeFn_flow κ u₀ T u,
      coeFn_flow κ u₀ T w] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases ht : t ∈ Icc 0 T
    · simp only [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, sub_zero]
  have hpt : ∀ t, ‖liftLp 4 (curve κ u₀ T u t) - liftLp 4 (curve κ u₀ T w t)‖ₑ ≤
      ‖eLpNorm (duhamel (4 / 3) (8 / 7) t (κ • (cubeT T u - cubeT T w))) 4 volume‖ₑ := fun t => by
    rw [eNorm_eq_self]
    refine (enorm_liftLp_sub_le _ _).trans (le_of_eq ?_)
    rw [curve, curve, add_sub_add_left_eq_sub, duhamel_sub, smul_sub]
  rw [Lp.eNorm_def, eLpNorm_congr_ae hae]
  refine (eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet).trans
    ((eLpNorm_mono_eNorm ((stronglyMeasurable_liftLp_curve κ u₀ T u).sub
      (stronglyMeasurable_liftLp_curve κ u₀ T w)).aestronglyMeasurable hpt).trans ?_)
  exact eLpNorm_duhamel_le _

variable {T}

/-- The Duhamel map sends the ball of radius `R` into the ball of radius
`C‖u₀‖ + K|κ|√T R³`. -/
lemma norm_flow_le (hT : 0 ≤ T) (u : Y) :
    ‖flow κ u₀ T u‖ ≤ freeConst * ‖u₀‖ + duhamelConst * ‖κ‖ * Real.sqrt T * ‖u‖ ^ 3 := by
  have hK := duhamelConst_nonneg
  have h1 : duhamelConst * ‖κ • cubeT T u‖ ≤ duhamelConst * ‖κ‖ * Real.sqrt T * ‖u‖ ^ 3 := by
    rw [norm_smul]
    calc duhamelConst * (‖κ‖ * ‖cubeT T u‖) ≤ duhamelConst * (‖κ‖ * (‖u‖ ^ 3 * Real.sqrt T)) := by
          gcongr
          exact norm_cubeT_le hT u
      _ = _ := by ring
  refine norm_le_of_enorm_le (by have := freeConst_nonneg; positivity)
    ((enorm_flow_le κ u₀ T u).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg freeConst_nonneg (norm_nonneg _))
    (mul_nonneg hK (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl h1)

/-- The Duhamel map is Lipschitz on balls with constant `2K|κ|√T(‖u‖² + ‖w‖²)`. -/
lemma norm_flow_sub_le (hT : 0 ≤ T) (u w : Y) :
    ‖flow κ u₀ T u - flow κ u₀ T w‖ ≤
      2 * duhamelConst * ‖κ‖ * Real.sqrt T * (‖u‖ ^ 2 + ‖w‖ ^ 2) * ‖u - w‖ := by
  have hK := duhamelConst_nonneg
  refine norm_le_of_enorm_le (by positivity) ((enorm_flow_sub_le κ u₀ T u w).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_smul]
  calc duhamelConst * (‖κ‖ * ‖cubeT T u - cubeT T w‖)
      ≤ duhamelConst * (‖κ‖ * (2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) * ‖u - w‖ * Real.sqrt T)) := by
        gcongr
        exact norm_cubeT_sub_le hT u w
    _ = _ := by ring

end Flow

/-! ## H. Local well-posedness -/

section WellPosedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [hE : Fact (Module.finrank ℝ E = 1)]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)
local notation "Y" => Lp (Lp ℂ 4 (volume : Measure E)) 8 (volume : Measure ℝ)

/-- The radius `2C m` of the ball in `L⁸_t L⁴_x` for initial data of mass `m²`. -/
def radius (m : ℝ) : ℝ := 2 * freeConst * m

/-- The existence time `(8K|κ|R² + 1)⁻²`, which depends only on the `L²` norm `m` of the
initial data. -/
def localTime (κ : ℂ) (m : ℝ) : ℝ := ((8 * duhamelConst * ‖κ‖ * radius m ^ 2 + 1)⁻¹) ^ 2

lemma localTime_pos (κ : ℂ) (m : ℝ) : 0 < localTime κ m := by
  have := duhamelConst_nonneg
  have := freeConst_nonneg
  unfold localTime radius
  positivity

lemma sqrt_localTime (κ : ℂ) (m : ℝ) :
    Real.sqrt (localTime κ m) = (8 * duhamelConst * ‖κ‖ * radius m ^ 2 + 1)⁻¹ := by
  have := duhamelConst_nonneg
  rw [localTime, Real.sqrt_sq (by positivity)]

/-- At the existence time, `K|κ|√T R² ≤ 1/8`. -/
lemma small_localTime (κ : ℂ) (m : ℝ) :
    duhamelConst * ‖κ‖ * Real.sqrt (localTime κ m) * radius m ^ 2 ≤ 1 / 8 := by
  have := duhamelConst_nonneg
  rw [sqrt_localTime κ m]
  set x := duhamelConst * ‖κ‖ * radius m ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have : duhamelConst * ‖κ‖ * (8 * duhamelConst * ‖κ‖ * radius m ^ 2 + 1)⁻¹ * radius m ^ 2 =
      x / (8 * x + 1) := by
    rw [hx]
    field_simp
  rw [this, div_le_iff₀ (by positivity)]
  linarith

variable (κ : ℂ) (u₀ : Lp ℂ 2 (volume : Measure E))

lemma mapsTo_flow : MapsTo (flow κ u₀ (localTime κ ‖u₀‖))
    (Metric.closedBall 0 (radius ‖u₀‖)) (Metric.closedBall 0 (radius ‖u₀‖)) := by
  intro u hu
  rw [mem_closedBall_zero_iff] at hu ⊢
  have hm := norm_nonneg u₀
  have hC := freeConst_nonneg
  have hT := (localTime_pos κ ‖u₀‖).le
  have hs := small_localTime κ ‖u₀‖
  set R := radius ‖u₀‖ with hR
  have hR0 : 0 ≤ R := by rw [hR, radius]; positivity
  have hu3 : ‖u‖ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hu 3
  have hK : 0 ≤ duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖) := by
    have := duhamelConst_nonneg
    positivity
  calc ‖flow κ u₀ (localTime κ ‖u₀‖) u‖
      ≤ freeConst * ‖u₀‖ + duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖) * ‖u‖ ^ 3 :=
        norm_flow_le κ u₀ hT u
    _ ≤ R / 2 + R * (duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖) * R ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hu3 hK
        have h2 : freeConst * ‖u₀‖ = R / 2 := by rw [hR, radius]; ring
        have h3 : duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖) * R ^ 3 =
            R * (duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖) * R ^ 2) := by ring
        linarith
    _ ≤ R := by nlinarith

lemma dist_flow_le {u w : Y} (hu : u ∈ Metric.closedBall 0 (radius ‖u₀‖))
    (hw : w ∈ Metric.closedBall 0 (radius ‖u₀‖)) :
    dist (flow κ u₀ (localTime κ ‖u₀‖) u) (flow κ u₀ (localTime κ ‖u₀‖) w) ≤ 1 / 2 * dist u w := by
  rw [mem_closedBall_zero_iff] at hu hw
  rw [dist_eq_norm, dist_eq_norm]
  have hm := norm_nonneg u₀
  have hT := (localTime_pos κ ‖u₀‖).le
  have hs := small_localTime κ ‖u₀‖
  set R := radius ‖u₀‖
  have hK : 0 ≤ duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖) := by
    have := duhamelConst_nonneg
    positivity
  have h2 : ‖u‖ ^ 2 + ‖w‖ ^ 2 ≤ 2 * R ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg u) hu 2, pow_le_pow_left₀ (norm_nonneg w) hw 2]
  refine (norm_flow_sub_le κ u₀ hT u w).trans ?_
  have hd := norm_nonneg (u - w)
  calc 2 * duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖) * (‖u‖ ^ 2 + ‖w‖ ^ 2) * ‖u - w‖
      = 2 * (duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖)) * (‖u‖ ^ 2 + ‖w‖ ^ 2) *
          ‖u - w‖ := by ring
    _ ≤ 2 * (duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖)) * (2 * R ^ 2) * ‖u - w‖ := by
        gcongr
    _ = 4 * (duhamelConst * ‖κ‖ * Real.sqrt (localTime κ ‖u₀‖) * R ^ 2) * ‖u - w‖ := by ring
    _ ≤ 4 * (1 / 8) * ‖u - w‖ := by gcongr
    _ = 1 / 2 * ‖u - w‖ := by ring

include hE in
/-- **Local well-posedness of the cubic Schrödinger equation in `L²(ℝ)`.** For every initial
datum `u₀ ∈ L²(ℝ)` and coupling `κ ∈ ℂ` there is a unique `u` in the ball of radius
`2C‖u₀‖₂` of `L⁸_t L⁴_x` solving the Duhamel equation
`u(t) = 1_{[0,T]}(t) (e^{itΔ}u₀ + κ∫_0^t e^{i(t-s)Δ}|u|²u(s) ds)`, where the existence time
`T > 0` depends only on `‖u₀‖₂`. -/
theorem exists_unique_solution :
    ∃! u : Y, u ∈ Metric.closedBall 0 (radius ‖u₀‖) ∧ flow κ u₀ (localTime κ ‖u₀‖) u = u := by
  set f := flow κ u₀ (localTime κ ‖u₀‖)
  set s := Metric.closedBall (0 : Y) (radius ‖u₀‖)
  have hR0 : 0 ≤ radius ‖u₀‖ := by
    have := freeConst_nonneg
    rw [radius]
    positivity
  have hsf := mapsTo_flow κ u₀
  have hc : ContractingWith (1 / 2 : NNReal) (hsf.restrict f s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    exact dist_flow_le κ u₀ x.2 y.2
  obtain ⟨u, hu, hfix, -⟩ := hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
    (Metric.mem_closedBall_self hR0) (edist_ne_top _ _)
  refine ⟨u, ⟨hu, hfix⟩, fun w ⟨hw, hwfix⟩ => ?_⟩
  have h := dist_flow_le κ u₀ hw hu
  rw [show flow κ u₀ (localTime κ ‖u₀‖) w = w from hwfix,
    show flow κ u₀ (localTime κ ‖u₀‖) u = u from hfix] at h
  exact dist_le_zero.1 (by linarith [dist_nonneg (x := w) (y := u)])

end WellPosedness

end CubicSchrodinger
