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
- `CubicSchrodinger.Admissible.norm_flowOf_sub_le` : the Lipschitz bound of the linear Duhamel map
  `(a, F) ↦ 1_{[0,T]}(e^{itΔ}a + ∫_{s<t} e^{i(t-s)Δ}F(s) ds)` for an admissible pair, shared with
  `DipolarSchrodinger`.
- `CubicSchrodinger.existsUnique_fixedPoint_of_half` : the contraction principle on a closed set.
- `CubicSchrodinger.norm_cubeT_le`, `CubicSchrodinger.norm_cubeT_sub_le` : the space-time Hölder
  bounds of the cubic nonlinearity.
- `CubicSchrodinger.continuous_duhamel` : the retarded Duhamel term is continuous in time.

## iii. Table of contents

- A. Lifting `L²` functions to `L^s`
- B. Continuity of the Duhamel term
- C. Exponents and cubic Hölder bounds
- D. The cubic nonlinearity
- E. The truncated nonlinearity in space-time
- F. The Duhamel map for an admissible pair
- G. The cubic Duhamel map on the line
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

/-! ## F. The Duhamel map for an admissible pair -/

section AdmissiblePair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q P : ℝ≥0∞}

/-- The exponents `(q, 4)` of the solution and `(P, 4/3)` of the forcing are admissible on `E`:
`1 < P < 2`, `1/q + 1/P = 1` and `(d/2)(2/(4/3) - 1) = 2 - 2/P`. -/
structure Admissible (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q P : ℝ≥0∞) : Prop where
  one_lt : 1 < P.toReal
  lt_two : P.toReal < 2
  holderConjugate : q.toReal.HolderConjugate P.toReal
  scaling : (Module.finrank ℝ E : ℝ) / 2 * (2 / (4 / 3 : ℝ) - 1) = 2 - 2 / P.toReal

lemma toReal_four_thirds : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by norm_num [ENNReal.toReal_div]

lemma holderConjugate_four_thirds : (4 / 3 : ℝ≥0∞).toReal.HolderConjugate 4 := by
  rw [toReal_four_thirds, Real.holderConjugate_iff]
  norm_num

namespace Admissible

variable (h : Admissible E q P)
include h

lemma q_pos : 0 < q.toReal := h.holderConjugate.pos

lemma q_ne_zero : q ≠ 0 := fun hq => by simpa [hq] using h.q_pos

lemma q_ne_top : q ≠ ⊤ := fun hq => by simpa [hq] using h.q_pos

lemma P_ne_top : P ≠ ⊤ := fun hP => absurd h.one_lt (by simp [hP])

lemma retardedConst_nonneg : 0 ≤ retardedConst q.toReal P.toReal := by
  have h1 := h.holderConjugate.inv_add_inv_eq_one
  have h2 : 2⁻¹ < P.toReal⁻¹ := (inv_lt_inv₀ (by norm_num) (by linarith [h.one_lt])).2 h.lt_two
  refine div_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) ?_))
  simp only [one_div]
  linarith

lemma scaling' :
    (Module.finrank ℝ E : ℝ) / 2 * (2 / (4 / 3 : ℝ≥0∞).toReal - 1) = 2 - 2 / P.toReal := by
  rw [toReal_four_thirds]
  exact h.scaling

end Admissible

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ q)] [Fact (1 ≤ P)]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

lemma eLpNorm_le_ofReal_of_lintegral_rpow {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g) {c : ℝ}
    (hc : 0 ≤ c) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (h : ∫⁻ t, g t ^ p.toReal ≤ ENNReal.ofReal (c ^ p.toReal)) :
    eLpNorm g p volume ≤ ENNReal.ofReal c := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ t, g t ^ p.toReal) ^ (1 / p.toReal) ≤
        ENNReal.ofReal (c ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal c := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hc,
          mul_one_div_cancel hpr.ne', Real.rpow_one]

lemma measurable_eLpNorm_comp {U : ℝ → L2E} (hU : Continuous U) (s : ℝ≥0∞) :
    Measurable fun t => eLpNorm (U t) s volume :=
  ((lowerSemicontinuous_eLpNorm s).comp hU).measurable

namespace Admissible

variable (h : Admissible E q P)
include h

omit [Fact (1 ≤ q)] [Fact (1 ≤ P)] in
/-- The homogeneous Strichartz estimate `‖e^{itΔ}u₀‖_{L^q_t L⁴_x} ≤ C‖u₀‖₂`. -/
lemma eLpNorm_schrodinger_le (u₀ : L2E) :
    eLpNorm (fun t => eLpNorm (schrodinger t u₀) 4 volume) q volume ≤
      ENNReal.ofReal (adjointConstReal P.toReal * ‖u₀‖) := by
  refine eLpNorm_le_ofReal_of_lintegral_rpow
    (measurable_eLpNorm_comp (continuous_schrodinger u₀) 4).aemeasurable
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) h.q_ne_zero h.q_ne_top ?_
  have h' := lintegral_eLpNorm_schrodinger_rpow_le (ρ := 4 / 3) (r := 4)
    (by rw [Real.holderConjugate_iff]; norm_num) (by norm_num) (by norm_num) h.holderConjugate
    h.one_lt h.lt_two h.scaling u₀
  rwa [ENNReal.ofReal_ofNat] at h'

omit [Fact (1 ≤ q)] in
/-- The retarded Strichartz estimate
`‖∫_{s<t} e^{i(t-s)Δ}F(s) ds‖_{L^q_t L⁴_x} ≤ K‖F‖_{L^P_t L^{4/3}_x}`. -/
lemma eLpNorm_duhamel_le (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    eLpNorm (fun t => eLpNorm (duhamel (4 / 3) P t F) 4 volume) q volume ≤
      ENNReal.ofReal (retardedConst q.toReal P.toReal * ‖F‖) := by
  refine eLpNorm_le_ofReal_of_lintegral_rpow
    (measurable_eLpNorm_comp (continuous_duhamel h.P_ne_top F) 4).aemeasurable
    (mul_nonneg h.retardedConst_nonneg (norm_nonneg _)) h.q_ne_zero h.q_ne_top ?_
  have h' := lintegral_eLpNorm_duhamel_rpow_le (r := 4) holderConjugate_four_thirds
    (by rw [toReal_four_thirds]; norm_num) (by rw [toReal_four_thirds]; norm_num)
    h.holderConjugate h.one_lt h.lt_two h.scaling' F
  rwa [ENNReal.ofReal_ofNat] at h'

omit [Fact (1 ≤ q)] in
/-- The energy estimate `‖∫_{s<t} e^{i(t-s)Δ}F(s) ds‖₂ ≤ C‖F‖_{L^P_t L^{4/3}_x}`. -/
lemma norm_duhamel_le (t : ℝ)
    (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    ‖duhamel (4 / 3) P t F‖ ≤ adjointConstReal P.toReal * ‖F‖ :=
  Strichartz.norm_duhamel_le (4 / 3) P (by rw [toReal_four_thirds]; norm_num)
    (by rw [toReal_four_thirds]; norm_num) h.one_lt h.lt_two h.scaling' t F

end Admissible

/-- The curve `e^{itΔ}a + ∫_{s<t} e^{i(t-s)Δ}F(s) ds` in `L²`. -/
def curveOf (a : L2E) (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ))
    (t : ℝ) : L2E :=
  schrodinger t a + duhamel (4 / 3) P t F

lemma continuous_curveOf (hP : P ≠ ⊤) (a : L2E)
    (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    Continuous (curveOf a F) :=
  (continuous_schrodinger a).add (continuous_duhamel hP F)

lemma curveOf_sub (a b : L2E) (F G : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ))
    (t : ℝ) : curveOf a F t - curveOf b G t = curveOf (a - b) (F - G) t := by
  simp only [curveOf, duhamel, map_sub]
  abel

namespace Admissible

variable (h : Admissible E q P)
include h

omit [Fact (1 ≤ q)] in
lemma norm_curveOf_le (a : L2E)
    (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) (t : ℝ) :
    ‖curveOf a F t‖ ≤ ‖a‖ + adjointConstReal P.toReal * ‖F‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_schrodinger t a).le (h.norm_duhamel_le t F))

lemma eLpNorm_curveOf_le (a : L2E)
    (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    eLpNorm (fun t => eLpNorm (curveOf a F t) 4 volume) q volume ≤
      ENNReal.ofReal (adjointConstReal P.toReal * ‖a‖) +
        ENNReal.ofReal (retardedConst q.toReal P.toReal * ‖F‖) := by
  set f : ℝ → ℝ≥0∞ := fun t => eLpNorm (schrodinger t a) 4 volume
  set g : ℝ → ℝ≥0∞ := fun t => eLpNorm (duhamel (4 / 3) P t F) 4 volume
  have hpt : ∀ t, ‖eLpNorm (curveOf a F t) 4 volume‖ₑ ≤ ‖(f + g) t‖ₑ := fun t => by
    rw [eNorm_eq_self, eNorm_eq_self, curveOf, eLpNorm_congr_ae (Lp.coeFn_add _ _)]
    exact eLpNorm_add_le (by norm_num)
  calc eLpNorm (fun t => eLpNorm (curveOf a F t) 4 volume) q volume ≤ eLpNorm (f + g) q volume :=
        eLpNorm_mono_eNorm ((measurable_eLpNorm_comp (continuous_curveOf h.P_ne_top a F)
          4).aemeasurable.aestronglyMeasurable) hpt
    _ ≤ eLpNorm f q volume + eLpNorm g q volume := eLpNorm_add_le Fact.out
    _ ≤ _ := add_le_add (h.eLpNorm_schrodinger_le a) (h.eLpNorm_duhamel_le F)

lemma eLpNorm_liftLp_curveOf_le (a : L2E)
    (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    eLpNorm (fun t => liftLp 4 (curveOf a F t)) q volume ≤
      ENNReal.ofReal (adjointConstReal P.toReal * ‖a‖) +
        ENNReal.ofReal (retardedConst q.toReal P.toReal * ‖F‖) := by
  refine (eLpNorm_mono_eNorm (stronglyMeasurable_liftLp (by norm_num)
    (continuous_curveOf h.P_ne_top a F)).aestronglyMeasurable fun t => ?_).trans
      (h.eLpNorm_curveOf_le a F)
  rw [eNorm_eq_self]
  exact enorm_liftLp_le _

lemma memLp_flowOf (T : ℝ) (a : L2E)
    (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    MemLp ((Icc 0 T).indicator fun t => liftLp 4 (curveOf a F t)) q volume :=
  (eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet).trans_lt
    ((h.eLpNorm_liftLp_curveOf_le a F).trans_lt (by finiteness))

end Admissible

/-- The Duhamel map `1_{[0,T]}(t)(e^{itΔ}a + ∫_{s<t} e^{i(t-s)Δ}F(s) ds)` into `L^q_t L⁴_x`. -/
def flowOf (h : Admissible E q P) (T : ℝ) (a : L2E)
    (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    Lp (Lp ℂ 4 (volume : Measure E)) q (volume : Measure ℝ) :=
  (h.memLp_flowOf T a F).toLp _

namespace Admissible

variable (h : Admissible E q P)

lemma coeFn_flowOf (T : ℝ) (a : L2E)
    (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    ⇑(flowOf h T a F) =ᵐ[volume] (Icc 0 T).indicator fun t => liftLp 4 (curveOf a F t) :=
  MemLp.coeFn_toLp _

/-- The Duhamel map is bounded by `C‖a‖₂ + K‖F‖`. -/
lemma norm_flowOf_le (T : ℝ) (a : L2E)
    (F : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    ‖flowOf h T a F‖ ≤ adjointConstReal P.toReal * ‖a‖ +
      retardedConst q.toReal P.toReal * ‖F‖ := by
  have := h.retardedConst_nonneg
  have : 0 ≤ adjointConstReal P.toReal := Real.sqrt_nonneg _
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [Lp.eNorm_def, eLpNorm_congr_ae (h.coeFn_flowOf T a F), ENNReal.ofReal_add (by positivity)
    (by positivity)]
  exact (eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet).trans
    (h.eLpNorm_liftLp_curveOf_le a F)

/-- The Duhamel map is Lipschitz: `‖Φ(a, F) - Φ(b, G)‖ ≤ C‖a - b‖₂ + K‖F - G‖`. -/
lemma norm_flowOf_sub_le (T : ℝ) (a b : L2E)
    (F G : Lp (Lp ℂ (4 / 3) (volume : Measure E)) P (volume : Measure ℝ)) :
    ‖flowOf h T a F - flowOf h T b G‖ ≤ adjointConstReal P.toReal * ‖a - b‖ +
      retardedConst q.toReal P.toReal * ‖F - G‖ := by
  have hae : ⇑(flowOf h T a F - flowOf h T b G) =ᵐ[volume] (Icc 0 T).indicator
      fun t => liftLp 4 (curveOf a F t) - liftLp 4 (curveOf b G t) := by
    filter_upwards [Lp.coeFn_sub (flowOf h T a F) (flowOf h T b G), h.coeFn_flowOf T a F,
      h.coeFn_flowOf T b G] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases ht : t ∈ Icc 0 T
    · simp only [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, sub_zero]
  have hpt : ∀ t, ‖liftLp 4 (curveOf a F t) - liftLp 4 (curveOf b G t)‖ₑ ≤
      ‖eLpNorm (curveOf (a - b) (F - G) t) 4 volume‖ₑ := fun t => by
    rw [eNorm_eq_self, ← curveOf_sub]
    exact enorm_liftLp_sub_le _ _
  have := h.retardedConst_nonneg
  have : 0 ≤ adjointConstReal P.toReal := Real.sqrt_nonneg _
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [Lp.eNorm_def, eLpNorm_congr_ae hae, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet).trans
    ((eLpNorm_mono_eNorm ((stronglyMeasurable_liftLp (by norm_num)
      (continuous_curveOf h.P_ne_top a F)).sub (stronglyMeasurable_liftLp (by norm_num)
        (continuous_curveOf h.P_ne_top b G))).aestronglyMeasurable hpt).trans ?_)
  exact h.eLpNorm_curveOf_le _ _

end Admissible

/-- **Banach's fixed point theorem on a closed set.** A self-map of a nonempty closed subset of a
complete metric space that halves distances there has a unique fixed point in it. -/
theorem existsUnique_fixedPoint_of_half {X : Type*} [MetricSpace X] [CompleteSpace X]
    {s : Set X} (hs : IsClosed s) {x₀ : X} (hx₀ : x₀ ∈ s) {f : X → X} (hf : MapsTo f s s)
    (hd : ∀ {u w}, u ∈ s → w ∈ s → dist (f u) (f w) ≤ 1 / 2 * dist u w) :
    ∃! u, u ∈ s ∧ f u = u := by
  have hc : ContractingWith (1 / 2 : NNReal) (hf.restrict f s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    exact hd x.2 y.2
  obtain ⟨u, hu, hfix, -⟩ := hc.exists_fixedPoint' hs.isComplete hf hx₀ (edist_ne_top _ _)
  refine ⟨u, ⟨hu, hfix⟩, fun w ⟨hw, hwfix⟩ => ?_⟩
  have h := hd hw hu
  rw [hwfix, hfix] at h
  exact dist_le_zero.1 (by linarith [dist_nonneg (x := w) (y := u)])

end AdmissiblePair

/-! ## G. The cubic Duhamel map on the line -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [hE : Fact (Module.finrank ℝ E = 1)]

local notation "Y" => Lp (Lp ℂ 4 (volume : Measure E)) 8 (volume : Measure ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hE in
/-- The pair `(8, 4)` with dual exponents `(8/7, 4/3)` is admissible on the line. -/
lemma admissible : Admissible E 8 (8 / 7) where
  one_lt := by norm_num [ENNReal.toReal_div]
  lt_two := by norm_num [ENNReal.toReal_div]
  holderConjugate := by norm_num [ENNReal.toReal_div, Real.holderConjugate_iff]
  scaling := by rw [hE.out]; norm_num [ENNReal.toReal_div]

/-- The constant of the homogeneous estimate `L²_x → L⁸_t L⁴_x`. -/
abbrev freeConst : ℝ := adjointConstReal (8 / 7 : ℝ≥0∞).toReal

/-- The constant of the retarded estimate `L^{8/7}_t L^{4/3}_x → L⁸_t L⁴_x`. -/
abbrev duhamelConst : ℝ := retardedConst (8 : ℝ≥0∞).toReal (8 / 7 : ℝ≥0∞).toReal

lemma freeConst_nonneg : 0 ≤ freeConst := Real.sqrt_nonneg _

lemma duhamelConst_nonneg : 0 ≤ duhamelConst :=
  div_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by norm_num [ENNReal.toReal_div])))

variable (κ : ℂ) (u₀ : Lp ℂ 2 (volume : Measure E)) (T : ℝ)

include hE in
/-- The Duhamel map `u ↦ 1_{[0,T]}(t) (e^{itΔ}u₀ + κ∫_0^t e^{i(t-s)Δ}|u|²u(s) ds)` on
`L⁸_t L⁴_x`. Its fixed points are the solutions of the cubic Schrödinger equation
`i∂ₜu = -Δu + iκ|u|²u` on `[0, T]` in Duhamel form. -/
def flow (u : Y) : Y := flowOf admissible T u₀ (κ • cubeT T u)

variable {T}

/-- The Duhamel map sends the ball of radius `R` into the ball of radius
`C‖u₀‖ + K|κ|√T R³`. -/
lemma norm_flow_le (hT : 0 ≤ T) (u : Y) :
    ‖flow κ u₀ T u‖ ≤ freeConst * ‖u₀‖ + duhamelConst * ‖κ‖ * Real.sqrt T * ‖u‖ ^ 3 := by
  have hK := duhamelConst_nonneg
  refine (admissible.norm_flowOf_le T u₀ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul]
  calc duhamelConst * (‖κ‖ * ‖cubeT T u‖) ≤ duhamelConst * (‖κ‖ * (‖u‖ ^ 3 * Real.sqrt T)) := by
        gcongr
        exact norm_cubeT_le hT u
    _ = _ := by ring

/-- The Duhamel map is Lipschitz on balls with constant `2K|κ|√T(‖u‖² + ‖w‖²)`. -/
lemma norm_flow_sub_le (hT : 0 ≤ T) (u w : Y) :
    ‖flow κ u₀ T u - flow κ u₀ T w‖ ≤
      2 * duhamelConst * ‖κ‖ * Real.sqrt T * (‖u‖ ^ 2 + ‖w‖ ^ 2) * ‖u - w‖ := by
  have hK := duhamelConst_nonneg
  refine (admissible.norm_flowOf_sub_le T u₀ u₀ _ _).trans ?_
  rw [sub_self, norm_zero, mul_zero, zero_add, ← smul_sub, norm_smul]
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
  have hR0 : 0 ≤ radius ‖u₀‖ := by
    have := freeConst_nonneg
    rw [radius]
    positivity
  exact existsUnique_fixedPoint_of_half Metric.isClosed_closedBall
    (Metric.mem_closedBall_self hR0) (mapsTo_flow κ u₀) (dist_flow_le κ u₀)

end WellPosedness

end CubicSchrodinger
