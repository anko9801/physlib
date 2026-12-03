/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.StrichartzHomogeneous
public import PhyslibAlpha.Mathematics.Fourier.StrichartzInhomogeneous

/-!
# The retarded Strichartz estimate

For an admissible pair `(q, r)` with dual exponents `(P, ρ)`, the retarded Duhamel term
`∫_{s<t} e^{i(t-s)Δ} F(s) ds` maps `L^P_t L^ρ_x` into `L^q_t L^r_x`. This is the
`L^q_t L^r_x` part of the inhomogeneous Strichartz estimate.

## i. Overview

The non-retarded operator `F ↦ e^{itΔ} T*F` is bounded from `L^P L^ρ` to `L^q L^r` by the dual
and the homogeneous estimates. The truncation `s < t` is handled by the Christ–Kiselev lemma,
which needs `P < q`.

Let `m(t) = ∫_{-∞}^t ‖F(s)‖^P ds` be the mass of `F` before `t`, and `M = ‖F‖^P`. The mass
function is continuous and pushes `‖F‖^P ds` forward to Lebesgue measure on `[0, M]`. Up to a
null set the past `(-∞, t)` is `{m < m(t)}`, and the binary expansion of `m(t)/M` splits it into
dyadic cells: at each generation `n` whose binary digit is `1`, the left sibling of the cell
containing `m(t)` contributes. At generation `n` the Duhamel term is a sum over `2ⁿ` cells of
`1_J(t) e^{itΔ} T*(1_I F)` with disjoint `J` and `‖1_I F‖^P ≤ M/2ⁿ`, so its `L^q L^r` norm is at
most `C² 2^{n/q} (M/2ⁿ)^{1/P}`. Since `1/q < 1/P` these sum geometrically. The partial sums
converge in `L²` for each `t`, and lower semicontinuity of the `L^r` norm, Fatou's lemma and
Minkowski's inequality give the bound.

## ii. Key results

- `Strichartz.lintegral_eLpNorm_duhamel_rpow_le` : the retarded Strichartz estimate
  `∫ ‖∫_{s<t} e^{i(t-s)Δ} F(s) ds‖_{L^r}^q dt ≤ (K‖F‖_{L^P L^ρ})^q`.
- `Strichartz.mass_preimage_Iio` : the mass function pushes the mass forward to Lebesgue measure.
- `Strichartz.restrictLp_dyadic` : the dyadic decomposition of the past.

## iii. Table of contents

- A. Restrictions and the mass measure
- B. The mass function
- C. Dyadic cells
- D. The dyadic decomposition of the past
- E. Lower semicontinuity of the `L^r` norm
- F. The generations of the Duhamel term
- G. The retarded Strichartz estimate

## iv. References

* M. Christ, A. Kiselev, *Maximal functions associated to filtrations*, J. Funct. Anal. 179
  (2001).
* T. Tao, *Nonlinear Dispersive Equations*, CBMS 106, AMS (2006), Lemma 2.4.
-/

@[expose] public noncomputable section

namespace Strichartz

open MeasureTheory Set Filter Topology Dispersive
open scoped ENNReal

/-! ## A. Restrictions and the mass measure -/

section Mass

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma restrictLp_congr {A B : Set ℝ} (h : A = B) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (F : Lp X p (volume : Measure ℝ)) : restrictLp A hA F = restrictLp B hB F := by
  subst h; rfl

lemma restrictLp_union {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (F : Lp X p (volume : Measure ℝ)) :
    restrictLp (A ∪ B) (hA.union hB) F = restrictLp A hA F + restrictLp B hB F := by
  simp only [restrictLp_apply]
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply, indicator_union_of_disjoint hAB]

omit [NormedSpace ℂ X] [Fact (1 ≤ p)] in
lemma one_le_toReal (hp : p ≠ ⊤) [Fact (1 ≤ p)] : 1 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)

/-- The mass measure `‖F(s)‖^p ds` of `F ∈ L^p(ℝ; X)`. -/
abbrev mass (F : Lp X p (volume : Measure ℝ)) : Measure ℝ :=
  volume.withDensity fun s => ‖F s‖ₑ ^ p.toReal

omit [NormedSpace ℂ X] [Fact (1 ≤ p)] in
lemma mass_apply (F : Lp X p (volume : Measure ℝ)) {A : Set ℝ} (hA : MeasurableSet A) :
    mass F A = ∫⁻ s in A, ‖F s‖ₑ ^ p.toReal :=
  withDensity_apply _ hA

lemma enorm_restrictLp (hp : p ≠ ⊤) {A : Set ℝ} (hA : MeasurableSet A)
    (F : Lp X p (volume : Measure ℝ)) :
    ‖restrictLp A hA F‖ₑ = mass F A ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [restrictLp_apply, Lp.eNorm_toLp,
    eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable F).restrict,
    mass_apply F hA]

omit [NormedSpace ℂ X] in
lemma enorm_eq_mass (hp : p ≠ ⊤) (F : Lp X p (volume : Measure ℝ)) :
    ‖F‖ₑ = mass F univ ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable F),
    mass_apply F MeasurableSet.univ,
    Measure.restrict_univ]

omit [NormedSpace ℂ X] in
lemma mass_univ_ne_top (hp : p ≠ ⊤) (F : Lp X p (volume : Measure ℝ)) : mass F univ ≠ ⊤ := by
  have h : ‖F‖ₑ ≠ ⊤ := eNorm_ne_top
  rw [enorm_eq_mass hp] at h
  have hp1 : 0 < 1 / p.toReal := by have := one_le_toReal hp (p := p); positivity
  exact ((ENNReal.rpow_lt_top_iff_of_pos hp1).1 h.lt_top).ne

omit [NormedSpace ℂ X] in
lemma isFiniteMeasure_mass (hp : p ≠ ⊤) (F : Lp X p (volume : Measure ℝ)) :
    IsFiniteMeasure (mass F) :=
  ⟨(mass_univ_ne_top hp F).lt_top⟩

lemma restrictLp_eq_zero_of_mass (hp : p ≠ ⊤) {A : Set ℝ} (hA : MeasurableSet A)
    (F : Lp X p (volume : Measure ℝ)) (h : mass F A = 0) : restrictLp A hA F = 0 := by
  have hp1 : 0 < 1 / p.toReal := by have := one_le_toReal hp (p := p); positivity
  rw [← eNorm_eq_zero, enorm_restrictLp hp, h, ENNReal.zero_rpow_of_pos hp1]

lemma norm_restrictLp (hp : p ≠ ⊤) {A : Set ℝ} (hA : MeasurableSet A)
    (F : Lp X p (volume : Measure ℝ)) :
    ‖restrictLp A hA F‖ = (mass F A).toReal ^ (1 / p.toReal) := by
  rw [← toReal_eNorm, enorm_restrictLp hp, ENNReal.toReal_rpow]

end Mass

/-! ## B. The mass function -/

section MassFun

variable {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : p ≠ ⊤) (F : Lp X p (volume : Measure ℝ))

/-- The mass of `F` before time `t`. -/
def massFun (t : ℝ) : ℝ := (mass F (Iio t)).toReal

/-- The total mass `‖F‖^p`. -/
def totalMass : ℝ := (mass F univ).toReal

omit [Fact (1 ≤ p)] in
lemma massFun_nonneg (t : ℝ) : 0 ≤ massFun F t := ENNReal.toReal_nonneg

include hp in
lemma mass_Iio (t : ℝ) : mass F (Iio t) = ENNReal.ofReal (massFun F t) := by
  have := isFiniteMeasure_mass hp F
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

include hp in
lemma mass_univ : mass F univ = ENNReal.ofReal (totalMass F) :=
  (ENNReal.ofReal_toReal (mass_univ_ne_top hp F)).symm

include hp in
lemma massFun_le_totalMass (t : ℝ) : massFun F t ≤ totalMass F :=
  ENNReal.toReal_mono (mass_univ_ne_top hp F) (measure_mono (subset_univ _))

include hp in
lemma massFun_sub {s t : ℝ} (hst : s ≤ t) :
    massFun F t - massFun F s = (mass F (Ico s t)).toReal := by
  have := isFiniteMeasure_mass hp F
  have hd : Disjoint (Iio s) (Ico s t) := disjoint_left.2 fun x h1 h2 => (not_le.2 h1) h2.1
  rw [massFun, massFun, ← Iio_union_Ico_eq_Iio hst, measure_union hd measurableSet_Ico,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), add_sub_cancel_left]

include hp in
lemma monotone_massFun : Monotone (massFun F) := fun s t hst => by
  have := massFun_sub hp F hst
  linarith [show 0 ≤ (mass F (Ico s t)).toReal from ENNReal.toReal_nonneg]

include hp in
lemma abs_massFun_sub_le {s t δ : ℝ} (h : |s - t| ≤ δ) :
    |massFun F s - massFun F t| ≤ (mass F (Icc (t - δ) (t + δ))).toReal := by
  have := isFiniteMeasure_mass hp F
  rw [abs_le] at h
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [monotone_massFun hp F hst]),
      massFun_sub hp F hst]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · rw [abs_of_nonneg (by linarith [monotone_massFun hp F hst]), massFun_sub hp F hst]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

include hp in
lemma continuous_massFun : Continuous (massFun F) := by
  have := isFiniteMeasure_mass hp F
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.eventually_nhds_iff.1
    ((tendsto_measure_Icc (mass F) t).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))
  refine ⟨δ / 2, by positivity, fun s hs => ?_⟩
  have hI : mass F (Icc (t - δ / 2) (t + δ / 2)) < ENNReal.ofReal ε :=
    hδε (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  rw [Real.dist_eq] at hs ⊢
  exact (abs_massFun_sub_le hp F hs.le).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hI)

include hp in
lemma exists_massFun_lt {y : ℝ} (hy : 0 < y) : ∃ s, massFun F s < y := by
  have := isFiniteMeasure_mass hp F
  have h := tendsto_measure_iInter_atBot (μ := mass F) (s := fun x : ℝ => Iio x)
    (fun _ => measurableSet_Iio.nullMeasurableSet) (fun _ _ h => Iio_subset_Iio h)
    ⟨0, measure_ne_top _ _⟩
  rw [show (⋂ x : ℝ, Iio x) = ∅ from
    eq_empty_of_forall_notMem fun s hs => lt_irrefl s (mem_iInter.1 hs s), measure_empty] at h
  obtain ⟨s, hs⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hy))).exists
  exact ⟨s, ENNReal.toReal_lt_of_lt_ofReal hs⟩

include hp in
lemma totalMass_le_of_forall {y : ℝ} (hy : 0 ≤ y) (h : ∀ s, massFun F s < y) :
    totalMass F ≤ y := by
  have ht := tendsto_measure_iUnion_atTop (μ := mass F) (s := fun x : ℝ => Iio x)
    (fun _ _ h => Iio_subset_Iio h)
  rw [iUnion_Iio] at ht
  refine ENNReal.toReal_le_of_le_ofReal hy (le_of_tendsto' ht fun x => ?_)
  show mass F (Iio x) ≤ _
  rw [mass_Iio hp F]
  exact ENNReal.ofReal_le_ofReal (h x).le

include hp in
/-- The mass function pushes the mass measure forward to Lebesgue measure on `[0, ‖F‖^p]`. -/
lemma mass_preimage_Iio {y : ℝ} (hy : 0 ≤ y) :
    mass F (massFun F ⁻¹' Iio y) = ENNReal.ofReal (min y (totalMass F)) := by
  set m := massFun F with hm
  have hcont := continuous_massFun hp F
  have hT0 : 0 ≤ totalMass F := ENNReal.toReal_nonneg
  set L := m ⁻¹' Iio y with hL
  rcases hy.eq_or_lt with rfl | hy
  · have : L = ∅ := eq_empty_of_forall_notMem fun s hs => not_lt.2 (massFun_nonneg F s) hs
    rw [this, measure_empty, min_eq_left hT0, ENNReal.ofReal_zero]
  have hne : L.Nonempty := exists_massFun_lt hp F hy
  by_cases hb : BddAbove L
  · set c := sSup L with hc
    have hlub := isLUB_csSup hne hb
    have hopen : IsOpen L := isOpen_Iio.preimage hcont
    have hcL : c ∉ L := by
      intro hcL
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen c hcL
      have : c + ε / 2 ∈ L := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith)
      linarith [le_csSup hb this]
    have hmc : m c ≤ y := by
      have h1 : c ∈ closure L := hlub.mem_closure hne
      have h2 := hcont.closure_preimage_subset (Iio y) h1
      rwa [closure_Iio, mem_preimage, mem_Iic] at h2
    have hmc' : m c = y := le_antisymm hmc (not_lt.1 hcL)
    have hLc : L = Iio c := by
      ext s
      constructor
      · intro hs
        exact lt_of_le_of_ne (le_csSup hb hs) fun h => hcL (h ▸ hs)
      · intro hs
        obtain ⟨l, hl, hsl⟩ := exists_lt_of_lt_csSup hne hs
        exact lt_of_le_of_lt (monotone_massFun hp F hsl.le) hl
    rw [hLc, mass_Iio hp F, show massFun F c = y from hmc',
      min_eq_left (hmc' ▸ massFun_le_totalMass hp F c)]
  · have hLu : L = univ := by
      refine eq_univ_of_forall fun s => ?_
      obtain ⟨l, hl, hsl⟩ := not_bddAbove_iff.1 hb s
      exact lt_of_le_of_lt (monotone_massFun hp F hsl.le) hl
    have hT : totalMass F ≤ y := totalMass_le_of_forall hp F hy.le fun s => by
      have : s ∈ L := hLu ▸ mem_univ s
      exact this
    rw [hLu, min_eq_right hT, mass_univ hp F]

include hp in
lemma mass_preimage_Ico_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    mass F (massFun F ⁻¹' Ico a b) ≤ ENNReal.ofReal (b - a) := by
  have := isFiniteMeasure_mass hp F
  have hm := (continuous_massFun hp F).measurable
  have hsub : massFun F ⁻¹' Iio a ⊆ massFun F ⁻¹' Iio b := fun s hs => lt_of_lt_of_le hs hab
  have hset : massFun F ⁻¹' Ico a b = massFun F ⁻¹' Iio b \ massFun F ⁻¹' Iio a := by
    ext s; simp [and_comm]
  rw [hset, measure_sdiff hsub (hm measurableSet_Iio).nullMeasurableSet (measure_ne_top _ _),
    mass_preimage_Iio hp F (ha.trans hab), mass_preimage_Iio hp F ha,
    ← ENNReal.ofReal_sub (min b (totalMass F))
      (le_min ha (show 0 ≤ totalMass F from ENNReal.toReal_nonneg))]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total b (totalMass F) with h | h
  · rw [min_eq_left h, min_eq_left (hab.trans h)]
  · rw [min_eq_right h]
    rcases le_total a (totalMass F) with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith

include hp in
/-- Restricting to the past `(-∞, t)` is the same as restricting to the times of smaller mass. -/
lemma restrictLp_Iio_eq [NormedSpace ℂ X] (t : ℝ) :
    restrictLp (Iio t) measurableSet_Iio F =
      restrictLp (massFun F ⁻¹' Iio (massFun F t))
        ((continuous_massFun hp F).measurable measurableSet_Iio) F := by
  have := isFiniteMeasure_mass hp F
  have hm := (continuous_massFun hp F).measurable
  set B := massFun F ⁻¹' Iio (massFun F t)
  have hB : MeasurableSet B := hm measurableSet_Iio
  have hBt : B ⊆ Iio t := fun s hs => by
    by_contra h
    exact (not_le.2 hs) (monotone_massFun hp F (not_lt.1 h))
  have hdiff : mass F (Iio t \ B) = 0 := by
    rw [measure_sdiff hBt hB.nullMeasurableSet (measure_ne_top _ _), mass_Iio hp F,
      mass_preimage_Iio hp F (massFun_nonneg F t),
      min_eq_left (massFun_le_totalMass hp F t), tsub_self]
  rw [restrictLp_congr (union_sdiff_cancel hBt).symm measurableSet_Iio
    (hB.union (measurableSet_Iio.diff hB)) F,
    restrictLp_union hB (measurableSet_Iio.diff hB) disjoint_sdiff_right F,
    restrictLp_eq_zero_of_mass hp _ F hdiff, add_zero]

end MassFun

/-! ## C. Dyadic cells -/

section Dyadic

variable {M : ℝ}

/-- The index of the dyadic cell of generation `n` of `[0, M)` containing `y`. -/
def dyadicIndex (M : ℝ) (n : ℕ) (y : ℝ) : ℕ := ⌊y * 2 ^ n / M⌋₊

/-- The `k`-th dyadic cell `[kM/2ⁿ, (k+1)M/2ⁿ)` of generation `n`. -/
def dyadicCell (M : ℝ) (n k : ℕ) : Set ℝ := Ico (k * M / 2 ^ n) ((k + 1) * M / 2 ^ n)

lemma mem_dyadicCell_iff (hM : 0 < M) {y : ℝ} (hy : 0 ≤ y) (n k : ℕ) :
    y ∈ dyadicCell M n k ↔ dyadicIndex M n y = k := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [dyadicCell, mem_Ico, dyadicIndex, Nat.floor_eq_iff (by positivity), div_le_iff₀ h2,
    lt_div_iff₀ h2, le_div_iff₀ hM, div_lt_iff₀ hM]

lemma dyadicIndex_mem (hM : 0 < M) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    y ∈ dyadicCell M n (dyadicIndex M n y) :=
  (mem_dyadicCell_iff hM hy n _).2 rfl

lemma dyadicIndex_le (hM : 0 < M) {y : ℝ} (hyM : y ≤ M) (n : ℕ) : dyadicIndex M n y ≤ 2 ^ n := by
  refine Nat.floor_le_of_le ?_
  rw [div_le_iff₀ hM]
  push_cast
  nlinarith [show (0 : ℝ) < 2 ^ n by positivity]

lemma dyadicIndex_succ (hM : 0 < M) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    dyadicIndex M (n + 1) y = 2 * dyadicIndex M n y ∨
      dyadicIndex M (n + 1) y = 2 * dyadicIndex M n y + 1 := by
  set x := y * 2 ^ n / M with hx
  have hx0 : 0 ≤ x := by positivity
  have h2x : y * 2 ^ (n + 1) / M = 2 * x := by rw [hx, pow_succ]; ring
  have hk := Nat.floor_le hx0
  have hk' := Nat.lt_floor_add_one x
  simp only [dyadicIndex, h2x, ← hx]
  rcases lt_or_ge x (⌊x⌋₊ + 1 / 2) with h | h
  · left
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor <;> linarith
  · right
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor <;> linarith

lemma dyadic_sub_lt (hM : 0 < M) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    dyadicIndex M n y * M / 2 ^ n ≤ y ∧ y - dyadicIndex M n y * M / 2 ^ n < M / 2 ^ n := by
  have h := dyadicIndex_mem hM hy n
  rw [dyadicCell, mem_Ico] at h
  refine ⟨h.1, ?_⟩
  have : ((dyadicIndex M n y : ℝ) + 1) * M / 2 ^ n =
      dyadicIndex M n y * M / 2 ^ n + M / 2 ^ n := by ring
  linarith [h.2]

end Dyadic

/-! ## D. The dyadic decomposition of the past -/

section Decomposition

open Finset

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : p ≠ ⊤) (F : Lp X p (volume : Measure ℝ)) {m : ℝ → ℝ} (hm : Measurable m)
  (hm0 : ∀ s, 0 ≤ m s) {M : ℝ} (hM : 0 < M)

include hp hm0 hM in
/-- Binary expansion: restricting to `{m < ⌊y2ᴺ/M⌋M/2ᴺ}` is the sum, over the generations
`n ≤ N` at which the binary digit of `y/M` is `1`, of the restrictions to the left sibling cell. -/
lemma restrictLp_dyadic {y : ℝ} (hy : 0 ≤ y) (hyM : y ≤ M) (N : ℕ) :
    restrictLp (m ⁻¹' Iio (dyadicIndex M N y * M / 2 ^ N)) (hm measurableSet_Iio) F =
      ∑ n ∈ range (N + 1), if Odd (dyadicIndex M n y) then
        restrictLp (m ⁻¹' dyadicCell M n (dyadicIndex M n y - 1)) (hm measurableSet_Ico) F
        else 0 := by
  induction N with
  | zero =>
    rw [sum_range_one]
    have hle := dyadicIndex_le hM hyM 0
    rw [pow_zero] at hle
    interval_cases h : dyadicIndex M 0 y
    · simp only [show ¬Odd 0 by decide, ↓reduceIte]
      refine restrictLp_eq_zero_of_mass hp _ F ?_
      rw [show m ⁻¹' Iio (((0 : ℕ) : ℝ) * M / 2 ^ 0) = ∅ by
        ext s; simp [not_lt.2 (hm0 s)], measure_empty]
    · simp only [show Odd 1 by decide, ↓reduceIte]
      refine restrictLp_congr ?_ _ _ F
      ext s
      simp [dyadicCell, hm0 s]
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    rcases dyadicIndex_succ hM hy N with h | h
    · simp only [h, show ¬Odd (2 * dyadicIndex M N y) from
        Nat.not_odd_iff_even.2 (even_two_mul _), ↓reduceIte, add_zero]
      refine restrictLp_congr ?_ _ _ F
      rw [pow_succ]
      push_cast
      congr 2
      field_simp
    · simp only [show Odd (dyadicIndex M (N + 1) y) from h ▸ odd_two_mul_add_one _,
        ↓reduceIte]
      have ha : (dyadicIndex M (N + 1) y : ℝ) * M / 2 ^ (N + 1) =
          dyadicIndex M N y * M / 2 ^ N + M / 2 ^ (N + 1) := by
        rw [h, pow_succ]; push_cast; field_simp
      have hcell : dyadicCell M (N + 1) (dyadicIndex M (N + 1) y - 1) =
          Ico (dyadicIndex M N y * M / 2 ^ N) (dyadicIndex M (N + 1) y * M / 2 ^ (N + 1)) := by
        rw [dyadicCell, ha, h, Nat.add_sub_cancel, pow_succ]
        push_cast
        congr 1
        · field_simp
        · field_simp
      have hlo : dyadicIndex M N y * M / 2 ^ N ≤ dyadicIndex M (N + 1) y * M / 2 ^ (N + 1) := by
        rw [ha]; linarith [show 0 < M / 2 ^ (N + 1) by positivity]
      rw [restrictLp_congr (congrArg (m ⁻¹' ·) hcell) _ (hm measurableSet_Ico) F,
        ← restrictLp_union (hm measurableSet_Iio) (hm measurableSet_Ico)
          (disjoint_left.2 fun s h1 h2 => (not_le.2 h1) h2.1)]
      refine restrictLp_congr ?_ _ _ F
      rw [← Set.preimage_union, Iio_union_Ico_eq_Iio hlo]

end Decomposition

/-! ## E. Lower semicontinuity of the `L^r` norm -/

section Semicontinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

/-- The `L^s` norm is lower semicontinuous on `L²`. -/
lemma lowerSemicontinuous_eLpNorm (s : ℝ≥0∞) :
    LowerSemicontinuous fun v : L2E => eLpNorm v s volume := by
  intro v c hc
  by_contra h
  rw [Filter.not_eventually] at h
  obtain ⟨u, hu, hle⟩ := exists_seq_forall_of_frequently h
  have := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun n => not_lt.1 (hle n))
    (tendstoInMeasure_of_tendsto_Lp hu) fun n => Lp.aestronglyMeasurable _
  exact absurd hc (not_lt.2 this)

lemma measurable_eLpNorm_schrodinger (w : L2E) (s : ℝ≥0∞) (q : ℝ) :
    Measurable fun t => eLpNorm (schrodinger t w) s volume ^ q :=
  ((lowerSemicontinuous_eLpNorm s).comp (continuous_schrodinger w)).measurable.pow_const q

lemma eLpNorm_coe_sum_le {ι : Type*} (S : Finset ι) (x : ι → L2E) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    eLpNorm (⇑(∑ i ∈ S, x i)) s volume ≤ ∑ i ∈ S, eLpNorm (x i) s volume := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume),
      eLpNorm_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc eLpNorm (⇑(x i + ∑ j ∈ S, x j)) s volume
        = eLpNorm (⇑(x i) + ⇑(∑ j ∈ S, x j)) s volume := eLpNorm_congr_ae (Lp.coeFn_add _ _)
      _ ≤ _ := eLpNorm_add_le hs
      _ ≤ _ := add_le_add le_rfl ih

end Semicontinuity

/-! ## F. The generations of the Duhamel term -/

section Generations

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Classical in
/-- Restriction to a time set, extended by `0` to non-measurable sets. -/
def restrictSet (A : Set ℝ) (F : Lp X p (volume : Measure ℝ)) : Lp X p (volume : Measure ℝ) :=
  if h : MeasurableSet A then restrictLp A h F else 0

lemma restrictSet_eq {A : Set ℝ} (h : MeasurableSet A) (F : Lp X p (volume : Measure ℝ)) :
    restrictSet A F = restrictLp A h F := by
  simp only [restrictSet, h, ↓reduceDIte]

variable (ρ P : ℝ≥0∞) [Fact (1 ≤ ρ)] [Fact (1 ≤ P)]

/-- The part of the Duhamel term at time `t` coming from generation `n`: if the `n`-th binary
digit of the mass before `t` is `1`, the free evolution of the left sibling cell. -/
def duhamelLevel (F : Lp (Lp ℂ ρ (volume : Measure E)) P (volume : Measure ℝ)) (n : ℕ)
    (t : ℝ) : L2E :=
  if Odd (dyadicIndex (totalMass F) n (massFun F t)) then
    schrodinger t (adjoint ρ P (restrictSet (massFun F ⁻¹' dyadicCell (totalMass F) n
      (dyadicIndex (totalMass F) n (massFun F t) - 1)) F))
  else 0

variable {ρ P}

lemma sum_duhamelLevel (hP : P ≠ ⊤) (F : Lp (Lp ℂ ρ (volume : Measure E)) P (volume : Measure ℝ))
    (hM : 0 < totalMass F) (N : ℕ) (t : ℝ) :
    ∑ n ∈ range (N + 1), duhamelLevel ρ P F n t = schrodinger t (adjoint ρ P
      (restrictLp (massFun F ⁻¹' Iio (dyadicIndex (totalMass F) N (massFun F t) *
        totalMass F / 2 ^ N)) ((continuous_massFun hP F).measurable measurableSet_Iio) F)) := by
  have hm := (continuous_massFun hP F).measurable
  rw [restrictLp_dyadic hP F hm (massFun_nonneg F) hM (massFun_nonneg F t)
    (massFun_le_totalMass hP F t) N, map_sum, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [duhamelLevel]
  split_ifs
  · rw [restrictSet_eq (hm (show MeasurableSet (dyadicCell _ _ _) from measurableSet_Ico))]
  · rw [map_zero, map_zero]

variable (hρ1 : 1 < ρ.toReal) (hρ2 : ρ.toReal < 2) (hP1 : 1 < P.toReal) (hP2 : P.toReal < 2)
  (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ.toReal - 1) = 2 - 2 / P.toReal)

include hρ1 hρ2 hP1 hP2 hadm in
lemma norm_adjoint_restrictLp_le (hP : P ≠ ⊤)
    (F : Lp (Lp ℂ ρ (volume : Measure E)) P (volume : Measure ℝ)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ‖adjoint ρ P (restrictLp (massFun F ⁻¹' Ico a b)
      ((continuous_massFun hP F).measurable measurableSet_Ico) F)‖ ≤
      adjointConstReal P.toReal * (b - a) ^ (1 / P.toReal) := by
  refine (norm_adjoint_le ρ P hρ1 hρ2 hP1 hP2 hadm _).trans
    (mul_le_mul_of_nonneg_left ?_ (by unfold adjointConstReal; positivity))
  rw [norm_restrictLp hP]
  have := one_le_toReal hP (p := P)
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) (mass_preimage_Ico_le hP F ha hab)

include hρ1 hρ2 hP1 hP2 hadm in
lemma tendsto_sum_duhamelLevel (hP : P ≠ ⊤)
    (F : Lp (Lp ℂ ρ (volume : Measure E)) P (volume : Measure ℝ)) (hM : 0 < totalMass F)
    (t : ℝ) :
    Tendsto (fun N => ∑ n ∈ range (N + 1), duhamelLevel ρ P F n t) atTop
      (𝓝 (duhamel ρ P t F)) := by
  have hm := (continuous_massFun hP F).measurable
  set M := totalMass F
  set y := massFun F t
  have hP0 : 0 < 1 / P.toReal := by have := one_le_toReal hP (p := P); positivity
  have hbound : ∀ N : ℕ, ‖∑ n ∈ range (N + 1), duhamelLevel ρ P F n t - duhamel ρ P t F‖ ≤
      adjointConstReal P.toReal * (M / 2 ^ N) ^ (1 / P.toReal) := by
    intro N
    obtain ⟨h1, h2⟩ := dyadic_sub_lt hM (massFun_nonneg F t) N
    set a := (dyadicIndex M N y : ℝ) * M / 2 ^ N
    have ha : 0 ≤ a := by positivity
    have hsplit : restrictLp (massFun F ⁻¹' Iio y) (hm measurableSet_Iio) F =
        restrictLp (massFun F ⁻¹' Iio a) (hm measurableSet_Iio) F +
          restrictLp (massFun F ⁻¹' Ico a y) (hm measurableSet_Ico) F := by
      rw [← restrictLp_union (hm measurableSet_Iio) (hm measurableSet_Ico)
        (disjoint_left.2 fun s h1 h2 => (not_le.2 h1) h2.1)]
      refine restrictLp_congr ?_ _ _ F
      rw [← Set.preimage_union, Iio_union_Ico_eq_Iio h1]
    rw [sum_duhamelLevel hP F hM, duhamel, restrictLp_Iio_eq hP F t, hsplit, map_add, map_add,
      sub_add_cancel_left, norm_neg, norm_schrodinger]
    refine (norm_adjoint_restrictLp_le hρ1 hρ2 hP1 hP2 hadm hP F ha h1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) h2.le hP0.le)
        (by unfold adjointConstReal; positivity))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) hbound ?_
  have h0 : Tendsto (fun N : ℕ => M / 2 ^ N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul M
  have := (h0.rpow_const (Or.inr hP0.le)).const_mul (adjointConstReal P.toReal)
  rwa [Real.zero_rpow hP0.ne', mul_zero] at this

include hρ1 hρ2 hP1 hP2 hadm in
lemma norm_adjoint_restrictSet_cell_le (hP : P ≠ ⊤)
    (F : Lp (Lp ℂ ρ (volume : Measure E)) P (volume : Measure ℝ)) (hM : 0 < totalMass F)
    (n k : ℕ) :
    ‖adjoint ρ P (restrictSet (massFun F ⁻¹' dyadicCell (totalMass F) n k) F)‖ ≤
      adjointConstReal P.toReal * (totalMass F / 2 ^ n) ^ (1 / P.toReal) := by
  have hm := (continuous_massFun hP F).measurable
  rw [restrictSet_eq (hm (show MeasurableSet (dyadicCell _ _ _) from measurableSet_Ico))]
  have h := norm_adjoint_restrictLp_le hρ1 hρ2 hP1 hP2 hadm hP F
    (a := k * totalMass F / 2 ^ n) (b := (k + 1) * totalMass F / 2 ^ n) (by positivity)
    (by gcongr; linarith)
  rwa [show ((k : ℝ) + 1) * totalMass F / 2 ^ n - k * totalMass F / 2 ^ n =
    totalMass F / 2 ^ n by ring] at h

lemma eLpNorm_duhamelLevel_rpow (hP : P ≠ ⊤)
    (F : Lp (Lp ℂ ρ (volume : Measure E)) P (volume : Measure ℝ)) (hM : 0 < totalMass F)
    (s : ℝ≥0∞) {q : ℝ} (hq : 0 < q) (n : ℕ) (t : ℝ) :
    eLpNorm (duhamelLevel ρ P F n t) s volume ^ q =
      ∑ j ∈ range (2 ^ n), (massFun F ⁻¹' dyadicCell (totalMass F) n (2 * j + 1)).indicator
        (fun t => eLpNorm (schrodinger t (adjoint ρ P
          (restrictSet (massFun F ⁻¹' dyadicCell (totalMass F) n (2 * j)) F))) s volume ^ q) t := by
  have hmem : ∀ j, t ∈ massFun F ⁻¹' dyadicCell (totalMass F) n j ↔
      dyadicIndex (totalMass F) n (massFun F t) = j :=
    fun j => mem_dyadicCell_iff hM (massFun_nonneg F t) n j
  have hle := dyadicIndex_le hM (massFun_le_totalMass hP F t) n
  rw [duhamelLevel]
  by_cases hk : Odd (dyadicIndex (totalMass F) n (massFun F t))
  · obtain ⟨j0, hj0⟩ := hk
    have hj0lt : j0 < 2 ^ n := by omega
    simp only [show Odd (dyadicIndex (totalMass F) n (massFun F t)) from ⟨j0, hj0⟩, ↓reduceIte]
    rw [sum_eq_single j0
      (fun j _ hj => indicator_of_notMem (fun h => hj (by have := (hmem _).1 h; omega)) _)
      (fun h => absurd (mem_range.2 hj0lt) h), indicator_of_mem ((hmem _).2 hj0)]
    rw [show dyadicIndex (totalMass F) n (massFun F t) - 1 = 2 * j0 by omega]
  · simp only [hk, ↓reduceIte]
    rw [eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume), eLpNorm_zero,
      ENNReal.zero_rpow_of_pos hq]
    refine (sum_eq_zero fun j _ => indicator_of_notMem (fun h => hk ?_) _).symm
    exact ⟨j, (hmem _).1 h⟩

include hρ1 hρ2 hP1 hP2 hadm in
lemma lintegral_duhamelLevel_le (hP : P ≠ ⊤)
    (F : Lp (Lp ℂ ρ (volume : Measure E)) P (volume : Measure ℝ)) (hM : 0 < totalMass F)
    {r q : ℝ} (hρr : ρ.toReal.HolderConjugate r) (hqP : q.HolderConjugate P.toReal) (n : ℕ) :
    ∫⁻ t, eLpNorm (duhamelLevel ρ P F n t) (ENNReal.ofReal r) volume ^ q ≤
      2 ^ n * ENNReal.ofReal ((adjointConstReal P.toReal * (adjointConstReal P.toReal *
        (totalMass F / 2 ^ n) ^ (1 / P.toReal))) ^ q) := by
  have hq0 : 0 < q := by linarith [hqP.lt]
  have hm := (continuous_massFun hP F).measurable
  have hA0 : 0 ≤ adjointConstReal P.toReal := by unfold adjointConstReal; positivity
  simp_rw [eLpNorm_duhamelLevel_rpow hP F hM _ hq0 n]
  rw [lintegral_finsetSum _ fun j _ => (measurable_eLpNorm_schrodinger _ _ _).indicator
    (hm (show MeasurableSet (dyadicCell _ _ _) from measurableSet_Ico))]
  have hb : ∀ j ∈ range (2 ^ n),
      ∫⁻ t, (massFun F ⁻¹' dyadicCell (totalMass F) n (2 * j + 1)).indicator
      (fun t => eLpNorm (schrodinger t (adjoint ρ P
        (restrictSet (massFun F ⁻¹' dyadicCell (totalMass F) n (2 * j)) F)))
          (ENNReal.ofReal r) volume ^ q) t ≤
      ENNReal.ofReal ((adjointConstReal P.toReal * (adjointConstReal P.toReal *
        (totalMass F / 2 ^ n) ^ (1 / P.toReal))) ^ q) := by
    intro j _
    rw [lintegral_indicator (hm (show MeasurableSet (dyadicCell _ _ _) from measurableSet_Ico))]
    refine (setLIntegral_le_lintegral _ _).trans ((lintegral_eLpNorm_schrodinger_rpow_le hρr
      hρ1 hρ2 hqP hP1 hP2 hadm _).trans (ENNReal.ofReal_le_ofReal ?_))
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
      (norm_adjoint_restrictSet_cell_le hρ1 hρ2 hP1 hP2 hadm hP F hM n _) hA0) hq0.le
  refine (sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [card_range, nsmul_eq_mul]
  push_cast
  rfl

lemma lintegral_sum_rpow_le {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ t, (∑ i ∈ S, f i t) ^ q) ^ (1 / q) ≤ ∑ i ∈ S, (∫⁻ t, f i t ^ q) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  induction S using Finset.induction_on with
  | empty =>
    simp [hq0, ENNReal.zero_rpow_of_pos hq0]
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (ENNReal.lintegral_Lp_add_le (hf i).aemeasurable
      (Finset.measurable_sum S fun j _ => hf j).aemeasurable hq).trans (add_le_add le_rfl ih)

end Generations

/-! ## G. The retarded Strichartz estimate -/

section Retarded

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ρ P : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ P)]

/-- The constant `C² / (1 - 2^{1/q - 1/P})` of the retarded estimate, where `C` is the constant
of the dual estimate. -/
def retardedConst (q P : ℝ) : ℝ := adjointConstReal P ^ 2 / (1 - (2 : ℝ) ^ (1 / q - 1 / P))

private lemma geometric_level {A M q P : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hq : 0 < q) (n : ℕ) :
    (2 : ℝ) ^ n * (A * (A * (M / 2 ^ n) ^ (1 / P))) ^ q =
      (A ^ 2 * M ^ (1 / P) * ((2 : ℝ) ^ (1 / q - 1 / P)) ^ n) ^ q := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hX : 0 ≤ ((2 : ℝ) ^ n) ^ (-(1 / P)) := Real.rpow_nonneg (by positivity) _
  have e1 : ((2 : ℝ) ^ (1 / q - 1 / P)) ^ n =
      (2 : ℝ) ^ ((n : ℝ) / q) * ((2 : ℝ) ^ n) ^ (-(1 / P)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le, ← Real.rpow_natCast 2 n,
      ← Real.rpow_mul h2.le, ← Real.rpow_add h2]
    congr 1
    ring
  have e2 : (M / 2 ^ n) ^ (1 / P) = M ^ (1 / P) * ((2 : ℝ) ^ n) ^ (-(1 / P)) := by
    rw [Real.div_rpow hM (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
  rw [e1, e2, show A ^ 2 * M ^ (1 / P) * ((2 : ℝ) ^ ((n : ℝ) / q) * ((2 : ℝ) ^ n) ^ (-(1 / P))) =
      (2 : ℝ) ^ ((n : ℝ) / q) * (A * (A * (M ^ (1 / P) * ((2 : ℝ) ^ n) ^ (-(1 / P))))) by ring,
    Real.mul_rpow (by positivity)
      (mul_nonneg hA (mul_nonneg hA (mul_nonneg (Real.rpow_nonneg hM _) hX))),
    ← Real.rpow_mul h2.le, div_mul_cancel₀ _ hq.ne', Real.rpow_natCast]

/-- **The retarded Strichartz estimate** (Christ–Kiselev). For an admissible pair `(q, r)` with
dual exponents `(P, ρ)`, the retarded Duhamel term satisfies
`∫ ‖∫_{s<t} e^{i(t-s)Δ} F(s) ds‖_{L^r}^q dt ≤ (K‖F‖_{L^P_t L^ρ_x})^q`. -/
theorem lintegral_eLpNorm_duhamel_rpow_le {r q : ℝ} (hρr : ρ.toReal.HolderConjugate r)
    (hρ1 : 1 < ρ.toReal) (hρ2 : ρ.toReal < 2) (hqP : q.HolderConjugate P.toReal)
    (hP1 : 1 < P.toReal) (hP2 : P.toReal < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ.toReal - 1) = 2 - 2 / P.toReal)
    (F : Lp (Lp ℂ ρ (volume : Measure E)) P (volume : Measure ℝ)) :
    ∫⁻ t, eLpNorm (duhamel ρ P t F) (ENNReal.ofReal r) volume ^ q ≤
      ENNReal.ofReal ((retardedConst q P.toReal * ‖F‖) ^ q) := by
  have hP : P ≠ ⊤ := fun h => by rw [h, ENNReal.toReal_top] at hP1; linarith
  have hq1 : 1 < q := hqP.lt
  have hq0 : 0 < q := by linarith
  have hP0 : 0 < P.toReal := by linarith
  have hr1 : 1 ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hρr.symm.lt.le
  set A := adjointConstReal P.toReal with hA_def
  have hA0 : 0 ≤ A := by rw [hA_def]; unfold adjointConstReal; positivity
  have hθ0 : 0 < (2 : ℝ) ^ (1 / q - 1 / P.toReal) := by positivity
  have hθ1 : (2 : ℝ) ^ (1 / q - 1 / P.toReal) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    have hinv := hqP.inv_add_inv_eq_one
    have : (1 / 2 : ℝ) < P.toReal⁻¹ := by
      rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hP0).2 hP2
    rw [one_div, one_div]
    linarith
  rcases (show 0 ≤ totalMass F from ENNReal.toReal_nonneg).eq_or_lt with hM | hM
  · have hF : F = 0 := by
      have hmass : mass F univ = 0 := by rw [mass_univ hP F, ← hM, ENNReal.ofReal_zero]
      rw [← eNorm_eq_zero, enorm_eq_mass hP, hmass, ENNReal.zero_rpow_of_pos (by positivity)]
    have h0 : ∀ t, eLpNorm (duhamel ρ P t F) (ENNReal.ofReal r) volume ^ q = 0 := fun t => by
      rw [hF, duhamel, map_zero, map_zero, map_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume),
        eLpNorm_zero, ENNReal.zero_rpow_of_pos hq0]
    simp_rw [h0, lintegral_zero]
    exact bot_le
  set M := totalMass F with hM_def
  set e : ℕ → ℝ → ℝ≥0∞ := fun n t =>
    eLpNorm (duhamelLevel ρ P F n t) (ENNReal.ofReal r) volume with he
  have hm := (continuous_massFun hP F).measurable
  have hem : ∀ n, Measurable (e n) := by
    intro n
    have h1 : Measurable fun t => e n t ^ q := by
      simp only [e]
      simp_rw [eLpNorm_duhamelLevel_rpow hP F hM _ hq0 n]
      exact Finset.measurable_sum _ fun j _ => (measurable_eLpNorm_schrodinger _ _ _).indicator
        (hm (show MeasurableSet (dyadicCell _ _ _) from measurableSet_Ico))
    have : e n = fun t => (e n t ^ q) ^ q⁻¹ :=
      funext fun t => (ENNReal.rpow_rpow_inv hq0.ne' _).symm
    rw [this]
    exact h1.pow_const _
  set θ := (2 : ℝ) ^ (1 / q - 1 / P.toReal) with hθ
  set c : ℕ → ℝ := fun n => A ^ 2 * M ^ (1 / P.toReal) * θ ^ n with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hM.le _)) (pow_nonneg hθ0.le _)
  have hlevel : ∀ n, (∫⁻ t, e n t ^ q) ^ (1 / q) ≤ ENNReal.ofReal (c n) := by
    intro n
    have h := lintegral_duhamelLevel_le hρ1 hρ2 hP1 hP2 hadm hP F hM hρr hqP n
    rw [show (2 : ℝ≥0∞) ^ n * ENNReal.ofReal ((A * (A * (M / 2 ^ n) ^ (1 / P.toReal))) ^ q) =
        ENNReal.ofReal ((2 : ℝ) ^ n * (A * (A * (M / 2 ^ n) ^ (1 / P.toReal))) ^ q) by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat], geometric_level hA0 hM.le hq0] at h
    calc (∫⁻ t, e n t ^ q) ^ (1 / q) ≤ ENNReal.ofReal (c n ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow h (by positivity)
      _ = ENNReal.ofReal (c n) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hc0 n) _) (by positivity),
            ← Real.rpow_mul (hc0 n), mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hsum : Summable c := (summable_geometric_of_lt_one hθ0.le hθ1).mul_left _
  have hnorm : ‖F‖ = M ^ (1 / P.toReal) := by
    rw [← toReal_eNorm, enorm_eq_mass hP, ← ENNReal.toReal_rpow]
    rfl
  have hK : ∑' n, c n = retardedConst q P.toReal * ‖F‖ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1, hnorm, retardedConst, ← hA_def]
    ring
  have hK0 : 0 ≤ retardedConst q P.toReal * ‖F‖ := hK ▸ tsum_nonneg hc0
  have hpart : ∀ N, ∫⁻ t, (∑ n ∈ range (N + 1), e n t) ^ q ≤
      ENNReal.ofReal ((retardedConst q P.toReal * ‖F‖) ^ q) := by
    intro N
    have h2 : ∑ n ∈ range (N + 1), (∫⁻ t, e n t ^ q) ^ (1 / q) ≤
        ENNReal.ofReal (retardedConst q P.toReal * ‖F‖) := by
      refine (sum_le_sum fun n _ => hlevel n).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hc0 n, ← hK]
      exact ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum _ fun n _ => hc0 n)
    have h3 := (lintegral_sum_rpow_le (range (N + 1)) hem hq1.le).trans h2
    calc ∫⁻ t, (∑ n ∈ range (N + 1), e n t) ^ q
        = ((∫⁻ t, (∑ n ∈ range (N + 1), e n t) ^ q) ^ (1 / q)) ^ q := by
          rw [one_div, ENNReal.rpow_inv_rpow hq0.ne']
      _ ≤ ENNReal.ofReal (retardedConst q P.toReal * ‖F‖) ^ q := ENNReal.rpow_le_rpow h3 hq0.le
      _ = _ := ENNReal.ofReal_rpow_of_nonneg hK0 hq0.le
  have hpt : ∀ t, eLpNorm (duhamel ρ P t F) (ENNReal.ofReal r) volume ^ q ≤
      liminf (fun N => (∑ n ∈ range (N + 1), e n t) ^ q) atTop := fun t =>
    (rpow_eLpNorm_le_liminf (tendsto_sum_duhamelLevel hρ1 hρ2 hP1 hP2 hadm hP F hM t) hq0).trans
      (liminf_le_liminf (Eventually.of_forall fun N =>
        ENNReal.rpow_le_rpow (eLpNorm_coe_sum_le _ _ hr1) hq0.le))
  calc ∫⁻ t, eLpNorm (duhamel ρ P t F) (ENNReal.ofReal r) volume ^ q
      ≤ ∫⁻ t, liminf (fun N => (∑ n ∈ range (N + 1), e n t) ^ q) atTop := lintegral_mono hpt
    _ ≤ liminf (fun N => ∫⁻ t, (∑ n ∈ range (N + 1), e n t) ^ q) atTop :=
        lintegral_liminf_le fun N => (Finset.measurable_sum _ fun n _ => hem n).pow_const q
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ((retardedConst q P.toReal * ‖F‖) ^ q)) atTop :=
        liminf_le_liminf (Eventually.of_forall hpart)
    _ = _ := liminf_const _

end Retarded

end Strichartz
