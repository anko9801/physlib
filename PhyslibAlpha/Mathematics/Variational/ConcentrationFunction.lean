/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Sequences

/-!
# Lions' concentration lemma for sequences of measures

A bounded sequence of measures on a metric space has a subsequence that concentrates a
definite mass `α` in balls of fixed radius and no more than `α` in balls of slowly growing
radius.

## i. Overview

The concentration function `Q μ R = sup_y μ (closedBall y R)` measures the largest mass that
a ball of radius `R` can capture. For a sequence of measures of total mass at most `m`, a
diagonal argument gives a subsequence along which `Q (μ k) R` converges for every integer
radius. The limit increases to a value `α ≤ m`. Along this subsequence:
- for every `ε > 0` there are centers `y k` and a fixed radius `R` with
  `α < μ k (closedBall (y k) R) + ε`;
- there are radii `r k → ∞` with `Q (μ k) (r k) < α + ε` eventually.

This is Lions' trichotomy. If `α = 0` the sequence vanishes: every ball of fixed radius
captures asymptotically no mass. If `α = m` and every measure has mass `m`, the sequence is
tight up to translation. If `0 < α < m` the sequence splits: mass `α` sits in a fixed ball
around `y k`, the annulus out to radius `r k` carries at most `ε`, and the rest lies beyond
`r k`, at a distance tending to infinity. Applied to `|u k|²` for a minimizing sequence in
`H¹(ℝ^d)` this is the analytic input of the concentration-compactness method.

## ii. Key results

- `concentration` : Lévy's concentration function.
- `exists_tendsto_atTop_eventually` : radii can be sent to infinity slowly enough that a
  family of eventual properties holds along them.
- `IsConcentrationProfile` : the conclusion of Lions' lemma.
- `exists_subseq_isConcentrationProfile` : Lions' concentration lemma.
- `IsConcentrationProfile.vanishing`, `IsConcentrationProfile.tight`,
  `IsConcentrationProfile.dichotomy` : the three cases.

## iii. Table of contents

- A. The concentration function
- B. Slowly growing radii
- C. Lions' concentration lemma
- D. Vanishing, compactness and dichotomy

## iv. References

- P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The
  locally compact case. Part I*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984), 109–145,
  Lemma I.1.
- M. Struwe, *Variational Methods*, 4th ed., Springer (2008), Ch. I.4.
-/

@[expose] public noncomputable section

namespace ConcentrationCompactness

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-! ## A. The concentration function -/

/-- Lévy's concentration function: the largest mass captured by a closed ball of radius `R`. -/
def concentration (μ : Measure E) (R : ℝ) : ℝ≥0∞ := ⨆ y, μ (closedBall y R)

lemma measure_closedBall_le_concentration (μ : Measure E) (y : E) (R : ℝ) :
    μ (closedBall y R) ≤ concentration μ R :=
  le_iSup (fun y => μ (closedBall y R)) y

lemma concentration_mono (μ : Measure E) : Monotone (concentration μ) := fun _ _ h =>
  iSup_mono fun _ => measure_mono (closedBall_subset_closedBall h)

lemma concentration_le_measure_univ (μ : Measure E) (R : ℝ) : concentration μ R ≤ μ univ :=
  iSup_le fun _ => measure_mono (subset_univ _)

/-- A diagonal subsequence along which the concentration functions converge at every integer
radius. -/
lemma exists_subseq_tendsto_concentration (μ : ℕ → Measure E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : ℕ → ℝ≥0∞,
      ∀ j : ℕ, Tendsto (fun k => concentration (μ (φ k)) j) atTop (𝓝 (Q j)) := by
  obtain ⟨Q, φ, hφ, h⟩ :=
    CompactSpace.tendsto_subseq fun k (j : ℕ) => concentration (μ k) j
  exact ⟨φ, hφ, Q, fun j => tendsto_pi_nhds.1 h j⟩

/-! ## B. Slowly growing radii -/

/-- If for every `j` a property holds for all large `k`, then it holds along some `r k → ∞`
for all large `k`. -/
lemma exists_tendsto_atTop_eventually {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ k in atTop, P k j) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ᶠ k in atTop, P k (r k) := by
  classical
  choose N hN using fun j => eventually_atTop.1 (h j)
  let r : ℕ → ℕ := fun k => Nat.findGreatest (fun j => ∀ i ≤ j, N i ≤ k) k
  refine ⟨r, tendsto_atTop_atTop.2 fun M => ⟨M + (Finset.range (M + 1)).sup N, fun k hk => ?_⟩,
    eventually_atTop.2 ⟨N 0, fun k hk => ?_⟩⟩
  · refine Nat.le_findGreatest (by omega) fun i hi => ?_
    have : N i ≤ (Finset.range (M + 1)).sup N := Finset.le_sup (Finset.mem_range.2 (by omega))
    omega
  · have hP : ∀ i ≤ r k, N i ≤ k := Nat.findGreatest_spec (P := fun j => ∀ i ≤ j, N i ≤ k)
      (Nat.zero_le k) fun i hi => by rwa [Nat.le_zero.1 hi]
    exact hN (r k) k (hP (r k) le_rfl)

/-! ## C. Lions' concentration lemma -/

/-- The conclusion of Lions' concentration lemma for a sequence `μ` with concentrated mass
`α` and slowly growing radii `r`. -/
structure IsConcentrationProfile (μ : ℕ → Measure E) (α : ℝ≥0∞) (r : ℕ → ℝ) : Prop where
  /-- The radii grow without bound. -/
  tendsto_radius : Tendsto r atTop atTop
  /-- Balls of radius `r k` asymptotically capture at most `α`. -/
  concentration_lt : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop, concentration (μ k) (r k) < α + ε
  /-- Some ball of fixed radius asymptotically captures at least `α`. -/
  exists_ball : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (R : ℝ) (y : ℕ → E),
    ∀ᶠ k in atTop, α < μ k (closedBall (y k) R) + ε

/-- Mass near the limit of the concentration functions: some ball of fixed radius captures
mass within `ε` of `α = ⨆ j, Q j`, along the converging subsequence. -/
lemma exists_ball_of_tendsto [Nonempty E] {μ : ℕ → Measure E} {Q : ℕ → ℝ≥0∞}
    (hQ : ∀ j : ℕ, Tendsto (fun k => concentration (μ k) j) atTop (𝓝 (Q j)))
    (hα : ⨆ j, Q j ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ (R : ℝ) (y : ℕ → E),
      ∀ᶠ k in atTop, ⨆ j, Q j < μ k (closedBall (y k) R) + ε := by
  classical
  set α := ⨆ j, Q j
  by_cases hεα : α < ε
  · exact ⟨0, fun _ => Classical.arbitrary E, Eventually.of_forall fun _ =>
      hεα.trans_le le_add_self⟩
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hα0 : α ≠ 0 := (hε.trans_le (not_lt.1 hεα)).ne'
  obtain ⟨j, hj⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self hα hα0 hε2)
  have hev : ∀ᶠ k in atTop, α - ε / 2 < concentration (μ k) j := (hQ j).eventually
    (Ioi_mem_nhds hj)
  choose y hy using fun k => (em (α - ε / 2 < concentration (μ k) j)).elim
    (fun h => (lt_iSup_iff.1 h).imp fun y hy => fun _ => hy)
    (fun h => ⟨Classical.arbitrary E, fun h' => absurd h' h⟩)
  refine ⟨j, y, hev.mono fun k hk => ?_⟩
  have hle : ε / 2 ≤ α := ENNReal.half_le_self.trans (not_lt.1 hεα)
  calc α < μ k (closedBall (y k) j) + ε / 2 :=
        (ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top hα hle) hle).1 (hy k hk)
    _ ≤ μ k (closedBall (y k) j) + ε := by gcongr; exact ENNReal.half_le_self

/-- Lions' concentration lemma: a sequence of measures of mass at most `m < ∞` has a
subsequence with a concentration profile of some mass `α ≤ m`. -/
theorem exists_subseq_isConcentrationProfile [Nonempty E] (μ : ℕ → Measure E) {m : ℝ≥0∞}
    (hm : m ≠ ⊤) (hμ : ∀ k, μ k univ ≤ m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α ≤ m, ∃ r : ℕ → ℝ,
      IsConcentrationProfile (fun k => μ (φ k)) α r := by
  obtain ⟨φ, hφ, Q, hQ⟩ := exists_subseq_tendsto_concentration μ
  have hQm : ∀ j, Q j ≤ m := fun j => le_of_tendsto' (hQ j) fun k =>
    (concentration_le_measure_univ _ _).trans (hμ _)
  set α := ⨆ j, Q j
  have hαm : α ≤ m := iSup_le hQm
  have hα : α ≠ ⊤ := ne_top_of_le_ne_top hm hαm
  -- radii along which the concentration stays below `α + 1 / j`
  have hP : ∀ j : ℕ, ∀ᶠ k in atTop, concentration (μ (φ k)) j < α + (j : ℝ≥0∞)⁻¹ := fun j =>
    (hQ j).eventually (Iio_mem_nhds ((le_iSup Q j).trans_lt (ENNReal.lt_add_right hα
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top j)))))
  obtain ⟨r, hr, hrP⟩ := exists_tendsto_atTop_eventually hP
  refine ⟨φ, hφ, α, hαm, fun k => r k, ⟨tendsto_natCast_atTop_atTop.comp hr, fun ε hε => ?_,
    fun ε hε => exists_ball_of_tendsto hQ hα hε⟩⟩
  have hsmall : ∀ᶠ k in atTop, ((r k : ℕ) : ℝ≥0∞)⁻¹ < ε :=
    (ENNReal.tendsto_inv_nat_nhds_zero.comp hr).eventually (Iio_mem_nhds hε)
  filter_upwards [hrP, hsmall] with k hk hk'
  exact hk.trans (ENNReal.add_lt_add_left hα hk')

/-! ## D. Vanishing, compactness and dichotomy -/

/-- Balls of any fixed radius asymptotically capture at most `α`. -/
lemma IsConcentrationProfile.concentration_lt_of_radius {μ : ℕ → Measure E} {α : ℝ≥0∞}
    {r : ℕ → ℝ} (h : IsConcentrationProfile μ α r) (R : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ k in atTop, concentration (μ k) R < α + ε := by
  filter_upwards [h.concentration_lt ε hε, h.tendsto_radius.eventually_ge_atTop R] with k hk hR
  exact (concentration_mono _ hR).trans_lt hk

/-- Vanishing: if no mass concentrates, every ball of fixed radius captures asymptotically
no mass, uniformly in its center. -/
lemma IsConcentrationProfile.vanishing {μ : ℕ → Measure E} {r : ℕ → ℝ}
    (h : IsConcentrationProfile μ 0 r) (R : ℝ) :
    Tendsto (fun k => concentration (μ k) R) atTop (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.2 fun ε hε =>
    (h.concentration_lt_of_radius R hε).mono fun _ hk => by simpa using hk.le

omit [PseudoMetricSpace E] in
/-- Disjoint sets carry at most the total mass. -/
lemma measure_add_measure_le_univ {ν : Measure E} {A B : Set E} (hd : Disjoint A B)
    (hB : MeasurableSet B) : ν A + ν B ≤ ν univ := by
  rw [← measure_union hd hB]; exact measure_mono (subset_univ _)

/-- Two closed balls that each carry more than half the mass of a measure of mass at most `m`
intersect. -/
lemma not_disjoint_closedBall [OpensMeasurableSpace E] {ν : Measure E} {m a b : ℝ≥0∞}
    (hν : ν univ ≤ m) {y z : E} {R S : ℝ} (hy : m < ν (closedBall y R) + a)
    (hz : m < ν (closedBall z S) + b) (hab : a + b ≤ m) :
    ¬ Disjoint (closedBall y R) (closedBall z S) := by
  intro hd
  have h₁ := measure_add_measure_le_univ (ν := ν) hd measurableSet_closedBall
  have : m + m < m + m := calc
    m + m < ν (closedBall y R) + a + (ν (closedBall z S) + b) := ENNReal.add_lt_add hy hz
    _ = ν (closedBall y R) + ν (closedBall z S) + (a + b) := by ring
    _ ≤ m + m := add_le_add (h₁.trans hν) hab
  exact lt_irrefl _ this

/-- Compactness up to translation: if all the mass concentrates and every measure has mass
`m`, a single choice of centers captures all but `ε` of the mass in a ball of fixed radius,
for every `ε`. -/
theorem IsConcentrationProfile.tight [OpensMeasurableSpace E] {μ : ℕ → Measure E}
    {m : ℝ≥0∞} {r : ℕ → ℝ} (h : IsConcentrationProfile μ m r)
    (hμ : ∀ k, μ k univ ≤ m) :
    ∃ y : ℕ → E, ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ,
      ∀ᶠ k in atTop, m < μ k (closedBall (y k) R) + ε := by
  by_cases hm0 : m = 0
  · obtain ⟨-, y, -⟩ := h.exists_ball 1 one_pos
    exact ⟨y, fun ε hε => ⟨0, Eventually.of_forall fun _ => by
      rw [hm0]; exact hε.trans_le le_add_self⟩⟩
  have hm2 : 0 < m / 2 := ENNReal.half_pos hm0
  obtain ⟨R₀, y, hy⟩ := h.exists_ball (m / 2) hm2
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨R₁, z, hz⟩ := h.exists_ball (min ε (m / 2)) (lt_min hε hm2)
  refine ⟨R₁ + (R₀ + R₁), ?_⟩
  filter_upwards [hy, hz] with k hyk hzk
  have hint := not_disjoint_closedBall (hμ k) hyk hzk
    ((add_le_add le_rfl (min_le_right _ _)).trans (ENNReal.add_halves m).le)
  obtain ⟨w, hw₁, hw₂⟩ := not_disjoint_iff.1 hint
  have hdist : dist (z k) (y k) ≤ R₀ + R₁ := by
    rw [mem_closedBall] at hw₁ hw₂
    linarith [dist_triangle (z k) w (y k), dist_comm w (z k)]
  calc m < μ k (closedBall (z k) R₁) + min ε (m / 2) := hzk
    _ ≤ μ k (closedBall (y k) (R₁ + (R₀ + R₁))) + ε :=
      add_le_add (measure_mono (closedBall_subset_closedBall' (by linarith))) (min_le_left _ _)

/-- Dichotomy: mass `α` sits asymptotically in a ball of fixed radius `R` around `y k`, the
ball of radius `r k ≥ R` around `y k` carries at most `α + ε`, and the complement of that ball
carries the remaining mass up to `ε`. -/
theorem IsConcentrationProfile.dichotomy {μ : ℕ → Measure E} {α : ℝ≥0∞} {r : ℕ → ℝ}
    (h : IsConcentrationProfile μ α r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (R : ℝ) (y : ℕ → E), ∀ᶠ k in atTop, R ≤ r k ∧ α < μ k (closedBall (y k) R) + ε ∧
      μ k (closedBall (y k) (r k)) < α + ε ∧
      μ k univ ≤ μ k (closedBall (y k) (r k))ᶜ + (α + ε) := by
  obtain ⟨R, y, hy⟩ := h.exists_ball ε hε
  refine ⟨R, y, ?_⟩
  filter_upwards [hy, h.concentration_lt ε hε, h.tendsto_radius.eventually_ge_atTop R]
    with k hyk hk hR
  have hlt := (measure_closedBall_le_concentration (μ k) (y k) (r k)).trans_lt hk
  refine ⟨hR, hyk, hlt, ?_⟩
  calc μ k univ ≤ μ k (closedBall (y k) (r k)) + μ k (closedBall (y k) (r k))ᶜ := by
        rw [← union_compl_self (closedBall (y k) (r k))]; exact measure_union_le _ _
    _ ≤ μ k (closedBall (y k) (r k))ᶜ + (α + ε) := by rw [add_comm]; gcongr

end ConcentrationCompactness
