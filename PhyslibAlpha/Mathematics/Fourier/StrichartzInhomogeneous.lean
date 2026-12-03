/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.Strichartz

/-!
# The retarded Duhamel term

For `F ∈ L^P(ℝ; L^ρ)` the retarded Duhamel term `∫_{s<t} e^{i(t-s)Δ} F(s) ds` is bounded in `L²`
uniformly in `t`. This is the `L^∞_t L²_x` part of the inhomogeneous Strichartz estimate.

## i. Overview

Restricting `F` to the past `(-∞, t)` is a contraction on `L^P(ℝ; L^ρ)`. The Duhamel term at time
`t` is `e^{itΔ} T*(1_{(-∞,t)} F)`, where `T*` is the dual Strichartz operator
`Strichartz.adjoint`. Since `e^{itΔ}` is unitary, the dual Strichartz estimate gives
`‖∫_{s<t} e^{i(t-s)Δ} F(s) ds‖₂ ≤ C ‖F‖_{L^P_t L^ρ_x}` for every `t`. On space-time simple
functions the Duhamel term is the Bochner integral itself.

## ii. Key results

- `Strichartz.restrictLp` : restriction to a time set as a contraction on `L^p(ℝ; X)`.
- `Strichartz.duhamel_toMixed` : on simple functions, the Duhamel term is
  `∫_{s<t} e^{i(t-s)Δ} G(s) ds`.
- `Strichartz.norm_duhamel_le` : the uniform `L²` bound of the Duhamel term.

## iii. Table of contents

- A. Restriction to a time set
- B. The retarded Duhamel term

## iv. References

* T. Tao, *Nonlinear Dispersive Equations*, CBMS 106, AMS (2006), Theorem 2.3.
-/

@[expose] public noncomputable section

namespace Strichartz

open MeasureTheory Set Dispersive
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

/-! ## A. Restriction to a time set -/

section Restriction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NormedSpace ℂ X] [Fact (1 ≤ p)] in
private lemma norm_indicator_toLp_le {A : Set ℝ} (hA : MeasurableSet A)
    (F : Lp X p (volume : Measure ℝ)) : ‖((Lp.memLp F).indicator hA.nullMeasurableSet).toLp _‖ ≤ ‖F‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_indicator_le _ hA.nullMeasurableSet)

/-- Multiplication by the indicator of a measurable time set `A`, as a contraction on
`L^p(ℝ; X)`. -/
def restrictLp (A : Set ℝ) (hA : MeasurableSet A) :
    Lp X p (volume : Measure ℝ) →L[ℂ] Lp X p (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun F => ((Lp.memLp F).indicator hA.nullMeasurableSet).toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add F G] with t ht
        by_cases h : t ∈ A
        · simp only [Pi.add_apply, indicator_of_mem h]
          exact ht
        · simp only [Pi.add_apply, indicator_of_notMem h, add_zero]
      map_smul' := fun c F => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c F] with t ht
        by_cases h : t ∈ A
        · simp only [Pi.smul_apply, indicator_of_mem h]
          exact ht
        · simp only [Pi.smul_apply, indicator_of_notMem h, smul_zero] }
    1 fun F => by
      rw [one_mul]
      exact norm_indicator_toLp_le hA F

lemma restrictLp_apply (A : Set ℝ) (hA : MeasurableSet A) (F : Lp X p (volume : Measure ℝ)) :
    restrictLp A hA F = ((Lp.memLp F).indicator hA.nullMeasurableSet).toLp _ :=
  rfl

lemma norm_restrictLp_le (A : Set ℝ) (hA : MeasurableSet A) (F : Lp X p (volume : Measure ℝ)) :
    ‖restrictLp A hA F‖ ≤ ‖F‖ :=
  norm_indicator_toLp_le hA F

end Restriction

/-! ## B. The retarded Duhamel term -/

lemma restrict_mem_stepSpace {A : Set ℝ} (hA : MeasurableSet A)
    {G : SimpleFunc ℝ (SimpleFunc E ℂ)} (hG : G ∈ StepSpace E) : G.restrict A ∈ StepSpace E := by
  obtain ⟨hG0, hGi⟩ := mem_stepSpace.1 hG
  refine mem_stepSpace.2 ⟨ne_top_of_le_ne_top hG0 (measure_mono fun t ht h0 => ht ?_),
    fun t => ?_⟩
  · simp only [mem_preimage, mem_singleton_iff] at h0 ⊢
    rw [SimpleFunc.restrict_apply _ hA]
    by_cases h : t ∈ A
    · rw [indicator_of_mem h, h0]
    · rw [indicator_of_notMem h]
  · rw [SimpleFunc.restrict_apply _ hA]
    by_cases h : t ∈ A
    · rw [indicator_of_mem h]
      exact hGi t
    · rw [indicator_of_notMem h]
      simp

variable (r p : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ p)]

lemma restrictLp_toMixed {A : Set ℝ} (hA : MeasurableSet A) (G : StepSpace E) :
    restrictLp A hA (toMixed r p G) =
      toMixed r p ⟨G.1.restrict A, restrict_mem_stepSpace hA G.2⟩ := by
  rw [restrictLp_apply]
  refine MemLp.toLp_congr _
    (memLp_map_toLpE r p (mem_stepSpace.1 (restrict_mem_stepSpace hA G.2)).1) ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_map_toLpE r p (mem_stepSpace.1 G.2).1)] with t ht
  have ht' : (toMixed r p G : ℝ → Lp ℂ r (volume : Measure E)) t = toLpE r (G.1 t) := ht
  by_cases h : t ∈ A
  · rw [indicator_of_mem h, ht']
    simp [SimpleFunc.restrict_apply _ hA, h]
  · rw [indicator_of_notMem h]
    simp [SimpleFunc.restrict_apply _ hA, h, toLpE_zero]

/-- The retarded Duhamel term `∫_{s<t} e^{i(t-s)Δ} F(s) ds = e^{itΔ} T*(1_{(-∞,t)} F)`. -/
def duhamel (t : ℝ) (F : Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ)) : L2E :=
  schrodinger t (adjoint r p (restrictLp (Iio t) measurableSet_Iio F))

/-- On space-time simple functions the Duhamel term is the Bochner integral
`∫_{s<t} e^{i(t-s)Δ} G(s) ds`. -/
lemma duhamel_toMixed (hr1 : 1 < r.toReal) (hr2 : r.toReal < 2)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / r.toReal - 1) = 2 - 2 / p.toReal)
    (t : ℝ) (G : StepSpace E) :
    duhamel r p t (toMixed r p G) = ∫ s in Iio t, schrodinger (t - s) (toL2 (G.1 s)) := by
  have hR := restrict_mem_stepSpace measurableSet_Iio (A := Iio t) G.2
  rw [duhamel, restrictLp_toMixed, adjoint_toMixed r p hr1 hr2 hp1 hp2 hadm, adjointMap,
    ← (schrodinger t).integral_comp_comm (integrable_schrodinger_toL2 (mem_stepSpace.1 hR).1),
    ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [SimpleFunc.restrict_apply _ measurableSet_Iio]
  by_cases h : s ∈ Iio t
  · rw [indicator_of_mem h, indicator_of_mem h, schrodinger_add, ← sub_eq_add_neg]
  · rw [indicator_of_notMem h, indicator_of_notMem h, toL2_zero, map_zero, map_zero]

/-- **The energy part of the inhomogeneous Strichartz estimate.** For `1 < ρ, P < 2` with
`(n/2)(2/ρ - 1) = 2 - 2/P`, the retarded Duhamel term satisfies
`‖∫_{s<t} e^{i(t-s)Δ} F(s) ds‖₂ ≤ C ‖F‖_{L^P_t L^ρ_x}` for every `t`. -/
theorem norm_duhamel_le (hr1 : 1 < r.toReal) (hr2 : r.toReal < 2)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / r.toReal - 1) = 2 - 2 / p.toReal)
    (t : ℝ) (F : Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ)) :
    ‖duhamel r p t F‖ ≤ adjointConstReal p.toReal * ‖F‖ := by
  rw [duhamel, norm_schrodinger]
  exact (norm_adjoint_le r p hr1 hr2 hp1 hp2 hadm _).trans
    (mul_le_mul_of_nonneg_left (norm_restrictLp_le _ _ F) (Real.sqrt_nonneg _))

end Strichartz
