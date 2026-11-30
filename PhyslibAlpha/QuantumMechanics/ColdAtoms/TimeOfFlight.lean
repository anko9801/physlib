/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Probability.Moments.Variance
public import Physlib.StatisticalMechanics.BoltzmannConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!
# Time-of-flight thermometry

Ballistic release turns a measured spatial variance into a quadratic function of flight time.

## i. Overview

A probability measure describes the atoms at release. In one imaging direction their
initial positions `X` and velocities `V` have finite second moments. During free flight
each atom moves to `X + t V`. The cloud width includes the initial position–velocity
covariance. Three equally spaced width measurements recover the velocity variance even
for correlated initial data. Equipartition supplies the extra physical hypothesis for
interpreting that variance as a temperature for an atom of positive mass.

## ii. Key results

- `widthSq_eq` gives the expansion law with the covariance term.
- `second_difference` extracts the velocity variance without initial-state decorrelation.
- `temperature_of_three_widths` recovers the temperature from ideal measurements.

## iii. Table of contents

- A. Ballistic expansion
- B. Thermometry

## iv. References

- N. Šantić et al., *Cooling of atoms using an optical frequency comb*,
  https://doi.org/10.1038/s41598-018-38319-3.
-/

@[expose] public noncomputable section

namespace ColdAtoms.TimeOfFlight

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-!
## A. Ballistic expansion
-/

/-- Squared rms width about the mean position at flight time `t`. -/
def widthSq (X V : Ω → ℝ) (t : ℝ) : ℝ := variance (X + t • V) μ

variable {μ} {X V : Ω → ℝ}

/-- The exact quadratic includes the position–velocity correlation of the released cloud. -/
lemma widthSq_eq (hX : MemLp X 2 μ) (hV : MemLp V 2 μ) (t : ℝ) :
    widthSq μ X V t = variance X μ + 2 * t * covariance X V μ + t ^ 2 * variance V μ := by
  rw [widthSq, variance_add hX (hV.const_smul t), covariance_smul_right, variance_smul]
  ring

/-- Second finite differences of the spatial variance eliminate the initial width and
the covariance at any choice of starting time. -/
lemma second_difference (hX : MemLp X 2 μ) (hV : MemLp V 2 μ) (t h : ℝ) :
    widthSq μ X V (t + 2 * h) - 2 * widthSq μ X V (t + h) + widthSq μ X V t =
      2 * h ^ 2 * variance V μ := by
  simp only [widthSq_eq hX hV]
  ring

/-!
## B. Thermometry
-/

/-- For a decorrelated thermal cloud, ballistic broadening yields the usual time-of-flight law. -/
lemma thermal_widthSq (hX : MemLp X 2 μ) (hV : MemLp V 2 μ) (hcov : covariance X V μ = 0)
    (kB : BoltzmannConstant) {m T : ℝ} (hm : 0 < m)
    (heq : m * variance V μ = kB.val * T) (t : ℝ) :
    widthSq μ X V t = variance X μ + (kB.val * T / m) * t ^ 2 := by
  rw [widthSq_eq hX hV, hcov, mul_zero, add_zero, ← heq]
  field_simp

/-- Three equally spaced squared widths determine the thermal temperature when the velocity
variance obeys equipartition in the observed direction. -/
lemma temperature_of_three_widths (hX : MemLp X 2 μ) (hV : MemLp V 2 μ) (kB : BoltzmannConstant)
    {m T : ℝ} (heq : m * variance V μ = kB.val * T) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    m * (widthSq μ X V (t + 2 * h) - 2 * widthSq μ X V (t + h) + widthSq μ X V t) /
      (2 * h ^ 2 * kB.val) = T := by
  rw [second_difference hX hV]
  field_simp [hh.ne', kB.val_ne_zero]
  linear_combination heq

end ColdAtoms.TimeOfFlight
