/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.CubicSchrodinger
public import PhyslibAlpha.Mathematics.Fourier.TranslationSobolev

/-!
# H¹ well-posedness of the Schrödinger equation with a dipolar interaction in three dimensions

In three dimensions the Gross–Pitaevskii equation with contact and dipole–dipole interaction,
`∂ₜu = iΔu + 𝒦(|u|²) u` with `𝒦 = -i(g + C_dd K_dd *)`, has for every initial datum `u₀ ∈ H¹(ℝ³)`
a unique solution of the Duhamel equation on `[0, T]` in a closed set of `L^{8/3}_t L⁴_x`
described by `‖u(t)‖₄ ≤ A` and `‖u(· + q) - u‖_{L^{8/3}_t L⁴_x} ≤ B |q|`. The existence time
depends only on `‖u₀‖₂`, the `H¹` seminorm of `u₀` and the operator norm of `𝒦`. The only
property of `𝒦` used is that it is a bounded operator on `L²(ℝ³)` commuting with translations,
which holds for every Fourier multiplier with a bounded symbol, in particular for the dipolar
kernel, whose symbol `g + C_dd(3cos²θ - 1)` is bounded.

## i. Overview

The pair `(8/3, 4)` is admissible in three dimensions, with dual exponents `(8/5, 4/3)`. The
nonlinearity `N(v) = 𝒦(|v|²) v` maps `L⁴` to `L^{4/3}` with
`‖N(a) - N(b)‖_{4/3} ≤ ‖𝒦‖(‖a‖₄² + (‖a‖₄ + ‖b‖₄)‖b‖₄)‖a - b‖₄`, and it commutes with
translations. Derivatives are never taken: the `H¹` regularity is measured by the difference
quotients `u(· + q) - u`, and the Lipschitz bound of `N` controls the difference quotients of
`N(u)` as well. With `‖u(t)‖₄ ≤ A`, Hölder's inequality in time gives
`‖1_{[0,T]}N(u)‖_{L^{8/5}L^{4/3}} ≤ ‖𝒦‖A³T^{5/8}` and
`‖1_{[0,T]}(N(u) - N(w))‖_{L^{8/5}L^{4/3}} ≤ 3‖𝒦‖A²T^{1/4}‖u - w‖_{L^{8/3}L⁴}`.

The bound `‖u(t)‖₄ ≤ A` of the Duhamel map is recovered from the energy estimate and the Sobolev
bound by difference quotients `TranslationSobolev.eLpNorm_four_le_of_translate`, since
translations commute with the free group and the Duhamel term. The set of `u` with both bounds is
closed in `L^{8/3}_t L⁴_x`, and for `T` small the Duhamel map is a contraction on it.

## ii. Key results

- `DipolarSchrodinger.exists_unique_solution` : local well-posedness for a bounded interaction
  commuting with translations.
- `DipolarSchrodinger.exists_unique_solution_multiplier` : the same for a Fourier multiplier with
  bounded symbol, such as the contact plus dipolar interaction.
- `DipolarSchrodinger.norm_nl_sub_le` : the Lipschitz bound of the nonlinearity.
- `DipolarSchrodinger.norm_apply_flowOf_le` : the `L⁴` bound of the Duhamel map from the
  difference quotients.

## iii. Table of contents

- A. Exponents and the Strichartz estimates in three dimensions
- B. The nonlinearity in space
- C. The nonlinearity in space-time
- D. The Duhamel map
- E. Local well-posedness

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, AMS (2003), Sections 4.4 and 4.10.
* P. Antonelli and C. Sparber, *Existence of solitary waves in dipolar quantum gases*, Physica D
  240 (2011).
* R. Carles, P. A. Markowich and C. Sparber, *On the Gross–Pitaevskii equation for trapped dipolar
  quantum gases*, Nonlinearity 21 (2008).
-/

@[expose] public noncomputable section

namespace DipolarSchrodinger

open MeasureTheory MeasureTheory.L2 Set Filter Topology Dispersive Strichartz CubicSchrodinger
  TranslationSobolev
open scoped ENNReal

/-- The physical space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

local notation "L2E" => Lp ℂ 2 (volume : Measure Space)
local notation "L4" => Lp ℂ 4 (volume : Measure Space)
local notation "L43" => Lp ℂ (4 / 3) (volume : Measure Space)
local notation "Y" => Lp (Lp ℂ 4 (volume : Measure Space)) (8 / 3) (volume : Measure ℝ)
local notation "Z" => Lp (Lp ℂ (4 / 3) (volume : Measure Space)) (8 / 5) (volume : Measure ℝ)

/-! ## A. Exponents and the Strichartz estimates in three dimensions -/

section Exponents

instance fact_one_le_eight_thirds : Fact (1 ≤ (8 / 3 : ℝ≥0∞)) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num⟩

instance fact_one_le_eight_fifths : Fact (1 ≤ (8 / 5 : ℝ≥0∞)) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num⟩

instance holderTriple_four_four : ENNReal.HolderTriple 4 4 2 :=
  holderTriple_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma toReal_eight_thirds : (8 / 3 : ℝ≥0∞).toReal = 8 / 3 := by norm_num [ENNReal.toReal_div]

lemma toReal_eight_fifths : (8 / 5 : ℝ≥0∞).toReal = 8 / 5 := by norm_num [ENNReal.toReal_div]

lemma toReal_four_thirds : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by norm_num [ENNReal.toReal_div]

lemma admissible :
    (Module.finrank ℝ Space : ℝ) / 2 * (2 / (4 / 3 : ℝ) - 1) = 2 - 2 / (8 / 5 : ℝ) := by
  rw [finrank_euclideanSpace_fin]
  norm_num

/-- The constant of the homogeneous estimate `L²_x → L^{8/3}_t L⁴_x` and of the energy estimate
of the Duhamel term. -/
abbrev freeConst : ℝ := adjointConstReal (8 / 5)

/-- The constant of the retarded estimate `L^{8/5}_t L^{4/3}_x → L^{8/3}_t L⁴_x`. -/
abbrev duhamelConst : ℝ := retardedConst (8 / 3) (8 / 5)

lemma freeConst_nonneg : 0 ≤ freeConst := Real.sqrt_nonneg _

lemma duhamelConst_nonneg : 0 ≤ duhamelConst :=
  div_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by norm_num)))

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

/-- The homogeneous Strichartz estimate `‖e^{itΔ}u₀‖_{L^{8/3}_t L⁴_x} ≤ C‖u₀‖₂` on `ℝ³`. -/
lemma eLpNorm_schrodinger_le (u₀ : L2E) :
    eLpNorm (fun t => eLpNorm (schrodinger t u₀) 4 volume) (8 / 3) volume ≤
      ENNReal.ofReal (freeConst * ‖u₀‖) := by
  refine eLpNorm_le_ofReal_of_lintegral_rpow
    (measurable_eLpNorm_comp (continuous_schrodinger u₀) 4).aemeasurable
    (mul_nonneg freeConst_nonneg (norm_nonneg _)) (by norm_num) (by finiteness) ?_
  have h := lintegral_eLpNorm_schrodinger_rpow_le (ρ := 4 / 3) (r := 4) (q := 8 / 3)
    (P := 8 / 5) (by rw [Real.holderConjugate_iff]; norm_num) (by norm_num) (by norm_num)
    (by rw [Real.holderConjugate_iff]; norm_num) (by norm_num) (by norm_num) admissible u₀
  rw [ENNReal.ofReal_ofNat] at h
  rw [toReal_eight_thirds]
  exact h

/-- The retarded Strichartz estimate
`‖∫_{s<t} e^{i(t-s)Δ}F(s) ds‖_{L^{8/3}_t L⁴_x} ≤ K‖F‖_{L^{8/5}_t L^{4/3}_x}` on `ℝ³`. -/
lemma eLpNorm_duhamel_le (F : Z) :
    eLpNorm (fun t => eLpNorm (duhamel (4 / 3) (8 / 5) t F) 4 volume) (8 / 3) volume ≤
      ENNReal.ofReal (duhamelConst * ‖F‖) := by
  refine eLpNorm_le_ofReal_of_lintegral_rpow
    (measurable_eLpNorm_comp (continuous_duhamel (by finiteness) F) 4).aemeasurable
    (mul_nonneg duhamelConst_nonneg (norm_nonneg _)) (by norm_num) (by finiteness) ?_
  have h := lintegral_eLpNorm_duhamel_rpow_le (r := 4) (q := 8 / 3)
    (by rw [toReal_four_thirds, Real.holderConjugate_iff]; norm_num)
    (by rw [toReal_four_thirds]; norm_num) (by rw [toReal_four_thirds]; norm_num)
    (by rw [toReal_eight_fifths, Real.holderConjugate_iff]; norm_num)
    (by rw [toReal_eight_fifths]; norm_num) (by rw [toReal_eight_fifths]; norm_num)
    (by rw [toReal_four_thirds, toReal_eight_fifths]; exact admissible) F
  rw [ENNReal.ofReal_ofNat, toReal_eight_fifths] at h
  rw [toReal_eight_thirds]
  exact h

/-- The energy estimate `‖∫_{s<t} e^{i(t-s)Δ}F(s) ds‖₂ ≤ C‖F‖_{L^{8/5}_t L^{4/3}_x}` on `ℝ³`. -/
lemma norm_duhamel_le' (t : ℝ) (F : Z) :
    ‖duhamel (4 / 3) (8 / 5) t F‖ ≤ freeConst * ‖F‖ := by
  have h := norm_duhamel_le (E := Space) (4 / 3) (8 / 5)
    (by rw [toReal_four_thirds]; norm_num) (by rw [toReal_four_thirds]; norm_num)
    (by rw [toReal_eight_fifths]; norm_num) (by rw [toReal_eight_fifths]; norm_num)
    (by rw [toReal_four_thirds, toReal_eight_fifths]; exact admissible) t F
  rwa [toReal_eight_fifths] at h

/-- Translations commute with the Duhamel term on `ℝ³`. -/
lemma duhamel_shift (t : ℝ) (q : Space) (F : Z) :
    duhamel (4 / 3) (8 / 5) t (shiftMixed (4 / 3) (8 / 5) q F) =
      translate q (duhamel (4 / 3) (8 / 5) t F) :=
  duhamel_shiftMixed (4 / 3) (8 / 5)
    (by rw [toReal_four_thirds]; norm_num) (by rw [toReal_four_thirds]; norm_num)
    (by rw [toReal_eight_fifths]; norm_num) (by rw [toReal_eight_fifths]; norm_num)
    (by rw [toReal_four_thirds, toReal_eight_fifths]; exact admissible) t q F

end Exponents

/-! ## B. The nonlinearity in space -/

section Space

variable (Kop : L2E →L[ℂ] L2E)

/-- The bilinear bound `‖P v‖_{4/3} ≤ ‖P‖₂ ‖v‖₄`. -/
lemma eLpNorm_mul_le (P : L2E) (v : L4) :
    eLpNorm (fun x => P x * v x) (4 / 3) volume ≤ ‖P‖ₑ * ‖v‖ₑ := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 4) (r := 4 / 3)
    (fun a b : ℂ => a * b) 1 continuous_mul (Lp.aestronglyMeasurable P)
    (Lp.aestronglyMeasurable v) (ae_of_all _ fun x => by simp)
  simpa [Lp.eNorm_def] using h

lemma memLp_dens (v : L4) :
    MemLp (fun x => ((‖v x‖ * ‖v x‖ : ℝ) : ℂ)) 2 volume := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (fun a b : ℂ => ((‖a‖ * ‖b‖ : ℝ) : ℂ)) 1 (by fun_prop) (Lp.aestronglyMeasurable v)
    (Lp.aestronglyMeasurable v) (ae_of_all _ fun x => by simp [Complex.norm_real])
  refine h.trans_lt ?_
  simp only [ENNReal.coe_one, one_mul]
  exact ENNReal.mul_lt_top (Lp.memLp v) (Lp.memLp v)

/-- The density `|v|²` of `v ∈ L⁴`, as an element of `L²`. -/
def dens (v : L4) : L2E := (memLp_dens v).toLp _

lemma coeFn_dens (v : L4) : ⇑(dens v) =ᵐ[volume] fun x => ((‖v x‖ * ‖v x‖ : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

lemma norm_dens_le (v : L4) : ‖dens v‖ ≤ ‖v‖ ^ 2 := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (fun a b : ℂ => ((‖a‖ * ‖b‖ : ℝ) : ℂ)) 1 (by fun_prop) (Lp.aestronglyMeasurable v)
    (Lp.aestronglyMeasurable v) (ae_of_all _ fun x => by simp [Complex.norm_real])
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_dens v)]
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.coe_one, one_mul, ← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_mul
    (norm_nonneg _), sq]

lemma norm_dens_sub_le (a b : L4) : ‖dens a - dens b‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have hpt : ∀ᵐ x ∂volume, ‖(dens a - dens b) x‖ ≤
      1 * ‖(‖a x‖ + ‖b x‖ : ℝ)‖ * ‖(a - b) x‖ := by
    filter_upwards [Lp.coeFn_sub (dens a) (dens b), coeFn_dens a, coeFn_dens b,
      Lp.coeFn_sub a b] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
    have : ‖a x‖ * ‖a x‖ - ‖b x‖ * ‖b x‖ = (‖a x‖ + ‖b x‖) * (‖a x‖ - ‖b x‖) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
  have hab : AEStronglyMeasurable (fun x => (‖a x‖ + ‖b x‖ : ℝ)) volume :=
    (Lp.aestronglyMeasurable a).norm.add (Lp.aestronglyMeasurable b).norm
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (fun (s : ℝ) (z : ℂ) => (s : ℂ) * z) 1 (by fun_prop) hab
    (Lp.aestronglyMeasurable (a - b))
    (ae_of_all _ fun x => le_of_eq (by rw [norm_mul, Complex.norm_real, NNReal.coe_one, one_mul]))
  have hmono : eLpNorm (⇑(dens a - dens b)) 2 volume ≤
      eLpNorm (fun x => ((‖a x‖ + ‖b x‖ : ℝ) : ℂ) * (a - b) x) 2 volume := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hpt.mono fun x hx => hx.trans (le_of_eq ?_))
    rw [norm_mul, Complex.norm_real, one_mul]
  have hsum : eLpNorm (fun x => (‖a x‖ + ‖b x‖ : ℝ)) 4 volume ≤ ‖a‖ₑ + ‖b‖ₑ := by
    refine (eLpNorm_add_le (f := fun x => ‖a x‖) (g := fun x => ‖b x‖) (by norm_num)).trans
      (le_of_eq ?_)
    rw [eLpNorm_norm _ (Lp.aestronglyMeasurable a), eLpNorm_norm _ (Lp.aestronglyMeasurable b),
      Lp.eNorm_def, Lp.eNorm_def]
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [Lp.eNorm_def]
  refine hmono.trans (h.trans ?_)
  rw [ENNReal.coe_one, one_mul, ← Lp.eNorm_def]
  calc eLpNorm (fun x => (‖a x‖ + ‖b x‖ : ℝ)) 4 volume * ‖a - b‖ₑ ≤ (‖a‖ₑ + ‖b‖ₑ) * ‖a - b‖ₑ :=
        mul_le_mul_left hsum _
    _ = ENNReal.ofReal ((‖a‖ + ‖b‖) * ‖a - b‖) := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
          (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]

/-- The mean field `𝒦(|v|²)`. -/
def pot (v : L4) : L2E := Kop (dens v)

lemma memLp_nl (v : L4) : MemLp (fun x => pot Kop v x * v x) (4 / 3) volume :=
  (eLpNorm_mul_le (pot Kop v) v).trans_lt (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)

/-- The nonlinearity `N(v) = 𝒦(|v|²) v` as a map `L⁴ → L^{4/3}`. -/
def nl (v : L4) : L43 := (memLp_nl Kop v).toLp _

lemma coeFn_nl (v : L4) : ⇑(nl Kop v) =ᵐ[volume] fun x => pot Kop v x * v x :=
  MemLp.coeFn_toLp _

lemma norm_nl_le (v : L4) : ‖nl Kop v‖ ≤ ‖Kop‖ * ‖v‖ ^ 3 := by
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_nl Kop v)]
  refine (eLpNorm_mul_le _ v).trans ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖pot Kop v‖ * ‖v‖ ≤ ‖Kop‖ * ‖v‖ ^ 2 * ‖v‖ := by
        gcongr
        exact (Kop.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_dens_le v) (norm_nonneg _))
    _ = _ := by ring

/-- **The Lipschitz bound of the nonlinearity.**
`‖N(a) - N(b)‖_{4/3} ≤ ‖𝒦‖(‖a‖₄² + (‖a‖₄ + ‖b‖₄)‖b‖₄)‖a - b‖₄`. -/
lemma norm_nl_sub_le (a b : L4) :
    ‖nl Kop a - nl Kop b‖ ≤ ‖Kop‖ * (‖a‖ ^ 2 + (‖a‖ + ‖b‖) * ‖b‖) * ‖a - b‖ := by
  have hae : ⇑(nl Kop a - nl Kop b) =ᵐ[volume] fun x =>
      pot Kop a x * (a - b) x + (pot Kop a - pot Kop b) x * b x := by
    filter_upwards [Lp.coeFn_sub (nl Kop a) (nl Kop b), coeFn_nl Kop a, coeFn_nl Kop b,
      Lp.coeFn_sub a b, Lp.coeFn_sub (pot Kop a) (pot Kop b)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, Pi.sub_apply, Pi.sub_apply]
    ring
  have h1 := eLpNorm_mul_le (pot Kop a) (a - b)
  have h2 := eLpNorm_mul_le (pot Kop a - pot Kop b) b
  have hP : ‖pot Kop a‖ ≤ ‖Kop‖ * ‖a‖ ^ 2 :=
    (Kop.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_dens_le a) (norm_nonneg _))
  have hQ : ‖pot Kop a - pot Kop b‖ ≤ ‖Kop‖ * ((‖a‖ + ‖b‖) * ‖a - b‖) := by
    rw [pot, pot, ← map_sub]
    exact (Kop.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_dens_sub_le a b)
      (norm_nonneg _))
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [Lp.eNorm_def, eLpNorm_congr_ae hae]
  refine (eLpNorm_add_le (f := fun x => pot Kop a x * (a - b) x)
    (g := fun x => (pot Kop a - pot Kop b) x * b x) (Fact.out)).trans ?_
  refine (add_le_add h1 h2).trans ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := norm_nonneg b
  have hd := norm_nonneg (a - b)
  calc ‖pot Kop a‖ * ‖a - b‖ + ‖pot Kop a - pot Kop b‖ * ‖b‖ ≤
        ‖Kop‖ * ‖a‖ ^ 2 * ‖a - b‖ + ‖Kop‖ * ((‖a‖ + ‖b‖) * ‖a - b‖) * ‖b‖ := by gcongr
    _ = _ := by ring

lemma continuous_nl : Continuous (nl Kop) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun w : L4 => ‖Kop‖ * (‖w‖ ^ 2 + (‖w‖ + ‖v‖) * ‖v‖) * ‖w - v‖) (𝓝 v)
      (𝓝 0) := by
    have : Continuous fun w : L4 => ‖Kop‖ * (‖w‖ ^ 2 + (‖w‖ + ‖v‖) * ‖v‖) * ‖w - v‖ := by
      fun_prop
    simpa using this.tendsto v
  exact squeeze_zero (fun w => norm_nonneg _) (fun w => norm_nl_sub_le Kop w v) hg

lemma dens_shift (q : Space) (v : L4) : dens (shift 4 q v) = translate q (dens v) := by
  have hmp := (measurePreserving_add_right (volume : Measure Space) q).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [coeFn_dens (shift 4 q v), shift_apply_ae 4 q v,
    translate_apply_ae q (dens v), (coeFn_dens v).comp_tendsto hmp.tendsto_ae] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  exact h₄.symm

/-- The nonlinearity commutes with translations when `𝒦` does. -/
lemma nl_shift (hK : ∀ q f, Kop (translate q f) = translate q (Kop f)) (q : Space) (v : L4) :
    nl Kop (shift 4 q v) = shift (4 / 3) q (nl Kop v) := by
  have hmp := (measurePreserving_add_right (volume : Measure Space) q).quasiMeasurePreserving
  have hpot : pot Kop (shift 4 q v) = translate q (pot Kop v) := by
    rw [pot, pot, dens_shift, hK]
  apply Lp.ext
  filter_upwards [coeFn_nl Kop (shift 4 q v), shift_apply_ae 4 q v,
    shift_apply_ae (4 / 3) q (nl Kop v), translate_apply_ae q (pot Kop v),
    (coeFn_nl Kop v).comp_tendsto hmp.tendsto_ae] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, hpot, h₄]
  exact h₅.symm

end Space

/-! ## C. The nonlinearity in space-time -/

section SpaceTime

/-- Hölder's inequality in time for a function bounded by a constant on `[0, T]`. -/
lemma eLpNorm_indicator_le_const {X : Type*} [NormedAddCommGroup X] {f : ℝ → X}
    (hf : AEStronglyMeasurable f) {c : ℝ} (h : ∀ᵐ t, ‖f t‖ ≤ c) (T : ℝ) :
    eLpNorm ((Icc 0 T).indicator f) (8 / 5) volume ≤
      ENNReal.ofReal c * ENNReal.ofReal T ^ (5 / 8 : ℝ) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
  refine (eLpNorm_le_of_ae_bound hf.restrict (ae_restrict_of_ae h)).trans (le_of_eq ?_)
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, toReal_eight_fifths, mul_comm]
  norm_num

/-- Hölder's inequality in time `‖f‖_{L^{8/5}(0,T)} ≤ c ‖g‖_{L^{8/3}} T^{1/4}` for a pointwise
bound `‖f‖ ≤ c ‖g‖`. -/
lemma eLpNorm_indicator_le_mul {X W : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    {f : ℝ → X} (hf : AEStronglyMeasurable f) {g : ℝ → W} {c : ℝ}
    (h : ∀ᵐ t, ‖f t‖ ≤ c * ‖g t‖) (T : ℝ) :
    eLpNorm ((Icc 0 T).indicator f) (8 / 5) volume ≤
      ENNReal.ofReal c * eLpNorm g (8 / 3) volume * ENNReal.ofReal T ^ (1 / 4 : ℝ) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
  have hle : (8 / 5 : ℝ≥0∞) ≤ 8 / 3 := ENNReal.div_le_div_left (by norm_num) _
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle hf.restrict).trans ?_
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, toReal_eight_fifths,
    toReal_eight_thirds, show (1 / (8 / 5) - 1 / (8 / 3) : ℝ) = 1 / 4 by norm_num]
  refine mul_le_mul_left ?_ _
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.restrict (ae_restrict_of_ae h) _).trans ?_
  exact mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _

variable (Kop : L2E →L[ℂ] L2E)

lemma aestronglyMeasurable_nl_comp (u : Y) :
    AEStronglyMeasurable (fun t => nl Kop (u t)) volume :=
  (continuous_nl Kop).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)

open Classical in
/-- The nonlinearity `1_{[0,T]}(t) N(u(t))` as an element of `L^{8/5}_t L^{4/3}_x`, and `0` if it
is not in that space. -/
def nlT (T : ℝ) (u : Y) : Z :=
  if h : MemLp ((Icc 0 T).indicator fun t => nl Kop (u t)) (8 / 5) volume then h.toLp _ else 0

variable {Kop} {T A : ℝ}

lemma memLp_nlT {u : Y} (hu : ∀ᵐ t, ‖u t‖ ≤ A) :
    MemLp ((Icc 0 T).indicator fun t => nl Kop (u t)) (8 / 5) volume := by
  have hb : ∀ᵐ t, ‖nl Kop (u t)‖ ≤ ‖Kop‖ * A ^ 3 := by
    filter_upwards [hu] with t ht
    exact (norm_nl_le Kop _).trans (by gcongr)
  exact (eLpNorm_indicator_le_const (aestronglyMeasurable_nl_comp Kop u) hb T).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))

lemma coeFn_nlT {u : Y} (hu : ∀ᵐ t, ‖u t‖ ≤ A) :
    ⇑(nlT Kop T u) =ᵐ[volume] (Icc 0 T).indicator fun t => nl Kop (u t) := by
  simp only [nlT, memLp_nlT hu, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

lemma norm_nlT_le (hT : 0 ≤ T) (hA : 0 ≤ A) {u : Y} (hu : ∀ᵐ t, ‖u t‖ ≤ A) :
    ‖nlT Kop T u‖ ≤ ‖Kop‖ * A ^ 3 * T ^ (5 / 8 : ℝ) := by
  have hb : ∀ᵐ t, ‖nl Kop (u t)‖ ≤ ‖Kop‖ * A ^ 3 := by
    filter_upwards [hu] with t ht
    exact (norm_nl_le Kop _).trans (by gcongr)
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_nlT hu)]
  refine (eLpNorm_indicator_le_const (aestronglyMeasurable_nl_comp Kop u) hb T).trans
    (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hT (by norm_num), ← ENNReal.ofReal_mul (by positivity)]

lemma coeFn_nlT_sub {u w : Y} (hu : ∀ᵐ t, ‖u t‖ ≤ A) (hw : ∀ᵐ t, ‖w t‖ ≤ A) :
    ⇑(nlT Kop T u - nlT Kop T w) =ᵐ[volume]
      (Icc 0 T).indicator fun t => nl Kop (u t) - nl Kop (w t) := by
  filter_upwards [Lp.coeFn_sub (nlT Kop T u) (nlT Kop T w), coeFn_nlT (T := T) hu,
    coeFn_nlT (T := T) hw] with t h1 h2 h3
  refine h1.trans ((congrArg₂ (· - ·) h2 h3).trans ?_)
  by_cases ht : t ∈ Icc 0 T
  · exact (congrArg₂ (· - ·) (indicator_of_mem ht _) (indicator_of_mem ht _)).trans
      (indicator_of_mem ht (fun t => nl Kop (u t) - nl Kop (w t))).symm
  · exact (congrArg₂ (· - ·) (indicator_of_notMem ht _) (indicator_of_notMem ht _)).trans
      ((sub_zero _).trans
        (indicator_of_notMem ht (fun t => nl Kop (u t) - nl Kop (w t))).symm)

lemma norm_nl_sub_le_of_le (hA : 0 ≤ A) {a b : L4} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) :
    ‖nl Kop a - nl Kop b‖ ≤ 3 * ‖Kop‖ * A ^ 2 * ‖a - b‖ := by
  refine (norm_nl_sub_le Kop a b).trans ?_
  have hk := norm_nonneg Kop
  have hd := norm_nonneg (a - b)
  have ha0 := norm_nonneg a
  have hb0 := norm_nonneg b
  have : ‖a‖ ^ 2 + (‖a‖ + ‖b‖) * ‖b‖ ≤ 3 * A ^ 2 := by nlinarith
  calc ‖Kop‖ * (‖a‖ ^ 2 + (‖a‖ + ‖b‖) * ‖b‖) * ‖a - b‖ ≤ ‖Kop‖ * (3 * A ^ 2) * ‖a - b‖ := by
        gcongr
    _ = _ := by ring

lemma norm_nlT_sub_le (hT : 0 ≤ T) (hA : 0 ≤ A) {u w : Y} (hu : ∀ᵐ t, ‖u t‖ ≤ A)
    (hw : ∀ᵐ t, ‖w t‖ ≤ A) :
    ‖nlT Kop T u - nlT Kop T w‖ ≤ 3 * ‖Kop‖ * A ^ 2 * ‖u - w‖ * T ^ (1 / 4 : ℝ) := by
  have hb : ∀ᵐ t, ‖nl Kop (u t) - nl Kop (w t)‖ ≤ 3 * ‖Kop‖ * A ^ 2 * ‖(u - w) t‖ := by
    filter_upwards [hu, hw, Lp.coeFn_sub u w] with t h1 h2 h3
    refine (norm_nl_sub_le_of_le hA h1 h2).trans (le_of_eq ?_)
    rw [h3, Pi.sub_apply]
  have hc : 0 ≤ 3 * ‖Kop‖ * A ^ 2 := by positivity
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_nlT_sub hu hw)]
  refine (eLpNorm_indicator_le_mul ((aestronglyMeasurable_nl_comp Kop u).sub
    (aestronglyMeasurable_nl_comp Kop w)) hb T).trans (le_of_eq ?_)
  have e1 : eLpNorm (fun t => (u - w) t) (8 / 3) volume = ENNReal.ofReal ‖u - w‖ :=
    (Lp.eNorm_def _).symm.trans (ofReal_norm _).symm
  rw [e1, ENNReal.ofReal_rpow_of_nonneg hT (by norm_num), ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (by positivity)]

lemma bound_shift {u : Y} (hu : ∀ᵐ t, ‖u t‖ ≤ A) (q : Space) :
    ∀ᵐ t, ‖shiftMixed 4 (8 / 3) q u t‖ ≤ A := by
  filter_upwards [hu, shiftMixed_apply_ae 4 (8 / 3) q u] with t h1 h2
  rw [h2, LinearIsometry.norm_map]
  exact h1

/-- The truncated nonlinearity commutes with translations. -/
lemma nlT_shift (hK : ∀ q f, Kop (translate q f) = translate q (Kop f)) {u : Y}
    (hu : ∀ᵐ t, ‖u t‖ ≤ A) (q : Space) :
    nlT Kop T (shiftMixed 4 (8 / 3) q u) = shiftMixed (4 / 3) (8 / 5) q (nlT Kop T u) := by
  apply Lp.ext
  filter_upwards [coeFn_nlT (T := T) (bound_shift hu q),
    shiftMixed_apply_ae (4 / 3) (8 / 5) q (nlT Kop T u), coeFn_nlT (T := T) hu,
    shiftMixed_apply_ae 4 (8 / 3) q u] with t h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ (h2.trans (congrArg (shift (4 / 3) q) h3)).symm)
  by_cases ht : t ∈ Icc 0 T
  · refine (indicator_of_mem ht _).trans (Eq.trans ?_
      (congrArg (shift (4 / 3) q) (indicator_of_mem ht _)).symm)
    exact (congrArg (nl Kop) h4).trans (nl_shift Kop hK q (u t))
  · refine (indicator_of_notMem ht _).trans (Eq.trans ?_
      (congrArg (shift (4 / 3) q) (indicator_of_notMem ht _)).symm)
    exact (map_zero _).symm

end SpaceTime

/-! ## D. The Duhamel map -/

section Flow

/-- The curve `e^{itΔ}a + ∫_{s<t} e^{i(t-s)Δ}F(s) ds` in `L²`. -/
def curveOf (a : L2E) (F : Z) (t : ℝ) : L2E := schrodinger t a + duhamel (4 / 3) (8 / 5) t F

lemma continuous_curveOf (a : L2E) (F : Z) : Continuous (curveOf a F) :=
  (continuous_schrodinger a).add (continuous_duhamel (by finiteness) F)

lemma curveOf_sub (a b : L2E) (F G : Z) (t : ℝ) :
    curveOf a F t - curveOf b G t = curveOf (a - b) (F - G) t := by
  simp only [curveOf, duhamel, map_sub]
  abel

lemma norm_curveOf_le (a : L2E) (F : Z) (t : ℝ) : ‖curveOf a F t‖ ≤ ‖a‖ + freeConst * ‖F‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_schrodinger t a).le (norm_duhamel_le' t F))

lemma translate_curveOf (q : Space) (a : L2E) (F : Z) (t : ℝ) :
    translate q (curveOf a F t) = curveOf (translate q a) (shiftMixed (4 / 3) (8 / 5) q F) t := by
  calc translate q (curveOf a F t) =
        translate q (schrodinger t a) + translate q (duhamel (4 / 3) (8 / 5) t F) :=
        (translate q).map_add _ _
    _ = _ := congrArg₂ (· + ·) (translate_schrodinger q t a) (duhamel_shift t q F).symm

lemma eLpNorm_curveOf_le (a : L2E) (F : Z) :
    eLpNorm (fun t => eLpNorm (curveOf a F t) 4 volume) (8 / 3) volume ≤
      ENNReal.ofReal (freeConst * ‖a‖) + ENNReal.ofReal (duhamelConst * ‖F‖) := by
  set f : ℝ → ℝ≥0∞ := fun t => eLpNorm (schrodinger t a) 4 volume
  set g : ℝ → ℝ≥0∞ := fun t => eLpNorm (duhamel (4 / 3) (8 / 5) t F) 4 volume
  have hpt : ∀ t, ‖eLpNorm (curveOf a F t) 4 volume‖ₑ ≤ ‖(f + g) t‖ₑ := fun t => by
    rw [eNorm_eq_self, eNorm_eq_self, curveOf, eLpNorm_congr_ae (Lp.coeFn_add _ _)]
    exact eLpNorm_add_le (by norm_num)
  calc eLpNorm (fun t => eLpNorm (curveOf a F t) 4 volume) (8 / 3) volume ≤
        eLpNorm (f + g) (8 / 3) volume :=
        eLpNorm_mono_eNorm ((measurable_eLpNorm_comp (continuous_curveOf a F)
          4).aemeasurable.aestronglyMeasurable) hpt
    _ ≤ eLpNorm f (8 / 3) volume + eLpNorm g (8 / 3) volume := eLpNorm_add_le (Fact.out)
    _ ≤ _ := add_le_add (eLpNorm_schrodinger_le a) (eLpNorm_duhamel_le F)

lemma eLpNorm_liftLp_curveOf_le (a : L2E) (F : Z) :
    eLpNorm (fun t => liftLp 4 (curveOf a F t)) (8 / 3) volume ≤
      ENNReal.ofReal (freeConst * ‖a‖) + ENNReal.ofReal (duhamelConst * ‖F‖) := by
  refine (eLpNorm_mono_eNorm (stronglyMeasurable_liftLp (by norm_num)
    (continuous_curveOf a F)).aestronglyMeasurable fun t => ?_).trans (eLpNorm_curveOf_le a F)
  rw [eNorm_eq_self]
  exact enorm_liftLp_le _

lemma memLp_flowOf (T : ℝ) (a : L2E) (F : Z) :
    MemLp ((Icc 0 T).indicator fun t => liftLp 4 (curveOf a F t)) (8 / 3) volume :=
  (eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet).trans_lt
    ((eLpNorm_liftLp_curveOf_le a F).trans_lt (by finiteness))

/-- The Duhamel map `1_{[0,T]}(t)(e^{itΔ}a + ∫_{s<t} e^{i(t-s)Δ}F(s) ds)` into
`L^{8/3}_t L⁴_x`. -/
def flowOf (T : ℝ) (a : L2E) (F : Z) : Y := (memLp_flowOf T a F).toLp _

lemma coeFn_flowOf (T : ℝ) (a : L2E) (F : Z) :
    ⇑(flowOf T a F) =ᵐ[volume] (Icc 0 T).indicator fun t => liftLp 4 (curveOf a F t) :=
  MemLp.coeFn_toLp _

lemma norm_flowOf_sub_le (T : ℝ) (a b : L2E) (F G : Z) :
    ‖flowOf T a F - flowOf T b G‖ ≤ freeConst * ‖a - b‖ + duhamelConst * ‖F - G‖ := by
  have hae : ⇑(flowOf T a F - flowOf T b G) =ᵐ[volume] (Icc 0 T).indicator
      fun t => liftLp 4 (curveOf a F t) - liftLp 4 (curveOf b G t) := by
    filter_upwards [Lp.coeFn_sub (flowOf T a F) (flowOf T b G), coeFn_flowOf T a F,
      coeFn_flowOf T b G] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases ht : t ∈ Icc 0 T
    · simp only [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, sub_zero]
  have hpt : ∀ t, ‖liftLp 4 (curveOf a F t) - liftLp 4 (curveOf b G t)‖ₑ ≤
      ‖eLpNorm (curveOf (a - b) (F - G) t) 4 volume‖ₑ := fun t => by
    rw [eNorm_eq_self, ← curveOf_sub]
    exact enorm_liftLp_sub_le _ _
  have := freeConst_nonneg
  have := duhamelConst_nonneg
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [Lp.eNorm_def, eLpNorm_congr_ae hae]
  refine (eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet).trans
    ((eLpNorm_mono_eNorm ((stronglyMeasurable_liftLp (by norm_num) (continuous_curveOf a F)).sub
      (stronglyMeasurable_liftLp (by norm_num) (continuous_curveOf b G))).aestronglyMeasurable
        hpt).trans ((eLpNorm_curveOf_le _ _).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (mul_nonneg freeConst_nonneg (norm_nonneg _))
    (mul_nonneg duhamelConst_nonneg (norm_nonneg _))]

lemma liftLp_translate (q : Space) (v : L2E) :
    liftLp 4 (translate q v) = shift 4 q (liftLp 4 v) := by
  have hmp := measurePreserving_add_right (volume : Measure Space) q
  have heq : eLpNorm (translate q v) 4 volume = eLpNorm v 4 volume := by
    rw [eLpNorm_congr_ae (translate_apply_ae q v)]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable v) hmp
  by_cases h : MemLp v 4 volume
  · have h' : MemLp (translate q v) 4 volume := by
      change eLpNorm _ 4 volume < ⊤
      rw [heq]
      exact h
    rw [liftLp_of_memLp h', liftLp_of_memLp h]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp h', shift_apply_ae 4 q (h.toLp v), translate_apply_ae q v,
      (MemLp.coeFn_toLp h).comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae]
      with x h1 h2 h3 h4
    rw [h1, h2, h3]
    exact h4.symm
  · have h' : ¬MemLp (translate q v) 4 volume := by
      intro h'
      apply h
      change eLpNorm _ 4 volume < ⊤
      rw [← heq]
      exact h'
    rw [liftLp_of_not_memLp h', liftLp_of_not_memLp h, map_zero]

/-- Translations commute with the Duhamel map. -/
lemma shiftMixed_flowOf (T : ℝ) (q : Space) (a : L2E) (F : Z) :
    shiftMixed 4 (8 / 3) q (flowOf T a F) =
      flowOf T (translate q a) (shiftMixed (4 / 3) (8 / 5) q F) := by
  apply Lp.ext
  filter_upwards [shiftMixed_apply_ae 4 (8 / 3) q (flowOf T a F), coeFn_flowOf T a F,
    coeFn_flowOf T (translate q a) (shiftMixed (4 / 3) (8 / 5) q F)] with t h1 h2 h3
  refine h1.trans (Eq.trans ?_ h3.symm)
  refine (congrArg (shift 4 q) h2).trans ?_
  by_cases ht : t ∈ Icc 0 T
  · refine (congrArg (shift 4 q) (indicator_of_mem ht _)).trans (Eq.trans ?_
      (indicator_of_mem ht _).symm)
    exact (liftLp_translate q _).symm.trans (congrArg (liftLp 4) (translate_curveOf q a F t))
  · refine (congrArg (shift 4 q) (indicator_of_notMem ht _)).trans (Eq.trans ?_
      (indicator_of_notMem ht _).symm)
    exact map_zero _

/-- The constant `K^{1/4}` of the Sobolev bound `‖w‖₄ ≤ K^{1/4}(‖w‖₂ + M)` on `ℝ³`. -/
def sobConst : ℝ := (SobolevFour.fourConst 3 ^ (1 / 4 : ℝ)).toReal

lemma sobConst_nonneg : 0 ≤ sobConst := ENNReal.toReal_nonneg

lemma ofReal_sobConst :
    ENNReal.ofReal sobConst = SobolevFour.fourConst 3 ^ (1 / 4 : ℝ) :=
  ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (SobolevFour.fourConst_lt_top (by norm_num)).ne)

/-- **The `L⁴` bound of the Duhamel map.** If the translates of `a` and `F` satisfy
`‖a(· + q) - a‖₂ ≤ Mₐ|q|` and `‖F(· + q) - F‖ ≤ M_F|q|`, then for almost every `t` the Duhamel
map satisfies `‖Φ(t)‖₄ ≤ K^{1/4}(‖a‖₂ + C‖F‖ + Mₐ + C M_F)`. -/
lemma norm_apply_flowOf_le (T : ℝ) (a : L2E) (F : Z) {Ma MF : ℝ} (hMa : 0 ≤ Ma)
    (hMF : 0 ≤ MF) (ha : ∀ q, ‖translate q a - a‖ ≤ Ma * ‖q‖)
    (hF : ∀ q, ‖shiftMixed (4 / 3) (8 / 5) q F - F‖ ≤ MF * ‖q‖) :
    ∀ᵐ t, ‖flowOf T a F t‖ ≤ sobConst * (‖a‖ + freeConst * ‖F‖ + (Ma + freeConst * MF)) := by
  have hC := freeConst_nonneg
  have hS := sobConst_nonneg
  filter_upwards [coeFn_flowOf T a F] with t ht
  rw [ht]
  by_cases hm : t ∈ Icc 0 T
  · rw [indicator_of_mem hm]
    have hM : 0 ≤ Ma + freeConst * MF := by positivity
    have hv : ∀ q, ‖translate q (curveOf a F t) - curveOf a F t‖ ≤
        (Ma + freeConst * MF) * ‖q‖ := by
      intro q
      rw [translate_curveOf, curveOf_sub]
      refine (norm_curveOf_le _ _ t).trans ?_
      have h1 := ha q
      have h2 := hF q
      have := norm_nonneg q
      nlinarith
    have h4 : eLpNorm (curveOf a F t) 4 volume ≤
        ENNReal.ofReal (sobConst * (‖curveOf a F t‖ + (Ma + freeConst * MF))) := by
      refine (eLpNorm_four_le_of_translate (d := 3) le_rfl hM hv).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hS, ofReal_sobConst]
    have hl : ‖liftLp 4 (curveOf a F t)‖ ≤
        sobConst * (‖curveOf a F t‖ + (Ma + freeConst * MF)) :=
      norm_le_of_enorm_le (by positivity) ((enorm_liftLp_le _).trans h4)
    refine hl.trans ?_
    gcongr
    exact norm_curveOf_le a F t
  · rw [indicator_of_notMem hm, norm_zero]
    positivity

end Flow


/-! ## E. Local well-posedness -/

section WellPosedness

variable (Kop : L2E →L[ℂ] L2E)

/-- The Duhamel map `u ↦ 1_{[0,T]}(e^{itΔ}u₀ + ∫_0^t e^{i(t-s)Δ}N(u(s)) ds)` of the equation
`∂ₜu = iΔu + 𝒦(|u|²)u`. -/
def duhamelMap (u₀ : L2E) (T : ℝ) (u : Y) : Y := flowOf T u₀ (nlT Kop T u)

/-- The set of `u ∈ L^{8/3}_t L⁴_x` with `‖u(t)‖₄ ≤ A` for almost every `t` and
`‖u(· + q) - u‖ ≤ B|q|` for every `q`. -/
def solutionSet (A B : ℝ) : Set Y :=
  {u | (∀ᵐ t, ‖u t‖ ≤ A) ∧ ∀ q, ‖shiftMixed 4 (8 / 3) q u - u‖ ≤ B * ‖q‖}

lemma isClosed_ae_norm_le (A : ℝ) : IsClosed {u : Y | ∀ᵐ t, ‖u t‖ ≤ A} := by
  refine IsSeqClosed.isClosed fun {f u} hf hu => ?_
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hall : ∀ᵐ t, ∀ n, ‖f (ns n) t‖ ≤ A := ae_all_iff.2 fun n => hf (ns n)
  filter_upwards [hall, hns] with t h1 h2
  exact le_of_tendsto' h2.norm h1

lemma isClosed_solutionSet (A B : ℝ) : IsClosed (solutionSet A B) := by
  have h : solutionSet A B = {u : Y | ∀ᵐ t, ‖u t‖ ≤ A} ∩
      ⋂ q, {u : Y | ‖shiftMixed 4 (8 / 3) q u - u‖ ≤ B * ‖q‖} := by
    ext u
    simp [solutionSet]
  rw [h]
  exact (isClosed_ae_norm_le A).inter (isClosed_iInter fun q => isClosed_le
    ((shiftMixed 4 (8 / 3) q).continuous.sub continuous_id).norm continuous_const)

lemma zero_mem_solutionSet {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : (0 : Y) ∈ solutionSet A B := by
  refine ⟨?_, fun q => ?_⟩
  · filter_upwards [Lp.coeFn_zero (Lp ℂ 4 (volume : Measure Space)) (8 / 3) volume] with t ht
    rw [ht, Pi.zero_apply, norm_zero]
    exact hA
  · rw [map_zero, sub_zero, norm_zero]
    positivity

variable {Kop} (hK : ∀ q f, Kop (translate q f) = translate q (Kop f)) (u₀ : L2E) {M₀ : ℝ}
  (hM₀ : 0 ≤ M₀) (h₀ : ∀ q, ‖translate q u₀ - u₀‖ ≤ M₀ * ‖q‖)

include hK hM₀ h₀ in
lemma mapsTo_duhamelMap {A B T δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hTδ : T ^ (1 / 4 : ℝ) = δ) (hT58 : T ^ (5 / 8 : ℝ) ≤ δ)
    (hA2 : 2 * sobConst * (‖u₀‖ + M₀) ≤ A) (hB2 : 2 * freeConst * M₀ ≤ B)
    (hs1 : δ * (2 * sobConst * (freeConst * ‖Kop‖ * A ^ 2 + 3 * freeConst * ‖Kop‖ * A * B)) ≤ 1)
    (hs2 : δ * (6 * duhamelConst * ‖Kop‖ * A ^ 2) ≤ 1) :
    MapsTo (duhamelMap Kop u₀ T) (solutionSet A B) (solutionSet A B) := by
  intro u ⟨hu1, hu2⟩
  have hk := norm_nonneg Kop
  have hC := freeConst_nonneg
  have hD := duhamelConst_nonneg
  have hS := sobConst_nonneg
  have hm := norm_nonneg u₀
  have hF : ‖nlT Kop T u‖ ≤ ‖Kop‖ * A ^ 3 * δ :=
    (norm_nlT_le hT hA hu1).trans (mul_le_mul_of_nonneg_left hT58 (by positivity))
  have hMF : 0 ≤ 3 * ‖Kop‖ * A ^ 2 * B * δ := by positivity
  have hFq : ∀ q, ‖shiftMixed (4 / 3) (8 / 5) q (nlT Kop T u) - nlT Kop T u‖ ≤
      3 * ‖Kop‖ * A ^ 2 * B * δ * ‖q‖ := by
    intro q
    have e := nlT_shift (T := T) hK hu1 q
    calc ‖shiftMixed (4 / 3) (8 / 5) q (nlT Kop T u) - nlT Kop T u‖ =
          ‖nlT Kop T (shiftMixed 4 (8 / 3) q u) - nlT Kop T u‖ :=
          congrArg (fun x => ‖x - nlT Kop T u‖) e.symm
      _ ≤ 3 * ‖Kop‖ * A ^ 2 * ‖shiftMixed 4 (8 / 3) q u - u‖ * T ^ (1 / 4 : ℝ) :=
          norm_nlT_sub_le hT hA (bound_shift hu1 q) hu1
      _ ≤ 3 * ‖Kop‖ * A ^ 2 * (B * ‖q‖) * δ :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu2 q) (by positivity))
            (by positivity)).trans_eq (congrArg _ hTδ)
      _ = 3 * ‖Kop‖ * A ^ 2 * B * δ * ‖q‖ := by ring
  refine ⟨?_, fun q => ?_⟩
  · filter_upwards [norm_apply_flowOf_le T u₀ (nlT Kop T u) hM₀ hMF h₀ hFq] with t ht
    refine ht.trans ?_
    have f2 : sobConst * freeConst * ‖nlT Kop T u‖ ≤
        sobConst * freeConst * (‖Kop‖ * A ^ 3 * δ) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    have f3 := mul_le_mul_of_nonneg_left hs1 hA
    linarith
  · have hq := norm_nonneg q
    calc ‖shiftMixed 4 (8 / 3) q (duhamelMap Kop u₀ T u) - duhamelMap Kop u₀ T u‖ =
          ‖flowOf T (translate q u₀) (shiftMixed (4 / 3) (8 / 5) q (nlT Kop T u)) -
            flowOf T u₀ (nlT Kop T u)‖ :=
          congrArg (fun x => ‖x - flowOf T u₀ (nlT Kop T u)‖) (shiftMixed_flowOf T q u₀ _)
      _ ≤ freeConst * ‖translate q u₀ - u₀‖ + duhamelConst *
            ‖shiftMixed (4 / 3) (8 / 5) q (nlT Kop T u) - nlT Kop T u‖ :=
          norm_flowOf_sub_le T _ _ _ _
      _ ≤ freeConst * (M₀ * ‖q‖) + duhamelConst * (3 * ‖Kop‖ * A ^ 2 * B * δ * ‖q‖) := by
          gcongr
          · exact h₀ q
          · exact hFq q
      _ ≤ B * ‖q‖ := by
          have f1 := mul_le_mul_of_nonneg_right hB2 hq
          have f2 := mul_le_mul_of_nonneg_right hs2 (mul_nonneg hB hq)
          linarith

lemma dist_duhamelMap_le {A B T δ : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (hTδ : T ^ (1 / 4 : ℝ) = δ)
    (hs2 : δ * (6 * duhamelConst * ‖Kop‖ * A ^ 2) ≤ 1) {u w : Y} (hu : u ∈ solutionSet A B)
    (hw : w ∈ solutionSet A B) :
    dist (duhamelMap Kop u₀ T u) (duhamelMap Kop u₀ T w) ≤ 1 / 2 * dist u w := by
  rw [dist_eq_norm, dist_eq_norm]
  have hD := duhamelConst_nonneg
  have hk := norm_nonneg Kop
  have hd := norm_nonneg (u - w)
  refine (norm_flowOf_sub_le T _ _ _ _).trans ?_
  have h0 : freeConst * ‖u₀ - u₀‖ = 0 := by rw [sub_self, norm_zero, mul_zero]
  have h1 : ‖nlT Kop T u - nlT Kop T w‖ ≤ 3 * ‖Kop‖ * A ^ 2 * ‖u - w‖ * δ :=
    (norm_nlT_sub_le hT hA hu.1 hw.1).trans_eq (congrArg _ hTδ)
  have h2 := mul_le_mul_of_nonneg_left h1 hD
  have f := mul_le_mul_of_nonneg_right hs2 hd
  linarith

/-- The bound `2K^{1/4}(m + M₀)` of `‖u(t)‖₄` for data with `‖u₀‖₂ = m` and
`‖u₀(· + q) - u₀‖₂ ≤ M₀|q|`. -/
def normBound (m M₀ : ℝ) : ℝ := 2 * sobConst * (m + M₀)

/-- The bound `2CM₀` of the difference quotients in `L^{8/3}_t L⁴_x`. -/
def shiftBound (M₀ : ℝ) : ℝ := 2 * freeConst * M₀

/-- The smallness factor `δ = T^{1/4}` of the existence time. -/
def smallness (k A B : ℝ) : ℝ :=
  (1 + 2 * sobConst * (freeConst * k * A ^ 2 + 3 * freeConst * k * A * B) +
    6 * duhamelConst * k * A ^ 2)⁻¹

/-- The existence time `δ⁴`, which depends only on `‖𝒦‖`, `‖u₀‖₂` and the `H¹` bound `M₀`. -/
def existenceTime (k m M₀ : ℝ) : ℝ := smallness k (normBound m M₀) (shiftBound M₀) ^ 4

section Smallness

variable {k A B : ℝ} (hk : 0 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B)
include hk hA hB

lemma one_le_smallness_inv :
    1 ≤ 1 + 2 * sobConst * (freeConst * k * A ^ 2 + 3 * freeConst * k * A * B) +
      6 * duhamelConst * k * A ^ 2 := by
  have := freeConst_nonneg
  have := duhamelConst_nonneg
  have := sobConst_nonneg
  have : 0 ≤ 2 * sobConst * (freeConst * k * A ^ 2 + 3 * freeConst * k * A * B) := by positivity
  have : 0 ≤ 6 * duhamelConst * k * A ^ 2 := by positivity
  linarith

lemma smallness_pos : 0 < smallness k A B :=
  inv_pos.2 (zero_lt_one.trans_le (one_le_smallness_inv hk hA hB))

lemma smallness_le_one : smallness k A B ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_smallness_inv hk hA hB)

lemma smallness_mul_le :
    smallness k A B * (2 * sobConst * (freeConst * k * A ^ 2 + 3 * freeConst * k * A * B)) ≤ 1 ∧
      smallness k A B * (6 * duhamelConst * k * A ^ 2) ≤ 1 := by
  have := freeConst_nonneg
  have := duhamelConst_nonneg
  have := sobConst_nonneg
  have hx : 0 ≤ 2 * sobConst * (freeConst * k * A ^ 2 + 3 * freeConst * k * A * B) := by
    positivity
  have hy : 0 ≤ 6 * duhamelConst * k * A ^ 2 := by positivity
  have hpos : 0 < 1 + 2 * sobConst * (freeConst * k * A ^ 2 + 3 * freeConst * k * A * B) +
      6 * duhamelConst * k * A ^ 2 := by linarith
  unfold smallness
  constructor
  · rw [inv_mul_le_iff₀ hpos]
    linarith
  · rw [inv_mul_le_iff₀ hpos]
    linarith

lemma rpow_quarter_smallness : (smallness k A B ^ 4) ^ (1 / 4 : ℝ) = smallness k A B := by
  rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (smallness_pos hk hA hB).le (by norm_num)

lemma rpow_five_eighths_smallness_le :
    (smallness k A B ^ 4) ^ (5 / 8 : ℝ) ≤ smallness k A B := by
  have h0 := smallness_pos hk hA hB
  have h1 := smallness_le_one hk hA hB
  calc (smallness k A B ^ 4) ^ (5 / 8 : ℝ) ≤ (smallness k A B ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (pow_pos h0 4) (pow_le_one₀ h0.le h1) (by norm_num)
    _ = smallness k A B := rpow_quarter_smallness hk hA hB

end Smallness

lemma existenceTime_pos {k m M₀ : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (hM₀ : 0 ≤ M₀) :
    0 < existenceTime k m M₀ := by
  have := freeConst_nonneg
  have := sobConst_nonneg
  exact pow_pos (smallness_pos hk (by unfold normBound; positivity)
    (by unfold shiftBound; positivity)) 4

include hK hM₀ h₀ in
/-- **Local well-posedness in `H¹(ℝ³)` for an interaction commuting with translations.** Let
`𝒦` be a bounded operator on `L²(ℝ³)` commuting with translations and let `u₀ ∈ L²(ℝ³)` satisfy
`‖u₀(· + q) - u₀‖₂ ≤ M₀|q|`. Then the Duhamel equation
`u(t) = 1_{[0,T]}(t)(e^{itΔ}u₀ + ∫_0^t e^{i(t-s)Δ}𝒦(|u|²)u(s) ds)` has a unique solution in the
set of `u ∈ L^{8/3}_t L⁴_x` with `‖u(t)‖₄ ≤ 2K^{1/4}(‖u₀‖₂ + M₀)` and
`‖u(· + q) - u‖ ≤ 2CM₀|q|`, where the existence time `T > 0` depends only on `‖𝒦‖`, `‖u₀‖₂`
and `M₀`. -/
theorem exists_unique_solution :
    ∃! u : Y, u ∈ solutionSet (normBound ‖u₀‖ M₀) (shiftBound M₀) ∧
      duhamelMap Kop u₀ (existenceTime ‖Kop‖ ‖u₀‖ M₀) u = u := by
  have hk := norm_nonneg Kop
  have hC := freeConst_nonneg
  have hS := sobConst_nonneg
  have hm := norm_nonneg u₀
  have hA : 0 ≤ normBound ‖u₀‖ M₀ := by unfold normBound; positivity
  have hB : 0 ≤ shiftBound M₀ := by unfold shiftBound; positivity
  have hT := (existenceTime_pos hk hm hM₀).le
  have hTδ := rpow_quarter_smallness hk hA hB
  have hs := smallness_mul_le hk hA hB
  have hsf : MapsTo (duhamelMap Kop u₀ (existenceTime ‖Kop‖ ‖u₀‖ M₀))
      (solutionSet (normBound ‖u₀‖ M₀) (shiftBound M₀))
      (solutionSet (normBound ‖u₀‖ M₀) (shiftBound M₀)) :=
    mapsTo_duhamelMap hK u₀ hM₀ h₀ hA hB hT (smallness_pos hk hA hB).le hTδ
      (rpow_five_eighths_smallness_le hk hA hB) le_rfl le_rfl hs.1 hs.2
  have hdist : ∀ {u w : Y}, u ∈ solutionSet (normBound ‖u₀‖ M₀) (shiftBound M₀) →
      w ∈ solutionSet (normBound ‖u₀‖ M₀) (shiftBound M₀) →
      dist (duhamelMap Kop u₀ (existenceTime ‖Kop‖ ‖u₀‖ M₀) u)
        (duhamelMap Kop u₀ (existenceTime ‖Kop‖ ‖u₀‖ M₀) w) ≤ 1 / 2 * dist u w :=
    fun hu hw => dist_duhamelMap_le u₀ hA hT hTδ hs.2 hu hw
  have hc : ContractingWith (1 / 2 : NNReal) (hsf.restrict _ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    exact hdist x.2 y.2
  obtain ⟨u, hu, hfix, -⟩ := hc.exists_fixedPoint' (isClosed_solutionSet _ _).isComplete hsf
    (zero_mem_solutionSet hA hB) (edist_ne_top _ _)
  refine ⟨u, ⟨hu, hfix⟩, fun w ⟨hw, hwfix⟩ => ?_⟩
  have h := hdist hw hu
  rw [hwfix, hfix] at h
  exact dist_le_zero.1 (by linarith [dist_nonneg (x := w) (y := u)])

include hM₀ h₀ in
/-- **Local well-posedness in `H¹(ℝ³)` with a dipolar interaction.** The conclusion of
`exists_unique_solution` holds for every Fourier multiplier `𝒦` with an essentially bounded
symbol, such as the contact plus dipole–dipole interaction `-i(g + C_dd(3cos²θ - 1))`. -/
theorem exists_unique_solution_multiplier {a : Space → ℂ} (ha : MemLp a ⊤ volume) :
    ∃! u : Y, u ∈ solutionSet (normBound ‖u₀‖ M₀) (shiftBound M₀) ∧
      duhamelMap (multiplier ha) u₀ (existenceTime ‖multiplier ha‖ ‖u₀‖ M₀) u = u :=
  exists_unique_solution (fun q f => (translate_multiplier q ha f).symm) u₀ hM₀ h₀

end WellPosedness

end DipolarSchrodinger
