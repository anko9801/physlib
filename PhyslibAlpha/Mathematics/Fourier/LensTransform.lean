/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.StrichartzHomogeneous

/-!
# The lens transform and Strichartz estimates in a harmonic trap

For a trap frequency `ω > 0` and `|t| < π/(4ω)`, the lens transform
`(ℒ_t f)(x) = cos(2ωt)^{-d/2} e^{-iω tan(2ωt)|x|²/2} (e^{isΔ}f)(x / cos(2ωt))`, with
`s = tan(2ωt)/(2ω)`, turns the free evolution into the evolution in the harmonic trap: a direct
computation shows that `u(t) = ℒ_t f` solves `i∂ₜu = -Δu + ω²|x|²u` with `u(0) = f`. This file
proves the Strichartz estimate for `ℒ_t` on the whole interval `|t| < π/(4ω)`, with the constant of
the free estimate.

## i. Overview

The chirp has modulus one and the dilation by `c = cos(2ωt)` scales the `L^r` norm by `c^{d/r}`,
so `‖ℒ_t f‖_r = c^{d/r - d/2}‖e^{isΔ}f‖_r`. For an admissible pair, `q(d/r - d/2) = -2`, so
`‖ℒ_t f‖_r^q = c^{-2}‖e^{isΔ}f‖_r^q`, and `c^{-2} = ds/dt`. The substitution `s = tan(2ωt)/(2ω)`
maps `(-π/(4ω), π/(4ω))` onto `ℝ`, so the time integral of `‖ℒ_t f‖_r^q` over that interval
equals the time integral of `‖e^{isΔ}f‖_r^q` over `ℝ`, and the free homogeneous Strichartz
estimate applies. The case `r = 2` shows that `ℒ_t` preserves the `L²` norm.

That `ℒ_t f` solves the equation in the trap is the classical computation of Niederer and Carles,
and is not formalized here; the free group and the substitution are.

## ii. Key results

- `LensTransform.eLpNorm_lens` : `‖ℒ_t f‖_r = c^{-d/2}(c^d)^{1/r}‖e^{isΔ}f‖_r`.
- `LensTransform.eLpNorm_lens_two` : the lens transform preserves the `L²` norm.
- `LensTransform.lintegral_eLpNorm_lens_rpow_le` : the Strichartz estimate in a harmonic trap.

## iii. Table of contents

- A. Dilations
- B. The lens transform
- C. The change of time
- D. The Strichartz estimate

## iv. References

* U. Niederer, *The maximal kinematical invariance group of the harmonic oscillator*, Helv. Phys.
  Acta 46 (1973).
* R. Carles, *Remarks on nonlinear Schrödinger equations with harmonic potential*, Ann. Henri
  Poincaré 3 (2002).
* T. Tao, *Nonlinear Dispersive Equations*, CBMS 106, AMS (2006), Exercise 2.28.
-/

@[expose] public noncomputable section

namespace LensTransform

open MeasureTheory Set Dispersive Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

/-! ## A. Dilations -/

section Dilation

lemma map_inv_smul {c : ℝ} (hc : 0 < c) :
    Measure.map (fun x : E => c⁻¹ • x) volume =
      ENNReal.ofReal (c ^ finrank ℝ E) • (volume : Measure E) := by
  rw [Measure.map_addHaar_smul (volume : Measure E) (inv_ne_zero hc.ne'), inv_pow, inv_inv,
    abs_of_pos (by positivity)]

lemma aestronglyMeasurable_comp_inv_smul {g : E → ℂ} (hg : AEStronglyMeasurable g volume)
    {c : ℝ} (hc : 0 < c) : AEStronglyMeasurable (fun x => g (c⁻¹ • x)) volume := by
  have h : AEStronglyMeasurable g (Measure.map (fun x : E => c⁻¹ • x) volume) := by
    rw [map_inv_smul hc]
    exact hg.smul_measure _
  exact h.comp_aemeasurable (measurable_const_smul _).aemeasurable

/-- The dilation `g(x/c)` multiplies the `L^p` norm by `(c^d)^{1/p}`. -/
lemma eLpNorm_comp_inv_smul {g : E → ℂ} (hg : AEStronglyMeasurable g volume) {c : ℝ}
    (hc : 0 < c) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    eLpNorm (fun x => g (c⁻¹ • x)) p volume =
      ENNReal.ofReal (c ^ finrank ℝ E) ^ (1 / p).toReal * eLpNorm g p volume := by
  have h : AEStronglyMeasurable g (Measure.map (fun x : E => c⁻¹ • x) volume) := by
    rw [map_inv_smul hc]
    exact hg.smul_measure _
  rw [← Function.comp_def, ← eLpNorm_map_measure h (measurable_const_smul _).aemeasurable,
    map_inv_smul hc, eLpNorm_smul_measure_of_ne_top hp _ _ hg, smul_eq_mul]

end Dilation

/-! ## B. The lens transform -/

section Lens

/-- The scale `cos(2ωt)` of the lens transform. -/
def scale (ω t : ℝ) : ℝ := Real.cos (2 * ω * t)

/-- The time `tan(2ωt)/(2ω)` of the free evolution in the lens transform. -/
def freeTime (ω t : ℝ) : ℝ := Real.tan (2 * ω * t) / (2 * ω)

/-- The chirp `e^{-iω tan(2ωt)|x|²/2}` of the lens transform. -/
def chirp (ω t : ℝ) (x : E) : ℂ :=
  Complex.exp (((-(ω * Real.tan (2 * ω * t) / 2 * ‖x‖ ^ 2) : ℝ) : ℂ) * Complex.I)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_chirp (ω t : ℝ) (x : E) : ‖chirp ω t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_chirp (ω t : ℝ) : Continuous (chirp (E := E) ω t) := by
  unfold chirp
  fun_prop

/-- The lens transform `cos(2ωt)^{-d/2} e^{-iω tan(2ωt)|x|²/2} (e^{isΔ}f)(x / cos(2ωt))` with
`s = tan(2ωt)/(2ω)`, the evolution of `f` in the harmonic trap of frequency `ω` for
`|t| < π/(4ω)`. -/
def lens (ω t : ℝ) (f : L2E) (x : E) : ℂ :=
  (scale ω t ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) •
    (chirp ω t x * ⇑(schrodinger (freeTime ω t) f) ((scale ω t)⁻¹ • x))

/-- **The `L^r` norm of the lens transform**: `‖ℒ_t f‖_r = c^{-d/2}(c^d)^{1/r}‖e^{isΔ}f‖_r` with
`c = cos(2ωt) > 0`. -/
lemma eLpNorm_lens {ω t : ℝ} (hc : 0 < scale ω t) (f : L2E) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    eLpNorm (lens ω t f) p volume =
      ENNReal.ofReal (scale ω t ^ (-(finrank ℝ E : ℝ) / 2)) *
        (ENNReal.ofReal (scale ω t ^ finrank ℝ E) ^ (1 / p).toReal *
          eLpNorm (schrodinger (freeTime ω t) f) p volume) := by
  set g : E → ℂ := ⇑(schrodinger (freeTime ω t) f)
  have hg : AEStronglyMeasurable g volume := Lp.aestronglyMeasurable _
  have hd := aestronglyMeasurable_comp_inv_smul hg hc
  have h1 : lens ω t f = (scale ω t ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) •
      fun x => chirp ω t x * g ((scale ω t)⁻¹ • x) := rfl
  have h2 : eLpNorm (fun x => chirp ω t x * g ((scale ω t)⁻¹ • x)) p volume =
      eLpNorm (fun x => g ((scale ω t)⁻¹ • x)) p volume :=
    eLpNorm_congr_norm_ae ((continuous_chirp ω t).aestronglyMeasurable.mul hd) hd
      (ae_of_all _ fun x => by rw [norm_mul, norm_chirp, one_mul])
  rw [h1, eLpNorm_const_smul, h2, eLpNorm_comp_inv_smul hg hc hp, ← ofReal_norm,
    Real.norm_of_nonneg (by positivity)]

/-- **The lens transform preserves the `L²` norm.** -/
lemma eLpNorm_lens_two {ω t : ℝ} (hc : 0 < scale ω t) (f : L2E) :
    eLpNorm (lens ω t f) 2 volume = ‖f‖ₑ := by
  rw [eLpNorm_lens hc f (by norm_num), ← Lp.eNorm_def, ← ofReal_norm, norm_schrodinger,
    ofReal_norm, ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
    ← Real.rpow_add hc, show ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 by norm_num,
    show -(finrank ℝ E : ℝ) / 2 + finrank ℝ E * (1 / 2) = 0 by ring,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

end Lens

/-! ## C. The change of time -/

section Time

variable {ω : ℝ}

lemma two_mul_mem_Ioo (hω : 0 < ω) {t : ℝ} (ht : t ∈ Ioo (-(Real.pi / (4 * ω)))
    (Real.pi / (4 * ω))) : 2 * ω * t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨h1, h2⟩ := ht
  have h1' : -(Real.pi / (4 * ω)) * (2 * ω) < t * (2 * ω) :=
    mul_lt_mul_of_pos_right h1 (by linarith)
  have h2' : t * (2 * ω) < Real.pi / (4 * ω) * (2 * ω) := mul_lt_mul_of_pos_right h2 (by linarith)
  have e : Real.pi / (4 * ω) * (2 * ω) = Real.pi / 2 := by field_simp; ring
  constructor <;> nlinarith

lemma scale_pos (hω : 0 < ω) {t : ℝ} (ht : t ∈ Ioo (-(Real.pi / (4 * ω))) (Real.pi / (4 * ω))) :
    0 < scale ω t :=
  Real.cos_pos_of_mem_Ioo (two_mul_mem_Ioo hω ht)

lemma hasDerivAt_freeTime (hω : 0 < ω) {t : ℝ} (hc : scale ω t ≠ 0) :
    HasDerivAt (freeTime ω) (1 / scale ω t ^ 2) t := by
  have h := ((Real.hasDerivAt_tan hc).comp t ((hasDerivAt_id t).const_mul (2 * ω))).div_const
    (2 * ω)
  convert h using 1
  · ext s
    simp [freeTime]
  · unfold scale
    field_simp

lemma injOn_freeTime (hω : 0 < ω) :
    InjOn (freeTime ω) (Ioo (-(Real.pi / (4 * ω))) (Real.pi / (4 * ω))) := by
  intro a ha b hb hab
  have h := Real.strictMonoOn_tan.injOn (two_mul_mem_Ioo hω ha) (two_mul_mem_Ioo hω hb)
    (by simpa [freeTime, hω.ne'] using hab)
  have : (2 * ω) ≠ 0 := by positivity
  exact mul_left_cancel₀ this h

lemma image_freeTime (hω : 0 < ω) :
    freeTime ω '' Ioo (-(Real.pi / (4 * ω))) (Real.pi / (4 * ω)) = univ := by
  refine eq_univ_of_forall fun s => ⟨Real.arctan (2 * ω * s) / (2 * ω), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (2 * ω * s)
    have e : Real.pi / (4 * ω) * (2 * ω) = Real.pi / 2 := by field_simp; ring
    constructor
    · rw [lt_div_iff₀ (by positivity), neg_mul, e]
      exact h1
    · rw [div_lt_iff₀ (by positivity), e]
      exact h2
  · have : (2 * ω) ≠ 0 := by positivity
    simp only [freeTime, mul_div_cancel₀ _ this, Real.tan_arctan]
    field_simp

end Time

/-! ## D. The Strichartz estimate -/

section Strichartz

variable {ρ r q P : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma admissible_exponent (hρr : ρ.HolderConjugate r) (hqP : q.HolderConjugate P)
    (hadm : (finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) :
    (-(finrank ℝ E : ℝ) / 2 + finrank ℝ E * (1 / r)) * q = -2 := by
  have h1 := hρr.inv_add_inv_eq_one
  have h2 := hqP.inv_add_inv_eq_one
  have h3 : q * q⁻¹ = 1 := mul_inv_cancel₀ hqP.pos.ne'
  simp only [div_eq_mul_inv] at hadm ⊢
  linear_combination (-q) * hadm + q * (finrank ℝ E : ℝ) * h1 + 2 * q * h2 - 2 * h3

/-- **Strichartz estimate in a harmonic trap.** For an admissible pair `(q, r)` with dual exponents
`(P, ρ)`, the lens transform satisfies
`∫_{|t| < π/(4ω)} ‖ℒ_t f‖_{L^r}^q dt ≤ (C‖f‖_{L²})^q` with the constant of the free estimate. -/
theorem lintegral_eLpNorm_lens_rpow_le {ω : ℝ} (hω : 0 < ω) (hρr : ρ.HolderConjugate r)
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) (hqP : q.HolderConjugate P) (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) (f : L2E) :
    ∫⁻ t in Ioo (-(Real.pi / (4 * ω))) (Real.pi / (4 * ω)),
        eLpNorm (lens ω t f) (ENNReal.ofReal r) volume ^ q ≤
      ENNReal.ofReal ((Strichartz.adjointConstReal P * ‖f‖) ^ q) := by
  have hr0 : 0 < r := hρr.symm.pos
  have hq0 : 0 < q := hqP.pos
  have hexp := admissible_exponent hρr hqP hadm
  have hpt : EqOn (fun t => eLpNorm (lens ω t f) (ENNReal.ofReal r) volume ^ q)
      (fun t => ENNReal.ofReal |1 / scale ω t ^ 2| *
        eLpNorm (schrodinger (freeTime ω t) f) (ENNReal.ofReal r) volume ^ q)
      (Ioo (-(Real.pi / (4 * ω))) (Real.pi / (4 * ω))) := by
    intro t ht
    have hc := scale_pos hω ht
    simp only
    rw [eLpNorm_lens hc f ENNReal.ofReal_ne_top, ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_one, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le, ← Real.rpow_add hc, ← Real.rpow_mul hc.le, hexp,
      abs_of_pos (by positivity), Real.rpow_neg hc.le, one_div]
    norm_cast
  calc ∫⁻ t in Ioo (-(Real.pi / (4 * ω))) (Real.pi / (4 * ω)),
        eLpNorm (lens ω t f) (ENNReal.ofReal r) volume ^ q =
        ∫⁻ t in Ioo (-(Real.pi / (4 * ω))) (Real.pi / (4 * ω)),
          ENNReal.ofReal |1 / scale ω t ^ 2| *
            eLpNorm (schrodinger (freeTime ω t) f) (ENNReal.ofReal r) volume ^ q :=
        setLIntegral_congr_fun measurableSet_Ioo hpt
    _ = ∫⁻ s in freeTime ω '' Ioo (-(Real.pi / (4 * ω))) (Real.pi / (4 * ω)),
          eLpNorm (schrodinger s f) (ENNReal.ofReal r) volume ^ q :=
        (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
          (fun t ht => (hasDerivAt_freeTime hω (scale_pos hω ht).ne').hasDerivWithinAt)
          (injOn_freeTime hω)
          (fun s => eLpNorm (schrodinger s f) (ENNReal.ofReal r) volume ^ q)).symm
    _ = ∫⁻ s, eLpNorm (schrodinger s f) (ENNReal.ofReal r) volume ^ q := by
        rw [image_freeTime hω, Measure.restrict_univ]
    _ ≤ _ := Strichartz.lintegral_eLpNorm_schrodinger_rpow_le hρr hρ1 hρ2 hqP hP1 hP2 hadm f

end Strichartz

end LensTransform
