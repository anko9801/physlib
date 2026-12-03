/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.Strichartz

/-!
# The homogeneous Strichartz estimate

## i. Overview

For an admissible pair `(q, r)`, with dual exponents `(P, ρ)` satisfying
`d/2 · (2/ρ - 1) = 2 - 2/P`, the free Schrödinger evolution maps `L²` into `L^q_t L^r_x`:
`∫ ‖e^{itΔ}f‖_{L^r}^q dt ≤ (C‖f‖_{L²})^q`, where `C` is the constant of the dual estimate
`Strichartz.norm_adjoint_le`.

The mixed-norm dual space `(L^q L^r)* = L^P L^ρ` is not available, so the duality is carried out
by hand. For simple data and a compact time set away from `0`, the map `t ↦ e^{itΔ}φ` is
uniformly continuous into `L^r` (interpolating the dispersive `L^∞` bound with `L²`). The time
set is cut into short slices; on each slice the `L^r` norm is nearly constant and is tested
against a norming function, rescaled by `N^{q-1}`. The tested estimate for disjoint step
functions, together with an elementary inequality for the resulting sums, bounds the sliced
`L^q` norm, and the slicing error vanishes as the slices shrink. Exhausting `ℝ ∖ {0}` by annuli
gives the estimate on the whole line, and Fatou's lemma, applied pointwise in `t` through
convergence in measure, passes to general `L²` data.

## ii. Key results

- `Strichartz.lintegral_eLpNorm_schrodinger_rpow_le` : the homogeneous Strichartz estimate
  `∫ ‖e^{itΔ}f‖_{L^r}^q dt ≤ (C‖f‖_{L²})^q` for every `f ∈ L²`.
- `Strichartz.lintegral_lrNorm_rpow_le` : the same estimate for integrable simple data.
- `Strichartz.lintegral_le_of_slices` : the time-slicing estimate behind it.

## iii. Table of contents

- A. Hölder's inequality and norming functions
- B. Interpolation between `L²` and `L^∞`
- C. The tested estimate for disjoint step functions
- D. The arithmetic of time slicing
- E. The free evolution of simple data
- F. Time slicing for simple data
- G. General `L²` data

## iv. References

* T. Tao, *Nonlinear Dispersive Equations*, CBMS 106, AMS (2006), Theorem 2.3.
-/

@[expose] public noncomputable section

namespace Strichartz

open MeasureTheory Set Dispersive
open scoped ENNReal ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

/-! ## A. Hölder's inequality and norming functions -/

section Norming

variable {ρ r : ℝ}

/-- The `L^r` norm of a function as a real number. -/
def lrNorm (r : ℝ) (g : E → ℂ) : ℝ := (eLpNorm g (ENNReal.ofReal r) volume).toReal

lemma lrNorm_eq (hr : 0 < r) {g : E → ℂ} (hg : MemLp g (ENNReal.ofReal r)) :
    lrNorm r g = (∫ x, ‖g x‖ ^ r) ^ (1 / r) := by
  rw [lrNorm, hg.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ => by positivity) _), one_div]

/-- **Hölder's inequality** for the pairing `∫ ψ̄ g`. -/
lemma norm_integral_conj_mul_le (hρr : ρ.HolderConjugate r) {ψ g : E → ℂ}
    (hψ : MemLp ψ (ENNReal.ofReal ρ)) (hg : MemLp g (ENNReal.ofReal r)) :
    ‖∫ x, conj (ψ x) * g x‖ ≤ lqNorm ρ ψ * lrNorm r g := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  refine (integral_mul_norm_le_Lp_mul_Lq hρr hψ hg).trans (le_of_eq ?_)
  rw [lrNorm_eq hρr.symm.pos hg, lqNorm]

private lemma norm_mul_rpow_sub_two (hr : 1 < r) (z : ℂ) :
    ‖z * ((‖z‖ ^ (r - 2) : ℝ) : ℂ)‖ = ‖z‖ ^ (r - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, zero_mul, Real.zero_rpow (by linarith)]
  · rw [show r - 1 = 1 + (r - 2) by ring, Real.rpow_add (norm_pos_iff.2 hz), Real.rpow_one]

private lemma conj_mul_rpow_sub_two (z : ℂ) :
    conj (z * ((‖z‖ ^ (r - 2) : ℝ) : ℂ)) * z = ((‖z‖ ^ 2 * ‖z‖ ^ (r - 2) : ℝ) : ℂ) := by
  rw [map_mul, Complex.conj_ofReal, mul_comm (conj z), mul_assoc, Complex.conj_mul']
  push_cast
  ring

/-- The norming function `z |z|^{r-2} / c` of a simple function. -/
def normingFun (r c : ℝ) (s : SimpleFunc E ℂ) : SimpleFunc E ℂ :=
  s.map fun z => z * ((‖z‖ ^ (r - 2) : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma normingFun_apply (r c : ℝ) (s : SimpleFunc E ℂ) (x : E) :
    normingFun r c s x = s x * ((‖s x‖ ^ (r - 2) : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) :=
  rfl

lemma integrable_normingFun {r : ℝ} (hr : 1 < r) (c : ℝ) {s : SimpleFunc E ℂ}
    (hs : MemLp s (ENNReal.ofReal r)) : Integrable (normingFun r c s) := by
  have hsupp := s.measure_support_lt_top_of_memLp hs (ENNReal.ofReal_pos.2 (by linarith)).ne'
    ENNReal.ofReal_ne_top
  refine SimpleFunc.integrable_iff.2 fun y hy => lt_of_le_of_lt (measure_mono fun x hx => ?_) hsupp
  intro h0
  apply hy
  rw [← hx]
  simp [normingFun_apply, h0]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma norm_normingFun_rpow (hρr : ρ.HolderConjugate r) {c : ℝ} (hc : 0 < c)
    (s : SimpleFunc E ℂ) (x : E) : ‖normingFun r c s x‖ ^ ρ = ‖s x‖ ^ r * (c ^ ρ)⁻¹ := by
  rw [normingFun_apply, norm_mul, norm_mul_rpow_sub_two hρr.symm.lt, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hc.le), Real.mul_rpow (by positivity) (inv_nonneg.2 hc.le),
    ← Real.rpow_mul (norm_nonneg _), hρr.symm.sub_one_mul_conj, Real.inv_rpow hc.le]

private lemma sq_mul_rpow_sub_two (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    a ^ 2 * a ^ (r - 2) = a ^ r := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_pow two_ne_zero, zero_mul, Real.zero_rpow hr.ne']
  · rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    push_cast
    ring

private lemma lrNorm_le_add (hr : 1 ≤ r) {g h : E → ℂ} (hg : MemLp g (ENNReal.ofReal r))
    (hh : MemLp h (ENNReal.ofReal r)) : lrNorm r g ≤ lrNorm r h + lrNorm r (g - h) := by
  rw [lrNorm, lrNorm, lrNorm, ← ENNReal.toReal_add hh.eLpNorm_ne_top (hg.sub hh).eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hh.eLpNorm_ne_top,
    (hg.sub hh).eLpNorm_ne_top⟩) ?_
  calc eLpNorm g (ENNReal.ofReal r) volume = eLpNorm (h + (g - h)) (ENNReal.ofReal r) volume := by
        rw [add_sub_cancel]
    _ ≤ _ := eLpNorm_add_le (by simpa using hr)

/-- **Norming functions.** For `g ∈ L^r` and `ε > 0` there is a simple `ψ` with `‖ψ‖_ρ ≤ 1` and
`Re ∫ ψ̄ g ≥ ‖g‖_r - ε`. -/
lemma exists_norming (hρr : ρ.HolderConjugate r) {g : E → ℂ} (hg : MemLp g (ENNReal.ofReal r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : SimpleFunc E ℂ, Integrable ψ ∧ lqNorm ρ ψ ≤ 1 ∧
      lrNorm r g - ε ≤ (∫ x, conj (ψ x) * g x).re := by
  have hr1 : 1 < r := hρr.symm.lt
  have hr0 : 0 < r := by linarith
  have hρ0 : 0 < ρ := hρr.pos
  have := hρr.ennrealOfReal
  by_cases hN : lrNorm r g ≤ ε
  · refine ⟨0, integrable_zero _ _ _, ?_, ?_⟩
    · simp [lqNorm, Real.zero_rpow hρ0.ne', Real.zero_rpow (inv_pos.2 hρ0).ne']
    · simp only [FunLike.coe_zero, Pi.zero_apply, map_zero, zero_mul, integral_zero,
        Complex.zero_re]
      linarith
  push Not at hN
  obtain ⟨s, hgs, hs⟩ := hg.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  have hgs' : lrNorm r (g - ⇑s) < ε / 2 :=
    ENNReal.toReal_lt_of_lt_ofReal hgs
  have htri := lrNorm_le_add hr1.le hg hs
  set A := ∫ x, ‖s x‖ ^ r with hA
  have hsA : lrNorm r s = A ^ (1 / r) := lrNorm_eq hr0 hs
  have hApos : 0 < A := by
    have hpos : 0 < lrNorm r s := by linarith
    rw [hsA] at hpos
    rcases (integral_nonneg fun x => by positivity : 0 ≤ A).eq_or_lt with h0 | h0
    · have h0' : A = 0 := h0.symm
      rw [h0', Real.zero_rpow (by positivity)] at hpos
      exact absurd hpos (lt_irrefl _)
    · exact h0
  set c := A ^ ((r - 1) / r) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hApos _
  set ψ := normingFun r c s with hψdef
  have hψi : Integrable ψ := integrable_normingFun hr1 c hs
  have hψ1 : lqNorm ρ ψ = 1 := by
    rw [lqNorm, integral_congr_ae (ae_of_all _ fun x => norm_normingFun_rpow hρr hcpos s x),
      integral_mul_const, ← hA, hc, ← Real.rpow_mul hApos.le,
      show (r - 1) / r * ρ = 1 by rw [div_mul_eq_mul_div, hρr.symm.sub_one_mul_conj,
        div_self hr0.ne'], Real.rpow_one, mul_inv_cancel₀ hApos.ne', Real.one_rpow]
  have hψm : MemLp (conjSimple ψ) (ENNReal.ofReal ρ) :=
    memLp_of_integrable _ (integrable_conjSimple hψi)
  have hint1 : Integrable fun x => conj (ψ x) * s x := hψm.integrable_mul hs
  have hint2 : Integrable fun x => conj (ψ x) * (g - ⇑s) x := hψm.integrable_mul (hg.sub hs)
  have hsplit : ∫ x, conj (ψ x) * g x =
      (∫ x, conj (ψ x) * s x) + ∫ x, conj (ψ x) * (g - ⇑s) x := by
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_add hint1 hint2)
    simp only [Pi.sub_apply]
    ring
  have hmain : ∫ x, conj (ψ x) * s x = ((A ^ (1 / r) : ℝ) : ℂ) := by
    have hpt : ∀ x, conj (ψ x) * s x = ((‖s x‖ ^ r * c⁻¹ : ℝ) : ℂ) := fun x => by
      rw [hψdef, normingFun_apply, map_mul, Complex.conj_ofReal, mul_right_comm,
        conj_mul_rpow_sub_two, sq_mul_rpow_sub_two hr0 (norm_nonneg _)]
      push_cast
      ring
    rw [integral_congr_ae (ae_of_all _ hpt), integral_complex_ofReal, integral_mul_const, ← hA]
    congr 1
    rw [mul_inv_eq_iff_eq_mul₀ hcpos.ne', hc, ← Real.rpow_add hApos,
      show 1 / r + (r - 1) / r = 1 by field_simp; ring, Real.rpow_one]
  refine ⟨ψ, hψi, hψ1.le, ?_⟩
  have hhold := norm_integral_conj_mul_le hρr (memLp_of_integrable _ hψi) (hg.sub hs)
  rw [hψ1, one_mul] at hhold
  have hre := (abs_le.1 (Complex.abs_re_le_norm (∫ x, conj (ψ x) * (g - ⇑s) x))).1
  rw [hsplit]
  simp only [Complex.add_re, hmain, Complex.ofReal_re]
  rw [← hsA]
  linarith

end Norming

/-! ## B. Interpolation between `L²` and `L^∞` -/

section Interpolation

variable {r : ℝ}

lemma lintegral_rpow_le_of_bound (hr : 2 ≤ r) {g : E → ℂ} {M : ℝ}
    (hb : ∀ᵐ x, ‖g x‖ ≤ M) :
    ∫⁻ x, ‖g x‖ₑ ^ r ≤ ENNReal.ofReal M ^ (r - 2) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := by
  rw [← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae (hb.mono fun x hx => ?_)
  have hsplit : ‖g x‖ₑ ^ r = ‖g x‖ₑ ^ (r - 2) * ‖g x‖ₑ ^ (2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), sub_add_cancel]
  rw [hsplit]
  refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ (by linarith)) _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

private lemma lintegral_sq_eq (u : L2E) : ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) = ‖u‖ₑ ^ (2 : ℝ) := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u), ENNReal.toReal_ofNat, one_div,
    ENNReal.rpow_inv_rpow two_ne_zero]

/-- A bounded `L²` function lies in `L^r` for `r ≥ 2`. -/
lemma memLp_of_bound (hr : 2 ≤ r) (u : L2E) {M : ℝ} (hb : ∀ᵐ x, ‖u x‖ ≤ M) :
    MemLp u (ENNReal.ofReal r) := by
  have hr0 : 0 < r := by linarith
  suffices h : eLpNorm u (ENNReal.ofReal r) volume < ⊤ from h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable u), ENNReal.toReal_ofReal hr0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ne_top_of_le_ne_top ?_ (lintegral_rpow_le_of_bound hr hb))
  rw [lintegral_sq_eq]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (eNorm_ne_top))

/-- **Interpolation between `L²` and `L^∞`:** `‖u‖_r ≤ M^{1-2/r} ‖u‖₂^{2/r}`. -/
lemma lrNorm_le_of_bound (hr : 2 ≤ r) (u : L2E) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x, ‖u x‖ ≤ M) : lrNorm r u ≤ M ^ (1 - 2 / r) * ‖u‖ ^ (2 / r) := by
  have hr0 : 0 < r := by linarith
  have h := lintegral_rpow_le_of_bound hr hb
  rw [lintegral_sq_eq] at h
  have h2 : eLpNorm u (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal M ^ (1 - 2 / r) * ‖u‖ₑ ^ (2 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr0).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable u), ENNReal.toReal_ofReal hr0.le]
    calc (∫⁻ x, ‖u x‖ₑ ^ r) ^ (1 / r)
        ≤ (ENNReal.ofReal M ^ (r - 2) * ‖u‖ₑ ^ (2 : ℝ)) ^ (1 / r) :=
          ENNReal.rpow_le_rpow h (by positivity)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        congr 2 <;> field_simp
  rw [lrNorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by
      rw [sub_nonneg, div_le_one hr0]
      exact hr) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (eNorm_ne_top))) h2).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM,
    toReal_eNorm]

end Interpolation

/-! ## C. The tested estimate for disjoint step functions -/

section Tested

variable {ρ : ℝ}

private lemma lintegral_stepNorm_rpow {ι : Type*} {S : Finset ι} {A : ι → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : (S : Set ι).PairwiseDisjoint A)
    (φ : ι → SimpleFunc E ℂ) {P : ℝ} (hP : 0 < P) :
    ∫⁻ τ, ENNReal.ofReal (stepNorm (ρ := ρ) S A φ τ ^ P) =
      ∑ i ∈ S, volume (A i) * ENNReal.ofReal (lqNorm ρ (φ i) ^ P) := by
  have hpt : ∀ τ, ENNReal.ofReal (stepNorm (ρ := ρ) S A φ τ ^ P) =
      ∑ i ∈ S, (A i).indicator (fun _ => ENNReal.ofReal (lqNorm ρ (φ i) ^ P)) τ := by
    intro τ
    by_cases h : ∃ i ∈ S, τ ∈ A i
    · obtain ⟨i, hi, hτ⟩ := h
      rw [stepNorm_of_mem hdisj φ hi hτ, Finset.sum_eq_single i (fun j hj hji =>
        indicator_of_notMem (fun hτj => (hdisj hj hi hji).ne_of_mem hτj hτ rfl) _)
        (fun h => (h hi).elim), indicator_of_mem hτ]
    · push Not at h
      rw [stepNorm, Finset.sum_eq_zero fun i hi => indicator_of_notMem (h i hi) _,
        Finset.sum_eq_zero fun i hi => indicator_of_notMem (h i hi) _, Real.zero_rpow hP.ne',
        ENNReal.ofReal_zero]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hA i)]
  exact Finset.sum_congr rfl fun i _ => by rw [lintegral_indicator_const (hA i), mul_comm]

private lemma le_of_ofReal_sq_le {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ENNReal.ofReal x ^ 2 ≤ C * ENNReal.ofReal a * ENNReal.ofReal y ^ 2) :
    x ≤ Real.sqrt C.toReal * Real.sqrt a * y := by
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hy,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h2 := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq hx, Real.sqrt_mul (by positivity), Real.sqrt_mul ENNReal.toReal_nonneg,
    Real.sqrt_sq hy] at h2

/-- **The Strichartz estimate tested against disjoint step functions**, in real form:
`|Σ_i ∫_{A_i} ⟨φ_i, e^{itΔ} f⟩ dt| ≤ C (Σ_i |A_i| ‖φ_i‖_ρ^P)^{1/P} ‖f‖₂`. -/
lemma norm_sum_integral_inner_le {ι : Type*} (S : Finset ι) {A : ι → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, volume (A i) ≠ ⊤)
    (hdisj : (S : Set ι).PairwiseDisjoint A) (φ : ι → SimpleFunc E ℂ)
    (hφ : ∀ i ∈ S, Integrable (φ i)) (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {P : ℝ} (hP1 : 1 < P)
    (hP2 : P < 2) (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) (f : L2E) :
    ‖∑ i ∈ S, ∫ t in A i, inner ℂ (toL2 (φ i)) (schrodinger t f)‖ ≤
      adjointConstReal P * (∑ i ∈ S, volume.real (A i) * lqNorm ρ (φ i) ^ P) ^ (1 / P) *
        ‖f‖ := by
  have hP : 0 < P := by linarith
  have h := enorm_sum_integral_inner_sq_le S hA hAf φ hφ hρ1 hρ2 hP1 hP2 hadm f
  rw [levelNorm_mul_add_eq (measurable_stepNorm S hA φ) (stepNorm_nonneg S A φ) hP1 hP2,
    lintegral_stepNorm_rpow hA hdisj φ hP] at h
  set T := ∑ i ∈ S, volume.real (A i) * lqNorm ρ (φ i) ^ P with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ =>
    mul_nonneg measureReal_nonneg (Real.rpow_nonneg (lqNorm_nonneg _ _) _)
  have hTs : ∑ i ∈ S, volume (A i) * ENNReal.ofReal (lqNorm ρ (φ i) ^ P) = ENNReal.ofReal T := by
    rw [hT, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg measureReal_nonneg (Real.rpow_nonneg (lqNorm_nonneg _ _) _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal (hAf i)]
  rw [hTs, div_eq_mul_inv (ENNReal.ofReal T), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hT0 (by positivity)] at h
  have h' : ENNReal.ofReal ‖∑ i ∈ S, ∫ t in A i, inner ℂ (toL2 (φ i)) (schrodinger t f)‖ ^ 2 ≤
      adjointConst P * ENNReal.ofReal (T ^ (2 / P)) * ENNReal.ofReal ‖f‖ ^ 2 := by
    rw [ofReal_norm, ofReal_norm]
    refine h.trans (le_of_eq ?_)
    unfold adjointConst
    ring
  have hfin := le_of_ofReal_sq_le (norm_nonneg _) (norm_nonneg _) (by positivity)
    (adjointConst_ne_top hP) h'
  rw [Real.sqrt_eq_rpow (T ^ (2 / P)), ← Real.rpow_mul hT0,
    show 2 / P * (1 / 2) = 1 / P by ring] at hfin
  rw [adjointConstReal]
  exact hfin

end Tested

/-! ## D. The arithmetic of time slicing -/

section Slicing

open Finset

variable {q P : ℝ}

private lemma rpow_one_div_le_of_le (hqP : q.HolderConjugate P) {S K : ℝ} (hS : 0 ≤ S)
    (hK : 0 ≤ K) (h : S ≤ K * S ^ (1 / P)) : S ^ (1 / q) ≤ K := by
  rcases hS.eq_or_lt with rfl | hS
  · rw [Real.zero_rpow (one_div_pos.2 hqP.pos).ne']
    exact hK
  have hsplit : S = S ^ (1 / q) * S ^ (1 / P) := by
    rw [← Real.rpow_add hS, one_div, one_div, hqP.inv_add_inv_eq_one, Real.rpow_one]
  rw [hsplit] at h
  exact le_of_mul_le_mul_right (h.trans_eq (by rw [← hsplit])) (Real.rpow_pos_of_pos hS _)

private lemma sum_rpow_sub_one_le (hqP : q.HolderConjugate P) (n : ℕ) (N : ℕ → ℝ)
    (hN : ∀ k, 0 ≤ N k) :
    ∑ k ∈ range n, N k ^ (q - 1) ≤
      (n : ℝ) ^ (1 / q) * (∑ k ∈ range n, N k ^ q) ^ (1 / P) := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (range n) (f := fun _ => (1 : ℝ))
    (g := fun k => N k ^ (q - 1)) hqP (fun _ _ => zero_le_one)
    (fun k _ => Real.rpow_nonneg (hN k) _)
  simp only [one_mul, Real.one_rpow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [← Real.rpow_mul (hN k), hqP.sub_one_mul_conj]

private lemma sum_add_rpow_le (hq : 1 ≤ q) (n : ℕ) (N : ℕ → ℝ) (hN : ∀ k, 0 ≤ N k) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (∑ k ∈ range n, (N k + ε) ^ q) ^ (1 / q) ≤
      (∑ k ∈ range n, N k ^ q) ^ (1 / q) + (n : ℝ) ^ (1 / q) * ε := by
  refine (Real.Lp_add_le_of_nonneg (range n) (f := N) (g := fun _ => ε) hq (fun k _ => hN k)
    (fun _ _ => hε)).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Real.mul_rpow (Nat.cast_nonneg _)
    (Real.rpow_nonneg hε _), ← Real.rpow_mul hε, mul_one_div_cancel (by linarith), Real.rpow_one]

/-- The arithmetic of the time-slicing argument: from
`w ΣN^q - 2εw ΣN^{q-1} ≤ C (w ΣN^q)^{1/P}` it follows that
`(w Σ(N + ε)^q)^{1/q} ≤ C + 3ε (nw)^{1/q}`. -/
lemma slicing_bound (hqP : q.HolderConjugate P) {n : ℕ} {w C ε : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (N : ℕ → ℝ) (hN : ∀ k, 0 ≤ N k)
    (h : w * ∑ k ∈ range n, N k ^ q - 2 * ε * (w * ∑ k ∈ range n, N k ^ (q - 1)) ≤
      C * (w * ∑ k ∈ range n, N k ^ q) ^ (1 / P)) :
    (w * ∑ k ∈ range n, (N k + ε) ^ q) ^ (1 / q) ≤ C + 3 * ε * ((n : ℝ) * w) ^ (1 / q) := by
  set X := ∑ k ∈ range n, N k ^ q with hX
  have hX0 : 0 ≤ X := sum_nonneg fun k _ => Real.rpow_nonneg (hN k) _
  have hY := sum_rpow_sub_one_le hqP n N hN
  rw [← hX] at hY
  have hq1 : 0 < 1 / q := one_div_pos.2 hqP.pos
  have hwsplit : w = w ^ (1 / q) * w ^ (1 / P) := by
    rw [← Real.rpow_add hw, one_div, one_div, hqP.inv_add_inv_eq_one, Real.rpow_one]
  have hS : w * X ≤ (C + 2 * ε * ((n : ℝ) * w) ^ (1 / q)) * (w * X) ^ (1 / P) := by
    have h2 : 2 * ε * (w * ∑ k ∈ range n, N k ^ (q - 1)) ≤
        2 * ε * (((n : ℝ) * w) ^ (1 / q) * (w * X) ^ (1 / P)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc w * ∑ k ∈ range n, N k ^ (q - 1) ≤ w * ((n : ℝ) ^ (1 / q) * X ^ (1 / P)) :=
            mul_le_mul_of_nonneg_left hY hw.le
        _ = _ := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) hw.le, Real.mul_rpow hw.le hX0]
          conv_lhs => rw [hwsplit]
          ring
    linarith
  have hS' := rpow_one_div_le_of_le hqP (mul_nonneg hw.le hX0) (by positivity) hS
  have hmink := sum_add_rpow_le hqP.lt.le n N hN hε
  calc (w * ∑ k ∈ range n, (N k + ε) ^ q) ^ (1 / q)
      = w ^ (1 / q) * (∑ k ∈ range n, (N k + ε) ^ q) ^ (1 / q) :=
        Real.mul_rpow hw.le (sum_nonneg fun k _ => Real.rpow_nonneg (by linarith [hN k]) _)
    _ ≤ w ^ (1 / q) * (X ^ (1 / q) + (n : ℝ) ^ (1 / q) * ε) :=
        mul_le_mul_of_nonneg_left hmink (by positivity)
    _ = (w * X) ^ (1 / q) + ε * ((n : ℝ) * w) ^ (1 / q) := by
        rw [Real.mul_rpow hw.le hX0, Real.mul_rpow (Nat.cast_nonneg _) hw.le]
        ring
    _ ≤ C + 3 * ε * ((n : ℝ) * w) ^ (1 / q) := by
        have : 0 ≤ ε * ((n : ℝ) * w) ^ (1 / q) := by positivity
        linarith

end Slicing

/-! ## E. The free evolution of simple data -/

section Evolution

open Filter Topology

variable {r : ℝ}

/-- The `L^∞` bound `(4πδ)^{-n/2} ‖φ‖₁` of `e^{itΔ} φ` for `|t| ≥ δ`. -/
def dispBound (φ : E → ℂ) (δ : ℝ) : ℝ :=
  (4 * Real.pi * δ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ y, ‖φ y‖

lemma dispBound_nonneg (φ : E → ℂ) {δ : ℝ} (hδ : 0 < δ) : 0 ≤ dispBound φ δ :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (integral_nonneg fun _ => norm_nonneg _)

lemma ae_norm_schrodinger_le {φ : SimpleFunc E ℂ} (hφ : Integrable φ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : δ ≤ |t|) : ∀ᵐ x, ‖schrodinger t (toL2 φ) x‖ ≤ dispBound φ δ := by
  have ht0 : t ≠ 0 := fun h => by
    rw [h, abs_zero] at ht
    linarith
  have hn : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  rw [toL2_eq (memLp_two_of_integrable hφ)]
  filter_upwards [dispersive_estimate ht0 hφ (memLp_two_of_integrable hφ)] with x hx
  refine hx.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by gcongr) (by linarith)) (integral_nonneg fun _ => norm_nonneg _))

lemma lrNorm_congr {g h : E → ℂ} (hgh : g =ᵐ[volume] h) : lrNorm r g = lrNorm r h := by
  rw [lrNorm, lrNorm, eLpNorm_congr_ae hgh]

lemma norm_schrodinger_sub (f : L2E) (s t : ℝ) :
    ‖schrodinger t f - schrodinger s f‖ = ‖schrodinger (t - s) f - f‖ := by
  rw [show schrodinger t f = schrodinger s (schrodinger (t - s) f) by
    rw [schrodinger_add, add_sub_cancel], ← map_sub, norm_schrodinger]

/-- The modulus of continuity `(2B)^{1-2/r} ‖e^{iτΔ} f - f‖₂^{2/r}` of `e^{itΔ} φ` in `L^r`. -/
def lrModulus (r B : ℝ) (f : L2E) (τ : ℝ) : ℝ :=
  (2 * B) ^ (1 - 2 / r) * ‖schrodinger τ f - f‖ ^ (2 / r)

lemma tendsto_lrModulus (hr : 2 ≤ r) (B : ℝ) (f : L2E) :
    Tendsto (lrModulus r B f) (𝓝 0) (𝓝 0) := by
  have hr0 : 0 < 2 / r := by
    have : 0 < r := by linarith
    positivity
  have hc : Continuous fun τ => lrModulus r B f τ :=
    continuous_const.mul (((continuous_schrodinger f).sub continuous_const).norm.rpow_const
      fun _ => Or.inr hr0.le)
  have h0 : lrModulus r B f 0 = 0 := by
    rw [lrModulus, schrodinger_zero, sub_self, norm_zero, Real.zero_rpow hr0.ne', mul_zero]
  simpa [h0] using hc.tendsto 0

lemma lrNorm_sub_le (hr : 2 ≤ r) {φ : SimpleFunc E ℂ} (hφ : Integrable φ) {δ s t : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ |s|) (ht : δ ≤ |t|) :
    lrNorm r (⇑(schrodinger t (toL2 φ)) - ⇑(schrodinger s (toL2 φ))) ≤
      lrModulus r (dispBound φ δ) (toL2 φ) (t - s) := by
  rw [← lrNorm_congr (Lp.coeFn_sub _ _), lrModulus, ← norm_schrodinger_sub]
  refine lrNorm_le_of_bound hr _ (by linarith [dispBound_nonneg (φ : E → ℂ) hδ]) ?_
  filter_upwards [Lp.coeFn_sub (schrodinger t (toL2 φ)) (schrodinger s (toL2 φ)),
    ae_norm_schrodinger_le hφ hδ ht, ae_norm_schrodinger_le hφ hδ hs] with x hx h1 h2
  rw [hx, Pi.sub_apply]
  exact (norm_sub_le _ _).trans (by linarith)

lemma memLp_schrodinger (hr : 2 ≤ r) {φ : SimpleFunc E ℂ} (hφ : Integrable φ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : δ ≤ |t|) : MemLp (schrodinger t (toL2 φ)) (ENNReal.ofReal r) :=
  memLp_of_bound hr _ (ae_norm_schrodinger_le hφ hδ ht)

end Evolution

/-! ## F. Time slicing for simple data -/

section SlicingSimple

variable {ρ r : ℝ}

lemma inner_toL2_eq_integral {ψ : SimpleFunc E ℂ} (hψ : Integrable ψ) (u : L2E) :
    inner ℂ (toL2 ψ) u = ∫ x, conj (ψ x) * u x := by
  rw [toL2_eq (memLp_two_of_integrable hψ), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_of_integrable hψ).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

/-- A lower bound for `Re ∫ ψ̄ g` from one for `Re ∫ ψ̄ g'` and `‖g - g'‖_r ≤ ε`. -/
lemma le_re_integral_conj_mul (hρr : ρ.HolderConjugate r) {ψ : SimpleFunc E ℂ}
    (hψ : Integrable ψ) (hψ1 : lqNorm ρ ψ ≤ 1) {g g' : E → ℂ}
    (hg : MemLp g (ENNReal.ofReal r)) (hg' : MemLp g' (ENNReal.ofReal r)) {c ε : ℝ}
    (h0 : c ≤ (∫ x, conj (ψ x) * g' x).re) (hd : lrNorm r (g - g') ≤ ε) :
    c - ε ≤ (∫ x, conj (ψ x) * g x).re := by
  have := hρr.ennrealOfReal
  have hψm : MemLp (conjSimple ψ) (ENNReal.ofReal ρ) :=
    memLp_of_integrable _ (integrable_conjSimple hψ)
  have hint1 : Integrable fun x => conj (ψ x) * g' x := hψm.integrable_mul hg'
  have hint2 : Integrable fun x => conj (ψ x) * (g - g') x := hψm.integrable_mul (hg.sub hg')
  have hsplit : ∫ x, conj (ψ x) * g x =
      (∫ x, conj (ψ x) * g' x) + ∫ x, conj (ψ x) * (g - g') x := by
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_add hint1 hint2)
    simp only [Pi.sub_apply]
    ring
  have hhold := norm_integral_conj_mul_le hρr (memLp_of_integrable _ hψ) (hg.sub hg')
  have hre := (abs_le.1 (Complex.abs_re_le_norm (∫ x, conj (ψ x) * (g - g') x))).1
  rw [hsplit, Complex.add_re]
  have : lqNorm ρ ψ * lrNorm r (g - g') ≤ ε :=
    (mul_le_mul hψ1 hd (by rw [lrNorm]; exact ENNReal.toReal_nonneg) zero_le_one).trans_eq
      (one_mul ε)
  linarith

lemma lqNorm_real_smul {c : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) (ψ : SimpleFunc E ℂ) :
    lqNorm ρ ⇑((c : ℂ) • ψ) = c * lqNorm ρ ψ := by
  have h : ∫ x, ‖((c : ℂ) • ψ) x‖ ^ ρ = c ^ ρ * ∫ x, ‖ψ x‖ ^ ρ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc, Real.mul_rpow hc (norm_nonneg _)]
  rw [lqNorm, h, Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity),
    ← Real.rpow_mul hc, mul_one_div_cancel hρ.ne', Real.rpow_one, lqNorm]

lemma rpow_sub_one_mul_self {q : ℝ} (hq : 1 < q) {N : ℝ} (hN : 0 ≤ N) :
    N ^ (q - 1) * N = N ^ q := by
  rcases hN.eq_or_lt with rfl | hN
  · rw [mul_zero, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_sub_one hN.ne', div_mul_cancel₀ _ hN.ne']

/-- The slice `[a + kw, a + (k+1)w)`. -/
def slice (a w : ℝ) (k : ℕ) : Set ℝ := Ico (a + k * w) (a + k * w + w)

lemma measurableSet_slice (a w : ℝ) (k : ℕ) : MeasurableSet (slice a w k) := measurableSet_Ico

lemma volume_slice_ne_top (a w : ℝ) (k : ℕ) : volume (slice a w k) ≠ ⊤ := measure_Ico_lt_top.ne

lemma pairwiseDisjoint_slice (a : ℝ) {w : ℝ} (hw : 0 < w) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (slice a w) := by
  intro j _ k _ hjk
  refine Set.disjoint_left.2 fun t htj htk => ?_
  rcases lt_or_gt_of_ne hjk with h | h
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    have := htj.2
    have := htk.1
    nlinarith
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    have := htj.1
    have := htk.2
    nlinarith

lemma exists_mem_slice {a b : ℝ} {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ k < n, t ∈ slice a ((b - a) / n) k := by
  have hab : 0 < b - a := by linarith [ht.1, ht.2]
  have hw : 0 < (b - a) / n := div_pos hab (Nat.cast_pos.2 hn)
  set x := (t - a) / ((b - a) / n)
  have hx : 0 ≤ x := div_nonneg (by linarith [ht.1]) hw.le
  refine ⟨⌊x⌋₊, ?_, ?_, ?_⟩
  · have hnw : (n : ℝ) * ((b - a) / n) = b - a := by
      field_simp
    rw [Nat.floor_lt hx, div_lt_iff₀ hw, hnw]
    linarith [ht.2]
  · have := Nat.floor_le hx
    rw [le_div_iff₀ hw] at this
    linarith
  · have := Nat.lt_floor_add_one x
    rw [div_lt_iff₀ hw] at this
    linarith

lemma slice_subset_Ico {a b : ℝ} {n : ℕ} {k : ℕ} (hk : k < n) :
    slice a ((b - a) / n) k ⊆ Ico a b := by
  intro t ht
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt hk)
  simp only [slice, mem_Ico] at ht
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  rcases le_or_gt b a with hab | hab
  · have hw : (b - a) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le
    have h0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hw
    linarith [ht.1, ht.2]
  have hw0 : 0 < (b - a) / n := div_pos (by linarith) hn
  have hnw : (n : ℝ) * ((b - a) / n) = b - a := by field_simp
  have h0 := mul_nonneg (Nat.cast_nonneg k) hw0.le
  have h1 := mul_le_mul_of_nonneg_right hk' hw0.le
  rw [add_mul, one_mul] at h1
  constructor <;> linarith [ht.1, ht.2]

lemma volume_real_slice (a : ℝ) {w : ℝ} (hw : 0 ≤ w) (k : ℕ) : volume.real (slice a w k) = w := by
  rw [slice, Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left]

lemma pairwiseDisjoint_Ico_of_le {s : ℕ → ℝ} {w : ℝ} (hs : ∀ j k, j < k → s j + w ≤ s k)
    (S : Finset ℕ) : (S : Set ℕ).PairwiseDisjoint (fun k => Ico (s k) (s k + w)) := by
  intro j _ k _ hjk
  refine Set.disjoint_left.2 fun t htj htk => ?_
  rcases lt_or_gt_of_ne hjk with h | h
  · linarith [hs j k h, htj.2, htk.1]
  · linarith [hs k j h, htj.1, htk.2]

open Finset in
/-- The time-slicing estimate: if a measurable set `A` of times is covered by `n` disjoint
intervals of length `w`, on which the dispersive bound holds and `w` is below the modulus of
continuity for `ε`, then `∫_A ‖e^{itΔ}φ‖_r^q ≤ (C‖φ‖ + 3ε(nw)^{1/q})^q`. -/
lemma lintegral_le_of_slices (hρr : ρ.HolderConjugate r) (hr : 2 ≤ r) (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) {q P : ℝ} (hqP : q.HolderConjugate P) (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P)
    {φ : SimpleFunc E ℂ} (hφ : Integrable φ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {n : ℕ}
    {w : ℝ} (hw0 : 0 < w) {s : ℕ → ℝ} (hs : ∀ j k, j < k → s j + w ≤ s k)
    (hreg : ∀ k < n, ∀ t ∈ Ico (s k) (s k + w), δ ≤ |t|)
    (hmod : ∀ τ, 0 ≤ τ → τ < w → lrModulus r (dispBound φ δ) (toL2 φ) τ < ε)
    {A : Set ℝ} (hA : MeasurableSet A) (hcov : ∀ t ∈ A, ∃ k < n, t ∈ Ico (s k) (s k + w)) :
    ∫⁻ t in A, ENNReal.ofReal (lrNorm r (schrodinger t (toL2 φ)) ^ q) ≤
      ENNReal.ofReal ((adjointConstReal P * ‖toL2 φ‖ + 3 * ε * (n * w) ^ (1 / q)) ^ q) := by
  set f := toL2 φ with hf
  have hA0 : 0 ≤ adjointConstReal P := by unfold adjointConstReal; positivity
  set C := adjointConstReal P * ‖f‖ with hC
  have hC0 : 0 ≤ C := mul_nonneg hA0 (norm_nonneg _)
  have hq1 : 1 < q := hqP.lt
  have hq0 : 0 < q := by linarith
  have hP0 : 0 < P := by linarith
  set N : ℝ → ℝ := fun t => lrNorm r (schrodinger t f) with hN
  have hN0 : ∀ t, 0 ≤ N t := fun t => ENNReal.toReal_nonneg
  set I : ℕ → Set ℝ := fun k => Ico (s k) (s k + w) with hI
  have hImeas : ∀ k, MeasurableSet (I k) := fun k => measurableSet_Ico
  have hIfin : ∀ k, volume (I k) ≠ ⊤ := fun k => measure_Ico_lt_top.ne
  have hIvol : ∀ k, volume.real (I k) = w := fun k => by
    simp only [I]; rw [Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left]
  have hsk : ∀ k, s k ∈ I k := fun k => ⟨le_rfl, by linarith⟩
  have hmem : ∀ k < n, ∀ t ∈ I k, MemLp (schrodinger t f) (ENNReal.ofReal r) :=
    fun k hk t ht => memLp_schrodinger hr hφ hδ (hreg k hk t ht)
  have hclose : ∀ k < n, ∀ t ∈ I k,
      lrNorm r (⇑(schrodinger t f) - ⇑(schrodinger (s k) f)) ≤ ε := fun k hk t ht =>
    (lrNorm_sub_le hr hφ hδ (hreg k hk _ (hsk k)) (hreg k hk t ht)).trans
      (hmod _ (by linarith [ht.1]) (by linarith [ht.2])).le
  have hnorm : ∀ k, ∃ ψ : SimpleFunc E ℂ, Integrable ψ ∧ lqNorm ρ ψ ≤ 1 ∧
      (k < n → N (s k) - ε ≤ (∫ x, conj (ψ x) * schrodinger (s k) f x).re) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨ψ, h1, h2, h3⟩ := exists_norming hρr (hmem k hk _ (hsk k)) hε
      exact ⟨ψ, h1, h2, fun _ => h3⟩
    · exact ⟨0, integrable_zero _ _ _, by
        simp [lqNorm, Real.zero_rpow (by linarith : ρ ≠ 0),
          Real.zero_rpow (inv_ne_zero (by linarith : ρ ≠ 0))],
        fun h => absurd h hk⟩
  choose ψ hψi hψ1 hψn using hnorm
  have hlow : ∀ k < n, ∀ t ∈ I k,
      N (s k) - ε - ε ≤ (∫ x, conj (ψ k x) * schrodinger t f x).re :=
    fun k hk t ht => le_re_integral_conj_mul hρr (hψi k) (hψ1 k) (hmem k hk t ht)
      (hmem k hk _ (hsk k)) (hψn k hk) (hclose k hk t ht)
  -- the tested functions
  set c : ℕ → ℝ := fun k => N (s k) ^ (q - 1) with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => Real.rpow_nonneg (hN0 _) _
  set φ' : ℕ → SimpleFunc E ℂ := fun k => ((c k : ℝ) : ℂ) • ψ k with hφ'
  have hφ'i : ∀ k, Integrable (φ' k) := fun k => by
    simp only [φ']
    rw [FunLike.coe_smul]
    exact (hψi k).smul _
  have hinner : ∀ k t, inner ℂ (toL2 (φ' k)) (schrodinger t f) =
      ((c k : ℝ) : ℂ) * ∫ x, conj (ψ k x) * schrodinger t f x := by
    intro k t
    rw [inner_toL2_eq_integral (hφ'i k), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [φ', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  have hcontC : ∀ k, Continuous fun t => inner ℂ (toL2 (φ' k)) (schrodinger t f) :=
    fun k => continuous_const.inner (continuous_schrodinger f)
  have hre : ∀ k ∈ range n, c k * (N (s k) - ε - ε) * w ≤
      (∫ t in I k, inner ℂ (toL2 (φ' k)) (schrodinger t f)).re := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hint : IntegrableOn (fun t => inner ℂ (toL2 (φ' k)) (schrodinger t f)) (I k) :=
      (hcontC k).integrableOn_Icc.mono_set Ico_subset_Icc_self
    have h := integral_re (𝕜 := ℂ) hint
    simp only [RCLike.re_to_complex] at h
    rw [← h, show c k * (N (s k) - ε - ε) * w = c k * (N (s k) - ε - ε) * volume.real (I k) by
      rw [hIvol]]
    refine setIntegral_ge_of_const_le_real (hImeas k) (hIfin k) (fun t ht => ?_)
      ((Complex.continuous_re.comp (hcontC k)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    rw [hinner, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hlow k hk t ht) (hc0 k)
  have halg : w * ∑ k ∈ range n, N (s k) ^ q - 2 * ε * (w * ∑ k ∈ range n, N (s k) ^ (q - 1))
      = ∑ k ∈ range n, c k * (N (s k) - ε - ε) * w := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← rpow_sub_one_mul_self hq1 (hN0 (s k))]
    ring
  have hupper : ∑ k ∈ range n, volume.real (I k) * lqNorm ρ (φ' k) ^ P ≤
      w * ∑ k ∈ range n, N (s k) ^ q := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [hIvol]
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    have hl : lqNorm ρ (φ' k) = c k * lqNorm ρ (ψ k) := lqNorm_real_smul (hc0 k) (by linarith) _
    rw [hl, ← mul_one (N (s k) ^ q), ← hqP.sub_one_mul_conj, Real.rpow_mul (hN0 _), mul_one]
    exact Real.rpow_le_rpow (mul_nonneg (hc0 k) (lqNorm_nonneg _ _))
      (mul_le_of_le_one_right (hc0 k) (hψ1 k)) hP0.le
  have hmain : w * ∑ k ∈ range n, N (s k) ^ q -
      2 * ε * (w * ∑ k ∈ range n, N (s k) ^ (q - 1)) ≤
      C * (w * ∑ k ∈ range n, N (s k) ^ q) ^ (1 / P) := by
    rw [halg]
    calc ∑ k ∈ range n, c k * (N (s k) - ε - ε) * w
        ≤ ∑ k ∈ range n, (∫ t in I k, inner ℂ (toL2 (φ' k)) (schrodinger t f)).re :=
          sum_le_sum hre
      _ = (∑ k ∈ range n, ∫ t in I k, inner ℂ (toL2 (φ' k)) (schrodinger t f)).re :=
          (Complex.re_sum _ _).symm
      _ ≤ ‖∑ k ∈ range n, ∫ t in I k, inner ℂ (toL2 (φ' k)) (schrodinger t f)‖ :=
          Complex.re_le_norm _
      _ ≤ adjointConstReal P * (∑ k ∈ range n, volume.real (I k) *
            lqNorm ρ (φ' k) ^ P) ^ (1 / P) * ‖f‖ :=
          norm_sum_integral_inner_le (range n) hImeas hIfin (pairwiseDisjoint_Ico_of_le hs _) φ'
            (fun k _ => hφ'i k) hρ1 hρ2 hP1 hP2 hadm f
      _ = C * (∑ k ∈ range n, volume.real (I k) * lqNorm ρ (φ' k) ^ P) ^ (1 / P) := by
          rw [hC]; ring
      _ ≤ C * (w * ∑ k ∈ range n, N (s k) ^ q) ^ (1 / P) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sum_nonneg fun k _ =>
            mul_nonneg measureReal_nonneg (Real.rpow_nonneg (lqNorm_nonneg _ _) _)) hupper
            (by positivity)) hC0
  have hsl := slicing_bound hqP hw0 hC0 hε.le (fun k => N (s k)) (fun k => hN0 _) hmain
  have hS0 : 0 ≤ w * ∑ k ∈ range n, (N (s k) + ε) ^ q :=
    mul_nonneg hw0.le (sum_nonneg fun k _ => Real.rpow_nonneg (add_nonneg (hN0 _) hε.le) _)
  have hS : w * ∑ k ∈ range n, (N (s k) + ε) ^ q ≤ (C + 3 * ε * (n * w) ^ (1 / q)) ^ q := by
    calc _ = ((w * ∑ k ∈ range n, (N (s k) + ε) ^ q) ^ (1 / q)) ^ q := by
          rw [one_div, Real.rpow_inv_rpow hS0 hq0.ne']
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hsl hq0.le
  -- pointwise domination on `A` by a step function
  have hpt : ∀ t ∈ A, ENNReal.ofReal (N t ^ q) ≤
      ∑ k ∈ range n, (I k).indicator (fun _ => ENNReal.ofReal ((N (s k) + ε) ^ q)) t := by
    intro t ht
    obtain ⟨k, hk, hts⟩ := hcov t ht
    have hle : N t ≤ N (s k) + ε :=
      (lrNorm_le_add (by linarith) (hmem k hk t hts) (hmem k hk _ (hsk k))).trans
        (add_le_add le_rfl (hclose k hk t hts))
    refine le_trans ?_ (single_le_sum (f := fun j => (I j).indicator
      (fun _ => ENNReal.ofReal ((N (s j) + ε) ^ q)) t) (fun j _ => bot_le)
      (Finset.mem_range.2 hk))
    rw [indicator_of_mem hts]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hN0 _) hle hq0.le)
  calc ∫⁻ t in A, ENNReal.ofReal (N t ^ q)
      ≤ ∫⁻ t in A, ∑ k ∈ range n, (I k).indicator
          (fun _ => ENNReal.ofReal ((N (s k) + ε) ^ q)) t := setLIntegral_mono' hA hpt
    _ ≤ ∫⁻ t, ∑ k ∈ range n, (I k).indicator
          (fun _ => ENNReal.ofReal ((N (s k) + ε) ^ q)) t := setLIntegral_le_lintegral _ _
    _ = ∑ k ∈ range n, ENNReal.ofReal ((N (s k) + ε) ^ q) * volume (I k) := by
        rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (hImeas k)]
        exact sum_congr rfl fun k _ => lintegral_indicator_const (hImeas k) _
    _ = ENNReal.ofReal (w * ∑ k ∈ range n, (N (s k) + ε) ^ q) := by
        rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ =>
          mul_nonneg hw0.le (Real.rpow_nonneg (add_nonneg (hN0 _) hε.le) _)]
        refine sum_congr rfl fun k _ => ?_
        rw [← ofReal_measureReal (hIfin k), hIvol, mul_comm w,
          ENNReal.ofReal_mul (Real.rpow_nonneg (add_nonneg (hN0 _) hε.le) _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hS

open Filter Topology in
/-- The homogeneous estimate on `[-M, -δ) ∪ [δ, M)` for simple data. -/
lemma lintegral_lrNorm_rpow_annulus_le (hρr : ρ.HolderConjugate r) (hr : 2 ≤ r) (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) {q P : ℝ} (hqP : q.HolderConjugate P) (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P)
    {φ : SimpleFunc E ℂ} (hφ : Integrable φ) {δ M : ℝ} (hδ : 0 < δ) (hδM : δ < M) :
    ∫⁻ t in Ico (-M) (-δ) ∪ Ico δ M, ENNReal.ofReal (lrNorm r (schrodinger t (toL2 φ)) ^ q) ≤
      ENNReal.ofReal ((adjointConstReal P * ‖toL2 φ‖) ^ q) := by
  have hA0 : 0 ≤ adjointConstReal P := by unfold adjointConstReal; positivity
  set C := adjointConstReal P * ‖toL2 φ‖ with hC
  have hq0 : 0 < q := by linarith [hqP.lt]
  have key : ∀ ε, 0 < ε → ∫⁻ t in Ico (-M) (-δ) ∪ Ico δ M,
      ENNReal.ofReal (lrNorm r (schrodinger t (toL2 φ)) ^ q) ≤
      ENNReal.ofReal ((C + 3 * ε * (2 * (M - δ)) ^ (1 / q)) ^ q) := by
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := Metric.eventually_nhds_iff.1
      ((tendsto_lrModulus hr (dispBound φ δ) (toL2 φ)).eventually (gt_mem_nhds hε))
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - δ) / η)
    have hn0 : 0 < n := by
      have : 0 < (M - δ) / η := div_pos (by linarith) hη
      exact_mod_cast this.trans hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    set w := (M - δ) / n with hw
    have hw0 : 0 < w := div_pos (by linarith) hnR
    have hnw : (n : ℝ) * w = M - δ := by rw [hw]; field_simp
    have hwη : w < η := by
      rw [div_lt_iff₀ hη] at hn
      rw [hw, div_lt_iff₀ hnR]
      linarith [mul_comm (n : ℝ) η]
    set s : ℕ → ℝ := fun k => -M + k * w + if n ≤ k then 2 * δ else 0 with hs_def
    have hs : ∀ j k, j < k → s j + w ≤ s k := by
      intro j k hjk
      have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      have h1 := mul_le_mul_of_nonneg_right hjk' hw0.le
      rw [add_mul, one_mul] at h1
      simp only [s]
      split_ifs with h2 h3 h3
      · linarith
      · exact absurd (h2.trans hjk.le) h3
      · linarith
      · linarith
    have hreg : ∀ k < 2 * n, ∀ t ∈ Ico (s k) (s k + w), δ ≤ |t| := by
      intro k _ t ht
      simp only [s] at ht
      split_ifs at ht with h
      · have h1 := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ k by exact_mod_cast h) hw0.le
        exact le_abs.2 (Or.inl (by linarith [ht.1]))
      · have h1 := mul_le_mul_of_nonneg_right
          (show (k : ℝ) + 1 ≤ n by exact_mod_cast (not_le.1 h)) hw0.le
        rw [add_mul, one_mul] at h1
        exact le_abs.2 (Or.inr (by linarith [ht.2]))
    have hmod : ∀ τ, 0 ≤ τ → τ < w → lrModulus r (dispBound φ δ) (toL2 φ) τ < ε := by
      intro τ h0 h1
      refine hηε ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
      linarith
    have hcov : ∀ t ∈ Ico (-M) (-δ) ∪ Ico δ M, ∃ k < 2 * n, t ∈ Ico (s k) (s k + w) := by
      intro t ht
      rcases ht with ht | ht
      · obtain ⟨k, hk, hkt⟩ := exists_mem_slice hn0 ht
        rw [show -δ - -M = M - δ by ring] at hkt
        refine ⟨k, by omega, ?_⟩
        simp only [s, show ¬n ≤ k from not_le.2 hk, ↓reduceIte, add_zero]
        exact hkt
      · obtain ⟨k, hk, hkt⟩ := exists_mem_slice hn0 ht
        refine ⟨n + k, by omega, ?_⟩
        have : s (n + k) = δ + k * w := by
          simp only [s, show n ≤ n + k from Nat.le_add_right n k, ↓reduceIte]
          push_cast
          linarith
        rw [this]
        exact hkt
    have h := lintegral_le_of_slices hρr hr hρ1 hρ2 hqP hP1 hP2 hadm hφ hδ hε hw0 hs hreg hmod
      (measurableSet_Ico.union measurableSet_Ico) hcov
    rwa [show ((2 * n : ℕ) : ℝ) * w = 2 * (M - δ) by push_cast; rw [mul_assoc, hnw]] at h
  have hlim : Tendsto (fun ε => ENNReal.ofReal ((C + 3 * ε * (2 * (M - δ)) ^ (1 / q)) ^ q))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (C ^ q))) := by
    have hcont : Continuous fun ε : ℝ =>
        ENNReal.ofReal ((C + 3 * ε * (2 * (M - δ)) ^ (1 / q)) ^ q) :=
      ENNReal.continuous_ofReal.comp
        ((by fun_prop : Continuous fun ε : ℝ => C + 3 * ε * (2 * (M - δ)) ^ (1 / q)).rpow_const
          fun _ => Or.inr hq0.le)
    have := hcont.tendsto 0
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- The annuli `[-(m+2), -1/(m+2)) ∪ [1/(m+2), m+2)` exhaust `ℝ ∖ {0}`. -/
def annulus (m : ℕ) : Set ℝ :=
  Ico (-((m : ℝ) + 2)) (-(1 / ((m : ℝ) + 2))) ∪ Ico (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2)

lemma monotone_annulus : Monotone annulus := by
  intro m m' h
  have h' : (m : ℝ) + 2 ≤ m' + 2 := by exact_mod_cast Nat.add_le_add_right h 2
  have h1 : 1 / ((m' : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) h'
  exact Set.union_subset_union (Ico_subset_Ico (by linarith) (by linarith))
    (Ico_subset_Ico h1 h')

lemma iUnion_annulus : ⋃ m, annulus m = {0}ᶜ := by
  ext t
  simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, annulus, mem_union, mem_Ico]
  constructor
  · rintro ⟨m, h | h⟩ <;> intro ht <;> subst ht
    · have : 0 < 1 / ((m : ℝ) + 2) := by positivity
      linarith [h.2]
    · have : 0 < 1 / ((m : ℝ) + 2) := by positivity
      linarith [h.1]
  · intro ht
    have hta : 0 < |t| := abs_pos.2 ht
    obtain ⟨m, hm⟩ := exists_nat_gt (max |t| (1 / |t|))
    have h1 : |t| < (m : ℝ) + 2 := by linarith [le_max_left |t| (1 / |t|)]
    have h2 : 1 / ((m : ℝ) + 2) < |t| := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 / |t| < (m : ℝ) + 2 := by linarith [le_max_right |t| (1 / |t|)]
      rw [div_lt_iff₀ hta] at this
      linarith
    refine ⟨m, ?_⟩
    rcases lt_or_gt_of_ne ht with h | h
    · rw [abs_of_neg h] at h1 h2
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_pos h] at h1 h2
      exact Or.inr ⟨h2.le, h1⟩

/-- The homogeneous Strichartz estimate for simple data, in the form
`∫ ‖e^{itΔ}φ‖_r^q dt ≤ (C‖φ‖₂)^q`. -/
lemma lintegral_lrNorm_rpow_le (hρr : ρ.HolderConjugate r) (hr : 2 ≤ r) (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) {q P : ℝ} (hqP : q.HolderConjugate P) (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P)
    {φ : SimpleFunc E ℂ} (hφ : Integrable φ) :
    ∫⁻ t, ENNReal.ofReal (lrNorm r (schrodinger t (toL2 φ)) ^ q) ≤
      ENNReal.ofReal ((adjointConstReal P * ‖toL2 φ‖) ^ q) := by
  calc ∫⁻ t, ENNReal.ofReal (lrNorm r (schrodinger t (toL2 φ)) ^ q)
      = ∫⁻ t in ⋃ m, annulus m, ENNReal.ofReal (lrNorm r (schrodinger t (toL2 φ)) ^ q) := by
        rw [iUnion_annulus, restrict_compl_singleton]
    _ = ⨆ m, ∫⁻ t in annulus m, ENNReal.ofReal (lrNorm r (schrodinger t (toL2 φ)) ^ q) :=
        setLIntegral_iUnion_of_directed _ monotone_annulus.directed_le
    _ ≤ _ := by
        refine iSup_le fun m => ?_
        have hm : (0 : ℝ) < m + 2 := by positivity
        have hδM : 1 / ((m : ℝ) + 2) < m + 2 := by
          rw [div_lt_iff₀ hm]; nlinarith
        exact lintegral_lrNorm_rpow_annulus_le hρr hr hρ1 hρ2 hqP hP1 hP2 hadm hφ
          (by positivity) hδM

end SlicingSimple

/-! ## G. General `L²` data -/

section General

open Filter Topology

variable {ρ r : ℝ}

lemma continuousOn_lrNorm_schrodinger (hr : 2 ≤ r) {φ : SimpleFunc E ℂ} (hφ : Integrable φ) :
    ContinuousOn (fun t => lrNorm r (schrodinger t (toL2 φ))) {0}ᶜ := by
  intro t0 ht0
  refine ContinuousAt.continuousWithinAt ?_
  have ht0' : t0 ≠ 0 := ht0
  set δ := |t0| / 2 with hδ_def
  have hδ : 0 < δ := by have := abs_pos.2 ht0'; positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := Metric.eventually_nhds_iff.1
    ((tendsto_lrModulus hr (dispBound φ δ) (toL2 φ)).eventually (gt_mem_nhds hε))
  refine ⟨min η δ, lt_min hη hδ, fun {t} ht => ?_⟩
  have h1 : |t - t0| < η := by rw [← Real.dist_eq]; exact ht.trans_le (min_le_left _ _)
  have h2 : |t - t0| < δ := by rw [← Real.dist_eq]; exact ht.trans_le (min_le_right _ _)
  have hδ0 : δ ≤ |t0| := by linarith [abs_nonneg t0]
  have hδt : δ ≤ |t| := by
    have := abs_sub_abs_le_abs_sub t0 t
    rw [abs_sub_comm] at this
    linarith
  have hm := memLp_schrodinger hr hφ hδ hδt
  have hm0 := memLp_schrodinger hr hφ hδ hδ0
  have b1 := (lrNorm_sub_le hr hφ hδ hδ0 hδt).trans_lt
    (hηε (by rwa [Real.dist_eq, sub_zero]))
  have b2 := (lrNorm_sub_le hr hφ hδ hδt hδ0).trans_lt
    (hηε (by rwa [Real.dist_eq, sub_zero, abs_sub_comm]))
  have c1 := lrNorm_le_add (by linarith) hm hm0
  have c2 := lrNorm_le_add (by linarith) hm0 hm
  simp only [Real.dist_eq]
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

lemma eLpNorm_schrodinger_eq (hr : 2 ≤ r) {φ : SimpleFunc E ℂ} (hφ : Integrable φ) {t : ℝ}
    (ht : t ≠ 0) : eLpNorm (schrodinger t (toL2 φ)) (ENNReal.ofReal r) volume =
      ENNReal.ofReal (lrNorm r (schrodinger t (toL2 φ))) :=
  (ENNReal.ofReal_toReal (memLp_schrodinger hr hφ (abs_pos.2 ht) le_rfl).eLpNorm_ne_top).symm

lemma eLpNorm_schrodinger_rpow_ae_eq (hr : 2 ≤ r) {φ : SimpleFunc E ℂ} (hφ : Integrable φ)
    {q : ℝ} (hq : 0 ≤ q) :
    (fun t => eLpNorm (schrodinger t (toL2 φ)) (ENNReal.ofReal r) volume ^ q) =ᵐ[volume]
      fun t => ENNReal.ofReal (lrNorm r (schrodinger t (toL2 φ)) ^ q) := by
  filter_upwards [Measure.ae_ne volume 0] with t ht
  rw [eLpNorm_schrodinger_eq hr hφ ht,
    ENNReal.ofReal_rpow_of_nonneg (by rw [lrNorm]; exact ENNReal.toReal_nonneg) hq]

lemma aemeasurable_eLpNorm_schrodinger_rpow (hr : 2 ≤ r) {φ : SimpleFunc E ℂ}
    (hφ : Integrable φ) {q : ℝ} (hq : 0 ≤ q) :
    AEMeasurable (fun t => eLpNorm (schrodinger t (toL2 φ)) (ENNReal.ofReal r) volume ^ q) := by
  refine AEMeasurable.congr ?_ (eLpNorm_schrodinger_rpow_ae_eq hr hφ hq).symm
  have h := ((ENNReal.continuous_ofReal.comp_continuousOn
    ((continuousOn_lrNorm_schrodinger hr hφ).rpow_const fun _ _ => Or.inr hq))).aemeasurable
    (μ := volume) (measurableSet_singleton (0 : ℝ)).compl
  rwa [restrict_compl_singleton] at h

lemma exists_seq_toL2_tendsto (f : L2E) : ∃ φ : ℕ → SimpleFunc E ℂ, (∀ j, Integrable (φ j)) ∧
    Tendsto (fun j => toL2 (φ j)) atTop (𝓝 f) := by
  have hd := Lp.simpleFunc.denseRange (E := ℂ) (μ := (volume : Measure E)) (p := 2)
    ENNReal.ofNat_ne_top
  have hf : f ∈ closure (Set.range ((↑) : Lp.simpleFunc ℂ 2 (volume : Measure E) → L2E)) := by
    rw [hd.closure_range]; trivial
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  choose h hh using hg
  refine ⟨fun j => Lp.simpleFunc.toSimpleFunc (h j), fun j =>
    (SimpleFunc.memLp_iff_integrable two_ne_zero ENNReal.ofNat_ne_top).1
      (Lp.simpleFunc.memLp (h j)), ?_⟩
  convert hlim using 2 with j
  rw [← hh j, toL2_eq_toLpE, toLpE_eq (Lp.simpleFunc.memLp (h j))]
  conv_rhs => rw [← Lp.simpleFunc.toLp_toSimpleFunc (h j)]

/-- Lower semicontinuity of the `L^r` norm along an `L²`-convergent sequence. -/
lemma rpow_eLpNorm_le_liminf {g : ℕ → L2E} {u : L2E} (hg : Tendsto g atTop (𝓝 u))
    {p : ℝ≥0∞} {q : ℝ} (hq : 0 < q) :
    eLpNorm u p volume ^ q ≤ liminf (fun j => eLpNorm (g j) p volume ^ q) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨σ, hσ, hσc⟩ := extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc)
  have hb : ∀ j, eLpNorm (g (σ j)) p volume ≤ c ^ q⁻¹ := fun j => by
    rw [← ENNReal.rpow_rpow_inv hq.ne' (eLpNorm (g (σ j)) p volume)]
    exact ENNReal.rpow_le_rpow (hσc j).le (inv_nonneg.2 hq.le)
  have := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hb)
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hσ.tendsto_atTop)) fun j => Lp.aestronglyMeasurable _
  calc eLpNorm u p volume ^ q ≤ (c ^ q⁻¹) ^ q := ENNReal.rpow_le_rpow this hq.le
    _ = c := ENNReal.rpow_inv_rpow hq.ne' c

/-- **Homogeneous Strichartz estimate**: for an admissible pair `(q, r)` with dual exponents
`(P, ρ)`, `∫ ‖e^{itΔ}f‖_{L^r}^q dt ≤ (C‖f‖_{L²})^q`. -/
theorem lintegral_eLpNorm_schrodinger_rpow_le (hρr : ρ.HolderConjugate r) (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) {q P : ℝ} (hqP : q.HolderConjugate P) (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) (f : L2E) :
    ∫⁻ t, eLpNorm (schrodinger t f) (ENNReal.ofReal r) volume ^ q ≤
      ENNReal.ofReal ((adjointConstReal P * ‖f‖) ^ q) := by
  have hr : 2 ≤ r := by
    have h := hρr.inv_add_inv_eq_one
    have hr0 := hρr.symm.pos
    have hρ0 : 0 < ρ := by linarith
    have : 2⁻¹ < ρ⁻¹ := (inv_lt_inv₀ (by norm_num) hρ0).2 hρ2
    exact ((inv_lt_inv₀ hr0 (by norm_num)).1 (by linarith)).le
  have hq0 : 0 < q := by linarith [hqP.lt]
  obtain ⟨φ, hφi, hlim⟩ := exists_seq_toL2_tendsto f
  have hC : Tendsto (fun j => ENNReal.ofReal ((adjointConstReal P * ‖toL2 (φ j)‖) ^ q)) atTop
      (𝓝 (ENNReal.ofReal ((adjointConstReal P * ‖f‖) ^ q))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.mul hlim.norm).rpow_const (Or.inr hq0.le))
  calc ∫⁻ t, eLpNorm (schrodinger t f) (ENNReal.ofReal r) volume ^ q
      ≤ ∫⁻ t, liminf (fun j => eLpNorm (schrodinger t (toL2 (φ j))) (ENNReal.ofReal r)
          volume ^ q) atTop :=
        lintegral_mono fun t => rpow_eLpNorm_le_liminf
          (((schrodinger t).continuous.tendsto f).comp hlim) hq0
    _ ≤ liminf (fun j => ∫⁻ t, eLpNorm (schrodinger t (toL2 (φ j))) (ENNReal.ofReal r)
          volume ^ q) atTop :=
        lintegral_liminf_le' fun j => aemeasurable_eLpNorm_schrodinger_rpow hr (hφi j) hq0.le
    _ ≤ liminf (fun j => ENNReal.ofReal ((adjointConstReal P * ‖toL2 (φ j)‖) ^ q)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
        rw [lintegral_congr_ae (eLpNorm_schrodinger_rpow_ae_eq hr (hφi j) hq0.le)]
        exact lintegral_lrNorm_rpow_le hρr hr hρ1 hρ2 hqP hP1 hP2 hadm (hφi j)
    _ = _ := hC.liminf_eq

end General

end Strichartz
