/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.DispersiveEstimate
public import PhyslibAlpha.Mathematics.MeasureTheory.HardyLittlewoodSobolev

/-!
# The Strichartz estimate for the free Schrödinger group

For admissible exponents, the free Schrödinger group satisfies the dual Strichartz estimate
`‖∫ e^{-isΔ} F(s) ds‖_{L²} ≤ C ‖F‖_{L^{q'}_t L^{r'}_x}`.

## i. Overview

This is the `T T*` argument of Ginibre–Velo and Strichartz. Write `T* F = ∫ e^{-isΔ} F(s) ds`
for a step function `F` in time with simple values. Expanding the square,
`‖T* F‖² = ∫∫ ⟨F(s), e^{i(s-t)Δ} F(t)⟩ ds dt`. The interpolated dispersive estimate bounds the
integrand by `C |s - t|^{-n(1/2 - 1/r)} ‖F(s)‖_{r'} ‖F(t)‖_{r'}`. For admissible exponents
`2/q = n(1/2 - 1/r)` with `2 < q < ∞`, the Hardy–Littlewood–Sobolev inequality in time bounds
the resulting double integral by `C ‖‖F‖_{r'}‖_{L^{q'}}²`.

## ii. Key results

- `Strichartz.norm_integral_schrodinger_le'` : the homogeneous `L^{p'} → L^p` pairing bound.
- `Strichartz.norm_inner_le` : `|⟨φ, e^{iτΔ} ψ⟩| ≤ (4π|τ|)^{-γ} ‖ψ‖_ρ ‖φ‖_ρ`.
- `Strichartz.enorm_sum_piece_sq_le` : the dual Strichartz estimate for step functions.
- `Strichartz.enorm_sum_piece_sq_le_mixed` : the same in mixed norm form.
- `Strichartz.enorm_sum_integral_inner_sq_le` : the Strichartz estimate tested against
  space-time step functions.
- `Strichartz.norm_adjoint_le` : the dual Strichartz estimate on all of `L^P(ℝ; L^ρ)`, for the
  continuous extension `Strichartz.adjoint` of `T*` from space-time simple functions.

## iii. Table of contents

- A. The homogeneous pairing bound
- B. The group and the pairing
- C. The dual Strichartz estimate
- D. The Strichartz estimate
- E. Space-time simple functions
- F. The dual Strichartz estimate on `L^P_t L^ρ_x`

## iv. References

* J. Ginibre and G. Velo, *Smoothing properties and retarded estimates for some dispersive
  evolution equations*, Comm. Math. Phys. 144 (1992), 163–188.
* T. Tao, *Nonlinear Dispersive Equations*, CBMS 106, AMS (2006), Theorem 2.3.
-/

@[expose] public noncomputable section

namespace Strichartz

open MeasureTheory Set Dispersive
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## A. The homogeneous pairing bound -/

/-- The `L^q` norm `(∫ |φ|^q)^{1/q}` of a function. -/
def lqNorm (q : ℝ) (φ : E → ℂ) : ℝ := (∫ x, ‖φ x‖ ^ q) ^ (1 / q)

lemma lqNorm_nonneg (q : ℝ) (φ : E → ℂ) : 0 ≤ lqNorm q φ :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

private lemma integral_norm_smul_rpow {q : ℝ} (c : ℝ) (hc : 0 ≤ c) (φ : E → ℂ) :
    ∫ x, ‖(c : ℂ) * φ x‖ ^ q = c ^ q * ∫ x, ‖φ x‖ ^ q := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Real.mul_rpow hc (norm_nonneg _)]

private lemma integral_eq_lqNorm_rpow {q : ℝ} (hq : 0 < q) (φ : E → ℂ) :
    ∫ x, ‖φ x‖ ^ q = lqNorm q φ ^ q := by
  rw [lqNorm, ← Real.rpow_mul (integral_nonneg fun _ => by positivity), one_div,
    inv_mul_cancel₀ hq.ne', Real.rpow_one]

private lemma ae_eq_zero_of_lqNorm {q : ℝ} (hq : 0 < q) {φ : SimpleFunc E ℂ}
    (hφ : Integrable φ) (h : lqNorm q φ = 0) : ⇑φ =ᵐ[volume] 0 := by
  have hI : ∫ x, ‖φ x‖ ^ q = 0 := by
    rw [integral_eq_lqNorm_rpow hq, h, Real.zero_rpow hq.ne']
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity)
    (RieszThorin.integrable_norm_rpow hφ hq)).1 hI
  filter_upwards [h0] with x hx
  have : ‖φ x‖ ^ q = 0 := hx
  rw [Real.rpow_eq_zero (norm_nonneg _) hq.ne', norm_eq_zero] at this
  exact this

/-- **The `L^{p'} → L^p` pairing bound**, homogeneous form: for `1 < q < 2`, `θ = 2 - 2/q` and
simple `φ, g`, `|∫ e^{itΔ} φ · g| ≤ ((4π|t|)^{-n/2})^{1-θ} ‖φ‖_q ‖g‖_q`. -/
theorem norm_integral_schrodinger_le' {t : ℝ} (ht : t ≠ 0) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    {φ g : SimpleFunc E ℂ} (hφ : Integrable φ) (hg : Integrable g) (hφ2 : MemLp φ 2) :
    ‖∫ x, schrodinger t (hφ2.toLp φ) x * g x‖ ≤
      ((4 * Real.pi * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ^ (1 - (2 - 2 / q)) *
        lqNorm q φ * lqNorm q g := by
  have hq : 0 < q := by linarith
  set A := ((4 * Real.pi * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ^ (1 - (2 - 2 / q))
  have hA : 0 ≤ A := by positivity
  set a := lqNorm q φ
  set b := lqNorm q g
  have hRHS : 0 ≤ A * a * b := mul_nonneg (mul_nonneg hA (lqNorm_nonneg q φ)) (lqNorm_nonneg q g)
  rcases (lqNorm_nonneg q φ).eq_or_lt with ha | ha
  · have h0 : hφ2.toLp φ = 0 := by
      exact Lp.eq_zero_iff_ae_eq_zero.2
        (hφ2.coeFn_toLp.trans (ae_eq_zero_of_lqNorm hq hφ ha.symm))
    rw [h0, map_zero]
    refine le_of_eq_of_le ?_ hRHS
    rw [norm_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
    rw [hx]
    simp
  rcases (lqNorm_nonneg q g).eq_or_lt with hb | hb
  · refine le_of_eq_of_le ?_ hRHS
    rw [norm_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_eq_zero_of_lqNorm hq hg hb.symm] with x hx
    simp [hx]
  -- normalize
  set φ' : SimpleFunc E ℂ := ((a⁻¹ : ℝ) : ℂ) • φ
  set g' : SimpleFunc E ℂ := ((b⁻¹ : ℝ) : ℂ) • g
  have hφ' : Integrable φ' := by
    show Integrable (fun x => ((a⁻¹ : ℝ) : ℂ) * φ x)
    exact hφ.const_mul _
  have hg' : Integrable g' := by
    show Integrable (fun x => ((b⁻¹ : ℝ) : ℂ) * g x)
    exact hg.const_mul _
  have hφ2' : MemLp φ' 2 := by
    show MemLp (fun x => ((a⁻¹ : ℝ) : ℂ) • φ x) 2
    exact hφ2.const_smul ((a⁻¹ : ℝ) : ℂ)
  have hn (ψ : SimpleFunc E ℂ) (c : ℝ) (hc : 0 < c) (hψ : lqNorm q ψ = c) :
      ∫ x, ‖(((c⁻¹ : ℝ) : ℂ) • ψ) x‖ ^ q = 1 := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_norm_smul_rpow _ (inv_nonneg.2 hc.le), integral_eq_lqNorm_rpow hq, hψ,
      Real.inv_rpow hc.le, inv_mul_cancel₀ (by positivity)]
  have h := norm_integral_schrodinger_le ht hq1 hq2 hφ' hg' hφ2' (hn φ a ha rfl) (hn g b hb rfl)
  have htoLp : hφ2'.toLp φ' = ((a⁻¹ : ℝ) : ℂ) • hφ2.toLp φ := by
    simp only [φ', FunLike.coe_smul]
    exact MemLp.toLp_const_smul _ _
  rw [htoLp, map_smul] at h
  have hint : ∫ x, (((a⁻¹ : ℝ) : ℂ) • schrodinger t (hφ2.toLp φ)) x * g' x =
      ((a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) * ∫ x, schrodinger t (hφ2.toLp φ) x * g x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul ((a⁻¹ : ℝ) : ℂ) (schrodinger t (hφ2.toLp φ))] with x hx
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul, g', FunLike.coe_smul]
    ring
  rw [hint, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 ha.le), Real.norm_of_nonneg (inv_nonneg.2 hb.le)] at h
  have hab : 0 < a⁻¹ * b⁻¹ := by positivity
  calc ‖∫ x, schrodinger t (hφ2.toLp φ) x * g x‖
      = (a⁻¹ * b⁻¹ * ‖∫ x, schrodinger t (hφ2.toLp φ) x * g x‖) * (a * b) := by
        rw [show a⁻¹ * b⁻¹ * ‖∫ x, schrodinger t (hφ2.toLp φ) x * g x‖ * (a * b) =
          ‖∫ x, schrodinger t (hφ2.toLp φ) x * g x‖ * (a * a⁻¹) * (b * b⁻¹) by ring,
          mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne', mul_one, mul_one]
    _ ≤ A * (a * b) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = A * a * b := by ring

/-! ## B. The group and the pairing -/

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

lemma schrodinger_add (s t : ℝ) (u : L2E) :
    schrodinger s (schrodinger t u) = schrodinger (s + t) u :=
  (L2.phaseGroup (Lp.fourierTransformₗᵢ E ℂ) measurable_dispersion).free_add s t u

lemma schrodinger_zero (u : L2E) : schrodinger 0 u = u :=
  (L2.phaseGroup (Lp.fourierTransformₗᵢ E ℂ) measurable_dispersion).free_zero u

lemma continuous_schrodinger (u : L2E) : Continuous fun t => schrodinger t u :=
  (L2.phaseGroup (Lp.fourierTransformₗᵢ E ℂ) measurable_dispersion).free_joint.comp
    (continuous_id.prodMk continuous_const)

lemma inner_schrodinger (t : ℝ) (u v : L2E) :
    inner ℂ (schrodinger t u) (schrodinger t v) = inner ℂ u v :=
  (show L2E →ₗᵢ[ℂ] L2E from ⟨(schrodinger t).toLinearMap, norm_schrodinger t⟩).inner_map_map u v

/-- The adjoint relation `⟨e^{-isΔ} u, e^{-itΔ} v⟩ = ⟨u, e^{i(s-t)Δ} v⟩`. -/
lemma inner_schrodinger_neg (s t : ℝ) (u v : L2E) :
    inner ℂ (schrodinger (-s) u) (schrodinger (-t) v) = inner ℂ u (schrodinger (s - t) v) := by
  rw [← inner_schrodinger s, schrodinger_add, schrodinger_add, add_neg_cancel, schrodinger_zero,
    ← sub_eq_add_neg]

/-- The complex conjugate of a simple function. -/
def conjSimple (φ : SimpleFunc E ℂ) : SimpleFunc E ℂ := φ.map (starRingEnd ℂ)

lemma lqNorm_conjSimple (q : ℝ) (φ : SimpleFunc E ℂ) : lqNorm q (conjSimple φ) = lqNorm q φ := by
  simp [lqNorm, conjSimple, SimpleFunc.map_apply]

lemma integrable_conjSimple {φ : SimpleFunc E ℂ} (hφ : Integrable φ) :
    Integrable (conjSimple φ) := by
  refine hφ.norm.mono' (SimpleFunc.aestronglyMeasurable _) (ae_of_all _ fun x => ?_)
  simp [conjSimple, SimpleFunc.map_apply]

/-- The pairing `⟨φ, e^{iτΔ} ψ⟩` as the bilinear integral of the Riesz–Thorin bound. -/
lemma inner_eq_integral {φ ψ : SimpleFunc E ℂ} (hφ2 : MemLp φ 2) (hψ2 : MemLp ψ 2) (τ : ℝ) :
    inner ℂ (hφ2.toLp φ) (schrodinger τ (hψ2.toLp ψ)) =
      ∫ x, schrodinger τ (hψ2.toLp ψ) x * conjSimple φ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ2.coeFn_toLp] with x hx
  rw [RCLike.inner_apply', hx, mul_comm]
  rfl

/-- **The dispersive pairing bound.** For `1 < ρ < 2` and `τ ≠ 0`,
`|⟨φ, e^{iτΔ} ψ⟩| ≤ (4π)^{-γ} |τ|^{-γ} ‖φ‖_ρ ‖ψ‖_ρ` with `γ = (n/2)(2/ρ - 1)`. -/
theorem norm_inner_le {τ : ℝ} (hτ : τ ≠ 0) {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ < 2)
    {φ ψ : SimpleFunc E ℂ} (hφ : Integrable φ) (hψ : Integrable ψ) (hφ2 : MemLp φ 2)
    (hψ2 : MemLp ψ 2) :
    ‖inner ℂ (hφ2.toLp φ) (schrodinger τ (hψ2.toLp ψ))‖ ≤
      (4 * Real.pi * |τ|) ^ (-((Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1))) *
        lqNorm ρ ψ * lqNorm ρ φ := by
  rw [inner_eq_integral, ← lqNorm_conjSimple ρ φ]
  refine (norm_integral_schrodinger_le' hτ hρ1 hρ2 hψ (integrable_conjSimple hφ) hψ2).trans
    (le_of_eq ?_)
  rw [← Real.rpow_mul (by positivity)]
  congr 2
  ring_nf

/-! ## C. The dual Strichartz estimate -/

open Classical in
/-- The `L²` class of a simple function, or `0` if it is not square integrable. -/
def toL2 (v : SimpleFunc E ℂ) : L2E := if h : MemLp v 2 then h.toLp v else 0

lemma toL2_eq {v : SimpleFunc E ℂ} (h : MemLp v 2) : toL2 v = h.toLp v := by
  simp [toL2, h]

lemma memLp_two_of_integrable {v : SimpleFunc E ℂ} (hv : Integrable v) : MemLp v 2 :=
  (SimpleFunc.memLp_iff_integrable two_ne_zero ENNReal.ofNat_ne_top).2 hv

/-- The piece `∫_A e^{-isΔ} u ds` of `T* F` for a step function `F`. -/
def piece (A : Set ℝ) (u : L2E) : L2E := ∫ s in A, schrodinger (-s) u

lemma integrableOn_schrodinger_neg {A : Set ℝ} (hA : volume A ≠ ⊤) (u : L2E) :
    IntegrableOn (fun s => schrodinger (-s) u) A :=
  Measure.integrableOn_of_bounded hA
    ((continuous_schrodinger u).comp continuous_neg).aestronglyMeasurable (M := ‖u‖)
    (ae_of_all _ fun s => (norm_schrodinger (-s) u).le)

private lemma inner_integral_left {f : ℝ → L2E} {S : Set ℝ} (hf : IntegrableOn f S) (w : L2E) :
    inner ℂ (∫ s in S, f s) w = ∫ s in S, inner ℂ (f s) w := by
  rw [← inner_conj_symm, ← integral_inner hf w, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun s => inner_conj_symm _ _)

lemma inner_piece {A B : Set ℝ} (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) (u v : L2E) :
    inner ℂ (piece A u) (piece B v) =
      ∫ s in A, ∫ t in B, inner ℂ u (schrodinger (s - t) v) := by
  rw [piece, inner_integral_left (integrableOn_schrodinger_neg hA u)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [piece, ← integral_inner (integrableOn_schrodinger_neg hB v)]
  exact integral_congr_ae (ae_of_all _ fun t => inner_schrodinger_neg s t u v)

private lemma ae_ne_restrict (S : Set ℝ) (s : ℝ) : ∀ᵐ t ∂(volume.restrict S), t ≠ s :=
  ae_restrict_of_ae (ae_iff.2 (by simp))

variable {ρ : ℝ}

/-- The pairing of two pieces is bounded by the kernel `|s - t|^{-γ}`. -/
lemma enorm_inner_piece_le (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {A B : Set ℝ} (hA : volume A ≠ ⊤)
    (hB : volume B ≠ ⊤) {φ ψ : SimpleFunc E ℂ} (hφ : Integrable φ) (hψ : Integrable ψ)
    (hφ2 : MemLp φ 2) (hψ2 : MemLp ψ 2) :
    ‖inner ℂ (piece A (hφ2.toLp φ)) (piece B (hψ2.toLp ψ))‖ₑ ≤
      ∫⁻ s in A, ∫⁻ t in B, ENNReal.ofReal
        ((4 * Real.pi) ^ (-((Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1))) *
          (lqNorm ρ φ * HLS.kernel ((Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1)) s t *
            lqNorm ρ ψ)) := by
  set γ := (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1)
  rw [inner_piece hA hB]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_ne_restrict B s] with t ht
  have hst : s - t ≠ 0 := sub_ne_zero.2 ht.symm
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_inner_le hst hρ1 hρ2 hφ hψ hφ2 hψ2).trans (le_of_eq ?_))
  rw [HLS.kernel, Real.mul_rpow (by positivity) (abs_nonneg _)]
  ring

private lemma setLIntegral_prod_indicator {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (G : ℝ → ℝ → ℝ) :
    ∫⁻ s in A, ∫⁻ t in B, ENNReal.ofReal (G s t) =
      ∫⁻ s, ∫⁻ t, ENNReal.ofReal (A.indicator 1 s * B.indicator 1 t * G s t) := by
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs, ← lintegral_indicator hB]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ B
    · simp [indicator_of_mem hs, indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  · simp [indicator_of_notMem hs]

private lemma sum_lintegral_lintegral {ι : Type*} (S : Finset ι) (G : ι → ℝ → ℝ → ℝ≥0∞)
    (hG : ∀ i, Measurable fun p : ℝ × ℝ => G i p.1 p.2) :
    ∑ i ∈ S, ∫⁻ s, ∫⁻ t, G i s t = ∫⁻ s, ∫⁻ t, ∑ i ∈ S, G i s t := by
  rw [← lintegral_finsetSum' _ fun i _ => (hG i).lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun s =>
    (lintegral_finsetSum' _ fun i _ => ((hG i).comp measurable_prodMk_left).aemeasurable).symm

/-- The step function `τ ↦ Σ_i 1_{A_i}(τ) ‖φ_i‖_{L^ρ}`. For disjoint `A_i` it is the norm
`‖F(τ)‖_{L^ρ}` of `F = Σ_i 1_{A_i} φ_i`. -/
def stepNorm {ι : Type*} (S : Finset ι) (A : ι → Set ℝ) (φ : ι → SimpleFunc E ℂ) (τ : ℝ) :
    ℝ :=
  ∑ i ∈ S, (A i).indicator (fun _ => lqNorm ρ (φ i)) τ

lemma stepNorm_nonneg {ι : Type*} (S : Finset ι) (A : ι → Set ℝ) (φ : ι → SimpleFunc E ℂ)
    (τ : ℝ) : 0 ≤ stepNorm (ρ := ρ) S A φ τ :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => lqNorm_nonneg _ _) _

lemma measurable_stepNorm {ι : Type*} (S : Finset ι) {A : ι → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (φ : ι → SimpleFunc E ℂ) :
    Measurable (stepNorm (ρ := ρ) S A φ) :=
  Finset.measurable_sum _ fun i _ => measurable_const.indicator (hA i)

/-- For disjoint `A_i`, the step norm at `τ ∈ A_i` is `‖φ_i‖_{L^ρ}`. -/
lemma stepNorm_of_mem {ι : Type*} {S : Finset ι} {A : ι → Set ℝ}
    (hdisj : (S : Set ι).PairwiseDisjoint A) (φ : ι → SimpleFunc E ℂ) {i : ι} (hi : i ∈ S)
    {τ : ℝ} (hτ : τ ∈ A i) : stepNorm (ρ := ρ) S A φ τ = lqNorm ρ (φ i) := by
  rw [stepNorm, Finset.sum_eq_single i (fun j hj hji => indicator_of_notMem
    (fun hτj => (hdisj hj hi hji).ne_of_mem hτj hτ rfl) _) (fun h => (h hi).elim),
    indicator_of_mem hτ]

private lemma stepNorm_eq {ι : Type*} (S : Finset ι) (A : ι → Set ℝ) (φ : ι → SimpleFunc E ℂ)
    (τ : ℝ) : stepNorm (ρ := ρ) S A φ τ = ∑ i ∈ S, (A i).indicator 1 τ * lqNorm ρ (φ i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : τ ∈ A i <;> simp [h]

/-- **The dual Strichartz estimate.** For `F = Σ_i 1_{A_i} φ_i` with simple `φ_i` and sets
`A_i` of finite measure, `‖∫ e^{-isΔ} F(s) ds‖₂² ≤ C ‖F‖²_{L^P_t L^ρ_x}` whenever
`(n/2)(2/ρ - 1) = 2 - 2/P`, that is, whenever `(P', ρ')` is a Schrödinger admissible pair. The
time norm enters through `HLS.levelNorm`, with `∫ A^P = P · levelNorm P A`. -/
theorem enorm_sum_piece_sq_le {ι : Type*} (S : Finset ι) {A : ι → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, volume (A i) ≠ ⊤)
    (φ : ι → SimpleFunc E ℂ) (hφ : ∀ i ∈ S, Integrable (φ i))
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) :
    ‖∑ i ∈ S, piece (A i) (toL2 (φ i))‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(2 - 2 / P))) *
        (ENNReal.ofReal (2 ^ (2 - 2 / P) / (1 - (2 - 2 / P))) *
          ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) *
            (HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) *
                HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) ^ (2 / P - 1) +
              HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) *
                HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) ^ (2 / P - 1))) := by
  set v : ι → L2E := fun i => piece (A i) (toL2 (φ i))
  set C : ℝ := (4 * Real.pi) ^ (-(2 - 2 / P))
  set N := stepNorm (ρ := ρ) S A φ
  set k := HLS.kernel (2 - 2 / P)
  set g : ι → ι → ℝ → ℝ → ℝ := fun i j s t =>
    (A i).indicator 1 s * (A j).indicator 1 t * (C * (lqNorm ρ (φ i) * k s t * lqNorm ρ (φ j)))
  have hgm : ∀ i j, Measurable fun p : ℝ × ℝ => ENNReal.ofReal (g i j p.1 p.2) := by
    intro i j
    refine ENNReal.measurable_ofReal.comp (((((measurable_const.indicator
      (hA i)).comp measurable_fst).mul ((measurable_const.indicator
        (hA j)).comp measurable_snd))).mul (measurable_const.mul
          ((measurable_const.mul (HLS.measurable_kernel' _)).mul measurable_const)))
  -- Step 1: expand the square.
  have h1 : ‖∑ i ∈ S, v i‖ₑ ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ₑ := by
    have hsq : ‖∑ i ∈ S, v i‖ₑ ^ 2 = ‖inner ℂ (∑ i ∈ S, v i) (∑ i ∈ S, v i)‖ₑ := by
      rw [inner_self_eq_norm_sq_to_K, eNorm_pow, ← ofReal_norm, ← ofReal_norm]
      simp
    rw [hsq, sum_inner]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [inner_sum]
    exact eNorm_sum_le _ _
  -- Step 2: bound each pairing by the kernel.
  have h2 : ∀ i ∈ S, ∀ j ∈ S, ‖inner ℂ (v i) (v j)‖ₑ ≤
      ∫⁻ s, ∫⁻ t, ENNReal.ofReal (g i j s t) := by
    intro i hi j hj
    have h := enorm_inner_piece_le hρ1 hρ2 (hAf i) (hAf j) (hφ i hi) (hφ j hj)
      (memLp_two_of_integrable (hφ i hi)) (memLp_two_of_integrable (hφ j hj))
    rw [hadm, ← toL2_eq, ← toL2_eq] at h
    exact h.trans (le_of_eq (setLIntegral_prod_indicator (hA i) (hA j) _))
  -- Step 3: collect the sum under the integrals.
  have h3 : ∑ i ∈ S, ∑ j ∈ S, ∫⁻ s, ∫⁻ t, ENNReal.ofReal (g i j s t) =
      ∫⁻ s, ∫⁻ t, ∑ i ∈ S, ∑ j ∈ S, ENNReal.ofReal (g i j s t) := by
    rw [Finset.sum_congr rfl fun i _ => sum_lintegral_lintegral S
      (fun j s t => ENNReal.ofReal (g i j s t)) fun j => hgm i j]
    exact sum_lintegral_lintegral S _ fun i => Finset.measurable_sum _ fun j _ => hgm i j
  -- Step 4: the sum is the kernel against the step norm.
  have hN0 := stepNorm_nonneg (ρ := ρ) S A φ
  have hC0 : 0 ≤ C := by positivity
  have h4 : ∀ s t, ∑ i ∈ S, ∑ j ∈ S, ENNReal.ofReal (g i j s t) =
      ENNReal.ofReal C * (ENNReal.ofReal (N s) * ENNReal.ofReal (k s t) *
        ENNReal.ofReal (N t)) := by
    intro s t
    have hg0 : ∀ i j, 0 ≤ g i j s t := fun i j => by
      have := lqNorm_nonneg ρ (φ i); have := lqNorm_nonneg ρ (φ j)
      have := HLS.kernel_nonneg (γ := 2 - 2 / P) s t
      have : 0 ≤ (A i).indicator (1 : ℝ → ℝ) s := indicator_nonneg (fun _ _ => zero_le_one) _
      have : 0 ≤ (A j).indicator (1 : ℝ → ℝ) t := indicator_nonneg (fun _ _ => zero_le_one) _
      positivity
    rw [Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_sum_of_nonneg fun j _ => hg0 i j).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hg0 i j,
      ← ENNReal.ofReal_mul (hN0 s), ← ENNReal.ofReal_mul (mul_nonneg (hN0 s)
        (HLS.kernel_nonneg s t)), ← ENNReal.ofReal_mul hC0]
    congr 1
    simp only [N, stepNorm_eq, g, k, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc ‖∑ i ∈ S, piece (A i) (toL2 (φ i))‖ₑ ^ 2
      ≤ ∑ i ∈ S, ∑ j ∈ S, ∫⁻ s, ∫⁻ t, ENNReal.ofReal (g i j s t) :=
        h1.trans (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h2 i hi j hj)
    _ = ENNReal.ofReal C * ∫⁻ s, ∫⁻ t, ENNReal.ofReal (N s) * ENNReal.ofReal (k s t) *
          ENNReal.ofReal (N t) := by
        rw [h3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun t => h4 s t
    _ ≤ _ := by
        gcongr
        exact HLS.lintegral_le (measurable_stepNorm S hA φ) hN0 (measurable_stepNorm S hA φ)
          hN0 hP1 hP2

/-- The right-hand side of the dual Strichartz estimate in terms of `∫ N^P`:
`2 L^{2/P}` with `L = (∫ N^P) / P`. -/
lemma levelNorm_mul_add_eq {N : ℝ → ℝ} (hN : Measurable N) (hN0 : ∀ τ, 0 ≤ N τ) {P : ℝ}
    (hP1 : 1 < P) (hP2 : P < 2) :
    HLS.levelNorm P N * HLS.levelNorm P N ^ (2 / P - 1) +
        HLS.levelNorm P N * HLS.levelNorm P N ^ (2 / P - 1) =
      2 * ((∫⁻ τ, ENNReal.ofReal (N τ ^ P)) / ENNReal.ofReal P) ^ (2 / P) := by
  have hP0 : 0 < P := by linarith
  have hL : HLS.levelNorm P N = (∫⁻ τ, ENNReal.ofReal (N τ ^ P)) / ENNReal.ofReal P := by
    rw [HLS.levelNorm_eq hN hN0 hP0, mul_comm, ENNReal.mul_div_cancel_right
      (by simpa using hP0) ENNReal.ofReal_ne_top]
  have he : (0 : ℝ) ≤ 2 / P - 1 := by
    rw [sub_nonneg, le_div_iff₀ hP0]
    linarith
  have hpow : HLS.levelNorm P N ^ (2 / P) =
      HLS.levelNorm P N * HLS.levelNorm P N ^ (2 / P - 1) := by
    rw [show 2 / P = 1 + (2 / P - 1) by ring, ENNReal.rpow_add_of_nonneg _ _ zero_le_one he,
      ENNReal.rpow_one, add_sub_cancel_left]
  rw [← hL, ← hpow, two_mul]

/-- **The dual Strichartz estimate in mixed norm form.**
`‖∫ e^{-isΔ} F(s) ds‖₂² ≤ C (∫ ‖F(τ)‖_{L^ρ}^P dτ / P)^{2/P}`, where for disjoint `A_i` the
step norm is `‖F(τ)‖_{L^ρ}` (see `stepNorm_of_mem`). -/
lemma enorm_sum_piece_sq_le_mixed {ι : Type*} (S : Finset ι) {A : ι → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, volume (A i) ≠ ⊤)
    (φ : ι → SimpleFunc E ℂ) (hφ : ∀ i ∈ S, Integrable (φ i))
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) :
    ‖∑ i ∈ S, piece (A i) (toL2 (φ i))‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(2 - 2 / P))) *
        (ENNReal.ofReal (2 ^ (2 - 2 / P) / (1 - (2 - 2 / P))) *
          ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) *
            (2 * ((∫⁻ τ, ENNReal.ofReal (stepNorm (ρ := ρ) S A φ τ ^ P)) /
              ENNReal.ofReal P) ^ (2 / P))) := by
  rw [← levelNorm_mul_add_eq (measurable_stepNorm S hA φ) (stepNorm_nonneg S A φ) hP1 hP2]
  exact enorm_sum_piece_sq_le S hA hAf φ hφ hρ1 hρ2 hP1 hP2 hadm

/-! ## D. The Strichartz estimate -/

/-- **The Strichartz estimate**, tested against space-time step functions. For `f ∈ L²` and
`G = Σ_i 1_{A_i} φ_i` with simple `φ_i` and sets `A_i` of finite measure,
`|∫ ⟨G(t), e^{itΔ} f⟩ dt|² ≤ C ‖G‖²_{L^P_t L^ρ_x} ‖f‖₂²` whenever
`(n/2)(2/ρ - 1) = 2 - 2/P`. By duality this is `‖e^{itΔ} f‖_{L^{P'}_t L^{ρ'}_x} ≤ C ‖f‖₂`. -/
theorem enorm_sum_integral_inner_sq_le {ι : Type*} (S : Finset ι) {A : ι → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, volume (A i) ≠ ⊤)
    (φ : ι → SimpleFunc E ℂ) (hφ : ∀ i ∈ S, Integrable (φ i))
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) (f : L2E) :
    ‖∑ i ∈ S, ∫ t in A i, inner ℂ (toL2 (φ i)) (schrodinger t f)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(2 - 2 / P))) *
        (ENNReal.ofReal (2 ^ (2 - 2 / P) / (1 - (2 - 2 / P))) *
          ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) *
            (HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) *
                HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) ^ (2 / P - 1) +
              HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) *
                HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) ^ (2 / P - 1))) * ‖f‖ₑ ^ 2 := by
  have hsum : ∑ i ∈ S, ∫ t in A i, inner ℂ (toL2 (φ i)) (schrodinger t f) =
      inner ℂ (∑ i ∈ S, piece (A i) (toL2 (φ i))) f := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [piece, inner_integral_left (integrableOn_schrodinger_neg (hAf i) _)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h := inner_schrodinger_neg t 0 (toL2 (φ i)) f
    rw [neg_zero, schrodinger_zero, sub_zero] at h
    exact h.symm
  rw [hsum]
  calc ‖inner ℂ (∑ i ∈ S, piece (A i) (toL2 (φ i))) f‖ₑ ^ 2
      ≤ (‖∑ i ∈ S, piece (A i) (toL2 (φ i))‖ₑ * ‖f‖ₑ) ^ 2 := by
        gcongr
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _ = ‖∑ i ∈ S, piece (A i) (toL2 (φ i))‖ₑ ^ 2 * ‖f‖ₑ ^ 2 := mul_pow _ _ _
    _ ≤ _ := by
        gcongr
        exact enorm_sum_piece_sq_le S hA hAf φ hφ hρ1 hρ2 hP1 hP2 hadm

/-! ## E. Space-time simple functions -/

/-- The set where a space-time simple function `G` takes the value `v`, away from the zero
set of `G`. -/
def stepSet (G : SimpleFunc ℝ (SimpleFunc E ℂ)) (v : SimpleFunc E ℂ) : Set ℝ :=
  G ⁻¹' {v} \ G ⁻¹' {0}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma mem_stepSet {G : SimpleFunc ℝ (SimpleFunc E ℂ)} {v : SimpleFunc E ℂ} {t : ℝ} :
    t ∈ stepSet G v ↔ G t = v ∧ G t ≠ 0 := by
  simp [stepSet]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma measurableSet_stepSet (G : SimpleFunc ℝ (SimpleFunc E ℂ)) (v : SimpleFunc E ℂ) :
    MeasurableSet (stepSet G v) :=
  (G.measurableSet_preimage _).diff (G.measurableSet_preimage _)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma volume_stepSet_ne_top {G : SimpleFunc ℝ (SimpleFunc E ℂ)} (hG : volume (G ⁻¹' {0})ᶜ ≠ ⊤)
    (v : SimpleFunc E ℂ) : volume (stepSet G v) ≠ ⊤ :=
  ne_top_of_le_ne_top hG (measure_mono fun _ ht => ht.2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma pairwiseDisjoint_stepSet (G : SimpleFunc ℝ (SimpleFunc E ℂ)) :
    (G.range : Set (SimpleFunc E ℂ)).PairwiseDisjoint (stepSet G) :=
  fun _ _ _ _ hvw => Set.disjoint_left.2 fun _ h1 h2 =>
    hvw ((mem_stepSet.1 h1).1.symm.trans (mem_stepSet.1 h2).1)

/-- `T* G = ∫ e^{-itΔ} G(t) dt` for a space-time simple function `G`. -/
def adjointMap (G : SimpleFunc ℝ (SimpleFunc E ℂ)) : L2E := ∫ t, schrodinger (-t) (toL2 (G t))

lemma toL2_zero : toL2 (0 : SimpleFunc E ℂ) = 0 := by
  have h : MemLp ((0 : SimpleFunc E ℂ) : E → ℂ) 2 := by
    simp
  rw [toL2_eq h]
  exact MemLp.toLp_zero _

lemma schrodinger_toL2_eq_sum (G : SimpleFunc ℝ (SimpleFunc E ℂ)) (t : ℝ) :
    schrodinger (-t) (toL2 (G t)) =
      ∑ v ∈ G.range, (stepSet G v).indicator (fun s => schrodinger (-s) (toL2 v)) t := by
  by_cases h0 : G t = 0
  · rw [h0, toL2_zero, map_zero]
    exact (Finset.sum_eq_zero fun v _ => indicator_of_notMem (fun h => (mem_stepSet.1 h).2 h0) _).symm
  · rw [Finset.sum_eq_single (G t) (fun v _ hv => indicator_of_notMem
      (fun h => hv (mem_stepSet.1 h).1.symm) _) (fun h => (h (G.mem_range_self t)).elim),
      indicator_of_mem (mem_stepSet.2 ⟨rfl, h0⟩)]

/-- `T* G` is the sum of its pieces over the values of `G`. -/
lemma adjointMap_eq_sum {G : SimpleFunc ℝ (SimpleFunc E ℂ)} (hG : volume (G ⁻¹' {0})ᶜ ≠ ⊤) :
    adjointMap G = ∑ v ∈ G.range, piece (stepSet G v) (toL2 v) := by
  rw [adjointMap, integral_congr_ae (ae_of_all _ (schrodinger_toL2_eq_sum G)),
    integral_finsetSum]
  · exact Finset.sum_congr rfl fun v _ => integral_indicator (measurableSet_stepSet G v)
  · exact fun v _ => (integrableOn_schrodinger_neg (volume_stepSet_ne_top hG v) _).integrable_indicator
      (measurableSet_stepSet G v)

private lemma lqNorm_zero {ρ : ℝ} (hρ : 0 < ρ) : lqNorm ρ ((0 : SimpleFunc E ℂ) : E → ℂ) = 0 := by
  simp [lqNorm, Real.zero_rpow hρ.ne', Real.zero_rpow (inv_pos.2 hρ).ne']

/-- The step norm of the values of `G` is `τ ↦ ‖G(τ)‖_{L^ρ}`. -/
lemma stepNorm_stepSet (hρ : 0 < ρ) (G : SimpleFunc ℝ (SimpleFunc E ℂ)) (τ : ℝ) :
    stepNorm (ρ := ρ) G.range (stepSet G) (fun v => v) τ = lqNorm ρ (G τ) := by
  by_cases h0 : G τ = 0
  · rw [h0, lqNorm_zero hρ]
    exact Finset.sum_eq_zero fun v _ => indicator_of_notMem (fun h => (mem_stepSet.1 h).2 h0) _
  · exact stepNorm_of_mem (pairwiseDisjoint_stepSet G) _ (G.mem_range_self τ) (mem_stepSet.2 ⟨rfl, h0⟩)

/-- **The dual Strichartz estimate for space-time simple functions.** For a simple
`G : ℝ → L^ρ ∩ L²` with integrable values and support of finite measure,
`‖∫ e^{-itΔ} G(t) dt‖₂² ≤ C (∫ ‖G(τ)‖_{L^ρ}^P dτ / P)^{2/P}`. -/
lemma enorm_adjointMap_sq_le {G : SimpleFunc ℝ (SimpleFunc E ℂ)}
    (hG : volume (G ⁻¹' {0})ᶜ ≠ ⊤) (hGi : ∀ t, Integrable (G t))
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) :
    ‖adjointMap G‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(2 - 2 / P))) *
        (ENNReal.ofReal (2 ^ (2 - 2 / P) / (1 - (2 - 2 / P))) *
          ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) *
            (2 * ((∫⁻ τ, ENNReal.ofReal (lqNorm ρ (G τ) ^ P)) / ENNReal.ofReal P) ^ (2 / P))) := by
  have hint : ∀ v ∈ G.range, Integrable v := fun v hv => by
    obtain ⟨t, rfl⟩ := G.mem_range.1 hv
    exact hGi t
  have h := enorm_sum_piece_sq_le_mixed G.range (measurableSet_stepSet G)
    (volume_stepSet_ne_top hG) (fun v => v) hint hρ1 hρ2 hP1 hP2 hadm
  simp only [stepNorm_stepSet (by linarith : (0 : ℝ) < ρ)] at h
  rwa [adjointMap_eq_sum hG]

/-! ## F. The dual Strichartz estimate on `L^P_t L^ρ_x` -/

section Extension

open Classical in
/-- The `L^p` class of a simple function, or `0` if it is not in `L^p`. -/
def toLpE (p : ℝ≥0∞) (v : SimpleFunc E ℂ) : Lp ℂ p (volume : Measure E) :=
  if h : MemLp v p then h.toLp v else 0

lemma toLpE_eq {p : ℝ≥0∞} {v : SimpleFunc E ℂ} (h : MemLp v p) : toLpE p v = h.toLp v := by
  simp [toLpE, h]

lemma toL2_eq_toLpE (v : SimpleFunc E ℂ) : toL2 v = toLpE 2 v := rfl

lemma memLp_of_integrable (p : ℝ≥0∞) {v : SimpleFunc E ℂ} (hv : Integrable v) : MemLp v p :=
  SimpleFunc.memLp_of_finite_measure_preimage p fun _ hy =>
    SimpleFunc.measure_preimage_lt_top_of_integrable v hv hy

lemma toLpE_zero (p : ℝ≥0∞) : toLpE p (0 : SimpleFunc E ℂ) = 0 := by
  have h : MemLp ((0 : SimpleFunc E ℂ) : E → ℂ) p := by
    simp
  rw [toLpE_eq h]
  exact MemLp.toLp_zero _

lemma toLpE_add (p : ℝ≥0∞) {v w : SimpleFunc E ℂ} (hv : Integrable v) (hw : Integrable w) :
    toLpE p (v + w) = toLpE p v + toLpE p w := by
  have hvw : Integrable (v + w : SimpleFunc E ℂ) := by
    rw [FunLike.coe_add]
    exact hv.add hw
  rw [toLpE_eq (memLp_of_integrable p hv), toLpE_eq (memLp_of_integrable p hw),
    toLpE_eq (memLp_of_integrable p hvw), ← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => rfl)

lemma toLpE_smul (p : ℝ≥0∞) (c : ℂ) {v : SimpleFunc E ℂ} (hv : Integrable v) :
    toLpE p (c • v) = c • toLpE p v := by
  have hcv : Integrable (c • v : SimpleFunc E ℂ) := by
    rw [FunLike.coe_smul]
    exact hv.smul c
  rw [toLpE_eq (memLp_of_integrable p hv), toLpE_eq (memLp_of_integrable p hcv),
    ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => rfl)

lemma eNorm_toLpE {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) {v : SimpleFunc E ℂ}
    (hv : Integrable v) : ‖toLpE r v‖ₑ = ENNReal.ofReal (lqNorm r.toReal v) := by
  rw [toLpE_eq (memLp_of_integrable r hv), Lp.eNorm_toLp,
    MemLp.eLpNorm_eq_integral_rpow_norm hr0 hr (memLp_of_integrable r hv), lqNorm, one_div]

variable (E) in
/-- Space-time simple functions with integrable values whose support has finite measure. -/
def StepSpace : Submodule ℂ (SimpleFunc ℝ (SimpleFunc E ℂ)) where
  carrier := {G | volume (G ⁻¹' {0})ᶜ ≠ ⊤ ∧ ∀ t, Integrable (G t)}
  add_mem' {G H} hG hH := by
    refine ⟨ne_top_of_le_ne_top (measure_union_ne_top hG.1 hH.1) (measure_mono fun t ht => ?_),
      fun t => ?_⟩
    · by_contra h
      simp only [mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff, not_or,
        not_not] at h ht
      exact ht (by rw [FunLike.coe_add, Pi.add_apply, h.1, h.2, add_zero])
    · rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_add]
      exact (hG.2 t).add (hH.2 t)
  zero_mem' := ⟨by
    rw [Set.compl_empty_iff.2 (Set.eq_univ_of_forall fun _ => rfl), measure_empty]
    exact ENNReal.zero_ne_top, fun t => by simp⟩
  smul_mem' c G hG := by
    refine ⟨ne_top_of_le_ne_top hG.1 (measure_mono fun t ht h => ht ?_), fun t => ?_⟩
    · simp only [mem_preimage, mem_singleton_iff] at h ⊢
      rw [FunLike.coe_smul, Pi.smul_apply, h, smul_zero]
    · rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul]
      exact (hG.2 t).smul c

lemma mem_stepSpace {G : SimpleFunc ℝ (SimpleFunc E ℂ)} :
    G ∈ StepSpace E ↔ volume (G ⁻¹' {0})ᶜ ≠ ⊤ ∧ ∀ t, Integrable (G t) :=
  Iff.rfl

lemma integrable_schrodinger_toL2 {G : SimpleFunc ℝ (SimpleFunc E ℂ)}
    (hG : volume (G ⁻¹' {0})ᶜ ≠ ⊤) : Integrable fun t => schrodinger (-t) (toL2 (G t)) :=
  (integrable_finsetSum G.range
    (f := fun v => (stepSet G v).indicator fun s => schrodinger (-s) (toL2 v)) fun v _ =>
      (integrableOn_schrodinger_neg (volume_stepSet_ne_top hG v) _).integrable_indicator
        (measurableSet_stepSet G v)).congr
    (ae_of_all _ fun t => (schrodinger_toL2_eq_sum G t).symm)

/-- `T* G = ∫ e^{-itΔ} G(t) dt` as a linear map on `StepSpace E`. -/
def adjointLinear : StepSpace E →ₗ[ℂ] L2E where
  toFun G := adjointMap G.1
  map_add' G H := by
    obtain ⟨hG, hGi⟩ := mem_stepSpace.1 G.2
    obtain ⟨hH, hHi⟩ := mem_stepSpace.1 H.2
    simp only [Submodule.coe_add, adjointMap]
    rw [← integral_add (integrable_schrodinger_toL2 hG) (integrable_schrodinger_toL2 hH)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [FunLike.coe_add, Pi.add_apply, toL2_eq_toLpE, toLpE_add 2 (hGi t) (hHi t), map_add]
    rfl
  map_smul' c G := by
    obtain ⟨hG, hGi⟩ := mem_stepSpace.1 G.2
    simp only [Submodule.coe_smul, adjointMap, RingHom.id_apply]
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [FunLike.coe_smul, Pi.smul_apply, toL2_eq_toLpE, toLpE_smul 2 c (hGi t), map_smul]
    rfl

lemma adjointLinear_apply (G : StepSpace E) : adjointLinear G = adjointMap G.1 := rfl

private lemma ne_top_of_one_lt_toReal {r : ℝ≥0∞} (h : 1 < r.toReal) : r ≠ ⊤ := by
  rintro rfl
  rw [ENNReal.toReal_top] at h
  linarith

private lemma ne_zero_of_one_lt_toReal {r : ℝ≥0∞} (h : 1 < r.toReal) : r ≠ 0 := by
  rintro rfl
  rw [ENNReal.toReal_zero] at h
  linarith

variable (r p : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
lemma memLp_map_toLpE {G : SimpleFunc ℝ (SimpleFunc E ℂ)} (hG : volume (G ⁻¹' {0})ᶜ ≠ ⊤) :
    MemLp (G.map (toLpE r)) p :=
  SimpleFunc.memLp_of_finite_measure_preimage p fun y hy =>
    lt_of_le_of_lt (measure_mono (show _ ⊆ (G ⁻¹' {0})ᶜ from fun t ht h0 => hy (by
      simp only [mem_preimage, mem_singleton_iff, SimpleFunc.coe_map, Function.comp_apply] at ht h0
      rw [← ht, h0, toLpE_zero]))) hG.lt_top

/-- The embedding of `StepSpace E` into the mixed space `L^p(ℝ; L^r(E))`. -/
def toMixed : StepSpace E →ₗ[ℂ] Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ) where
  toFun G := (memLp_map_toLpE r p (mem_stepSpace.1 G.2).1).toLp _
  map_add' G H := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun t => ?_)
    simp only [Submodule.coe_add, SimpleFunc.coe_map, Function.comp_apply, Pi.add_apply,
      FunLike.coe_add]
    exact toLpE_add r ((mem_stepSpace.1 G.2).2 t) ((mem_stepSpace.1 H.2).2 t)
  map_smul' c G := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun t => ?_)
    simp only [Submodule.coe_smul, SimpleFunc.coe_map, Function.comp_apply, Pi.smul_apply,
      FunLike.coe_smul]
    exact toLpE_smul r c ((mem_stepSpace.1 G.2).2 t)

lemma eNorm_toMixed_rpow (hp1 : 1 < p.toReal) (G : StepSpace E) :
    ‖toMixed r p G‖ₑ ^ p.toReal = ∫⁻ τ, ‖toLpE r (G.1 τ)‖ₑ ^ p.toReal := by
  have hp0 : p.toReal ≠ 0 := by positivity
  change ‖(memLp_map_toLpE r p (mem_stepSpace.1 G.2).1).toLp _‖ₑ ^ p.toReal = _
  rw [Lp.eNorm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ne_zero_of_one_lt_toReal hp1)
    (ne_top_of_one_lt_toReal hp1) (SimpleFunc.aestronglyMeasurable _), one_div,
    ENNReal.rpow_inv_rpow hp0]
  rfl

/-- The constant in the dual Strichartz estimate `‖T* F‖₂² ≤ C ‖F‖²_{L^P_t L^ρ_x}`. -/
def adjointConst (P : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * Real.pi) ^ (-(2 - 2 / P))) *
    (ENNReal.ofReal (2 ^ (2 - 2 / P) / (1 - (2 - 2 / P))) *
      ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) * (2 * (ENNReal.ofReal P)⁻¹ ^ (2 / P)))

lemma adjointConst_ne_top {P : ℝ} (hP : 0 < P) : adjointConst P ≠ ⊤ := by
  have h : (ENNReal.ofReal P)⁻¹ ^ (2 / P) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hP).ne')
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h))

lemma enorm_adjointLinear_sq_le (hr1 : 1 < r.toReal) (hr2 : r.toReal < 2)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / r.toReal - 1) = 2 - 2 / p.toReal)
    (G : StepSpace E) :
    ‖adjointLinear G‖ₑ ^ 2 ≤ adjointConst p.toReal * ‖toMixed r p G‖ₑ ^ 2 := by
  obtain ⟨hG, hGi⟩ := mem_stepSpace.1 G.2
  have hP : 0 < p.toReal := by linarith
  have hI : ∫⁻ τ, ENNReal.ofReal (lqNorm r.toReal (G.1 τ) ^ p.toReal) =
      ‖toMixed r p G‖ₑ ^ p.toReal := by
    rw [eNorm_toMixed_rpow r p hp1]
    refine lintegral_congr fun τ => ?_
    rw [eNorm_toLpE (ne_zero_of_one_lt_toReal hr1) (ne_top_of_one_lt_toReal hr1) (hGi τ),
      ENNReal.ofReal_rpow_of_nonneg (lqNorm_nonneg _ _) hP.le]
  have h := enorm_adjointMap_sq_le hG hGi hr1 hr2 hp1 hp2 hadm
  rw [hI, div_eq_mul_inv (‖toMixed r p G‖ₑ ^ p.toReal), ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show p.toReal * (2 / p.toReal) = 2 by field_simp, ENNReal.rpow_two] at h
  rw [adjointLinear_apply]
  calc _ ≤ _ := h
    _ = _ := by
      unfold adjointConst
      ring

/-- The constant `√C` of the dual Strichartz estimate `‖T* F‖₂ ≤ √C ‖F‖_{L^P_t L^ρ_x}`. -/
def adjointConstReal (P : ℝ) : ℝ := Real.sqrt (adjointConst P).toReal

lemma norm_adjointLinear_le (hr1 : 1 < r.toReal) (hr2 : r.toReal < 2)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / r.toReal - 1) = 2 - 2 / p.toReal)
    (G : StepSpace E) :
    ‖adjointLinear G‖ ≤ adjointConstReal p.toReal * ‖toMixed r p G‖ := by
  have h := enorm_adjointLinear_sq_le r p hr1 hr2 hp1 hp2 hadm G
  have hC := adjointConst_ne_top (by linarith : (0 : ℝ) < p.toReal)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_toReal hC,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [adjointConstReal, ← Real.sqrt_sq (norm_nonneg (adjointLinear G)),
    ← Real.sqrt_sq (norm_nonneg (toMixed r p G)), ← Real.sqrt_mul ENNReal.toReal_nonneg]
  exact Real.sqrt_le_sqrt h

lemma continuous_indicatorConstLp_const {s : Set ℝ} (hs : MeasurableSet s)
    (hμs : volume s ≠ ⊤) :
    Continuous fun c : Lp ℂ r (volume : Measure E) => indicatorConstLp p hs hμs c := by
  let f : Lp ℂ r (volume : Measure E) →+ Lp (Lp ℂ r (volume : Measure E)) p volume :=
    AddMonoidHom.mk' (fun c => indicatorConstLp p hs hμs c) fun _ _ => indicatorConstLp_add.symm
  exact AddMonoidHomClass.continuous_of_bound f _ fun c =>
    (norm_indicatorConstLp_le (p := p) (hs := hs) (hμs := hμs) (c := c)).trans_eq (mul_comm _ _)

omit [Fact (1 ≤ p)] in
lemma indicatorConstLp_mem_range {s : Set ℝ} (hs : MeasurableSet s) (hμs : volume s ≠ ⊤)
    {v : SimpleFunc E ℂ} (hv : Integrable v) :
    indicatorConstLp p hs hμs (toLpE r v) ∈ LinearMap.range (toMixed (E := E) r p) := by
  have hG : SimpleFunc.piecewise s hs (SimpleFunc.const ℝ v) 0 ∈ StepSpace E := by
    refine mem_stepSpace.2 ⟨ne_top_of_le_ne_top hμs (measure_mono fun t ht => ?_), fun t => ?_⟩
    · by_contra h
      exact ht (by simp [h])
    · by_cases h : t ∈ s <;> simp [h, hv]
  refine ⟨⟨_, hG⟩, MemLp.toLp_congr (memLp_map_toLpE r p (mem_stepSpace.1 hG).1)
    (memLp_indicator_const p hs.nullMeasurableSet (toLpE r v) (.inr hμs)) (ae_of_all _ fun t => ?_)⟩
  by_cases h : t ∈ s <;> simp [h, toLpE_zero]

lemma denseRange_toMixed (hr : r ≠ ⊤) (hp : p ≠ ⊤) : DenseRange (toMixed (E := E) r p) := by
  set R := LinearMap.range (toMixed (E := E) r p)
  set V := R.topologicalClosure
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have key : ∀ F, F ∈ V := by
    refine Lp.induction hp (fun F => F ∈ V) (fun c s hs hμs => ?_)
      (fun f g _ _ _ hf hg => V.add_mem hf hg) R.isClosed_topologicalClosure
    rw [Lp.simpleFunc.coe_indicatorConst]
    refine (Lp.simpleFunc.denseRange hr).induction_on c
      (R.isClosed_topologicalClosure.preimage (continuous_indicatorConstLp_const r p hs hμs.ne))
      fun g => ?_
    have hv : Integrable (Lp.simpleFunc.toSimpleFunc g) :=
      (SimpleFunc.memLp_iff_integrable hr0 hr).1 (Lp.simpleFunc.memLp g)
    have hg : (g : Lp ℂ r (volume : Measure E)) = toLpE r (Lp.simpleFunc.toSimpleFunc g) := by
      rw [toLpE_eq (Lp.simpleFunc.memLp g)]
      conv_lhs => rw [← Lp.simpleFunc.toLp_toSimpleFunc g]
    change indicatorConstLp p hs hμs.ne (g : Lp ℂ r (volume : Measure E)) ∈ V
    rw [hg]
    exact R.le_topologicalClosure (indicatorConstLp_mem_range r p hs hμs.ne hv)
  intro F
  have := key F
  rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at this

/-- The operator `T* F = ∫ e^{-itΔ} F(t) dt` on `L^p(ℝ; L^r(E))`, extended by continuity from
space-time simple functions. -/
def adjoint : Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ) →L[ℂ] L2E :=
  (adjointLinear (E := E)).extendOfNorm (toMixed r p)

lemma adjoint_toMixed (hr1 : 1 < r.toReal) (hr2 : r.toReal < 2)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / r.toReal - 1) = 2 - 2 / p.toReal)
    (G : StepSpace E) : adjoint r p (toMixed r p G) = adjointMap G.1 :=
  LinearMap.extendOfNorm_eq
    (denseRange_toMixed r p (ne_top_of_one_lt_toReal hr1) (ne_top_of_one_lt_toReal hp1))
    ⟨_, norm_adjointLinear_le r p hr1 hr2 hp1 hp2 hadm⟩ G

/-- **The dual Strichartz estimate.** For `1 < ρ, P < 2` with `(n/2)(2/ρ - 1) = 2 - 2/P`, the
operator `T* F = ∫ e^{-itΔ} F(t) dt` is bounded from `L^P(ℝ; L^ρ(E))` to `L²(E)`. -/
theorem norm_adjoint_le (hr1 : 1 < r.toReal) (hr2 : r.toReal < 2)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / r.toReal - 1) = 2 - 2 / p.toReal)
    (F : Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ)) :
    ‖adjoint r p F‖ ≤ adjointConstReal p.toReal * ‖F‖ :=
  LinearMap.norm_extendOfNorm_apply_le
    (denseRange_toMixed r p (ne_top_of_one_lt_toReal hr1) (ne_top_of_one_lt_toReal hp1)) _
    (norm_adjointLinear_le r p hr1 hr2 hp1 hp2 hadm) F

end Extension

end Strichartz
