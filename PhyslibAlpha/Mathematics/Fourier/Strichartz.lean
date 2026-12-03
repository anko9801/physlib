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

## iii. Table of contents

- A. The homogeneous pairing bound
- B. The group and the pairing
- C. The dual Strichartz estimate
- D. The Strichartz estimate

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
    (φ : ι → SimpleFunc E ℂ) (hφ : ∀ i, Integrable (φ i)) (hφ2 : ∀ i, MemLp (φ i) 2)
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) :
    ‖∑ i ∈ S, piece (A i) ((hφ2 i).toLp (φ i))‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(2 - 2 / P))) *
        (ENNReal.ofReal (2 ^ (2 - 2 / P) / (1 - (2 - 2 / P))) *
          ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) *
            (HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) *
                HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) ^ (2 / P - 1) +
              HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) *
                HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) ^ (2 / P - 1))) := by
  set v : ι → L2E := fun i => piece (A i) ((hφ2 i).toLp (φ i))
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
  have h2 : ∀ i j, ‖inner ℂ (v i) (v j)‖ₑ ≤ ∫⁻ s, ∫⁻ t, ENNReal.ofReal (g i j s t) := by
    intro i j
    have h := enorm_inner_piece_le hρ1 hρ2 (hAf i) (hAf j) (hφ i) (hφ j) (hφ2 i) (hφ2 j)
    rw [hadm] at h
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
  calc ‖∑ i ∈ S, piece (A i) ((hφ2 i).toLp (φ i))‖ₑ ^ 2
      ≤ ∑ i ∈ S, ∑ j ∈ S, ∫⁻ s, ∫⁻ t, ENNReal.ofReal (g i j s t) :=
        h1.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j)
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
    (φ : ι → SimpleFunc E ℂ) (hφ : ∀ i, Integrable (φ i)) (hφ2 : ∀ i, MemLp (φ i) 2)
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) :
    ‖∑ i ∈ S, piece (A i) ((hφ2 i).toLp (φ i))‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(2 - 2 / P))) *
        (ENNReal.ofReal (2 ^ (2 - 2 / P) / (1 - (2 - 2 / P))) *
          ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) *
            (2 * ((∫⁻ τ, ENNReal.ofReal (stepNorm (ρ := ρ) S A φ τ ^ P)) /
              ENNReal.ofReal P) ^ (2 / P))) := by
  rw [← levelNorm_mul_add_eq (measurable_stepNorm S hA φ) (stepNorm_nonneg S A φ) hP1 hP2]
  exact enorm_sum_piece_sq_le S hA hAf φ hφ hφ2 hρ1 hρ2 hP1 hP2 hadm

/-! ## D. The Strichartz estimate -/

/-- **The Strichartz estimate**, tested against space-time step functions. For `f ∈ L²` and
`G = Σ_i 1_{A_i} φ_i` with simple `φ_i` and sets `A_i` of finite measure,
`|∫ ⟨G(t), e^{itΔ} f⟩ dt|² ≤ C ‖G‖²_{L^P_t L^ρ_x} ‖f‖₂²` whenever
`(n/2)(2/ρ - 1) = 2 - 2/P`. By duality this is `‖e^{itΔ} f‖_{L^{P'}_t L^{ρ'}_x} ≤ C ‖f‖₂`. -/
theorem enorm_sum_integral_inner_sq_le {ι : Type*} (S : Finset ι) {A : ι → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, volume (A i) ≠ ⊤)
    (φ : ι → SimpleFunc E ℂ) (hφ : ∀ i, Integrable (φ i)) (hφ2 : ∀ i, MemLp (φ i) 2)
    (hρ1 : 1 < ρ) (hρ2 : ρ < 2) {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / ρ - 1) = 2 - 2 / P) (f : L2E) :
    ‖∑ i ∈ S, ∫ t in A i, inner ℂ ((hφ2 i).toLp (φ i)) (schrodinger t f)‖ₑ ^ 2 ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(2 - 2 / P))) *
        (ENNReal.ofReal (2 ^ (2 - 2 / P) / (1 - (2 - 2 / P))) *
          ENNReal.ofReal ((P / 2) ^ (-(2 - 2 / P))) *
            (HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) *
                HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) ^ (2 / P - 1) +
              HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) *
                HLS.levelNorm P (stepNorm (ρ := ρ) S A φ) ^ (2 / P - 1))) * ‖f‖ₑ ^ 2 := by
  have hsum : ∑ i ∈ S, ∫ t in A i, inner ℂ ((hφ2 i).toLp (φ i)) (schrodinger t f) =
      inner ℂ (∑ i ∈ S, piece (A i) ((hφ2 i).toLp (φ i))) f := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [piece, inner_integral_left (integrableOn_schrodinger_neg (hAf i) _)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h := inner_schrodinger_neg t 0 ((hφ2 i).toLp (φ i)) f
    rw [neg_zero, schrodinger_zero, sub_zero] at h
    exact h.symm
  rw [hsum]
  calc ‖inner ℂ (∑ i ∈ S, piece (A i) ((hφ2 i).toLp (φ i))) f‖ₑ ^ 2
      ≤ (‖∑ i ∈ S, piece (A i) ((hφ2 i).toLp (φ i))‖ₑ * ‖f‖ₑ) ^ 2 := by
        gcongr
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _ = ‖∑ i ∈ S, piece (A i) ((hφ2 i).toLp (φ i))‖ₑ ^ 2 * ‖f‖ₑ ^ 2 := mul_pow _ _ _
    _ ≤ _ := by
        gcongr
        exact enorm_sum_piece_sq_le S hA hAf φ hφ hφ2 hρ1 hρ2 hP1 hP2 hadm

end Strichartz
