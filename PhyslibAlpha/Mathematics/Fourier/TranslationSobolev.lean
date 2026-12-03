/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.Mathematics.Fourier.SobolevFour
public import PhyslibAlpha.Mathematics.Fourier.StrichartzInhomogeneous

/-!
# Translations, Fourier multipliers and the Sobolev bound by difference quotients

Translations `τ_q f = f(· + q)` commute with every Fourier multiplier on `L²`, in particular with
the free Schrödinger group, and with the dual Strichartz operator and the retarded Duhamel term.
A square-integrable function `w` on `ℝᵈ`, `d ≤ 3`, whose translates satisfy
`‖τ_q w - w‖₂ ≤ M |q|` lies in `L⁴` with `‖w‖₄ ≤ K^{1/4} (‖w‖₂ + M)`.

## i. Overview

On the Fourier side a translation is the modulation `𝓕(τ_q f)(ξ) = e^{2πi⟪q, ξ⟫} 𝓕f(ξ)`, which
commutes with multiplication by any bounded symbol. The dual Strichartz operator is the
continuous extension of `G ↦ ∫ e^{-itΔ} G(t) dt` from space-time step functions, and the
translate of a step function is a step function, so the commutation extends by density.

For the Sobolev bound, take `q = s eⱼ`. Jordan's inequality `sin x ≥ 2x/π` on `[0, π/2]` gives
`|e^{2πisξⱼ} - 1| ≥ 4|s ξⱼ|` when `|ξⱼ| ≤ 1/(2s)`, so `∫_{|ξⱼ| ≤ R} ξⱼ² |ŵ|² ≤ M²/16` for every
`R`, and monotone convergence gives `∫ ξⱼ² |ŵ|² ≤ M²/16`. Summing over `j ≤ 3`, the profile
`(1 + |ξ|) ŵ` has norm at most `‖w‖₂ + M`, and the embedding `H¹ ⊂ L⁴` applies.

## ii. Key results

- `TranslationSobolev.fourier_translate` : `𝓕(τ_q f) = e^{2πi⟪q, ·⟫} 𝓕f` on `L²`.
- `TranslationSobolev.translate_multiplier` : translations commute with Fourier multipliers.
- `TranslationSobolev.eLpNorm_four_le_of_translate` : the `L⁴` bound from the difference
  quotients.
- `TranslationSobolev.duhamel_shiftMixed` : translations commute with the Duhamel term.

## iii. Table of contents

- A. Translations on the Fourier side
- B. Fourier multipliers
- C. The Sobolev bound by difference quotients
- D. Translations and the Duhamel term

## iv. References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  (1970), Chapter V.
* T. Cazenave, *Semilinear Schrödinger Equations*, AMS (2003), Section 4.4.
-/

@[expose] public noncomputable section

namespace TranslationSobolev

open MeasureTheory MeasureTheory.L2 FourierTransform SchwartzMap
open scoped ENNReal FourierTransform RealInnerProductSpace

/-! ## A. Translations on the Fourier side -/

section Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

local notation "L2V" => Lp ℂ 2 (volume : Measure V)

private lemma schwartz_translate_toLp (q : V) (f : 𝓢(V, ℂ)) :
    translate q (f.toLp 2) = (f.compSubConstCLM ℂ (-q)).toLp 2 := by
  apply Lp.ext
  filter_upwards [translate_apply_ae q (f.toLp 2),
    (f.coeFn_toLp 2).comp_tendsto
      (measurePreserving_add_right volume q).quasiMeasurePreserving.tendsto_ae,
    (f.compSubConstCLM ℂ (-q)).coeFn_toLp 2] with x h₁ h₂ h₃
  simpa [h₁, h₃] using h₂

private lemma fourier_schwartz_translate (q : V) (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (f.compSubConstCLM ℂ (-q)) ξ =
      Complex.exp (-Complex.I * ((-1 : ℝ) * translationPhase q ξ : ℝ)) • 𝓕 f ξ := by
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar (volume : Measure V) (innerₗ V) (f : V → ℂ) q) ξ
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  change VectorFourier.fourierIntegral _ _ _ _ ξ = _ • VectorFourier.fourierIntegral _ _ _ _ ξ
  convert he using 1
  · congr 2
    ext u
    simp
  · simp only [Circle.smul_def, show (innerₗ V q) ξ = inner ℝ q ξ from rfl,
      Real.fourierChar_apply, translationPhase_apply]
    congr 2
    push_cast
    ring

/-- **Translation on the Fourier side.** `𝓕(f(· + q))(ξ) = e^{2πi⟪q, ξ⟫} 𝓕f(ξ)` on `L²`. -/
lemma fourier_translate (q : V) (f : L2V) :
    𝓕 (translate q f) = phaseMul volume (measurable_translationPhase q) (-1) (𝓕 f) := by
  apply DenseRange.induction_on (p := fun f : L2V =>
    𝓕 (translate q f) = phaseMul volume (measurable_translationPhase q) (-1) (𝓕 f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ V ℂ).continuous.comp (translate q).continuous)
      ((phaseMul volume (measurable_translationPhase q) (-1)).continuous.comp
        (Lp.fourierTransformₗᵢ V ℂ).continuous)
  intro g
  change 𝓕 (translate q (g.toLp 2)) = phaseMul _ _ _ (𝓕 (g.toLp 2))
  rw [schwartz_translate_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (g.compSubConstCLM ℂ (-q))).coeFn_toLp 2, (𝓕 g).coeFn_toLp 2,
    phaseMul_apply_ae (measurable_translationPhase q) (-1) ((𝓕 g).toLp 2)] with x hl hg hr
  rw [hl, hr, hg, fourier_schwartz_translate]
  simp

/-! ## B. Fourier multipliers -/

/-- The Fourier multiplier `f ↦ 𝓕⁻(a 𝓕f)` on `L²` with an essentially bounded symbol `a`. -/
def multiplier {a : V → ℂ} (ha : MemLp a ⊤ volume) : L2V →L[ℂ] L2V :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    scalarMultiplier ha ∘L (Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap

lemma fourier_multiplier {a : V → ℂ} (ha : MemLp a ⊤ volume) (f : L2V) :
    𝓕 (multiplier ha f) = scalarMultiplier ha (𝓕 f) :=
  (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _

private lemma scalarMultiplier_comm {a b : V → ℂ} (ha : MemLp a ⊤ volume)
    (hb : MemLp b ⊤ volume) (f : L2V) :
    scalarMultiplier ha (scalarMultiplier hb f) = scalarMultiplier hb (scalarMultiplier ha f) := by
  apply Lp.ext
  filter_upwards [scalarMultiplier_apply_ae ha (scalarMultiplier hb f),
    scalarMultiplier_apply_ae hb f, scalarMultiplier_apply_ae hb (scalarMultiplier ha f),
    scalarMultiplier_apply_ae ha f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

private lemma scalarMultiplier_phaseMul_comm {a : V → ℂ} (ha : MemLp a ⊤ volume) {ω : V → ℝ}
    (hω : Measurable ω) (s : ℝ) (f : L2V) :
    phaseMul volume hω s (scalarMultiplier ha f) = scalarMultiplier ha (phaseMul volume hω s f) := by
  apply Lp.ext
  filter_upwards [phaseMul_apply_ae hω s (scalarMultiplier ha f), scalarMultiplier_apply_ae ha f,
    scalarMultiplier_apply_ae ha (phaseMul volume hω s f), phaseMul_apply_ae hω s f]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

private lemma phaseMul_comm {ω ω' : V → ℝ} (hω : Measurable ω) (hω' : Measurable ω') (s s' : ℝ)
    (f : L2V) :
    phaseMul volume hω s (phaseMul volume hω' s' f) =
      phaseMul volume hω' s' (phaseMul volume hω s f) := by
  apply Lp.ext
  filter_upwards [phaseMul_apply_ae hω s (phaseMul volume hω' s' f), phaseMul_apply_ae hω' s' f,
    phaseMul_apply_ae hω' s' (phaseMul volume hω s f), phaseMul_apply_ae hω s f]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm]

/-- **Translations commute with Fourier multipliers.** -/
lemma translate_multiplier (q : V) {a : V → ℂ} (ha : MemLp a ⊤ volume) (f : L2V) :
    translate q (multiplier ha f) = multiplier ha (translate q f) := by
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  change 𝓕 (translate q (multiplier ha f)) = 𝓕 (multiplier ha (translate q f))
  rw [fourier_translate, fourier_multiplier, fourier_multiplier, fourier_translate]
  exact scalarMultiplier_phaseMul_comm _ _ _ _

/-- Translations commute with the free Schrödinger group. -/
lemma translate_schrodinger (q : V) (t : ℝ) (f : L2V) :
    translate q (Dispersive.schrodinger t f) = Dispersive.schrodinger t (translate q f) := by
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  change 𝓕 (translate q (Dispersive.schrodinger t f)) =
    𝓕 (Dispersive.schrodinger t (translate q f))
  have hS : ∀ g : L2V, 𝓕 (Dispersive.schrodinger t g) =
      phaseMul volume Dispersive.measurable_dispersion t (𝓕 g) := fun g =>
    (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _
  rw [fourier_translate, hS, hS, fourier_translate]
  exact phaseMul_comm _ _ _ _ _

end Fourier

/-! ## C. The Sobolev bound by difference quotients -/

section Sobolev

open Sobolev SobolevFour

variable {d : ℕ}

private lemma hcoord (j : Fin d) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (ξ j ^ 2) := by
  fun_prop

/-- Jordan's inequality in the form `2|θ|/π ≤ |e^{iθ} - 1|` for `|θ| ≤ π`. -/
lemma mul_abs_le_norm_exp_sub_one {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    2 / Real.pi * |θ| ≤ ‖Complex.exp (Complex.I * θ) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  have hπ := Real.pi_pos
  have key : 2 / Real.pi * |θ / 2| ≤ |Real.sin (θ / 2)| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ θ / 2)]
      rw [abs_of_nonneg h] at hθ
      exact (Real.mul_le_sin (by linarith) (by linarith)).trans (le_abs_self _)
    · rw [abs_of_nonpos (by linarith : θ / 2 ≤ 0)]
      rw [abs_of_nonpos h] at hθ
      have := Real.mul_le_sin (x := -(θ / 2)) (by linarith) (by linarith)
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  rw [abs_div, abs_two] at key
  calc 2 / Real.pi * |θ| = 2 * (2 / Real.pi * (|θ| / 2)) := by ring
    _ ≤ 2 * |Real.sin (θ / 2)| := by gcongr

private lemma fourier_translate_sub_ae (q : EuclideanSpace ℝ (Fin d)) (w : Profile d) :
    ⇑(𝓕 (translate q w - w) : Profile d) =ᵐ[volume] fun ξ =>
      (Complex.exp (Complex.I * (translationPhase q ξ : ℝ)) - 1) * (𝓕 w : Profile d) ξ := by
  have h : 𝓕 (translate q w - w) =
      phaseMul volume (measurable_translationPhase q) (-1) (𝓕 w) - 𝓕 w := by
    rw [← fourier_translate]
    exact map_sub (Lp.fourierTransformₗᵢ _ ℂ) _ _
  rw [h]
  filter_upwards [Lp.coeFn_sub (phaseMul volume (measurable_translationPhase q) (-1) (𝓕 w))
    (𝓕 w : Profile d), phaseMul_apply_ae (measurable_translationPhase q) (-1)
      (𝓕 w : Profile d)] with ξ h₁ h₂
  rw [h₁, Pi.sub_apply, h₂, smul_eq_mul, sub_mul, one_mul]
  congr 3
  push_cast
  ring

/-- The bound `∫_{|ξⱼ| ≤ n + 1} ξⱼ² |ŵ|² ≤ M²/16` on a slab. -/
private lemma lintegral_slab_le {w : Profile d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ q, ‖translate q w - w‖ ≤ M * ‖q‖) (j : Fin d) (n : ℕ) :
    ∫⁻ ξ, {ξ : EuclideanSpace ℝ (Fin d) | |ξ j| ≤ n + 1}.indicator
        (fun ξ => ENNReal.ofReal (ξ j ^ 2) * ‖(𝓕 w : Profile d) ξ‖ₑ ^ 2) ξ ≤
      ENNReal.ofReal (M ^ 2 / 16) := by
  set R : ℝ := n + 1 with hR
  have hR0 : 0 < R := by positivity
  set s : ℝ := 1 / (2 * R) with hs
  have hs0 : 0 < s := by positivity
  set q : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j s
  have hq : ‖q‖ = s := by simp [q, EuclideanSpace.single, PiLp.norm_single, abs_of_pos hs0]
  set g := translate q w - w
  -- The square of the `L²` norm of `𝓕 g`.
  have hg : ∫⁻ ξ, ‖(𝓕 g : Profile d) ξ‖ₑ ^ 2 ≤ ENNReal.ofReal ((M * s) ^ 2) := by
    have h1 : ‖(𝓕 g : Profile d)‖ = ‖g‖ := (Lp.fourierTransformₗᵢ _ ℂ).norm_map g
    have h2 := l2_eq_ofReal_norm (𝓕 g : Profile d)
    rw [h1] at h2
    have h3 : l2 (fun ξ => ‖(𝓕 g : Profile d) ξ‖ₑ) ≤ ENNReal.ofReal (M * s) := by
      rw [h2, ← hq]
      exact ENNReal.ofReal_le_ofReal (h q)
    unfold l2 at h3
    have h4 := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at h4
  -- The pointwise lower bound on the slab.
  have hpt : ∀ᵐ ξ ∂volume, ENNReal.ofReal (16 * s ^ 2) *
      {ξ : EuclideanSpace ℝ (Fin d) | |ξ j| ≤ R}.indicator
        (fun ξ => ENNReal.ofReal (ξ j ^ 2) * ‖(𝓕 w : Profile d) ξ‖ₑ ^ 2) ξ ≤
      ‖(𝓕 g : Profile d) ξ‖ₑ ^ 2 := by
    filter_upwards [fourier_translate_sub_ae q w] with ξ hξ
    by_cases hm : |ξ j| ≤ R
    · rw [Set.indicator_of_mem (by exact hm), hξ, eNorm_mul, mul_pow, ← mul_assoc]
      gcongr
      have hθ : translationPhase q ξ = 2 * Real.pi * (s * ξ j) := by
        rw [translationPhase_apply]
        simp [q, EuclideanSpace.inner_single_left]
      have hb : |translationPhase q ξ| ≤ Real.pi := by
        rw [hθ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_mul,
          abs_of_pos hs0]
        calc 2 * Real.pi * (s * |ξ j|) ≤ 2 * Real.pi * (s * R) := by gcongr
          _ = Real.pi := by rw [hs]; field_simp
      have hl := mul_abs_le_norm_exp_sub_one hb
      rw [hθ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_mul,
        abs_of_pos hs0] at hl
      have hl' : 4 * s * |ξ j| ≤ ‖Complex.exp (Complex.I * ↑(translationPhase q ξ)) - 1‖ := by
        rw [hθ]
        convert hl using 1
        field_simp
        ring
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow
        (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 16 * s ^ 2 * ξ j ^ 2 = (4 * s * |ξ j|) ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hl' 2
    · rw [Set.indicator_of_notMem (by exact hm), mul_zero]
      exact zero_le
  have hle := (lintegral_mono_ae hpt).trans hg
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
  have hsq : ENNReal.ofReal ((M * s) ^ 2) =
      ENNReal.ofReal (16 * s ^ 2) * ENNReal.ofReal (M ^ 2 / 16) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hsq] at hle
  exact (ENNReal.mul_le_mul_iff_right (by simp; positivity) ENNReal.ofReal_ne_top).1 hle

/-- The bound `∫ ξⱼ² |ŵ|² ≤ M²/16`. -/
lemma lintegral_coord_sq_le {w : Profile d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ q, ‖translate q w - w‖ ≤ M * ‖q‖) (j : Fin d) :
    ∫⁻ ξ, ENNReal.ofReal (ξ j ^ 2) * ‖(𝓕 w : Profile d) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (M ^ 2 / 16) := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun ξ => ENNReal.ofReal (ξ j ^ 2) * ‖(𝓕 w : Profile d) ξ‖ₑ ^ 2
  have hf : AEMeasurable f := by
    exact (hcoord j).aemeasurable.mul ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)
  set S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n => {ξ | |ξ j| ≤ n + 1}
  have hS : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_le (by fun_prop) measurable_const
  have hsup : ∀ ξ, f ξ = ⨆ n, (S n).indicator f ξ := by
    intro ξ
    obtain ⟨n, hn⟩ := exists_nat_ge |ξ j|
    refine le_antisymm ?_ (iSup_le fun m => Set.indicator_le_self _ _ _)
    refine le_iSup_of_le n (le_of_eq ?_)
    rw [Set.indicator_of_mem (show ξ ∈ S n by simp only [S, Set.mem_ofPred_eq]; linarith)]
  have hmono : Monotone fun n => (S n).indicator f := by
    intro m n hmn ξ
    refine Set.indicator_le_indicator_of_subset (fun ξ hξ => ?_) (fun _ => zero_le) ξ
    simp only [S, Set.mem_ofPred_eq] at hξ ⊢
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  calc ∫⁻ ξ, f ξ = ∫⁻ ξ, ⨆ n, (S n).indicator f ξ := lintegral_congr hsup
    _ = ⨆ n, ∫⁻ ξ, (S n).indicator f ξ :=
        lintegral_iSup' (fun n => hf.indicator (hS n)) (ae_of_all _ fun ξ m n hmn => hmono hmn ξ)
    _ ≤ _ := iSup_le fun n => lintegral_slab_le hM h j n

/-- **The Sobolev bound by difference quotients.** In dimension `d ≤ 3`, a square-integrable
function with `‖w(· + q) - w‖₂ ≤ M |q|` for every `q` satisfies `‖w‖₄ ≤ K^{1/4} (‖w‖₂ + M)`. -/
lemma eLpNorm_four_le_of_translate (hd : d ≤ 3) {w : Profile d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ q, ‖translate q w - w‖ ≤ M * ‖q‖) :
    eLpNorm w 4 volume ≤ fourConst d ^ (1 / 4 : ℝ) * ENNReal.ofReal (‖w‖ + M) := by
  set W : Profile d := 𝓕 w
  set Ff : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ => ((weight 1 ξ : ℝ) : ℂ) * W ξ
  have hWm : AEStronglyMeasurable W := Lp.aestronglyMeasurable W
  have hFm : AEStronglyMeasurable Ff :=
    (Complex.measurable_ofReal.comp (measurable_weight 1)).aestronglyMeasurable.mul hWm
  have hnorm : ∀ ξ, ‖Ff ξ‖ₑ = ‖W ξ‖ₑ + ENNReal.ofReal ‖ξ‖ * ‖W ξ‖ₑ := by
    intro ξ
    rw [eNorm_mul, ← ofReal_norm (((weight 1 ξ : ℝ) : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg (weight_pos 1 ξ).le, weight, Real.rpow_one,
      ENNReal.ofReal_add zero_le_one (norm_nonneg _), ENNReal.ofReal_one, add_mul, one_mul]
  -- The weighted part.
  have hξ : l2 (fun ξ => ENNReal.ofReal ‖ξ‖ * ‖W ξ‖ₑ) ≤ ENNReal.ofReal M := by
    have hsum : ∫⁻ ξ, (ENNReal.ofReal ‖ξ‖ * ‖W ξ‖ₑ) ^ 2 =
        ∑ j : Fin d, ∫⁻ ξ, ENNReal.ofReal (ξ j ^ 2) * ‖W ξ‖ₑ ^ 2 := by
      rw [← lintegral_finsetSum']
      · refine lintegral_congr fun ξ => ?_
        rw [mul_pow, ← Finset.sum_mul, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _), EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        simp only [Real.norm_eq_abs, sq_abs]
      · intro j _
        exact (hcoord j).aemeasurable.mul (hWm.eNorm.pow_const 2)
    have hb : ∫⁻ ξ, (ENNReal.ofReal ‖ξ‖ * ‖W ξ‖ₑ) ^ 2 ≤ ENNReal.ofReal M ^ 2 := by
      rw [hsum]
      calc ∑ j : Fin d, ∫⁻ ξ, ENNReal.ofReal (ξ j ^ 2) * ‖W ξ‖ₑ ^ 2
          ≤ ∑ _j : Fin d, ENNReal.ofReal (M ^ 2 / 16) :=
            Finset.sum_le_sum fun j _ => lintegral_coord_sq_le hM h j
        _ = ENNReal.ofReal (d * (M ^ 2 / 16)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (M ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : (d : ℝ) ≤ 3 := by exact_mod_cast hd
            nlinarith [sq_nonneg M]
        _ = ENNReal.ofReal M ^ 2 := ENNReal.ofReal_pow hM 2
    unfold l2
    calc (∫⁻ ξ, (ENNReal.ofReal ‖ξ‖ * ‖W ξ‖ₑ) ^ 2) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal M ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hb (by norm_num)
      _ = ENNReal.ofReal M := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  have hl2 : eLpNorm Ff 2 volume ≤ ENNReal.ofReal (‖w‖ + M) := by
    rw [eLpNorm_two_eq_l2 hFm]
    calc l2 (fun ξ => ‖Ff ξ‖ₑ)
        = l2 (fun ξ => ‖W ξ‖ₑ + ENNReal.ofReal ‖ξ‖ * ‖W ξ‖ₑ) := by simp only [hnorm]
      _ ≤ l2 (fun ξ => ‖W ξ‖ₑ) + l2 (fun ξ => ENNReal.ofReal ‖ξ‖ * ‖W ξ‖ₑ) :=
          l2_add_le hWm.eNorm
            ((ENNReal.measurable_ofReal.comp measurable_norm).aemeasurable.mul hWm.eNorm)
      _ ≤ ENNReal.ofReal ‖w‖ + ENNReal.ofReal M := by
          gcongr
          rw [l2_eq_ofReal_norm]
          exact le_of_eq (congrArg _ ((Lp.fourierTransformₗᵢ _ ℂ).norm_map w))
      _ = ENNReal.ofReal (‖w‖ + M) := (ENNReal.ofReal_add (norm_nonneg _) hM).symm
  have hF : MemLp Ff 2 volume := hl2.trans_lt ENNReal.ofReal_lt_top
  set F : Profile d := hF.toLp Ff
  have hphys : phys F = w := by
    have hlow : lowerOne F = W := by
      apply Lp.ext
      filter_upwards [lowerOne_apply_ae F, hF.coeFn_toLp] with ξ h₁ h₂
      rw [h₁, h₂, invWeight, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (weight_pos 1 ξ).ne', Complex.ofReal_one, one_mul]
    rw [phys, hlow]
    exact fourierInv_fourier_eq w
  have hFn : ‖F‖ₑ ≤ ENNReal.ofReal (‖w‖ + M) := by
    rw [Lp.eNorm_toLp]
    exact hl2
  calc eLpNorm w 4 volume = eLpNorm (phys F) 4 volume := by rw [hphys]
    _ ≤ fourConst d ^ (1 / 4 : ℝ) * ‖F‖ₑ := eLpNorm_phys_four_le (by omega) F
    _ ≤ _ := by gcongr

end Sobolev

/-! ## D. Translations and the Duhamel term -/

section Duhamel

open Strichartz Dispersive Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "L2E" => Lp ℂ 2 (volume : Measure E)

variable (r p : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ p)]

/-- The translation `f ↦ f(· + q)` on `L^r(E)`. -/
def shift (q : E) : Lp ℂ r (volume : Measure E) →ₗᵢ[ℂ] Lp ℂ r (volume : Measure E) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume q)

lemma shift_apply_ae (q : E) (f : Lp ℂ r (volume : Measure E)) :
    ⇑(shift r q f) =ᵐ[volume] fun x => f (x + q) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume q)

lemma shift_two (q : E) : shift 2 q = translate (E := ℂ) q := by
  ext1 f
  apply Lp.ext
  filter_upwards [shift_apply_ae 2 q f, translate_apply_ae q f] with x h₁ h₂
  rw [h₁, h₂]

/-- The translation in space `F ↦ F(t)(· + q)` on `L^p(ℝ; L^r(E))`. -/
def shiftMixed (q : E) :
    Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ) →L[ℂ]
      Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ) :=
  (shift r q).toContinuousLinearMap.compLpL p volume

lemma shiftMixed_apply_ae (q : E) (F : Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ)) :
    ⇑(shiftMixed r p q F) =ᵐ[volume] fun t => shift r q (F t) :=
  ContinuousLinearMap.coeFn_compLpL _ F

/-- The translation of a simple function. -/
def shiftSimple (q : E) (v : SimpleFunc E ℂ) : SimpleFunc E ℂ :=
  v.comp (· + q) (measurable_add_const q)

/-- The translation in space of a space-time simple function. -/
def shiftStep (q : E) (G : SimpleFunc ℝ (SimpleFunc E ℂ)) : SimpleFunc ℝ (SimpleFunc E ℂ) :=
  G.map (shiftSimple q)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma shiftSimple_zero (q : E) : shiftSimple q (0 : SimpleFunc E ℂ) = 0 := by
  ext x
  rfl

lemma shiftStep_mem {G : SimpleFunc ℝ (SimpleFunc E ℂ)} (hG : G ∈ StepSpace E) (q : E) :
    shiftStep q G ∈ StepSpace E := by
  obtain ⟨hG0, hGi⟩ := mem_stepSpace.1 hG
  refine mem_stepSpace.2 ⟨ne_top_of_le_ne_top hG0 (measure_mono fun t ht h0 => ht ?_),
    fun t => ?_⟩
  · simp only [mem_preimage, mem_singleton_iff] at h0 ⊢
    simp [shiftStep, h0, shiftSimple_zero]
  · exact (hGi t).comp_add_right q

lemma toLpE_shiftSimple {v : SimpleFunc E ℂ} (hv : Integrable v) (q : E) :
    toLpE r (shiftSimple q v) = shift r q (toLpE r v) := by
  have hv' : Integrable (shiftSimple q v) := hv.comp_add_right q
  rw [toLpE_eq (memLp_of_integrable r hv'), toLpE_eq (memLp_of_integrable r hv)]
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_of_integrable r hv'),
    shift_apply_ae r q ((memLp_of_integrable r hv).toLp v),
    (MemLp.coeFn_toLp (memLp_of_integrable r hv)).comp_tendsto
      (measurePreserving_add_right volume q).quasiMeasurePreserving.tendsto_ae] with x h₁ h₂ h₃
  simp only [Function.comp_apply] at h₃
  rw [h₁, h₂, h₃]
  rfl

lemma toMixed_shiftStep (q : E) (G : StepSpace E) :
    toMixed r p ⟨shiftStep q G.1, shiftStep_mem G.2 q⟩ = shiftMixed r p q (toMixed r p G) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_map_toLpE r p
      (mem_stepSpace.1 (shiftStep_mem G.2 q)).1),
    shiftMixed_apply_ae r p q (toMixed r p G),
    MemLp.coeFn_toLp (memLp_map_toLpE r p (mem_stepSpace.1 G.2).1)] with t h₁ h₂ h₃
  rw [h₂]
  refine Eq.trans h₁ ?_
  rw [show (toMixed r p G : ℝ → Lp ℂ r (volume : Measure E)) t = _ from h₃]
  simp only [SimpleFunc.coe_map, Function.comp_apply, shiftStep]
  exact toLpE_shiftSimple r ((mem_stepSpace.1 G.2).2 t) q

lemma adjointMap_shiftStep {G : SimpleFunc ℝ (SimpleFunc E ℂ)} (hG : G ∈ StepSpace E) (q : E) :
    adjointMap (shiftStep q G) = translate q (adjointMap G) := by
  obtain ⟨hG0, hGi⟩ := mem_stepSpace.1 hG
  rw [adjointMap, adjointMap, ← (translate (E := ℂ) q).integral_comp_comm]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [translate_schrodinger, toL2_eq_toLpE, toL2_eq_toLpE, ← shift_two]
  simp only [shiftStep, SimpleFunc.coe_map, Function.comp_apply]
  rw [toLpE_shiftSimple 2 (hGi t) q]

/-- Translations commute with the dual Strichartz operator. -/
lemma adjoint_shiftMixed (hr1 : 1 < r.toReal) (hr2 : r.toReal < 2)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / r.toReal - 1) = 2 - 2 / p.toReal) (q : E)
    (F : Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ)) :
    adjoint r p (shiftMixed r p q F) = translate q (adjoint r p F) := by
  have hr : r ≠ ⊤ := by
    rintro rfl
    norm_num at hr1
  have hp : p ≠ ⊤ := by
    rintro rfl
    norm_num at hp1
  refine (denseRange_toMixed r p hr hp).induction_on F
    (isClosed_eq ((adjoint r p).continuous.comp (shiftMixed r p q).continuous)
      ((translate (E := ℂ) q).continuous.comp (adjoint r p).continuous)) fun G => ?_
  rw [← toMixed_shiftStep, adjoint_toMixed r p hr1 hr2 hp1 hp2 hadm,
    adjoint_toMixed r p hr1 hr2 hp1 hp2 hadm, adjointMap_shiftStep G.2]

lemma restrictLp_shiftMixed {A : Set ℝ} (hA : MeasurableSet A) (q : E)
    (F : Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ)) :
    restrictLp A hA (shiftMixed r p q F) = shiftMixed r p q (restrictLp A hA F) := by
  apply Lp.ext
  rw [restrictLp_apply, restrictLp_apply]
  filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (shiftMixed r p q F)).indicator
      hA.nullMeasurableSet), shiftMixed_apply_ae r p q F,
    shiftMixed_apply_ae r p q (((Lp.memLp F).indicator hA.nullMeasurableSet).toLp _),
    MemLp.coeFn_toLp ((Lp.memLp F).indicator hA.nullMeasurableSet)] with t h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  by_cases h : t ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, h₂]
  · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero]

/-- **Translations commute with the Duhamel term.** -/
lemma duhamel_shiftMixed (hr1 : 1 < r.toReal) (hr2 : r.toReal < 2)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (hadm : (Module.finrank ℝ E : ℝ) / 2 * (2 / r.toReal - 1) = 2 - 2 / p.toReal) (t : ℝ)
    (q : E) (F : Lp (Lp ℂ r (volume : Measure E)) p (volume : Measure ℝ)) :
    duhamel r p t (shiftMixed r p q F) = translate q (duhamel r p t F) := by
  rw [duhamel, duhamel, restrictLp_shiftMixed, adjoint_shiftMixed r p hr1 hr2 hp1 hp2 hadm,
    translate_schrodinger]

end Duhamel

end TranslationSobolev
