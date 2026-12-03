/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.GrossPitaevskiiEnergy

/-!
# Global well-posedness of the repulsive Gross–Pitaevskii equation on the line

On the line, an `Hˢ` solution (`s ≥ 3`) of the Gross–Pitaevskii equation with an even,
nonnegative Fourier multiplier `m` exists for all times.

## i. Overview

The blow-up alternative says that a solution continues as long as its `Hˢ` norm stays bounded.
Mass and energy are conserved, but they only control the `H¹` norm. The bridge is the tame
product estimate `‖uv‖ₛ ≤ C (‖u‖ₛ ‖v‖ₜ + ‖u‖ₜ ‖v‖ₛ)` for `2t > d`, which makes the nonlinearity
grow linearly in the high norm, `‖N(u)‖ₛ ≤ K ‖u‖ₜ² ‖u‖ₛ`. With `t = 1` on the line:

1. For `m ≥ 0` the interaction energy is nonnegative, so the kinetic energy is bounded by the
   energy. Together with the mass this bounds `‖u(t)‖₁² ≤ 2 M + E / (2π²)` for all times.
2. Gronwall's inequality then gives `‖u(t)‖ₛ ≤ ‖u(0)‖ₛ e^{K t}`.
3. The solution exists on every bounded interval, hence globally.

The contact interaction `g δ` with `g ≥ 0` is the defocusing cubic equation.

## ii. Key results

- `ColdAtoms.GrossPitaevskiiGlobal.norm_nonlinearity_le_tame` : `‖N(u)‖ₛ ≤ K ‖u‖ₜ² ‖u‖ₛ`.
- `ColdAtoms.GrossPitaevskiiGlobal.norm_embed_sq_le` : the `H¹` norm is bounded by mass and
  kinetic energy.
- `ColdAtoms.GrossPitaevskiiGlobal.exists_unique_global` : global well-posedness.

## iii. Table of contents

- A. Tame estimates on profiles
- B. The nonlinearity
- C. Coercivity of the energy
- D. Global well-posedness

## iv. References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10 (2003),
  Theorem 4.10.1 and Corollary 6.1.2.
-/

@[expose] public noncomputable section

namespace ColdAtoms.GrossPitaevskiiGlobal

open MeasureTheory Set Sobolev GrossPitaevskiiSobolev GrossPitaevskiiEnergy
open scoped NNReal ENNReal

variable {d : ℕ} {τ : EnergyIndex d} {σ : Index d}

/-! ## A. Tame estimates on profiles -/

private lemma l2_congr_ae {a b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (h : a =ᵐ[volume] b) :
    l2 a = l2 b := by
  unfold l2
  rw [lintegral_congr_ae (g := fun x => b x ^ 2) (h.mono fun x hx => by simp only [hx])]

private lemma l2_le_of_ae {a b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (h : ∀ᵐ x ∂volume, a x ≤ b x) : l2 a ≤ l2 b :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hx => pow_le_pow_left₀ zero_le hx 2))
    (by norm_num)

lemma ofReal_norm_embed (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    ENNReal.ofReal ‖embed gap F‖ = l2 (lower σ.s τ.s F) := by
  rw [← l2_eq_ofReal_norm]
  refine l2_congr_ae ?_
  filter_upwards [L2.scalarMultiplier_apply_ae (memLp_ratio gap) F] with ξ h
  change ‖(L2.scalarMultiplier (memLp_ratio gap) F) ξ‖ₑ = _
  rw [h, ← enorm_lowerFun]
  rfl

private lemma ofReal_norm_productLp (A B : Profile d) :
    ENNReal.ofReal ‖productLp σ A B‖ = l2 (fun ξ => ‖product σ.s A B ξ‖ₑ) := by
  rw [← l2_eq_ofReal_norm]
  unfold productLp
  exact l2_congr_ae ((memLp_product σ A B).coeFn_toLp.mono fun ξ h => by simp only [h])

private lemma lower_productLp (A B : Profile d) :
    l2 (lower σ.s τ.s (productLp σ A B)) = l2 (lower σ.s τ.s (product σ.s A B)) := by
  unfold productLp
  exact l2_congr_ae ((memLp_product σ A B).coeFn_toLp.mono fun ξ h => by simp only [lower, h])

/-- The constant `2ˢ cₜ` of the tame estimate. -/
def tameConst (τ : EnergyIndex d) (σ : Index d) : ℝ := 2 ^ σ.s * (l1Const (d := d) τ.s).toReal

lemma tameConst_nonneg : 0 ≤ tameConst τ σ := by
  unfold tameConst
  positivity

/-- **The tame estimate.** `‖P(A, B)‖ₛ ≤ 2ˢ cₜ (‖A‖ₛ ‖B‖ₜ + ‖A‖ₜ ‖B‖ₛ)`. -/
lemma norm_productLp_le_tame (gap : τ.s + 2 ≤ σ.s) (A B : Profile d) :
    ‖productLp σ A B‖ ≤
      tameConst τ σ * (‖A‖ * ‖embed gap B‖ + ‖embed gap A‖ * ‖B‖) := by
  have hc := l1Const_lt_top (d := d) τ.half_dim_lt
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg tameConst_nonneg (by positivity)),
    ofReal_norm_productLp]
  refine (l2_product_le_tame σ.nonneg τ.s (Lp.stronglyMeasurable A)
    (Lp.stronglyMeasurable B)).trans_eq ?_
  rw [l2_eq_ofReal_norm, l2_eq_ofReal_norm, ← ofReal_norm_embed gap, ← ofReal_norm_embed gap,
    tameConst, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hc.ne, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]

/-- **The low norm of a product.** `‖P(A, B)‖ₜ ≤ Cₜ ‖A‖ₜ ‖B‖ₜ`. -/
lemma norm_embed_productLp_le (gap : τ.s + 2 ≤ σ.s) (A B : Profile d) :
    ‖embed gap (productLp σ A B)‖ ≤ τ.toIndex.const * ‖embed gap A‖ * ‖embed gap B‖ := by
  have hc := l1Const_lt_top (d := d) τ.half_dim_lt
  have h1 : (0 : ℝ) ≤ 2 ^ τ.s := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg τ.const_nonneg (norm_nonneg _))
    (norm_nonneg _)), ofReal_norm_embed, lower_productLp]
  refine (l2_lower_product_le τ.nonneg σ.s (Lp.stronglyMeasurable A)
    (Lp.stronglyMeasurable B)).trans_eq ?_
  rw [← ofReal_norm_embed gap, ← ofReal_norm_embed gap,
    ENNReal.ofReal_mul (mul_nonneg τ.const_nonneg (norm_nonneg _)),
    ENNReal.ofReal_mul τ.const_nonneg, Index.const, ENNReal.ofReal_mul h1,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hc.ne]

lemma norm_embed_multiplier_le (gap : τ.s + 2 ≤ σ.s)
    (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d))) (x : Profile d) :
    ‖embed gap (multiplier m x)‖ ≤ m.bound * ‖embed gap x‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm_embed,
    ENNReal.ofReal_mul (by positivity), ofReal_norm_embed,
    ← l2_const_mul _ (measurable_lower _ _ (Lp.stronglyMeasurable x))]
  refine l2_le_of_ae ?_
  filter_upwards [L2.scalarMultiplier_apply_ae _ x] with ξ h
  have hm : ‖((m.toFun ξ : ℝ) : ℂ)‖ₑ ≤ ENNReal.ofReal m.bound := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (m.abs_le ξ)
  rw [lower, lower, show (multiplier m x) ξ = _ from h, smul_eq_mul, eNorm_mul]
  calc ENNReal.ofReal (weight τ.s ξ / weight σ.s ξ) * (‖((m.toFun ξ : ℝ) : ℂ)‖ₑ * ‖x ξ‖ₑ)
      ≤ ENNReal.ofReal (weight τ.s ξ / weight σ.s ξ) * (ENNReal.ofReal m.bound * ‖x ξ‖ₑ) := by
        gcongr
    _ = _ := by ring

lemma norm_embed_reflect (gap : τ.s + 2 ≤ σ.s) (x : Profile d) :
    ‖embed gap (reflect d x)‖ ≤ ‖embed gap x‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm_embed, ofReal_norm_embed]
  refine le_of_eq ?_
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
  calc l2 (lower σ.s τ.s (reflect d x)) = l2 (fun ξ => lower σ.s τ.s x (-ξ)) := by
        refine l2_congr_ae ?_
        filter_upwards [reflect_apply_ae x] with ξ h
        rw [lower, lower, h, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj, weight, weight,
          weight, weight, norm_neg]
    _ = l2 (lower σ.s τ.s x) := by
        unfold l2
        rw [hmp.lintegral_comp (f := fun ξ => lower σ.s τ.s x ξ ^ 2)
          ((measurable_lower _ _ (Lp.stronglyMeasurable x)).pow_const 2)]

/-! ## B. The nonlinearity -/

variable (m : HartreeWellPosedness.BoundedKernel (EuclideanSpace ℝ (Fin d)))

/-- **The nonlinearity is linear in the high norm.**
`‖N(F)‖ₛ ≤ K ‖F‖ₜ² ‖F‖ₛ` with `K = 2ˢcₜ M (2 · 2ˢcₜ + Cₜ)`. -/
lemma norm_nonlinearity_le_tame (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    ‖nonlinearity σ m F‖ ≤ tameConst τ σ * m.bound * (2 * tameConst τ σ + τ.toIndex.const) *
      ‖embed gap F‖ ^ 2 * ‖F‖ := by
  set ℓ := ‖embed gap F‖
  have hK0 : 0 ≤ tameConst τ σ := tameConst_nonneg
  have hM0 : (0 : ℝ) ≤ m.bound := m.bound.2
  have hℓ0 : 0 ≤ ℓ := norm_nonneg _
  have hF0 := norm_nonneg F
  have hRF := norm_reflect_le F
  have hRl := norm_embed_reflect gap F
  have hρ : ‖density σ F‖ ≤ tameConst τ σ * (2 * ‖F‖ * ℓ) := by
    refine (norm_productLp_le_tame gap F (reflect d F)).trans
      (mul_le_mul_of_nonneg_left ?_ hK0)
    nlinarith [mul_le_mul_of_nonneg_left hRl hF0, mul_le_mul_of_nonneg_left hRF hℓ0]
  have hρl : ‖embed gap (density σ F)‖ ≤ τ.toIndex.const * ℓ ^ 2 := by
    refine (norm_embed_productLp_le gap _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hRl (mul_nonneg τ.const_nonneg hℓ0)
  have hMρ := (norm_multiplier_le m (density σ F)).trans (mul_le_mul_of_nonneg_left hρ hM0)
  have hMρl := (norm_embed_multiplier_le gap m (density σ F)).trans
    (mul_le_mul_of_nonneg_left hρl hM0)
  rw [nonlinearity, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_productLp_le_tame gap _ F).trans ?_
  have h1 := mul_le_mul_of_nonneg_right hMρ hℓ0
  have h2 := mul_le_mul_of_nonneg_right hMρl hF0
  have h3 : ‖multiplier m (density σ F)‖ * ℓ + ‖embed gap (multiplier m (density σ F))‖ * ‖F‖ ≤
      m.bound * (2 * tameConst τ σ + τ.toIndex.const) * ℓ ^ 2 * ‖F‖ := by
    nlinarith
  calc tameConst τ σ * (‖multiplier m (density σ F)‖ * ℓ +
        ‖embed gap (multiplier m (density σ F))‖ * ‖F‖)
      ≤ tameConst τ σ * (m.bound * (2 * tameConst τ σ + τ.toIndex.const) * ℓ ^ 2 * ‖F‖) :=
        mul_le_mul_of_nonneg_left h3 hK0
    _ = _ := by ring

/-! ## C. Coercivity of the energy -/

/-- For a nonnegative multiplier the interaction energy is nonnegative. -/
lemma inner_interaction_self_nonneg (hm0 : ∀ η, 0 ≤ m.toFun η) (P : Profile d) :
    0 ≤ inner ℝ P (interaction m P) := by
  rw [inner_interaction_eq]
  refine integral_nonneg fun η => ?_
  rw [Pi.zero_apply]
  have := mul_nonneg (hm0 η) (add_nonneg (sq_nonneg (P η).re) (sq_nonneg (P η).im))
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  nlinarith

/-- For a nonnegative multiplier the kinetic energy is bounded by the energy. -/
lemma inner_kinetic_le_energy (hm0 : ∀ η, 0 ≤ m.toFun η) (G : Profile d) :
    inner ℝ G (kinetic τ G) ≤ energy τ m G := by
  have := inner_interaction_self_nonneg m hm0 (densityMap τ G)
  rw [energy]
  linarith

private lemma re_conj_mul_real_mul (k : ℝ) (g : ℂ) :
    ((starRingEnd ℂ) g * ((k : ℂ) * g)).re = k * ‖g‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **The `H¹` norm is bounded by mass and kinetic energy.** For `t = 1`,
`‖u‖₁² ≤ 2 ‖u‖₂² + ‖∇u‖² / (2π²)`. -/
lemma norm_embed_sq_le (hτ1 : τ.s = 1) (gap : τ.s + 2 ≤ σ.s) (F : Profile d) :
    ‖embed gap F‖ ^ 2 ≤
      2 * mass σ F + 1 / (2 * Real.pi ^ 2) * inner ℝ (embed gap F) (kinetic τ (embed gap F)) := by
  set G := embed gap F
  have hK : Integrable fun ξ => ((starRingEnd ℂ) (G ξ) * (kinetic τ G) ξ).re :=
    (L2.integrable_inner (𝕜 := ℂ) G (kinetic τ G)).re.congr (ae_of_all _ fun ξ => by
      simp [RCLike.inner_apply]
      ring)
  have hU := HartreeWellPosedness.integrable_norm_sq (unweight σ F)
  rw [mass, ← HartreeWellPosedness.integral_norm_sq, ← HartreeWellPosedness.integral_norm_sq,
    inner_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hU.const_mul 2) (hK.const_mul _)]
  refine integral_mono_ae (HartreeWellPosedness.integrable_norm_sq G)
    ((hU.const_mul 2).add (hK.const_mul _)) ?_
  filter_upwards [L2.scalarMultiplier_apply_ae (memLp_ratio gap) F, unweight_apply_ae σ F,
    L2.scalarMultiplier_apply_ae (memLp_kineticWeight τ) G] with ξ hG hu hk
  have hG' : G ξ = ratio τ σ ξ • F ξ := hG
  have hk' : (kinetic τ G) ξ = kineticWeight τ ξ • G ξ := hk
  rw [hk', smul_eq_mul, kineticWeight, re_conj_mul_real_mul, hG', hu, ratio, smul_eq_mul,
    smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos σ.s ξ).le,
    Real.norm_of_nonneg (div_nonneg (weight_pos τ.s ξ).le (weight_pos σ.s ξ).le)]
  have hw : weight τ.s ξ = 1 + ‖ξ‖ := by rw [weight, hτ1, Real.rpow_one]
  have hW := weight_pos σ.s ξ
  have hn := norm_nonneg ξ
  set W := weight σ.s ξ
  set x := ‖F ξ‖
  set n := ‖ξ‖
  rw [hw, dispersion]
  have hπ : 0 < Real.pi := Real.pi_pos
  have key : 1 / (2 * Real.pi ^ 2) * ((2 * Real.pi) ^ 2 * n ^ 2 / (1 + n) ^ 2 *
      ((1 + n) / W * x) ^ 2) = 2 * n ^ 2 * x ^ 2 / W ^ 2 := by
    field_simp
  rw [key, show ((1 + n) / W * x) ^ 2 = (1 + n) ^ 2 * x ^ 2 / W ^ 2 by field_simp,
    show 2 * (W⁻¹ * x) ^ 2 = 2 * x ^ 2 / W ^ 2 by field_simp, ← add_div]
  gcongr
  nlinarith [sq_nonneg (n - 1), sq_nonneg x]

/-! ## D. Global well-posedness -/

/-- **Global well-posedness on the line.** For `t = 1` (so `d ≤ 1`), `s ≥ 3` and an even,
nonnegative interaction multiplier `m`, every `Hˢ` initial profile has a unique global mild
solution. The `H¹` norm stays below `2M + E/(2π²)` and the `Hˢ` norm grows at most
exponentially. -/
theorem exists_unique_global (hτ1 : τ.s = 1) (gap : τ.s + 2 ≤ σ.s)
    (hm : ∀ η, m.toFun (-η) = m.toFun η) (hm0 : ∀ η, 0 ≤ m.toFun η) (F₀ : Profile d) :
    ∃ F, (equation σ m).IsMildOn F₀ (Ici 0) F ∧
      ∀ G, (equation σ m).IsMildOn F₀ (Ici 0) G → EqOn F G (Ici 0) := by
  set B2 := 2 * mass σ F₀ + 1 / (2 * Real.pi ^ 2) * energy τ m (embed gap F₀)
  set K := tameConst τ σ * m.bound * (2 * tameConst τ σ + τ.toIndex.const) * B2
  have hC0 : 0 ≤ tameConst τ σ * m.bound * (2 * tameConst τ σ + τ.toIndex.const) := by
    have := tameConst_nonneg (τ := τ) (σ := σ)
    have := τ.const_nonneg
    have : (0 : ℝ) ≤ m.bound := m.bound.2
    positivity
  have hlow : ∀ T (G : ℝ → Profile d), (equation σ m).IsMildOn F₀ (Icc 0 T) G →
      ∀ s ∈ Icc 0 T, ‖embed gap (G s)‖ ^ 2 ≤ B2 := by
    intro T G hG s hs
    refine (norm_embed_sq_le hτ1 gap (G s)).trans ?_
    have hE := energy_eq m hm gap hG hs
    show _ ≤ 2 * mass σ F₀ + 1 / (2 * Real.pi ^ 2) * energy τ m (embed gap F₀)
    rw [mass_eq σ m hG hs, ← hE]
    have := inner_kinetic_le_energy m hm0 (τ := τ) (embed gap (G s))
    have : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 2) := by positivity
    nlinarith
  refine (equation σ m).exists_unique_forward_of_bound_on F₀ fun T' =>
    ⟨⟨‖F₀‖ * Real.exp (|K| * max T' 0), by positivity⟩, fun t ht G hG => ?_⟩
  have hGt := hG.norm_le_exp ht.1 (K := K) (fun s hs => ?_) t ⟨ht.1, le_rfl⟩
  · refine hGt.trans ?_
    show ‖F₀‖ * Real.exp (K * t) ≤ ‖F₀‖ * Real.exp (|K| * max T' 0)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    calc K * t ≤ |K| * t := mul_le_mul_of_nonneg_right (le_abs_self K) ht.1
      _ ≤ |K| * max T' 0 := mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left _ _))
          (abs_nonneg K)
  · refine (norm_nonlinearity_le_tame m gap (G s)).trans ?_
    have := hlow t G hG s hs
    have h2 := mul_le_mul_of_nonneg_left this hC0
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (G s))
    calc _ = tameConst τ σ * m.bound * (2 * tameConst τ σ + τ.toIndex.const) *
          ‖embed gap (G s)‖ ^ 2 * ‖G s‖ := rfl
      _ ≤ _ := h3

end ColdAtoms.GrossPitaevskiiGlobal
