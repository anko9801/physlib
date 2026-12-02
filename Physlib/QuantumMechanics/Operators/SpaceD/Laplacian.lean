/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.SpaceD.Fourier
public import Physlib.QuantumMechanics.Operators.SpaceD.Multiplication
public import Physlib.QuantumMechanics.Operators.SpectralTheory.KatoRellich
public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint

/-!
# The free Hamiltonian and potentials in `L² + L^∞`

In dimension `d ≤ 3`, `-Δ + V` is self-adjoint for real `V ∈ L² + L^∞`.

## i. Overview

The free Hamiltonian `-Δ` is the Fourier multiplier with symbol `(2π)² ‖k‖²` on its maximal domain
`H²(ℝᵈ)`; it is unitarily equivalent to a real multiplication operator and hence self-adjoint.

For `d < 4` the weight `((2π)² ‖k‖² + c)⁻¹` is square integrable, so by Cauchy–Schwarz a state
`ψ` in the domain of `-Δ` has integrable Fourier transform with
`∫ ‖𝓕 ψ‖ ≤ K(c) (‖-Δ ψ‖ + c ‖ψ‖)`. Hence `ψ` is essentially bounded by the same quantity, and
`K(c) → 0` as `c → ∞` by dominated convergence.

A potential `V = V₂ + V∞` with `V₂ ∈ L²` and `|V∞| ≤ C` then satisfies
`‖V ψ‖ ≤ K(c) ‖V₂‖ ‖-Δ ψ‖ + (K(c) c ‖V₂‖ + C) ‖ψ‖`. Choosing `c` with `K(c) ‖V₂‖ < 1`, the
Kato–Rellich theorem shows that `-Δ + V` is self-adjoint on `H²(ℝᵈ)`. This covers the Coulomb
potential in three dimensions.

## ii. Key results

- `negLaplacian d` : the free Hamiltonian `-Δ` on `L²(ℝᵈ)`.
- `negLaplacian_isSelfAdjoint` : `-Δ` is self-adjoint.
- `ae_norm_le_sobolev` : the **Sobolev bound** `‖ψ‖_∞ ≤ K(c) (‖-Δ ψ‖ + c ‖ψ‖)` for `d < 4`.
- `tendsto_sobolevConst` : `K(c) → 0` as `c → ∞`.
- `potential_relBound` : potentials in `L² + L^∞` are bounded relative to `-Δ`.
- `isSelfAdjoint_negLaplacian_add` : **`-Δ + V` is self-adjoint** for real `V ∈ L² + L^∞`.

## iii. Table of contents

- A. The free Hamiltonian
- B. The Sobolev bound
- C. Potentials in `L² + L^∞`

## iv. References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II*, Theorem X.15.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Section 8.3.
-/

@[expose] public section

namespace QuantumMechanics
namespace SpaceDHilbertSpace

open MeasureTheory LinearPMap Filter Topology
open scoped FourierTransform ComplexConjugate

variable {d : ℕ}

/-! ## A. The free Hamiltonian -/

/-- The symbol `(2π)² ‖k‖²` of `-Δ` for the Fourier transform `𝓕 f k = ∫ e^{-2πi⟪x, k⟫} f x`. -/
noncomputable def laplacianSymbol (k : Space d) : ℂ := (((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 : ℝ) : ℂ)

/-- The free Hamiltonian `-Δ` on `L²(ℝᵈ)`, the Fourier multiplier with symbol `(2π)² ‖k‖²` on its
maximal domain `H²(ℝᵈ)`. -/
noncomputable def negLaplacian (d : ℕ) : SpaceDHilbertSpace d →ₗ.[ℂ] SpaceDHilbertSpace d :=
  (𝓜 volume (laplacianSymbol (d := d))).unitaryConj (fourierUnitary d).symm

/-- The free Hamiltonian `-Δ` is self-adjoint. -/
lemma negLaplacian_isSelfAdjoint : IsSelfAdjoint (negLaplacian d) :=
  unitaryConj_isSelfAdjoint _ (mulOperator_isSelfAdjoint_ofReal
    (by unfold laplacianSymbol; fun_prop)
    (by ext k; simp only [Function.comp_apply, laplacianSymbol, Complex.conj_ofReal]))

/-- The domain of `-Δ` is `{ψ | (2π)² ‖k‖² 𝓕 ψ ∈ L²}`. -/
lemma mem_negLaplacian_domain_iff {ψ : SpaceDHilbertSpace d} :
    ψ ∈ (negLaplacian d).domain ↔ 𝓕 ψ ∈ (𝓜 volume (laplacianSymbol (d := d))).domain :=
  Iff.rfl

/-- `‖-Δ ψ‖ = ‖(2π)² ‖k‖² 𝓕 ψ‖` by Plancherel. -/
lemma norm_negLaplacian_apply (ψ : (negLaplacian d).domain) :
    ‖negLaplacian d ψ‖ = ‖𝓜 volume laplacianSymbol ⟨𝓕 (ψ : SpaceDHilbertSpace d), ψ.2⟩‖ :=
  (fourierUnitary d).symm.norm_map _

/-! ## B. The Sobolev bound -/

/-- The norm of `u ∈ L²` is `(∫ ‖u‖²)^(1/2)`. -/
lemma norm_eq_integral_rpow (u : SpaceDHilbertSpace d) :
    ‖u‖ = (∫ x, ‖u x‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]


/-- The weight `((2π)² ‖k‖² + c)⁻¹` of the Sobolev bound. -/
noncomputable def weightInv (c : ℝ) (k : Space d) : ℝ := ((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 + c)⁻¹

lemma weightInv_nonneg {c : ℝ} (hc : 0 ≤ c) (k : Space d) : 0 ≤ weightInv c k := by
  unfold weightInv
  positivity

lemma weightInv_sq_le {c : ℝ} (hc : 1 ≤ c) (k : Space d) :
    weightInv c k ^ 2 ≤ (1 + ‖k‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
  have hπ : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have h1 : 1 + ‖k‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 + c := by nlinarith [sq_nonneg ‖k‖]
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, weightInv, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)

lemma aestronglyMeasurable_weightInv (c : ℝ) :
    AEStronglyMeasurable (weightInv (d := d) c) := by
  unfold weightInv
  fun_prop

lemma integrable_bound (hd : d < 4) :
    Integrable (fun k : Space d => (1 + ‖k‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
  integrable_rpow_neg_one_add_norm_sq (by rw [Space.finrank_eq_dim]; exact_mod_cast hd)

lemma memLp_weightInv (hd : d < 4) {c : ℝ} (hc : 1 ≤ c) : MemLp (weightInv (d := d) c) 2 := by
  refine (memLp_two_iff_integrable_sq (aestronglyMeasurable_weightInv c)).2 ?_
  refine (integrable_bound hd).mono' ((aestronglyMeasurable_weightInv c).pow 2)
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact weightInv_sq_le hc k

/-- The constant `(∫ ((2π)² ‖k‖² + c)⁻²)^(1/2)` of the Sobolev bound. -/
noncomputable def sobolevConst (d : ℕ) (c : ℝ) : ℝ :=
  (∫ k : Space d, weightInv c k ^ 2) ^ (1 / 2 : ℝ)

lemma sobolevConst_nonneg (d : ℕ) (c : ℝ) : 0 ≤ sobolevConst d c :=
  Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _

/-- The Sobolev constant tends to zero as `c → ∞` when `d < 4`. -/
lemma tendsto_sobolevConst (hd : d < 4) : Tendsto (sobolevConst d) atTop (𝓝 0) := by
  have hlim : ∀ k : Space d, Tendsto (fun c : ℝ => weightInv c k ^ 2) atTop (𝓝 0) := fun k => by
    have h0 : Tendsto (fun c : ℝ => weightInv c k) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using h0.pow 2
  have hbd : ∀ᶠ c : ℝ in atTop, ∀ᵐ k : Space d,
      ‖weightInv c k ^ 2‖ ≤ (1 + ‖k‖ ^ 2) ^ (-(4 : ℝ) / 2) :=
    (eventually_ge_atTop 1).mono fun c hc => ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact weightInv_sq_le hc k
  have hmeas : ∀ c : ℝ, AEStronglyMeasurable (fun k : Space d => weightInv c k ^ 2) := by
    intro c
    unfold weightInv
    fun_prop
  have h : Tendsto (fun c : ℝ => ∫ k : Space d, weightInv c k ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := fun (c : ℝ) (k : Space d) => weightInv c k ^ 2) (f := fun _ => (0 : ℝ)) _
      (Eventually.of_forall hmeas) hbd
      (integrable_bound hd) (ae_of_all _ hlim)
    rwa [integral_zero] at this
  have h' := ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto).comp h
  rw [Real.zero_rpow (by norm_num)] at h'
  exact h'

/-- **Sobolev bound in Fourier space.** For `ψ` in the domain of `-Δ`, the Fourier transform of
`ψ` is integrable with `∫ ‖𝓕 ψ‖ ≤ K(c) (‖-Δ ψ‖ + c ‖ψ‖)`. -/
lemma integral_norm_fourier_le (hd : d < 4) {c : ℝ} (hc : 1 ≤ c) (ψ : (negLaplacian d).domain) :
    Integrable ((𝓕 (ψ : SpaceDHilbertSpace d) : SpaceDHilbertSpace d) : Space d → ℂ) ∧
    ∫ k, ‖(𝓕 (ψ : SpaceDHilbertSpace d) : SpaceDHilbertSpace d) k‖ ≤
      sobolevConst d c * (‖negLaplacian d ψ‖ + c * ‖(ψ : SpaceDHilbertSpace d)‖) := by
  set u : SpaceDHilbertSpace d := 𝓕 (ψ : SpaceDHilbertSpace d)
  set Φ := 𝓜 volume laplacianSymbol ⟨u, ψ.2⟩
  set b : SpaceDHilbertSpace d := Φ + (c : ℂ) • u
  have hb : ∀ᵐ k, ‖b k‖ = ((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 + c) * ‖u k‖ := by
    filter_upwards [Lp.coeFn_add Φ ((c : ℂ) • u), Lp.coeFn_smul (c : ℂ) u,
      mulOperator_apply_ae (μ := volume) (f := laplacianSymbol) ⟨u, ψ.2⟩] with k h1 h2 h3
    rw [h1, Pi.add_apply, h3, h2]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [← add_mul, norm_mul, laplacianSymbol, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)]
  have hfg : (fun k => ‖u k‖) =ᵐ[volume] fun k => weightInv c k * ‖b k‖ := by
    filter_upwards [hb] with k hk
    rw [hk, weightInv, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hf := memLp_weightInv hd hc
  have hg : MemLp (fun k => ‖b k‖) 2 := (Lp.memLp b).norm
  have hint : Integrable (fun k => weightInv c k * ‖b k‖) := hf.integrable_mul hg
  refine ⟨(integrable_norm_iff (Lp.aestronglyMeasurable u)).1 (hint.congr hfg.symm), ?_⟩
  rw [integral_congr_ae hfg]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (weightInv_nonneg (by linarith))) (ae_of_all _ fun k => norm_nonneg (b k))
    (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])
  simp only [Real.rpow_two] at hH
  refine hH.trans (mul_le_mul_of_nonneg_left ?_ (sobolevConst_nonneg d c))
  have hu : ‖u‖ = ‖(ψ : SpaceDHilbertSpace d)‖ := (fourierUnitary d).norm_map _
  rw [← norm_eq_integral_rpow b, norm_negLaplacian_apply, ← hu]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_of_nonneg (by linarith)]

/-- **Sobolev bound.** For `d < 4`, a state in the domain of `-Δ` is essentially bounded by
`K(c) (‖-Δ ψ‖ + c ‖ψ‖)`, where `K(c) → 0` as `c → ∞`. -/
lemma ae_norm_le_sobolev (hd : d < 4) {c : ℝ} (hc : 1 ≤ c) (ψ : (negLaplacian d).domain) :
    ∀ᵐ x, ‖(ψ : SpaceDHilbertSpace d) x‖ ≤
      sobolevConst d c * (‖negLaplacian d ψ‖ + c * ‖(ψ : SpaceDHilbertSpace d)‖) := by
  obtain ⟨hi, hle⟩ := integral_norm_fourier_le hd hc ψ
  filter_upwards [ae_norm_le_integral_norm_fourier _ hi] with x hx using hx.trans hle

/-! ## C. Potentials in `L² + L^∞` -/

/-- A potential `V₂ + Vb` with `V₂ ∈ L²` and `|Vb| ≤ C` is bounded relative to `-Δ`:
`‖V ψ‖ ≤ K(c) ‖V₂‖ ‖-Δ ψ‖ + (K(c) c ‖V₂‖ + C) ‖ψ‖`. -/
lemma potential_relBound (hd : d < 4) {V₂ Vb : Space d → ℝ} (h2 : MemLp V₂ 2)
    (hVb : AEStronglyMeasurable Vb) {C : ℝ} (hC : ∀ᵐ x, |Vb x| ≤ C) {c : ℝ} (hc : 1 ≤ c)
    (ψ : (negLaplacian d).domain) :
    ∃ hψ : (ψ : SpaceDHilbertSpace d) ∈ (𝓜 volume fun x => ((V₂ x + Vb x : ℝ) : ℂ)).domain,
      ‖𝓜 volume (fun x => ((V₂ x + Vb x : ℝ) : ℂ)) ⟨ψ, hψ⟩‖ ≤
        sobolevConst d c * ‖h2.toLp V₂‖ * ‖negLaplacian d ψ‖ +
          (sobolevConst d c * c * ‖h2.toLp V₂‖ + C) * ‖(ψ : SpaceDHilbertSpace d)‖ := by
  set φ : SpaceDHilbertSpace d := ψ.1
  set M := sobolevConst d c * (‖negLaplacian d ψ‖ + c * ‖φ‖)
  have hM : 0 ≤ M := (ae_norm_le_sobolev hd hc ψ).exists.elim fun x hx =>
    (norm_nonneg _).trans hx
  have hsob := ae_norm_le_sobolev hd hc ψ
  have hm : AEStronglyMeasurable (φ : Space d → ℂ) := Lp.aestronglyMeasurable φ
  -- the `L²` part
  have h1 : MemLp (fun x => (V₂ x : ℂ) * φ x) 2 :=
    (h2.const_mul M).of_le
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable h2.aestronglyMeasurable).mul hm)
      (by filter_upwards [hsob] with x hx
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs,
            abs_of_nonneg hM, mul_comm M]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  have hn1 : ‖h1.toLp _‖ ≤ M * ‖h2.toLp V₂‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp, hsob] with x hx1 hx2 hx
    rw [hx1, hx2, norm_mul, Complex.norm_real, mul_comm M]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  -- the bounded part
  have hVb' : MemLp (fun x => (Vb x : ℂ) * φ x) 2 :=
    ((Lp.memLp φ).const_mul C).of_le
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hVb).mul hm)
      (by filter_upwards [hC] with x hx
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
          refine mul_le_mul_of_nonneg_right (hx.trans ?_) (norm_nonneg _)
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact le_abs_self C)
  have hnb : ‖hVb'.toLp _‖ ≤ C * ‖φ‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hVb'.coeFn_toLp, hC] with x hx1 hx
    rw [hx1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hsum : (fun x => ((V₂ x + Vb x : ℝ) : ℂ)) • (φ : Space d → ℂ) =
      (fun x => (V₂ x : ℂ) * φ x) + fun x => (Vb x : ℂ) * φ x := by
    ext x
    simp [add_mul]
  have hψ : φ ∈ (𝓜 volume fun x => ((V₂ x + Vb x : ℝ) : ℂ)).domain := by
    rw [mem_mulOperator_domain_iff, hsum]
    exact h1.add hVb'
  refine ⟨hψ, ?_⟩
  have heq : 𝓜 volume (fun x => ((V₂ x + Vb x : ℝ) : ℂ)) ⟨φ, hψ⟩ = h1.toLp _ + hVb'.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [mulOperator_apply_ae (μ := volume) (f := fun x => ((V₂ x + Vb x : ℝ) : ℂ))
      ⟨φ, hψ⟩, Lp.coeFn_add (h1.toLp _) (hVb'.toLp _), h1.coeFn_toLp, hVb'.coeFn_toLp]
      with x hx hadd hx1 hx2
    rw [hx, hadd, Pi.add_apply, hx1, hx2]
    simp [add_mul]
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have : M * ‖h2.toLp V₂‖ = sobolevConst d c * ‖h2.toLp V₂‖ * ‖negLaplacian d ψ‖ +
      sobolevConst d c * c * ‖h2.toLp V₂‖ * ‖φ‖ := by
    simp only [M]
    ring
  nlinarith [hn1, hnb]

/-- **Self-adjointness of `-Δ + V`.** In dimension `d ≤ 3`, for a real potential `V = V₂ + Vb` with
`V₂ ∈ L²` and `Vb` essentially bounded, `-Δ + V` on the domain of `-Δ` is self-adjoint. -/
theorem isSelfAdjoint_negLaplacian_add (hd : d < 4) {V₂ Vb : Space d → ℝ} (h2 : MemLp V₂ 2)
    (hVb : AEStronglyMeasurable Vb) (hC : ∃ C, ∀ᵐ x, |Vb x| ≤ C) :
    IsSelfAdjoint (negLaplacian d + 𝓜 volume fun x => ((V₂ x + Vb x : ℝ) : ℂ)) := by
  obtain ⟨C₀, hC₀⟩ := hC
  set C := max C₀ 0
  have hC : ∀ᵐ x, |Vb x| ≤ C := hC₀.mono fun x hx => hx.trans (le_max_left _ _)
  obtain ⟨c, hc1, hcK⟩ : ∃ c : ℝ, 1 ≤ c ∧ sobolevConst d c * ‖h2.toLp V₂‖ < 1 :=
    ((eventually_ge_atTop 1).and (((tendsto_sobolevConst hd).mul_const ‖h2.toLp V₂‖).eventually
      (gt_mem_nhds (by simp)))).exists
  have hK := sobolevConst_nonneg d c
  have hle : (negLaplacian d).domain ≤ (𝓜 volume fun x => ((V₂ x + Vb x : ℝ) : ℂ)).domain :=
    fun ψ hψ => (potential_relBound hd h2 hVb hC hc1 ⟨ψ, hψ⟩).1
  have hV : IsSelfAdjoint (𝓜 volume fun x => ((V₂ x + Vb x : ℝ) : ℂ)) :=
    mulOperator_isSelfAdjoint_ofReal
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (h2.aestronglyMeasurable.add hVb))
      (by ext x; simp)
  refine LinearPMap.IsSelfAdjoint.add_of_relBound negLaplacian_isSelfAdjoint hle
    (LinearPMap.IsSelfAdjoint.isSymmetric hV)
    (a := sobolevConst d c * ‖h2.toLp V₂‖) (b := sobolevConst d c * c * ‖h2.toLp V₂‖ + C)
    (by positivity) hcK (by positivity) fun ψ => ?_
  obtain ⟨_, h⟩ := potential_relBound hd h2 hVb hC hc1 ψ
  exact h

end SpaceDHilbertSpace
end QuantumMechanics
