/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import QuantumInfo.Channels.Lindblad
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Sequences
public import QuantumInfo.ForMathlib.ExpDecay

/-!
# Stationary states of finite-dimensional quantum Markov semigroups

Every quantum Markov semigroup on `d × d` matrices has a stationary density matrix.

## i. Overview

Let `e^{tL}` be completely positive and trace preserving for `t ≥ 0`, for instance `L` of
Lindblad form. The time averages `T⁻¹ ∫₀ᵀ e^{tL} ρ₀ dt` of any initial state are density
matrices, and `L` maps them to `T⁻¹ (e^{TL} ρ₀ - ρ₀)`, which tends to `0`. The density matrices
form a compact set, so a subsequence of the averages converges to a density matrix `ρ` with
`L ρ = 0`. Such a `ρ` is fixed by the whole semigroup.

## ii. Key results

- `MatrixMap.evolution_apply_eq_self` : a state annihilated by `L` is stationary.
- `MatrixMap.exists_stationary` : existence of a stationary density matrix.
- `MatrixMap.tendsto_average_of_unique` : time averages converge to a unique stationary state.
- `MatrixMap.tendsto_evolution_of_spectralGap` : under a spectral gap the state itself
  converges.
- `MatrixMap.apply_eq_zero_of_apply_apply_eq_zero` : the eigenvalue `0` is semisimple.
- `MatrixMap.tendsto_evolution_stationary` : convergence with only the gap and uniqueness.

## iii. Table of contents

- A. Density matrices
- B. Differentiating the semigroup
- C. Stationarity from the kernel
- D. Existence of a stationary state and ergodic averages
- E. Convergence under a spectral gap
- F. Semisimplicity of the zero eigenvalue

## iv. References

- H. Spohn, *Kinetic equations from Hamiltonian dynamics: Markovian limits*,
  Rev. Mod. Phys. 52, 569 (1980), §II. https://doi.org/10.1103/RevModPhys.52.569
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology Matrix MeasureTheory

namespace MatrixMap

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ## A. Density matrices -/

/-- The density matrices: positive semidefinite with unit trace. -/
def densityMatrices (d : Type*) [Fintype d] : Set (Matrix d d ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

lemma densityMatrices_eq_range : densityMatrices d = Set.range (MState.m (d := d)) := by
  ext ρ
  refine ⟨fun h => ⟨⟨⟨ρ, h.1.1⟩, HermitianMat.zero_le_iff.mpr h.1, ?_⟩, rfl⟩, ?_⟩
  · have e := HermitianMat.trace_eq_re_trace (⟨ρ, h.1.1⟩ : HermitianMat d ℂ)
    rw [e]
    change ρ.trace.re = 1
    simp [h.2]
  · rintro ⟨σ, rfl⟩
    exact ⟨σ.psd, σ.tr'⟩

lemma isCompact_densityMatrices : IsCompact (densityMatrices d) := by
  rw [densityMatrices_eq_range]
  exact isCompact_range MState.Continuous_Matrix

omit [DecidableEq d] in
lemma convex_densityMatrices : Convex ℝ (densityMatrices d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · simpa [← Complex.coe_smul] using
      (hx.1.smul (Complex.zero_le_real.mpr ha)).add (hy.1.smul (Complex.zero_le_real.mpr hb))
  · simp only [trace_add, trace_smul, hx.2, hy.2, ← Complex.coe_smul, smul_eq_mul, mul_one]
    exact_mod_cast hab

/-- Completely positive, trace-preserving maps send density matrices to density matrices. -/
lemma mapsTo_densityMatrices {Φ : MatrixMap d d ℂ} (hCP : Φ.IsCompletelyPositive)
    (hTP : Φ.IsTracePreserving) : Set.MapsTo Φ (densityMatrices d) (densityMatrices d) :=
  fun _ hρ => ⟨IsCompletelyPositive.IsPositive hCP hρ.1, (hTP _).trans hρ.2⟩

/-! ## B. Differentiating the semigroup -/

section Derivative

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The generator commutes with the semigroup. -/
lemma comp_evolution (L : MatrixMap d d ℂ) (t : ℝ) :
    L ∘ₗ evolution L t = evolution L t ∘ₗ L := by
  have h : Commute (toMatrix L) (NormedSpace.exp (t • toMatrix L)) :=
    ((Commute.refl (toMatrix L)).smul_right t).exp_right
  apply toMatrix.injective
  rw [toMatrix_comp, toMatrix_comp, evolution, LinearEquiv.apply_symm_apply]
  exact h.eq

/-- `t ↦ e^{tL} ρ` has derivative `e^{tL} (L ρ)`. -/
lemma hasDerivAt_evolution_apply (L : MatrixMap d d ℂ) (ρ : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (fun s => evolution L s ρ) (evolution L t (L ρ)) t := by
  let E : Matrix (d × d) (d × d) ℂ →L[ℝ] Matrix d d ℂ := LinearMap.toContinuousLinearMap
    (((LinearMap.applyₗ ρ) ∘ₗ
      (toMatrix : MatrixMap d d ℂ ≃ₗ[ℂ] _).symm.toLinearMap).restrictScalars ℝ)
  have h := E.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (toMatrix L) t)
  refine h.congr_deriv ?_
  change (toMatrix.symm (NormedSpace.exp (t • toMatrix L) * toMatrix L) : MatrixMap d d ℂ) ρ = _
  rw [toMatrix_symm_mul, LinearEquiv.symm_apply_apply]
  rfl

/-- The integral of `e^{tL} (L ρ)` over `[0, T]` is `e^{TL} ρ - ρ`. -/
lemma integral_evolution_apply (L : MatrixMap d d ℂ) (ρ : Matrix d d ℂ) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, evolution L t (L ρ) = evolution L T ρ - ρ := by
  have hd := hasDerivAt_evolution_apply L
  have hc : Continuous fun t => evolution L t (L ρ) :=
    continuous_iff_continuousAt.mpr fun t => (hd (L ρ) t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd ρ t)
    (hc.intervalIntegrable _ _), evolution_zero]
  rfl

/-- The generator applied to the time integral of the orbit. -/
lemma apply_integral_evolution (L : MatrixMap d d ℂ) (ρ : Matrix d d ℂ) (T : ℝ) :
    L (∫ t in (0 : ℝ)..T, evolution L t ρ) = evolution L T ρ - ρ := by
  have hc : Continuous fun t => evolution L t ρ :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_evolution_apply L ρ t).continuousAt
  let Lc : Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
    (LinearMap.toContinuousLinearMap L).restrictScalars ℝ
  have h := Lc.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 T)
  change Lc _ = _
  refine h.symm.trans ((intervalIntegral.integral_congr fun t _ => ?_).trans
    (integral_evolution_apply L ρ T))
  exact LinearMap.congr_fun (comp_evolution L t) ρ

/-- The time average `T⁻¹ ∫₀ᵀ e^{tL} ρ dt` of a density matrix is a density matrix. -/
lemma average_mem_densityMatrices {L : MatrixMap d d ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving)
    {ρ : Matrix d d ℂ} (hρ : ρ ∈ densityMatrices d) {T : ℝ} (hT : 0 < T) :
    T⁻¹ • ∫ t in (0 : ℝ)..T, evolution L t ρ ∈ densityMatrices d := by
  have hc : Continuous fun t => evolution L t ρ :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_evolution_apply L ρ t).continuousAt
  have hmem := convex_densityMatrices.set_average_mem isCompact_densityMatrices.isClosed
    (μ := volume) (t := Set.Ioc 0 T) (by simp [hT]) (by simp)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht =>
      mapsTo_densityMatrices (h t ht.1.le).1 (h t ht.1.le).2 hρ))
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rwa [setAverage_eq, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
    sub_zero, ← intervalIntegral.integral_of_le hT.le] at hmem

end Derivative

/-! ## C. Stationarity from the kernel -/

/-- A state annihilated by the generator is fixed by the semigroup at every time. -/
lemma evolution_apply_eq_self {L : MatrixMap d d ℂ} {ρ : Matrix d d ℂ} (hρ : L ρ = 0)
    (t : ℝ) : evolution L t ρ = ρ := by
  refine exp_mem_of_one_add_smul_add_smul_mem (S := {X | (toMatrix.symm X : MatrixMap d d ℂ) ρ = ρ})
    ?_ ?_ ?_ _ (t ^ 2 • toMatrix (0 : MatrixMap d d ℂ)) fun N => ?_
  · exact isClosed_eq (LinearMap.continuous_of_finiteDimensional ((LinearMap.applyₗ ρ) ∘ₗ
      (toMatrix : MatrixMap d d ℂ ≃ₗ[ℂ] _).symm.toLinearMap)) continuous_const
  · simp [toMatrix_symm_one]
  · intro x hx y hy
    simp only [Set.mem_ofPred_eq, toMatrix_symm_mul, LinearMap.comp_apply] at *
    rw [hy, hx]
  · rw [Set.mem_ofPred_eq, toMatrix_symm_step]
    simp [hρ]

/-! ## D. Existence of a stationary state and ergodic averages -/

section Existence

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The generator maps time averages into a ball of radius `2 B / T`. -/
lemma norm_apply_average_le {L : MatrixMap d d ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving)
    {B : ℝ} (hB : ∀ σ ∈ densityMatrices d, ‖σ‖ ≤ B) {ρ : Matrix d d ℂ}
    (hρ : ρ ∈ densityMatrices d) {T : ℝ} (hT : 0 < T) :
    ‖L (T⁻¹ • ∫ t in (0 : ℝ)..T, evolution L t ρ)‖ ≤ T⁻¹ * (2 * B) := by
  rw [← Complex.coe_smul, map_smul, apply_integral_evolution, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, abs_of_pos hT]
  gcongr
  calc ‖evolution L T ρ - ρ‖ ≤ ‖evolution L T ρ‖ + ‖ρ‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hB _ (mapsTo_densityMatrices (h T hT.le).1 (h T hT.le).2 hρ))
        (hB _ hρ)
    _ = 2 * B := by ring

/-- **Existence of a stationary state.** If `e^{tL}` is completely positive and trace
preserving for all `t ≥ 0`, there is a density matrix `ρ` with `L ρ = 0`, hence
`e^{tL} ρ = ρ` for all `t`. -/
theorem exists_stationary [Nonempty d] {L : MatrixMap d d ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving) :
    ∃ ρ ∈ densityMatrices d, L ρ = 0 ∧ ∀ t, evolution L t ρ = ρ := by
  obtain ⟨B, hB⟩ := isCompact_densityMatrices.isBounded.exists_norm_le (E := Matrix d d ℂ)
  have hρ₀ : (MState.uniform (d := d)).m ∈ densityMatrices d := by
    rw [densityMatrices_eq_range]
    exact ⟨_, rfl⟩
  set a : ℕ → Matrix d d ℂ := fun n =>
    ((n : ℝ) + 1)⁻¹ • ∫ t in (0 : ℝ)..((n : ℝ) + 1), evolution L t (MState.uniform (d := d)).m
  have ha (n : ℕ) : a n ∈ densityMatrices d := average_mem_densityMatrices h hρ₀ (by positivity)
  have : FirstCountableTopology (Matrix d d ℂ) :=
    inferInstanceAs (FirstCountableTopology (d → d → ℂ))
  have hK : IsCompact (densityMatrices d) := isCompact_densityMatrices
  obtain ⟨ρ, hρ, φ, hφ, hlim⟩ := hK.tendsto_subseq ha
  have hL : L ρ = 0 := by
    have hcL : Continuous L := LinearMap.continuous_of_finiteDimensional L
    refine tendsto_nhds_unique ((hcL.tendsto ρ).comp hlim) ?_
    refine squeeze_zero_norm (fun n => norm_apply_average_le h hB hρ₀ (by positivity)) ?_
    have h1 : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add
        tendsto_const_nhds)
    simpa using h1.mul_const (2 * B)
  exact ⟨ρ, hρ, hL, evolution_apply_eq_self hL⟩

/-- **Mean ergodic theorem.** If `ρₛ` is the only density matrix annihilated by `L`, the time
averages `T⁻¹ ∫₀ᵀ e^{tL} ρ dt` of every initial density matrix converge to `ρₛ`. -/
lemma tendsto_average_of_unique {L : MatrixMap d d ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving)
    {ρₛ : Matrix d d ℂ} (hu : ∀ σ ∈ densityMatrices d, L σ = 0 → σ = ρₛ)
    {ρ : Matrix d d ℂ} (hρ : ρ ∈ densityMatrices d) :
    Tendsto (fun T : ℝ => T⁻¹ • ∫ t in (0 : ℝ)..T, evolution L t ρ) atTop (𝓝 ρₛ) := by
  obtain ⟨B, hB⟩ := isCompact_densityMatrices.isBounded.exists_norm_le (E := Matrix d d ℂ)
  have hK : IsCompact (densityMatrices d) := isCompact_densityMatrices
  refine hK.tendsto_nhds_of_unique_mapClusterPt ((eventually_gt_atTop 0).mono fun T hT =>
    average_mem_densityMatrices h hρ hT) fun σ hσ hc => hu σ hσ ?_
  have hL0 : Tendsto (fun T : ℝ => L (T⁻¹ • ∫ t in (0 : ℝ)..T, evolution L t ρ)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun T hT =>
      norm_apply_average_le h hB hρ hT) (by simpa using tendsto_inv_atTop_zero.mul_const (2 * B))
  have hcL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hcl : ClusterPt (L σ) (𝓝 0) :=
    ClusterPt.mono (hc.tendsto_comp (hcL.tendsto σ)) hL0
  exact eq_of_nhds_neBot hcl

end Existence

/-! ## E. Convergence under a spectral gap -/

section Gap

/-- Entries of a matrix as a vector indexed by `d × d`. -/
noncomputable def vecEquiv (d : Type*) [Fintype d] [DecidableEq d] :
    Matrix d d ℂ ≃ₗ[ℂ] (d × d → ℂ) :=
  (Matrix.stdBasis ℂ d d).equivFun

/-- A transfer matrix acts on the vector of entries by `mulVec`. -/
lemma vecEquiv_toMatrix_symm_apply (X : Matrix (d × d) (d × d) ℂ) (ρ : Matrix d d ℂ) :
    vecEquiv d ((toMatrix.symm X : MatrixMap d d ℂ) ρ) = X *ᵥ vecEquiv d ρ := by
  rw [toMatrix, LinearMap.toMatrix_symm, Matrix.toLin_apply, ← Module.Basis.equivFun_symm_apply,
    vecEquiv, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply]

/-- `L` and its transfer matrix are conjugate by `vecEquiv`. -/
lemma toLin'_toMatrix_apply (L : MatrixMap d d ℂ) (v : d × d → ℂ) :
    Matrix.toLin' (toMatrix L) v = vecEquiv d (L ((vecEquiv d).symm v)) := by
  conv_lhs => rw [Matrix.toLin'_apply, ← (vecEquiv d).apply_symm_apply v]
  rw [← vecEquiv_toMatrix_symm_apply, LinearEquiv.symm_apply_apply]

/-- The transfer matrix of `L` has the same eigenvalues as `L`. -/
lemma hasEigenvalue_of_toLin' {L : MatrixMap d d ℂ} {μ : ℂ}
    (h : Module.End.HasEigenvalue (Matrix.toLin' (toMatrix L)) μ) :
    Module.End.HasEigenvalue L μ := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv' := hv.apply_eq_smul
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (vecEquiv d).symm v)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simpa using hv.2⟩
  rw [toLin'_toMatrix_apply] at hv'
  simpa using congrArg (vecEquiv d).symm hv'

/-- The semigroup in coordinates: `e^{tL}` acts on the vector of entries by `exp (t A)`,
computed in the Banach algebra of operators on `ℂ^{d × d}`. -/
lemma vecEquiv_evolution_apply [Nonempty d] (L : MatrixMap d d ℂ) (t : ℝ) (ρ : Matrix d d ℂ) :
    vecEquiv d (evolution L t ρ) = NormedSpace.exp ((t : ℂ) •
      LinearMap.toContinuousLinearMap (Matrix.toLin' (toMatrix L))) (vecEquiv d ρ) := by
  set A := toMatrix L
  set v := vecEquiv d ρ
  set f := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  -- the operator side, as a limit of products
  have hf := ((ContinuousLinearMap.apply ℂ (d × d → ℂ) v).continuous.tendsto _).comp
    (tendsto_pow_one_add_smul_add_smul_exp (t • f) 0)
  -- the matrix side, as the same limit
  let _ : NormedRing (Matrix (d × d) (d × d) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (d × d) (d × d) ℂ) := Matrix.linftyOpNormedAlgebra
  have hA := ((LinearMap.continuous_of_finiteDimensional ((LinearMap.applyₗ v) ∘ₗ
    (Matrix.toLin' : Matrix (d × d) (d × d) ℂ ≃ₗ[ℂ] _).toLinearMap)).tendsto _).comp
    (tendsto_pow_one_add_smul_add_smul_exp (t • A) 0)
  rw [evolution, vecEquiv_toMatrix_symm_apply, ← Complex.coe_smul]
  refine tendsto_nhds_unique (hA.congr fun N => ?_) hf
  simp only [Function.comp_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    LinearMap.applyₗ_apply_apply, ContinuousLinearMap.apply_apply, smul_zero, add_zero]
  set c : ℝ := (N : ℝ)⁻¹
  have hpow (M : Matrix (d × d) (d × d) ℂ) (n : ℕ) :
      LinearMap.toContinuousLinearMap (Matrix.toLin' M) ^ n =
        LinearMap.toContinuousLinearMap (Matrix.toLin' (M ^ n)) := by
    induction n with
    | zero =>
      ext1 w
      simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext1 w
      simp [Matrix.toLin'_apply]
  have hone : (1 : (d × d → ℂ) →L[ℂ] (d × d → ℂ)) + c • t • f =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (1 + c • t • A)) := by
    ext1 w
    simp [f, Matrix.toLin'_apply, smul_mulVec]
  rw [hone, hpow]
  simp

/-- **Convergence to the stationary state.** Suppose every nonzero eigenvalue of `L` has
negative real part, `0` is a semisimple eigenvalue, and the stationary density matrix `ρₛ` is
unique. Then `e^{tL} ρ → ρₛ` for every initial density matrix `ρ`. -/
lemma tendsto_evolution_of_spectralGap {L : MatrixMap d d ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving)
    (hgap : ∀ μ : ℂ, μ ≠ 0 → Module.End.HasEigenvalue L μ → μ.re < 0)
    (hsemi : ∀ ρ, L (L ρ) = 0 → L ρ = 0)
    {ρₛ : Matrix d d ℂ} (hu : ∀ σ ∈ densityMatrices d, L σ = 0 → σ = ρₛ)
    {ρ : Matrix d d ℂ} (hρ : ρ ∈ densityMatrices d) :
    Tendsto (fun t : ℝ => evolution L t ρ) atTop (𝓝 ρₛ) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simpa [Matrix.trace] using hρ.2
  set f := LinearMap.toContinuousLinearMap (Matrix.toLin' (toMatrix L))
  have hgap' : ∀ μ : ℂ, μ ≠ 0 → Module.End.HasEigenvalue (f : Module.End ℂ (d × d → ℂ)) μ →
      μ.re < 0 := fun μ hμ hev => hgap μ hμ (hasEigenvalue_of_toLin' hev)
  have hsemi' : ∀ v, f (f v) = 0 → f v = 0 := fun v hv => by
    simp only [f, LinearMap.coe_toContinuousLinearMap', toLin'_toMatrix_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.map_eq_zero_iff] at hv ⊢
    exact hsemi _ hv
  obtain ⟨w, hw, hlim⟩ := f.exists_tendsto_exp_smul_apply hgap' hsemi' (vecEquiv d ρ)
  have hc : Continuous (vecEquiv d).symm := LinearMap.continuous_of_finiteDimensional _
  have hlim' : Tendsto (fun t : ℝ => evolution L t ρ) atTop (𝓝 ((vecEquiv d).symm w)) :=
    ((hc.tendsto w).comp hlim).congr fun t => by
      simp only [Function.comp_apply, f, ← vecEquiv_evolution_apply,
        LinearEquiv.symm_apply_apply]
  have hLw : L ((vecEquiv d).symm w) = 0 := by
    have := hw
    simp only [f, LinearMap.coe_toContinuousLinearMap', toLin'_toMatrix_apply,
      LinearEquiv.map_eq_zero_iff] at this
    exact this
  have hK : IsClosed (densityMatrices d) := isCompact_densityMatrices.isClosed
  have hmem := hK.mem_of_tendsto hlim' ((eventually_ge_atTop 0).mono fun t ht =>
    mapsTo_densityMatrices (h t ht).1 (h t ht).2 hρ)
  rwa [← hu _ hmem hLw]

end Gap

/-! ## F. Semisimplicity of the zero eigenvalue -/

section Semisimple

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

omit [DecidableEq d] in
/-- Every rank-one projector `w w*` is a multiple of a density matrix. -/
lemma vecMulVec_self_mem_span (w : d → ℂ) :
    vecMulVec w (star w) ∈ Submodule.span ℂ (densityMatrices d) := by
  set τ : ℂ := w ⬝ᵥ star w
  have hτ : 0 ≤ τ := by
    simp [τ]
  rcases eq_or_ne τ 0 with h0 | h0
  · rw [dotProduct_self_star_eq_zero.mp h0]
    simp
  have hσ : τ⁻¹ • vecMulVec w (star w) ∈ densityMatrices d :=
    ⟨(posSemidef_vecMulVec_self_star w).smul (inv_nonneg.mpr hτ),
      by rw [trace_smul, trace_vecMulVec, smul_eq_mul, inv_mul_cancel₀ h0]⟩
  have := Submodule.smul_mem _ τ (Submodule.subset_span hσ)
  rwa [smul_smul, mul_inv_cancel₀ h0, one_smul] at this

omit [DecidableEq d] in
/-- Polarization: `4 u v* = Σ_c conj(c) (v + c u)(v + c u)*` over `c ∈ {1, -1, i, -i}`. -/
lemma vecMulVec_mem_span (u v : d → ℂ) :
    vecMulVec u (star v) ∈ Submodule.span ℂ (densityMatrices d) := by
  have hP (c : ℂ) := vecMulVec_self_mem_span (v + c • u)
  have hsum := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ (1 : ℂ) (hP 1))
    (Submodule.smul_mem _ (-1 : ℂ) (hP (-1))))
    (Submodule.add_mem _ (Submodule.smul_mem _ (-Complex.I) (hP Complex.I))
      (Submodule.smul_mem _ Complex.I (hP (-Complex.I))))
  have h4 := Submodule.smul_mem _ (4 : ℂ)⁻¹ hsum
  convert h4 using 1
  ext i j
  simp only [vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    star_add, star_mul', Matrix.add_apply, Matrix.smul_apply, Complex.star_def, map_neg,
    Complex.conj_I, map_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Density matrices span all matrices. -/
lemma span_densityMatrices : Submodule.span ℂ (densityMatrices d) = ⊤ := by
  refine eq_top_iff.mpr fun X _ => ?_
  rw [matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have h : Matrix.single i j (X i j) =
      X i j • vecMulVec (Pi.single i 1) (star (Pi.single j (1 : ℂ))) := by
    ext a b
    simp only [Matrix.single_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      Pi.single_apply, smul_eq_mul]
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp_all [eq_comm]
  rw [h]
  exact Submodule.smul_mem _ _ (vecMulVec_mem_span _ _)

/-- A quantum Markov semigroup has bounded orbits. -/
lemma exists_bound_evolution {L : MatrixMap d d ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving) (X : Matrix d d ℂ) :
    ∃ C, ∀ t : ℝ, 0 ≤ t → ‖evolution L t X‖ ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_densityMatrices.isBounded.exists_norm_le (E := Matrix d d ℂ)
  have hX : X ∈ Submodule.span ℂ (densityMatrices d) := by
    rw [span_densityMatrices]
    trivial
  induction hX using Submodule.span_induction with
  | mem σ hσ => exact ⟨B, fun t ht => hB _ (mapsTo_densityMatrices (h t ht).1 (h t ht).2 hσ)⟩
  | zero => exact ⟨0, fun t _ => by simp⟩
  | add Y Z _ _ hY hZ =>
    obtain ⟨C₁, h₁⟩ := hY
    obtain ⟨C₂, h₂⟩ := hZ
    exact ⟨C₁ + C₂, fun t ht => by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩
  | smul a Y _ hY =>
    obtain ⟨C, hC⟩ := hY
    exact ⟨‖a‖ * C, fun t ht => by
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg a)⟩

/-- **The zero eigenvalue is semisimple.** For a quantum Markov semigroup, `L (L ρ) = 0`
forces `L ρ = 0`: otherwise `e^{tL} ρ = ρ + t L ρ` would be unbounded. -/
lemma apply_eq_zero_of_apply_apply_eq_zero {L : MatrixMap d d ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving) {ρ : Matrix d d ℂ} (hρ : L (L ρ) = 0) :
    L ρ = 0 := by
  have hlin (T : ℝ) : evolution L T ρ - ρ = T • L ρ := by
    rw [← integral_evolution_apply]
    simp [evolution_apply_eq_self hρ]
  obtain ⟨C, hC⟩ := exists_bound_evolution h ρ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  by_contra hne
  have hpos : 0 < ‖L ρ‖ := norm_pos_iff.mpr hne
  set T := (C + ‖ρ‖ + 1) / ‖L ρ‖
  have hT : 0 ≤ T := by positivity
  have h1 : ‖T • L ρ‖ = C + ‖ρ‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT, div_mul_cancel₀ _ hpos.ne']
  have h2 : ‖T • L ρ‖ ≤ C + ‖ρ‖ := by
    rw [← hlin]
    exact (norm_sub_le _ _).trans (add_le_add (hC T hT) le_rfl)
  linarith

/-- **Convergence to the stationary state.** If every nonzero eigenvalue of `L` has negative
real part and the stationary density matrix `ρₛ` is unique, then `e^{tL} ρ → ρₛ` for every
initial density matrix `ρ`. -/
theorem tendsto_evolution_stationary {L : MatrixMap d d ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → (evolution L t).IsCompletelyPositive ∧
      (evolution L t).IsTracePreserving)
    (hgap : ∀ μ : ℂ, μ ≠ 0 → Module.End.HasEigenvalue L μ → μ.re < 0)
    {ρₛ : Matrix d d ℂ} (hu : ∀ σ ∈ densityMatrices d, L σ = 0 → σ = ρₛ)
    {ρ : Matrix d d ℂ} (hρ : ρ ∈ densityMatrices d) :
    Tendsto (fun t : ℝ => evolution L t ρ) atTop (𝓝 ρₛ) :=
  tendsto_evolution_of_spectralGap h hgap (fun _ hσ => apply_eq_zero_of_apply_apply_eq_zero h hσ)
    hu hρ

end Semisimple

end MatrixMap
