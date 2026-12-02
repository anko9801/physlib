/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.ManyBodyOperators
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.MeanFieldEstimate
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing

/-!
# The mean-field limit of bosons with a bounded interaction

The condensate depletion grows at most like `e^{10 v t} / (N - 1)`.

## i. Overview

`N` bosons occupy a finite set `ι` of one-particle modes. They evolve with the Hamiltonian
`H_N = Σⱼ hⱼ + (1/(N-1)) Σ_{i<j} V(xᵢ, xⱼ)` with a Hermitian one-particle matrix `h` and a
real symmetric interaction bounded by `v`. The orbital `φ` evolves with the Hartree equation
`i φ' = h φ + (Σᵤ V(·, u) |φ(u)|²) φ` of `ColdAtoms.HartreeProduct`.

The depletion `α(t) = ‖(1 - |φ_t⟩⟨φ_t|₀) Ψ_t‖²` counts the fraction of particles outside the
condensate. For a symmetric state it equals `1 - ⟨φ_t, γ⁽¹⁾_t φ_t⟩`. Its derivative is the
expectation of the commutator of `|φ⟩⟨φ|₀` with `H_N` minus the Hartree Hamiltonian of
particle `0`. In this difference only the interaction of particle `0` with its partners
survives, together with the mean field `m₀` it replaces. Exchange symmetry makes every
partner equivalent, and Pickl's estimate of `ColdAtoms.MeanFieldEstimate` bounds the
derivative by `10 v (α + 1/(N-1))`. Exchange symmetry and the normalization of `Ψ` and `φ`
are conserved, so the bound holds at all times. Grönwall's inequality gives
`α(t) ≤ (α(0) + 1/(N-1)) e^{10 v t}`, for every time and with the rate `1/N`.

## ii. Key results

- `MeanFieldLimit.hasDerivAt_inner_projection` differentiates the expectation of a moving
  projection.
- `MeanFieldLimit.isExchangeSymmetric_evolution` conserves exchange symmetry.
- `MeanFieldLimit.norm_deriv_depletion_le` is the differential inequality for the depletion.
- `MeanFieldLimit.depletion_le` is the mean-field limit with rate `1/N` at every time.

## iii. Table of contents

- A. The Hamiltonian and the depletion
- B. Pickl's data on the `N`-particle space
- C. Evolution of expectation values
- D. Conserved quantities
- E. The mean-field limit

## iv. References

- P. Pickl, *A simple derivation of mean field limits for quantum systems*,
  Lett. Math. Phys. 97, 151–164 (2011), https://doi.org/10.1007/s11005-011-0470-4.
- I. Rodnianski and B. Schlein, *Quantum fluctuations and rate of convergence towards mean
  field dynamics*, Commun. Math. Phys. 291, 31–61 (2009),
  https://doi.org/10.1007/s00220-009-0867-4.
-/

@[expose] public noncomputable section

namespace ColdAtoms.MeanFieldLimit

open Finset Matrix ColdAtoms.BBGKY ColdAtoms.HartreeProduct ColdAtoms.ManyBodyOperators
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

local notation "𝓗" => EuclideanSpace ℂ (Fin N → ι)

local notation "toE" => Matrix.toEuclideanCLM (n := Fin N → ι) (𝕜 := ℂ)

/-!
## A. The Hamiltonian and the depletion
-/

/-- The multiplication by the pair interaction `V(xᵢ, xⱼ)`. -/
def pairPotential (V : ι → ι → ℝ) (i j : Fin N) : Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  diagonal fun x => (V (x i) (x j) : ℂ)

/-- The sum `Σ_{i ≠ j} V(xᵢ, xⱼ)` over ordered pairs of distinct particles. -/
def pairSum (V : ι → ι → ℝ) (x : Fin N → ι) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else V (x i) (x j)

/-- The mean-field Hamiltonian `Σⱼ hⱼ + (1/(N-1)) Σ_{i<j} V(xᵢ, xⱼ)`. -/
def hamiltonian (h : Matrix ι ι ℂ) (V : ι → ι → ℝ) (N : ℕ) :
    Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  freeHamiltonian h N + diagonal fun x => (((2 * ((N : ℝ) - 1))⁻¹ * pairSum V x : ℝ) : ℂ)

variable [NeZero N]

/-- The condensate projection `|φ⟩⟨φ|` acting on particle `0`. -/
def condensate (φ : ι → ℂ) : 𝓗 →L[ℂ] 𝓗 := toE (oneBody 0 (rankOne φ))

/-- The depletion `‖(1 - |φ⟩⟨φ|₀) Ψ‖²`, the probability that particle `0` is outside the
condensate. -/
def depletion (φ : ι → ℂ) (Ψ : 𝓗) : ℝ := ‖(1 - condensate φ) Ψ‖ ^ 2

/-- The sum of the interactions between particles other than `0`. -/
def restSum (V : ι → ι → ℝ) (x : Fin N → ι) : ℝ :=
  ∑ i ∈ univ.erase 0, ∑ j ∈ univ.erase 0, if i = j then 0 else V (x i) (x j)

omit [Fintype ι] [DecidableEq ι] in
/-- Splitting off the interactions of particle `0` from the pair sum. -/
lemma pairSum_eq (V : ι → ι → ℝ) (hV : ∀ a b, V a b = V b a) (x : Fin N → ι) :
    pairSum V x = 2 * ∑ j ∈ univ.erase 0, V (x 0) (x j) + restSum V x := by
  have hrow : ∀ i, ∑ j, (if i = j then 0 else V (x i) (x j)) =
      (if i = 0 then 0 else V (x i) (x 0)) +
        ∑ j ∈ univ.erase 0, if i = j then 0 else V (x i) (x j) := fun i =>
    (add_sum_erase _ _ (mem_univ 0)).symm
  simp only [pairSum, restSum, hrow, sum_add_distrib]
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin N)), ← add_sum_erase _ _ (mem_univ (0 : Fin N))]
  have h1 : ∑ i ∈ univ.erase (0 : Fin N), (if i = 0 then 0 else V (x i) (x 0)) =
      ∑ j ∈ univ.erase 0, V (x 0) (x j) :=
    sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi), hV]
  have h2 : ∑ j ∈ univ.erase (0 : Fin N), (if (0 : Fin N) = j then 0 else V (x 0) (x j)) =
      ∑ j ∈ univ.erase 0, V (x 0) (x j) :=
    sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj).symm]
  simp only [ite_true, h1, h2]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma restSum_update (V : ι → ι → ℝ) (x : Fin N → ι) (w : ι) :
    restSum V (Function.update x 0 w) = restSum V x := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hj)]

/-- The part of the Hamiltonian that does not act on particle `0`. -/
def spectatorHamiltonian (h : Matrix ι ι ℂ) (V : ι → ι → ℝ) (N : ℕ) [NeZero N] :
    Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  ∑ j ∈ univ.erase 0, oneBody j h +
    diagonal fun x => (((2 * ((N : ℝ) - 1))⁻¹ * restSum V x : ℝ) : ℂ)

lemma commute_spectatorHamiltonian (h : Matrix ι ι ℂ) (V : ι → ι → ℝ) (A : Matrix ι ι ℂ) :
    Commute (spectatorHamiltonian h V N) (oneBody 0 A) := by
  unfold spectatorHamiltonian
  refine Commute.add_left (Commute.sum_left _ _ _ fun j hj =>
    commute_oneBody (ne_of_mem_erase hj) h A) (commute_diagonal_oneBody (fun x w => ?_) A)
  rw [restSum_update]

/-- The Hamiltonian minus the Hartree Hamiltonian of particle `0` is the spectator
Hamiltonian plus the interaction of particle `0` with its partners, minus its mean field. -/
lemma hamiltonian_sub (h : Matrix ι ι ℂ) (V : ι → ι → ℝ) (hV : ∀ a b, V a b = V b a)
    (φ : ι → ℂ) : hamiltonian h V N - oneBody 0 (h + diagonal fun u => (meanField V φ u : ℂ)) =
      spectatorHamiltonian h V N +
        ((N : ℂ) - 1)⁻¹ • ∑ j ∈ univ.erase (0 : Fin N), pairPotential V 0 j
        - diagonal fun x => (meanField V φ (x 0) : ℂ) := by
  rw [hamiltonian, spectatorHamiltonian, freeHamiltonian_eq_sum, oneBody_add, oneBody_diagonal,
    ← add_sum_erase _ _ (mem_univ (0 : Fin N))]
  have hd : (diagonal fun x => (((2 * ((N : ℝ) - 1))⁻¹ * pairSum V x : ℝ) : ℂ)) =
      diagonal (fun x => (((2 * ((N : ℝ) - 1))⁻¹ * restSum V x : ℝ) : ℂ)) +
        ((N : ℂ) - 1)⁻¹ • ∑ j ∈ univ.erase (0 : Fin N), pairPotential V 0 j := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        pairPotential, pairSum_eq V hV, smul_eq_mul]
      push_cast
      rw [mul_inv]
      ring
    · simp [diagonal_apply_ne _ hxy, Matrix.sum_apply, pairPotential]
  rw [hd]
  abel

/-!
## B. Pickl's data on the `N`-particle space
-/

omit [DecidableEq ι] [NeZero N] in
/-- A normalized orbital gives a star projection. -/
lemma isStarProjection_rankOne {φ : ι → ℂ} (hφ : ∑ u, star (φ u) * φ u = 1) :
    IsStarProjection (rankOne φ) where
  isIdempotentElem := by
    ext a b
    simp only [rankOne, Matrix.mul_apply, of_apply]
    calc ∑ c, φ a * star (φ c) * (φ c * star (φ b))
        = φ a * star (φ b) * ∑ c, star (φ c) * φ c := by
          rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
      _ = _ := by rw [hφ, mul_one]
  isSelfAdjoint := by
    ext a b
    simp [rankOne, Matrix.star_apply, mul_comm]

omit [NeZero N] in
lemma isSelfAdjoint_diagonal (f : (Fin N → ι) → ℝ) :
    IsSelfAdjoint (toE (diagonal fun x => (f x : ℂ))) := by
  have hsa : IsSelfAdjoint (fun x => (f x : ℂ)) := by
    change star (fun x => (f x : ℂ)) = fun x => (f x : ℂ)
    ext x
    simp
  exact (Matrix.isHermitian_diagonal_of_self_adjoint _ hsa).isSelfAdjoint.map toE

omit [NeZero N] in
open scoped Matrix.Norms.L2Operator in
lemma norm_diagonal_le {f : (Fin N → ι) → ℂ} {v : ℝ} (hv : 0 ≤ v) (hf : ∀ x, ‖f x‖ ≤ v) :
    ‖toE (diagonal f)‖ ≤ v := by
  rw [← Matrix.cstar_norm_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hv).2 hf

omit [DecidableEq ι] [NeZero N] in
lemma norm_meanField_le {V : ι → ι → ℝ} {v : ℝ} (hv : ∀ a b, |V a b| ≤ v) {φ : ι → ℂ}
    (hφ : ∑ u, star (φ u) * φ u = 1) (a : ι) : |meanField V φ a| ≤ v := by
  have hn : ∑ u, Complex.normSq (φ u) = 1 := by
    have := congrArg Complex.re hφ
    simpa [Complex.normSq_apply, mul_comm] using this
  calc |meanField V φ a| ≤ ∑ u, |V a u * Complex.normSq (φ u)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, v * Complex.normSq (φ u) := sum_le_sum fun u _ => by
        rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hv a u) (Complex.normSq_nonneg _)
    _ = v := by rw [← mul_sum, hn, mul_one]

/-- The partners of particle `0`. -/
abbrev Partner (N : ℕ) [NeZero N] := {j : Fin N // j ≠ 0}

/-- The hypotheses of Pickl's estimate hold on the `N`-particle space. -/
lemma data {V : ι → ι → ℝ} {v : ℝ} (hv : ∀ a b, |V a b| ≤ v)
    (hv0 : 0 ≤ v) {φ : ι → ℂ} (hφ : ∑ u, star (φ u) * φ u = 1) :
    MeanFieldEstimate.Data (condensate (N := N) φ)
      (fun j : Partner N => toE (oneBody j.1 (rankOne φ)))
      (fun j : Partner N => toE (pairPotential V 0 j.1))
      (toE (diagonal fun x => (meanField V φ (x 0) : ℂ))) v where
  proj := ((isStarProjection_rankOne hφ).map (oneBodyHom 0)).map toE
  proj_partner j := ((isStarProjection_rankOne hφ).map (oneBodyHom j.1)).map toE
  comm j := (commute_oneBody j.2.symm _ _).map toE
  comm_partner j k := by
    by_cases hjk : j.1 = k.1
    · rw [hjk]
    · exact (commute_oneBody hjk _ _).map toE
  selfAdjoint j := isSelfAdjoint_diagonal fun x => V (x 0) (x j.1)
  norm_le j := norm_diagonal_le hv0 fun x => by simpa using hv (x 0) (x j.1)
  comm_interaction j k hjk := (commute_diagonal_oneBody (fun x w => by
    rw [Function.update_of_ne k.2.symm, Function.update_of_ne (Subtype.coe_ne_coe.2 hjk)]) _).map
      toE
  selfAdjoint_meanField := isSelfAdjoint_diagonal fun x => meanField V φ (x 0)
  norm_meanField_le := norm_diagonal_le hv0 fun x => by
    simpa using norm_meanField_le hv hφ (x 0)
  comm_meanField j := (commute_diagonal_oneBody (fun x w => by
    rw [Function.update_of_ne j.2.symm]) _).map toE
  meanField j := by
    simp only [← map_mul]
    rw [pairPotential, oneBody_mul_diagonal_mul_oneBody V φ j.2]

omit [NeZero N] in
lemma inner_toE (Ψ : 𝓗) (M : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    ⟪Ψ, toE M Ψ⟫_ℂ = M *ᵥ WithLp.ofLp Ψ ⬝ᵥ star (WithLp.ofLp Ψ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]

omit [NeZero N] in
lemma inner_reindexCfg {Ψ : 𝓗} (hΨ : IsExchangeSymmetric (WithLp.ofLp Ψ))
    (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    ⟪Ψ, toE (reindexCfg σ M) Ψ⟫_ℂ = ⟪Ψ, toE M Ψ⟫_ℂ := by
  rw [inner_toE, inner_toE, expect_reindex hΨ]

lemma norm_sq_eq_re_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {q : E →L[ℂ] E} (hq : IsStarProjection q) (Ψ : E) :
    ‖q Ψ‖ ^ 2 = (⟪Ψ, q Ψ⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeanFieldEstimate.inner_map_left hq.isSelfAdjoint]
  change RCLike.re ⟪Ψ, (q * q) Ψ⟫_ℂ = _
  rw [hq.isIdempotentElem.eq]
  rfl

/-- Every particle of a symmetric state has the depletion of particle `0`. -/
lemma norm_one_sub_partner {φ : ι → ℂ} (hφ : ∑ u, star (φ u) * φ u = 1) {Ψ : 𝓗}
    (hΨ : IsExchangeSymmetric (WithLp.ofLp Ψ)) (j : Fin N) :
    ‖(1 - toE (oneBody j (rankOne φ))) Ψ‖ = ‖(1 - condensate φ) Ψ‖ := by
  have hP := isStarProjection_rankOne hφ
  have e : ∀ k : Fin N, 1 - toE (oneBody k (rankOne φ)) = toE (oneBody k (1 - rankOne φ)) :=
    fun k => by
      show _ = toE (oneBodyHom k (1 - rankOne φ))
      rw [map_sub, map_one, map_sub, map_one]
      rfl
  have hj : IsStarProjection (toE (oneBody j (rankOne φ))) := (hP.map (oneBodyHom j)).map toE
  have h0 : IsStarProjection (toE (oneBody 0 (rankOne φ))) := (hP.map (oneBodyHom 0)).map toE
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [condensate, norm_sq_eq_re_inner hj.one_sub, norm_sq_eq_re_inner h0.one_sub]
  have hs := inner_reindexCfg hΨ (Equiv.swap 0 j) (oneBody 0 (1 - rankOne φ))
  rw [reindexCfg_oneBody, Equiv.swap_apply_left] at hs
  rw [e, e, hs]

/-!
## C. Evolution of expectation values
-/

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
/-- The expectation of a moving operator in a state evolving with `H`. If the operator `P`
evolves by the commutator with `K`, only the commutator with `H - K` remains. -/
lemma hasDerivAt_inner_projection {Ψ : ℝ → E} {P : ℝ → E →L[ℂ] E} {H K : E →L[ℂ] E} {t : ℝ}
    (hΨ : HasDerivAt Ψ (-Complex.I • H (Ψ t)) t)
    (hP : HasDerivAt P (-Complex.I • (K * P t - P t * K)) t) (hH : IsSelfAdjoint H) :
    HasDerivAt (fun s => ⟪Ψ s, P s (Ψ s)⟫_ℂ)
      (Complex.I * ⟪Ψ t, ((H - K) * P t - P t * (H - K)) (Ψ t)⟫_ℂ) t := by
  set R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hPR := (R.hasFDerivAt.comp_hasDerivAt t hP).clm_apply hΨ
  have hR : ∀ (X : E →L[ℂ] E) v, R X v = X v := fun _ _ => rfl
  refine (hΨ.inner ℂ hPR).congr_deriv ?_
  simp only [Function.comp_apply, hR, smul_apply, sub_apply, mul_apply_eq_comp,
    map_smul, map_sub, inner_add_right, inner_smul_right, inner_smul_left, inner_sub_right]
  rw [MeanFieldEstimate.inner_map_left hH]
  simp only [Complex.conj_neg_I]
  ring

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
/-- A state evolving with a self-adjoint generator keeps its norm. -/
lemma hasDerivAt_inner_self {u : ℝ → E} {A : E →L[ℂ] E} {t : ℝ}
    (hu : HasDerivAt u (-Complex.I • A (u t)) t) (hA : IsSelfAdjoint A) :
    HasDerivAt (fun s => ⟪u s, u s⟫_ℂ) 0 t := by
  refine (hu.inner ℂ hu).congr_deriv ?_
  simp only [inner_smul_right, inner_smul_left, MeanFieldEstimate.inner_map_left hA,
    Complex.conj_neg_I]
  ring

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
lemma norm_eq_of_hasDerivAt {u : ℝ → E} {A : ℝ → E →L[ℂ] E}
    (hu : ∀ t, HasDerivAt u (-Complex.I • A t (u t)) t) (hA : ∀ t, IsSelfAdjoint (A t))
    (t : ℝ) : ‖u t‖ = ‖u 0‖ := by
  have hd := fun s => hasDerivAt_inner_self (hu s) (hA s)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have h2 : ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg RCLike.re hc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
/-- The expectation of a commutator with a projection is controlled by the off-diagonal
block `P A (1 - P)`. -/
lemma norm_inner_commutator_le {A P : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hP : IsSelfAdjoint P)
    (Ψ : E) : ‖⟪Ψ, (A * P - P * A) Ψ⟫_ℂ‖ ≤ 2 * ‖⟪Ψ, (P * A * (1 - P)) Ψ⟫_ℂ‖ := by
  have hQ : IsSelfAdjoint (1 - P) := (IsSelfAdjoint.one _).sub hP
  have e : A * P - P * A = (1 - P) * A * P - P * A * (1 - P) := by noncomm_ring
  have hc : ⟪Ψ, ((1 - P) * A * P) Ψ⟫_ℂ = star ⟪Ψ, (P * A * (1 - P)) Ψ⟫_ℂ := by
    simp only [mul_apply_eq_comp]
    rw [← MeanFieldEstimate.inner_map_left hQ, ← MeanFieldEstimate.inner_map_left hA,
      ← MeanFieldEstimate.inner_map_left hP, ← inner_conj_symm]
    rfl
  rw [e, sub_apply, inner_sub_right, hc]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_star]
  linarith

end Evolution

/-!
## D. Conserved quantities
-/

/-- The Hartree Hamiltonian `h + Σᵤ V(·, u) |φ(u)|²` as a one-particle matrix. -/
def hartreeMatrix (h : Matrix ι ι ℂ) (V : ι → ι → ℝ) (φ : ι → ℂ) : Matrix ι ι ℂ :=
  h + diagonal fun u => (meanField V φ u : ℂ)

omit [NeZero N] in
lemma hartreeRHS_eq (h : Matrix ι ι ℂ) (V : ι → ι → ℝ) (φ : ι → ℂ) :
    hartreeRHS h V φ = hartreeMatrix h V φ *ᵥ φ := by
  ext x
  simp [hartreeRHS, hartreeMatrix, add_mulVec, mulVec_diagonal]

omit [NeZero N] in
lemma isHermitian_hartreeMatrix {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (V : ι → ι → ℝ)
    (φ : ι → ℂ) : (hartreeMatrix h V φ).IsHermitian :=
  hh.add (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext; simp))

omit [Fintype ι] [NeZero N] in
lemma isHermitian_hamiltonian {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (V : ι → ι → ℝ) :
    (hamiltonian h V N).IsHermitian :=
  (freeHamiltonian_isHermitian hh N).add
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext; simp))

omit [NeZero N] in
/-- The Hartree equation conserves the normalization of the orbital. -/
lemma sum_star_mul_hartree {h : Matrix ι ι ℂ} (hh : h.IsHermitian) {V : ι → ι → ℝ}
    {φ : ℝ → ι → ℂ}
    (hφ : ∀ t x, HasDerivAt (fun s => φ s x) (-Complex.I * hartreeRHS h V (φ t) x) t) (t : ℝ) :
    ∑ u, star (φ t u) * φ t u = ∑ u, star (φ 0 u) * φ 0 u := by
  set e := (EuclideanSpace.equiv ι ℂ).symm
  have hu : ∀ t, HasDerivAt (fun s => e (φ s))
      (-Complex.I • Matrix.toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h V (φ t)) (e (φ t))) t :=
    fun t => by
      refine ((e.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
        (hasDerivAt_pi.2 (hφ t))).congr_deriv ?_
      ext x
      simp [e, hartreeRHS_eq]
  have hn := norm_eq_of_hasDerivAt hu
    (fun t => (isHermitian_hartreeMatrix hh V (φ t)).isSelfAdjoint.map _) t
  have hsq : ∀ s, ∑ u, star (φ s u) * φ s u = ((‖e (φ s)‖ ^ 2 : ℝ) : ℂ) := fun s => by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine sum_congr rfl fun u _ => ?_
    have hu : (e (φ s)).ofLp u = φ s u := rfl
    rw [hu, mul_comm, Complex.star_def, Complex.mul_conj']
  rw [hsq, hsq, hn]

/-- The permutation of an amplitude by a relabeling of the particles. -/
def permMatrix (σ : Equiv.Perm (Fin N)) : Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  Matrix.of fun x y => if y = (permCfg σ).symm x then 1 else 0

omit [NeZero N] in
lemma permMatrix_mulVec (σ : Equiv.Perm (Fin N)) (ψ : (Fin N → ι) → ℂ) (x : Fin N → ι) :
    (permMatrix σ *ᵥ ψ) x = ψ ((permCfg σ).symm x) := by
  simp [permMatrix, mulVec, dotProduct]

omit [NeZero N] in
lemma permMatrix_mul (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    permMatrix σ * M = reindexCfg σ M * permMatrix σ := by
  ext x y
  simp only [Matrix.mul_apply, permMatrix, of_apply, reindexCfg_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', Fintype.sum_eq_single ((permCfg σ) y)]
  · simp
  · intro z hz
    refine ite_eq_right fun h => hz ?_
    rw [h, Equiv.apply_symm_apply]

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
lemma pairSum_permCfg (V : ι → ι → ℝ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ι) :
    pairSum V ((permCfg σ).symm x) = pairSum V x := by
  simp only [pairSum, permCfg_symm_apply]
  symm
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]
  simp only [σ.injective.eq_iff]

omit [NeZero N] in
/-- Relabeling the particles leaves the Hamiltonian invariant. -/
lemma reindexCfg_hamiltonian (h : Matrix ι ι ℂ) (V : ι → ι → ℝ) (σ : Equiv.Perm (Fin N)) :
    reindexCfg σ (hamiltonian h V N) = hamiltonian h V N := by
  rw [hamiltonian, map_add, freeHamiltonian_eq_sum, map_sum, reindexCfg_diagonal]
  simp only [reindexCfg_oneBody, pairSum_permCfg]
  congr 1
  exact Equiv.sum_comp σ (fun j => oneBody j h)

omit [NeZero N] in
/-- The evolution with the mean-field Hamiltonian conserves exchange symmetry. -/
lemma isExchangeSymmetric_evolution {h : Matrix ι ι ℂ} (hh : h.IsHermitian) {V : ι → ι → ℝ}
    {Ψ : ℝ → 𝓗} (hΨ : ∀ t, HasDerivAt Ψ (-Complex.I • toE (hamiltonian h V N) (Ψ t)) t)
    (h0 : IsExchangeSymmetric (WithLp.ofLp (Ψ 0))) (t : ℝ) :
    IsExchangeSymmetric (WithLp.ofLp (Ψ t)) := by
  intro σ
  set U := toE (permMatrix σ)
  set H := toE (hamiltonian h V N)
  have hUH : U * H = H * U := by
    rw [← map_mul, ← map_mul, permMatrix_mul, reindexCfg_hamiltonian]
  have hD : ∀ t, HasDerivAt (fun s => U (Ψ s) - Ψ s) (-Complex.I • H (U (Ψ t) - Ψ t)) t :=
    fun t => by
      refine (((U.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hΨ t)).sub
        (hΨ t)).congr_deriv ?_
      have hU : ∀ v, (U.restrictScalars ℝ) v = U v := fun _ => rfl
      simp only [hU, map_smul, map_sub, smul_sub]
      rw [← mul_apply_eq_comp U H, hUH, mul_apply_eq_comp]
  have hn := norm_eq_of_hasDerivAt hD
    (fun _ => (isHermitian_hamiltonian hh V).isSelfAdjoint.map _) t
  have h00 : U (Ψ 0) - Ψ 0 = 0 := by
    rw [sub_eq_zero]
    ext x
    simp only [U, Matrix.ofLp_toEuclideanCLM, permMatrix_mulVec]
    exact h0 σ x
  rw [h00, norm_zero, norm_eq_zero, sub_eq_zero] at hn
  intro x
  have := congrArg (fun φ : 𝓗 => WithLp.ofLp φ x) hn
  simpa [U, permMatrix_mulVec] using this

/-!
## E. The mean-field limit
-/

lemma isStarProjection_condensate {φ : ι → ℂ} (hφ : ∑ u, star (φ u) * φ u = 1) :
    IsStarProjection (condensate (N := N) φ) :=
  ((isStarProjection_rankOne hφ).map (oneBodyHom 0)).map toE

lemma one_sub_condensate (φ : ι → ℂ) :
    1 - condensate (N := N) φ = toE (oneBody 0 (1 - rankOne φ)) := by
  show _ = toE (oneBodyHom 0 (1 - rankOne φ))
  rw [map_sub, map_one, map_sub, map_one]
  rfl

lemma condensate_mul_mul (φ : ι → ℂ) (X : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    condensate φ * toE X * (1 - condensate φ) =
      toE (oneBody 0 (rankOne φ) * X * oneBody 0 (1 - rankOne φ)) := by
  rw [one_sub_condensate, map_mul, map_mul]
  rfl

/-- In a symmetric state every partner of particle `0` gives the same off-diagonal
interaction. -/
lemma inner_pairPotential_eq {Ψ : 𝓗} (hΨ : IsExchangeSymmetric (WithLp.ofLp Ψ))
    (V : ι → ι → ℝ) (φ : ι → ℂ) {j k : Fin N} (hj : j ≠ 0) (hk : k ≠ 0) :
    ⟪Ψ, ((condensate φ * toE (pairPotential V 0 j) * (1 - condensate φ) : 𝓗 →L[ℂ] 𝓗)) Ψ⟫_ℂ
      = ⟪Ψ, ((condensate φ * toE (pairPotential V 0 k) * (1 - condensate φ) : 𝓗 →L[ℂ] 𝓗)) Ψ⟫_ℂ := by
  rw [condensate_mul_mul, condensate_mul_mul,
    ← inner_reindexCfg hΨ (Equiv.swap j k) (oneBody 0 (rankOne φ) * pairPotential V 0 j *
      oneBody 0 (1 - rankOne φ))]
  congr 3
  rw [map_mul, map_mul, reindexCfg_oneBody, reindexCfg_oneBody,
    Equiv.swap_apply_of_ne_of_ne hj.symm hk.symm, pairPotential, pairPotential,
    reindexCfg_diagonal]
  congr 3
  funext x
  simp [Equiv.swap_apply_of_ne_of_ne hj.symm hk.symm]

lemma card_partner (N : ℕ) [NeZero N] : Fintype.card (Partner N) = N - 1 := by
  simp [Partner, Fintype.card_subtype_compl]

/-- The off-diagonal part of `H_N` minus the Hartree Hamiltonian of particle `0` is the
negative of Pickl's functional for the partner `1`. -/
lemma inner_offDiagonal_eq {h : Matrix ι ι ℂ} {V : ι → ι → ℝ} (hV : ∀ a b, V a b = V b a)
    {φ : ι → ℂ} (hφ : ∑ u, star (φ u) * φ u = 1) {Ψ : 𝓗}
    (hΨ : IsExchangeSymmetric (WithLp.ofLp Ψ)) (hN : 2 ≤ N) :
    ⟪Ψ, ((condensate φ * (toE (hamiltonian h V N) - toE (oneBody 0 (hartreeMatrix h V φ))) *
        (1 - condensate φ) : 𝓗 →L[ℂ] 𝓗)) Ψ⟫_ℂ =
      -⟪Ψ, ((condensate φ * (toE (diagonal fun x => (meanField V φ (x 0) : ℂ)) -
        toE (pairPotential V 0 ⟨1, hN⟩)) * (1 - condensate φ) : 𝓗 →L[ℂ] 𝓗)) Ψ⟫_ℂ := by
  have h1 : (⟨1, hN⟩ : Fin N) ≠ 0 := fun h => by simpa using congrArg Fin.val h
  have hP := isStarProjection_condensate (N := N) hφ
  have hS : Commute (condensate φ) (toE (spectatorHamiltonian h V N)) :=
    ((commute_spectatorHamiltonian h V (rankOne φ)).symm).map toE
  set P := condensate (N := N) φ
  set Q : 𝓗 →L[ℂ] 𝓗 := 1 - P with hQ
  set S := toE (spectatorHamiltonian h V N)
  set m := toE (diagonal fun x => (meanField V φ (x 0) : ℂ))
  have hPS : P * S * Q = 0 := by
    rw [hS.eq, mul_assoc, hQ, mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self, mul_zero]
  have hX : toE (hamiltonian h V N) - toE (oneBody 0 (hartreeMatrix h V φ)) =
      S + ((N : ℂ) - 1)⁻¹ • ∑ j ∈ univ.erase (0 : Fin N), toE (pairPotential V 0 j) - m := by
    rw [← map_sub, hartreeMatrix, hamiltonian_sub h V hV, map_sub, map_add, map_smul, map_sum]
  have hexp : P * (toE (hamiltonian h V N) - toE (oneBody 0 (hartreeMatrix h V φ))) * Q =
      P * S * Q + ((N : ℂ) - 1)⁻¹ • ∑ j ∈ univ.erase (0 : Fin N), P * toE (pairPotential V 0 j) * Q
        - P * m * Q := by
    rw [hX]
    ext v
    simp [mul_apply_eq_comp, map_sum, map_smul]
  have hR : P * (m - toE (pairPotential V 0 ⟨1, hN⟩)) * Q =
      P * m * Q - P * toE (pairPotential V 0 ⟨1, hN⟩) * Q := by rw [mul_sub P m, sub_mul _ _ Q]
  rw [hexp, hPS, zero_add, sub_apply, smul_apply, sum_apply, inner_sub_right, inner_smul_right,
    inner_sum, hR, sub_apply, inner_sub_right,
    sum_congr rfl fun j hj => inner_pairPotential_eq hΨ V φ (ne_of_mem_erase hj) h1,
    sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hN0 : (N : ℂ) - 1 ≠ 0 := by
    rw [← hN']; exact_mod_cast (by omega : N - 1 ≠ 0)
  rw [hN', ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  ring

/-- The differential inequality for the depletion at one instant. -/
lemma norm_deriv_le {h : Matrix ι ι ℂ} (hh : h.IsHermitian) {V : ι → ι → ℝ}
    (hV : ∀ a b, V a b = V b a) {v : ℝ} (hv : ∀ a b, |V a b| ≤ v) (hv0 : 0 ≤ v)
    {φ : ι → ℂ} (hφ : ∑ u, star (φ u) * φ u = 1) {Ψ : 𝓗}
    (hΨ : IsExchangeSymmetric (WithLp.ofLp Ψ)) (hn : ‖Ψ‖ = 1) (hN : 2 ≤ N) :
    ‖⟪Ψ, (((toE (hamiltonian h V N) - toE (oneBody 0 (hartreeMatrix h V φ))) * condensate φ -
        condensate φ * (toE (hamiltonian h V N) - toE (oneBody 0 (hartreeMatrix h V φ))) :
          𝓗 →L[ℂ] 𝓗)) Ψ⟫_ℂ‖
      ≤ 10 * v * (depletion φ Ψ + 1 / ((N : ℝ) - 1)) := by
  have hP := isStarProjection_condensate (N := N) hφ
  have hK : (oneBody (0 : Fin N) (hartreeMatrix h V φ)).IsHermitian := by
    rw [IsHermitian, oneBody_conjTranspose, (isHermitian_hartreeMatrix hh V φ).eq]
  have hA : IsSelfAdjoint (toE (hamiltonian h V N) - toE (oneBody 0 (hartreeMatrix h V φ))) := by
    rw [← map_sub]
    exact ((isHermitian_hamiltonian hh V).sub hK).isSelfAdjoint.map toE
  refine (norm_inner_commutator_le hA hP.isSelfAdjoint Ψ).trans ?_
  rw [inner_offDiagonal_eq hV hφ hΨ hN, norm_neg]
  have hD := data (N := N) hv hv0 hφ
  have : Nonempty (Partner N) := ⟨⟨⟨1, hN⟩, fun h => by simpa using congrArg Fin.val h⟩⟩
  have hest := hD.norm_inner_le Ψ hn (fun j => norm_one_sub_partner hφ hΨ j.1)
    (fun j k => by
      have e : ∀ X : 𝓗 →L[ℂ] 𝓗, condensate φ * (toE (diagonal fun x =>
          (meanField V φ (x 0) : ℂ)) - X) * (1 - condensate φ) =
            condensate φ * toE (diagonal fun x => (meanField V φ (x 0) : ℂ)) *
              (1 - condensate φ) - condensate φ * X * (1 - condensate φ) := fun X => by
        rw [mul_sub (condensate φ) _ X, sub_mul _ _ (1 - condensate φ)]
      rw [e, e, sub_apply, sub_apply, inner_sub_right, inner_sub_right,
        inner_pairPotential_eq hΨ V φ j.2 k.2])
    ⟨⟨1, hN⟩, fun h => by simpa using congrArg Fin.val h⟩
  rw [card_partner, Nat.cast_sub (by omega), Nat.cast_one] at hest
  rw [depletion]
  linarith

/-- The evolution of the condensate projection under the Hartree equation. -/
lemma hasDerivAt_condensate {h : Matrix ι ι ℂ} (hh : h.IsHermitian) {V : ι → ι → ℝ}
    {φ : ℝ → ι → ℂ} {t : ℝ}
    (hφ : ∀ x, HasDerivAt (fun s => φ s x) (-Complex.I * hartreeRHS h V (φ t) x) t) :
    HasDerivAt (fun s => condensate (N := N) (φ s))
      (-Complex.I • (toE (oneBody 0 (hartreeMatrix h V (φ t))) * condensate (φ t) -
        condensate (φ t) * toE (oneBody 0 (hartreeMatrix h V (φ t))))) t := by
  set L : (ι → ι → ℂ) →ₗ[ℂ] (𝓗 →L[ℂ] 𝓗) :=
    ((toE).toAlgEquiv.toLinearMap.comp (oneBodyHom (ι := ι) (0 : Fin N)).toAlgHom.toLinearMap).comp
      (Matrix.ofLinearEquiv ℂ).toLinearMap
  set Lc := LinearMap.toContinuousLinearMap L
  have hR : HasDerivAt (fun s => fun a b => rankOne (φ s) a b)
      (fun a b => -Complex.I * commutator (hartreeMatrix h V (φ t)) (rankOne (φ t)) a b) t :=
    hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b =>
      hasDerivAt_rankOne (isHermitian_hartreeMatrix hh V (φ t)) φ
        (fun x => by simpa [hartreeRHS_eq] using hφ x) a b
  have hc := (Lc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hR
  refine hc.congr_deriv ?_
  have e : Matrix.of (fun a b => -Complex.I * commutator (hartreeMatrix h V (φ t))
      (rankOne (φ t)) a b) = -Complex.I • (hartreeMatrix h V (φ t) * rankOne (φ t) -
        rankOne (φ t) * hartreeMatrix h V (φ t)) := by
    ext a b; simp [BBGKY.commutator, Matrix.sub_apply, Matrix.smul_apply]
  show toE (oneBodyHom 0 (Matrix.of _)) = _
  rw [e, map_smul, map_sub, map_mul, map_mul, map_smul, map_sub, map_mul, map_mul]
  rfl

/-- Along the evolution, the depletion is `1 - Re ⟨Ψ, P Ψ⟩`. -/
lemma depletion_eq {φ : ι → ℂ} (hφ : ∑ u, star (φ u) * φ u = 1) {Ψ : 𝓗} (hn : ‖Ψ‖ = 1) :
    depletion φ Ψ = 1 - (⟪Ψ, condensate φ Ψ⟫_ℂ).re := by
  have hP := isStarProjection_condensate (N := N) hφ
  have h1 : (⟪Ψ, Ψ⟫_ℂ).re = 1 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) Ψ
    rw [hn, one_pow] at this
    exact this
  rw [depletion, norm_sq_eq_re_inner hP.one_sub, sub_apply, one_apply_eq_self,
    inner_sub_right, Complex.sub_re, h1]

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
/-- Grönwall's bound for a growth rate `K (α + c)`. -/
lemma gronwallBound_le {δ c K x : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hx : 0 ≤ x) :
    gronwallBound δ K (K * c) x ≤ (δ + c) * Real.exp (K * x) := by
  have he : 1 ≤ Real.exp (K * x) := Real.one_le_exp (mul_nonneg hK hx)
  by_cases hK0 : K = 0
  · subst hK0
    simp [gronwallBound_K0]
    linarith
  · rw [gronwallBound_of_K_ne_0 hK0, mul_div_cancel_left₀ _ hK0]
    nlinarith

/-- **The mean-field limit with rate `1/N`.** Let `N ≥ 2` bosons on a finite mode set evolve
with `H_N = Σⱼ hⱼ + (1/(N-1)) Σ_{i<j} V(xᵢ, xⱼ)` from a normalized exchange-symmetric state,
and let `φ` solve the Hartree equation from a normalized orbital. If `|V| ≤ v`, then for every
`t ≥ 0` the depletion obeys `α(t) ≤ (α(0) + 1/(N-1)) e^{10 v t}`. -/
theorem depletion_le {h : Matrix ι ι ℂ} (hh : h.IsHermitian) {V : ι → ι → ℝ}
    (hV : ∀ a b, V a b = V b a) {v : ℝ} (hv : ∀ a b, |V a b| ≤ v) (hN : 2 ≤ N)
    {Ψ : ℝ → 𝓗} (hΨ : ∀ t, HasDerivAt Ψ (-Complex.I • toE (hamiltonian h V N) (Ψ t)) t)
    (hΨ0 : IsExchangeSymmetric (WithLp.ofLp (Ψ 0))) (hn0 : ‖Ψ 0‖ = 1)
    {φ : ℝ → ι → ℂ}
    (hφ : ∀ t x, HasDerivAt (fun s => φ s x) (-Complex.I * hartreeRHS h V (φ t) x) t)
    (hφ0 : ∑ u, star (φ 0 u) * φ 0 u = 1) {t : ℝ} (ht : 0 ≤ t) :
    depletion (φ t) (Ψ t) ≤
      (depletion (φ 0) (Ψ 0) + 1 / ((N : ℝ) - 1)) * Real.exp (10 * v * t) := by
  have hne : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hφ0
  have hv0 : 0 ≤ v := (abs_nonneg _).trans (hv (Classical.arbitrary _) (Classical.arbitrary _))
  have hHsa := (isHermitian_hamiltonian (N := N) hh V).isSelfAdjoint.map toE
  have hφn : ∀ s, ∑ u, star (φ s u) * φ s u = 1 := fun s =>
    (sum_star_mul_hartree hh hφ s).trans hφ0
  have hΨn : ∀ s, ‖Ψ s‖ = 1 := fun s => (norm_eq_of_hasDerivAt hΨ (fun _ => hHsa) s).trans hn0
  have hsym := isExchangeSymmetric_evolution hh hΨ hΨ0
  set Hop := toE (hamiltonian h V N)
  set K := fun s => toE (oneBody 0 (hartreeMatrix h V (φ s)))
  set z := fun s => ⟪Ψ s, (((Hop - K s) * condensate (φ s) - condensate (φ s) * (Hop - K s) :
    𝓗 →L[ℂ] 𝓗)) (Ψ s)⟫_ℂ
  have hfun : (fun s => depletion (φ s) (Ψ s)) =
      fun s => 1 - (⟪Ψ s, condensate (φ s) (Ψ s)⟫_ℂ).re :=
    funext fun s => depletion_eq (hφn s) (hΨn s)
  have hderiv : ∀ s, HasDerivAt (fun s => depletion (φ s) (Ψ s)) (-(Complex.I * z s).re) s :=
    fun s => by
      have h1 := hasDerivAt_inner_projection (hΨ s) (hasDerivAt_condensate hh (hφ s)) hHsa
      have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1).const_sub 1
      rw [hfun]
      refine h2.congr_deriv ?_
      simp only [Complex.reCLM_apply]
      rfl
  have hbound : ∀ s, ‖-(Complex.I * z s).re‖ ≤
      10 * v * ‖depletion (φ s) (Ψ s)‖ + 10 * v * (1 / ((N : ℝ) - 1)) := fun s => by
    have hd0 : 0 ≤ depletion (φ s) (Ψ s) := sq_nonneg _
    rw [norm_neg, Real.norm_of_nonneg hd0]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have := norm_deriv_le hh hV hv hv0 (hφn s) (hsym s) (hΨn s) hN
    linarith
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := t)
    (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ => (hderiv s).hasDerivWithinAt) le_rfl (fun s _ => hbound s) t ⟨ht, le_rfl⟩
  have hdt : 0 ≤ depletion (φ t) (Ψ t) := sq_nonneg _
  have hd0 : 0 ≤ depletion (φ 0) (Ψ 0) := sq_nonneg _
  rw [sub_zero, Real.norm_of_nonneg hdt, Real.norm_of_nonneg hd0] at hg
  refine hg.trans ?_
  have hc : 0 ≤ 1 / ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact div_nonneg zero_le_one (by linarith)
  exact gronwallBound_le hc (by positivity) ht


end ColdAtoms.MeanFieldLimit
