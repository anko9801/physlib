/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.BoundedHierarchy
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.HartreeProduct
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Uniqueness of factorized solutions of the Hartree hierarchy

Any bounded solution of the Hartree hierarchy with product initial data is the Hartree product.

## i. Overview

`ColdAtoms.HartreeProduct` shows that the products `|φ⟩⟨φ|^{⊗k}` of a Hartree solution `φ` solve
every level of the Hartree hierarchy on a finite mode space `ι`. This file shows the converse
needed for the mean-field limit. Take a continuous solution of the hierarchy on `[0, T]` whose
`k`-particle kernels grow at most geometrically in Hilbert–Schmidt norm and which starts from
`|φ(0)⟩⟨φ(0)|^{⊗k}`. It coincides with the Hartree product at all times.

The proof places the hierarchy in the interaction picture `U_k(t)† γ⁽ᵏ⁾(t) U_k(t)`, where
`U_k(t) = exp(-i t Σⱼ hⱼ)` is built from the spectral decomposition of the free Hamiltonian.
The Hilbert–Schmidt norm is unitarily invariant, so the conjugated collision maps are bounded
by `2 v √|ι| (k + 1)` with `v = Σ |V|`. The integral form of the hierarchy then falls under
`ColdAtoms.BoundedHierarchy.unique_on`. Hartree products have norm `‖φ(t)‖^{2k}`, and the
Hartree flow conserves `‖φ‖²`, which gives the geometric bound for the product family.

## ii. Key results

- `frobenius_norm_conj_unitary` : the Hilbert–Schmidt norm is invariant under unitary
  conjugation.
- `hasDerivAt_propagator` : the spectral propagator solves `i ∂ₜ U = H U`.
- `norm_collision_le` : the collision term is bounded by `2 k v √|ι|` in Hilbert–Schmidt norm.
- `isSolutionOn_interaction` : hierarchy solutions are mild solutions in the interaction picture.
- `mass_eq` : the Hartree flow conserves the particle number.
- `hierarchy_eq_hartreeProduct` : factorized solutions of the hierarchy are unique.

## iii. Table of contents

- A. The Hilbert–Schmidt norm
- B. The free propagator
- C. Entrywise calculus for matrix-valued curves
- D. The collision term and its Hilbert–Schmidt bound
- E. The interaction picture
- F. Mass conservation and the size of Hartree products
- G. Uniqueness of factorized solutions

## iv. References

- L. Erdős, B. Schlein and H.-T. Yau, *Derivation of the Gross-Pitaevskii equation for the
  dynamics of Bose-Einstein condensate*, Ann. of Math. 172, 291–370 (2010),
  https://annals.math.princeton.edu/2010/172-1/p06.
- H. Spohn, *Kinetic equations from Hamiltonian dynamics: Markovian limits*,
  Rev. Mod. Phys. 52, 569 (1980). https://doi.org/10.1103/RevModPhys.52.569
-/

@[expose] public noncomputable section

namespace ColdAtoms.HartreeUniqueness

open Matrix Finset Set
open scoped ComplexConjugate

open scoped Matrix.Norms.Frobenius
open MeasureTheory

/- The Hilbert–Schmidt norm is the only topology used on matrices here. -/
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-!
## A. The Hilbert–Schmidt norm
-/

section Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The squared Hilbert–Schmidt norm is the sum of the squared moduli of the entries. -/
lemma frobenius_norm_sq (A : Matrix m n ℂ) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]

/-- The squared Hilbert–Schmidt norm is `Tr (A† A)`. -/
lemma frobenius_norm_sq_eq_trace (A : Matrix m n ℂ) : ((‖A‖ ^ 2 : ℝ) : ℂ) = trace (Aᴴ * A) := by
  rw [frobenius_norm_sq, trace, sum_comm]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
    Complex.conj_mul']

/-- The Hilbert–Schmidt norm is invariant under conjugation by a unitary matrix. -/
lemma frobenius_norm_conj_unitary [DecidableEq n] {U : Matrix n n ℂ} (hU : U ∈ unitary _)
    (A : Matrix n n ℂ) : ‖Uᴴ * A * U‖ = ‖A‖ := by
  have h1 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  have e : (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = Uᴴ * (Aᴴ * A) * U := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, h1, Matrix.one_mul]
  have key : ((‖Uᴴ * A * U‖ ^ 2 : ℝ) : ℂ) = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, e, trace_mul_comm,
      ← Matrix.mul_assoc, h1, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective key)

end Frobenius

/-!
## B. The free propagator
-/

section Propagator

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- The phases `exp(-i t λᵢ)` of the eigenvalues of a Hermitian matrix. -/
def phase (hH : H.IsHermitian) (t : ℝ) (i : n) : ℂ :=
  Complex.exp (-Complex.I * t * hH.eigenvalues i)

/-- The propagator `exp(-i t H)` of a Hermitian matrix, built from its spectral
decomposition. -/
def propagator (hH : H.IsHermitian) (t : ℝ) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (phase hH t) *
    star (hH.eigenvectorUnitary : Matrix n n ℂ)

lemma star_phase_mul_phase (hH : H.IsHermitian) (t : ℝ) (i : n) :
    star (phase hH t i) * phase hH t i = 1 := by
  rw [phase, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

lemma diagonal_phase_mem_unitary (hH : H.IsHermitian) (t : ℝ) :
    diagonal (phase hH t) ∈ unitary (Matrix n n ℂ) := by
  have h : star (diagonal (phase hH t)) * diagonal (phase hH t) = 1 := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => star_phase_mul_phase hH t i)
  refine Unitary.mem_iff.mpr ⟨h, ?_⟩
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun i => by rw [mul_comm]; exact star_phase_mul_phase hH t i)

lemma propagator_mem_unitary (hH : H.IsHermitian) (t : ℝ) :
    propagator hH t ∈ unitary (Matrix n n ℂ) :=
  mul_mem (mul_mem hH.eigenvectorUnitary.2 (diagonal_phase_mem_unitary hH t))
    (Unitary.star_mem hH.eigenvectorUnitary.2)

/-- The generator times the propagator, in the eigenbasis. -/
lemma mul_propagator (hH : H.IsHermitian) (t : ℝ) :
    H * propagator hH t = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (hH.eigenvalues i : ℂ) * phase hH t i) *
      star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  have hW := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hS := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hS
  refine (congrArg (· * propagator hH t) hS).trans ?_
  rw [propagator]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star _) (hH.eigenvectorUnitary : Matrix n n ℂ), hW, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  rfl

lemma conj_diagonal_apply (W : Matrix n n ℂ) (d : n → ℂ) (x y : n) :
    (W * diagonal d * star W) x y = ∑ j, W x j * d j * star W j y := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The propagator solves `i ∂ₜ U = H U` entrywise. -/
lemma hasDerivAt_propagator (hH : H.IsHermitian) (t : ℝ) (x y : n) :
    HasDerivAt (fun s => propagator hH s x y) (-Complex.I * (H * propagator hH t) x y) t := by
  rw [mul_propagator]
  simp only [propagator, conj_diagonal_apply, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hp : HasDerivAt (fun s : ℝ => phase hH s i)
      (-Complex.I * hH.eigenvalues i * phase hH t i) t := by
    have hl : HasDerivAt (fun s : ℝ => -Complex.I * s * hH.eigenvalues i)
        (-Complex.I * hH.eigenvalues i) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)).mul_const
        (hH.eigenvalues i : ℂ)
    simpa [phase, mul_comm] using hl.cexp
  convert (hp.const_mul ((hH.eigenvectorUnitary : Matrix n n ℂ) x i)).mul_const
    (star (hH.eigenvectorUnitary : Matrix n n ℂ) i y) using 1
  ring

lemma continuous_propagator (hH : H.IsHermitian) (x y : n) :
    Continuous fun s => propagator hH s x y :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_propagator hH t x y).continuousAt

end Propagator

/-!
## C. Entrywise calculus for matrix-valued curves
-/

section Entrywise

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

omit [Fintype l] [Fintype n] in
lemma hasDerivAt_mul_apply {A : ℝ → Matrix l m ℂ} {B : ℝ → Matrix m n ℂ} {A' : Matrix l m ℂ}
    {B' : Matrix m n ℂ} {t : ℝ} (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) t) (i : l) (j : n) :
    HasDerivAt (fun s => (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)

omit [Fintype m] [Fintype n] in
lemma hasDerivAt_conjTranspose_apply {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) (i : n) (j : m) :
    HasDerivAt (fun s => (A s)ᴴ i j) (A'ᴴ i j) t := by
  simpa [conjTranspose_apply] using (hA j i).star

omit [Fintype l] [Fintype n] in
lemma continuousOn_mul_apply {A : ℝ → Matrix l m ℂ} {B : ℝ → Matrix m n ℂ} {S : Set ℝ}
    (hA : ∀ i j, ContinuousOn (fun s => A s i j) S)
    (hB : ∀ i j, ContinuousOn (fun s => B s i j) S) (i : l) (j : n) :
    ContinuousOn (fun s => (A s * B s) i j) S := by
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun k _ => (hA i k).mul (hB k j)

omit [Fintype m] [Fintype n] in
lemma continuousOn_conjTranspose_apply {A : ℝ → Matrix m n ℂ} {S : Set ℝ}
    (hA : ∀ i j, ContinuousOn (fun s => A s i j) S) (i : n) (j : m) :
    ContinuousOn (fun s => (A s)ᴴ i j) S := by
  simp only [conjTranspose_apply]
  exact (hA j i).star

/-- A matrix-valued curve is continuous for the Hilbert–Schmidt norm when its entries are. -/
lemma continuousOn_of_apply {A : ℝ → Matrix m n ℂ} {S : Set ℝ}
    (hA : ∀ i j, ContinuousOn (fun s => A s i j) S) : ContinuousOn A S :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hA i j

/-- Evaluation of one matrix entry as a continuous real-linear map. -/
def entryCLM (i : m) (j : n) : Matrix m n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

lemma entryCLM_apply (i : m) (j : n) (A : Matrix m n ℂ) : entryCLM i j A = A i j := rfl

end Entrywise

/-!
## D. The collision term and its Hilbert–Schmidt bound
-/

section Collision

open ColdAtoms.BBGKY ColdAtoms.HartreeProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι → ι → ℝ) (k : ℕ)

/-- The collision term `Σⱼ Tr_{k+1} [V_{j,k+1}, γ]` of the Hartree hierarchy. -/
def collision (Z : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  collisionAt (retainedPotential V k) (Z.submatrix (splitLast k) (splitLast k)) 0

omit [DecidableEq ι] in
lemma collision_apply (Z : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) (x y : Fin k → ι) :
    collision V k Z x y = ∑ u, (retainedPotential V k x u - retainedPotential V k y u) *
      Z (Fin.snoc x u) (Fin.snoc y u) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun _ => rfl

lemma hierarchyRHS_eq {h : Matrix ι ι ℂ} (γ : Matrix (Fin k → ι) (Fin k → ι) ℂ)
    (γ' : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) :
    hierarchyRHS h V γ γ' = commutator (freeHamiltonian h k) γ + collision V k γ' := rfl

omit [DecidableEq ι] in
lemma collision_add (A B : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) :
    collision V k (A + B) = collision V k A + collision V k B := by
  ext x y
  simp only [collision_apply, Matrix.add_apply, mul_add, sum_add_distrib]

omit [DecidableEq ι] in
lemma collision_smul (c : ℂ) (A : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) :
    collision V k (c • A) = c • collision V k A := by
  ext x y
  simp only [collision_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {V} {v : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma norm_retainedPotential_le (hv : ∀ x u, |V x u| ≤ v) (x : Fin k → ι) (u : ι) :
    ‖retainedPotential V k x u‖ ≤ k * v := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    (show ‖(V (x j) u : ℂ)‖ ≤ v by rw [Complex.norm_real, Real.norm_eq_abs]; exact hv _ _)

omit [DecidableEq ι] in
/-- A sum over `k+1` particles splits into the first `k` and the last one. -/
lemma sum_snoc (F : (Fin (k + 1) → ι) → ℝ) : ∑ x', F x' = ∑ x, ∑ u, F (Fin.snoc x u) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => ι) (fun p => F (Fin.snoc p.2 p.1)) F
    fun _ => rfl, Fintype.sum_prod_type, sum_comm]

omit [DecidableEq ι] in
private lemma norm_sq_collision_apply_le (hv : ∀ x u, |V x u| ≤ v)
    (Z : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) (x y : Fin k → ι) :
    ‖collision V k Z x y‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ u, (2 * k * v) ^ 2 * ‖Z (Fin.snoc x u) (Fin.snoc y u)‖ ^ 2 := by
  rw [collision_apply]
  have ha (u : ι) : ‖retainedPotential V k x u - retainedPotential V k y u‖ ≤ 2 * k * v := by
    have hx := norm_retainedPotential_le k hv x u
    have hy := norm_retainedPotential_le k hv y u
    exact (norm_sub_le _ _).trans (by linarith)
  calc
    _ ≤ (∑ u, ‖retainedPotential V k x u - retainedPotential V k y u‖ *
        ‖Z (Fin.snoc x u) (Fin.snoc y u)‖) ^ 2 := by
      gcongr
      exact (norm_sum_le _ _).trans (sum_le_sum fun u _ => (norm_mul _ _).le)
    _ ≤ (Fintype.card ι : ℝ) * ∑ u, (‖retainedPotential V k x u - retainedPotential V k y u‖ *
        ‖Z (Fin.snoc x u) (Fin.snoc y u)‖) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun u =>
        ‖retainedPotential V k x u - retainedPotential V k y u‖ *
          ‖Z (Fin.snoc x u) (Fin.snoc y u)‖)
    _ ≤ _ := by
      gcongr with u
      rw [mul_pow]
      gcongr
      exact ha u

/-- The collision term of `k` retained particles is bounded in Hilbert–Schmidt norm by
`2 k v √|ι|`, where `v` bounds the pair potential. -/
lemma norm_collision_le (hv0 : 0 ≤ v) (hv : ∀ x u, |V x u| ≤ v)
    (Z : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) :
    ‖collision V k Z‖ ≤ 2 * k * v * √(Fintype.card ι) * ‖Z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  calc
    _ ≤ ∑ x, ∑ y, (Fintype.card ι : ℝ) *
        ∑ u, (2 * k * v) ^ 2 * ‖Z (Fin.snoc x u) (Fin.snoc y u)‖ ^ 2 := by
      rw [frobenius_norm_sq]
      gcongr with x _ y _
      exact norm_sq_collision_apply_le k hv Z x y
    _ ≤ ∑ x, ∑ u, ∑ y, ∑ u', (Fintype.card ι : ℝ) *
        ((2 * k * v) ^ 2 * ‖Z (Fin.snoc x u) (Fin.snoc y u')‖ ^ 2) := by
      simp_rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun u _ => sum_le_sum fun y _ =>
        single_le_sum (f := fun u' => (Fintype.card ι : ℝ) * ((2 * k * v) ^ 2 *
          ‖Z (Fin.snoc x u) (Fin.snoc y u')‖ ^ 2)) (fun _ _ => by positivity) (Finset.mem_univ u)
    _ = (Fintype.card ι : ℝ) * (2 * k * v) ^ 2 * ‖Z‖ ^ 2 := by
      rw [frobenius_norm_sq, sum_snoc, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_snoc, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [show (2 * k * v * √(Fintype.card ι) * ‖Z‖) ^ 2 =
        (2 * k * v) ^ 2 * √(Fintype.card ι : ℝ) ^ 2 * ‖Z‖ ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
      ring

end Collision

/-!
## E. The interaction picture
-/

section Interaction

open ColdAtoms.BBGKY ColdAtoms.HartreeProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h : Matrix ι ι ℂ} (hH : h.IsHermitian)
  (V : ι → ι → ℝ)

/-- The free propagator `exp(-i t Σⱼ hⱼ)` of `k` particles. -/
def freeProp (k : ℕ) (t : ℝ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  propagator (freeHamiltonian_isHermitian hH k) t

/-- The interaction-picture kernel `U_k(t)† γ U_k(t)`. -/
def interaction (k : ℕ) (t : ℝ) (γ : Matrix (Fin k → ι) (Fin k → ι) ℂ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  (freeProp hH k t)ᴴ * γ * freeProp hH k t

lemma freeProp_mem_unitary (k : ℕ) (t : ℝ) : freeProp hH k t ∈ unitary _ :=
  propagator_mem_unitary _ t

lemma freeProp_mul_conjTranspose (k : ℕ) (t : ℝ) : freeProp hH k t * (freeProp hH k t)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem (freeProp_mem_unitary hH k t)

lemma conjTranspose_mul_freeProp (k : ℕ) (t : ℝ) : (freeProp hH k t)ᴴ * freeProp hH k t = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem (freeProp_mem_unitary hH k t)

/-- Returning from the interaction picture. -/
lemma freeProp_mul_interaction (k : ℕ) (t : ℝ) (γ : Matrix (Fin k → ι) (Fin k → ι) ℂ) :
    freeProp hH k t * interaction hH k t γ * (freeProp hH k t)ᴴ = γ := by
  simp only [interaction, ← Matrix.mul_assoc, freeProp_mul_conjTranspose, Matrix.one_mul]
  rw [Matrix.mul_assoc, freeProp_mul_conjTranspose, Matrix.mul_one]

lemma norm_interaction (k : ℕ) (t : ℝ) (γ : Matrix (Fin k → ι) (Fin k → ι) ℂ) :
    ‖interaction hH k t γ‖ = ‖γ‖ :=
  frobenius_norm_conj_unitary (freeProp_mem_unitary hH k t) γ

/-- The collision map in the interaction picture,
`Y ↦ U_k(t)† (-i Σⱼ Tr_{k+1}[V_{j,k+1}, U_{k+1}(t) Y U_{k+1}(t)†]) U_k(t)`. -/
def collisionMap (k : ℕ) (t : ℝ) :
    Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ →L[ℝ] Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => (freeProp hH k t)ᴴ * (-Complex.I • collision V k
        (freeProp hH (k + 1) t * Y * (freeProp hH (k + 1) t)ᴴ)) * freeProp hH k t
      map_add' := fun A B => by
        simp only [Matrix.mul_add, Matrix.add_mul, collision_add, smul_add]
      map_smul' := fun c A => by
        simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul,
          collision_smul, smul_comm (c : ℂ) (-Complex.I)] }

lemma collisionMap_apply (k : ℕ) (t : ℝ) (Y : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) :
    collisionMap hH V k t Y = (freeProp hH k t)ᴴ * (-Complex.I • collision V k
      (freeProp hH (k + 1) t * Y * (freeProp hH (k + 1) t)ᴴ)) * freeProp hH k t := rfl

lemma collisionMap_interaction (k : ℕ) (t : ℝ)
    (γ' : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ) :
    collisionMap hH V k t (interaction hH (k + 1) t γ') =
      (freeProp hH k t)ᴴ * (-Complex.I • collision V k γ') * freeProp hH k t := by
  rw [collisionMap_apply, freeProp_mul_interaction]

/-- The interaction-picture collision maps are bounded by `C (k + 1)` with
`C = 2 v √|ι|`. -/
lemma norm_collisionMap_le {v : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x u, |V x u| ≤ v) (k : ℕ) (t : ℝ) :
    ‖collisionMap hH V k t‖ ≤ 2 * v * √(Fintype.card ι) * (k + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  rw [collisionMap_apply, frobenius_norm_conj_unitary (freeProp_mem_unitary hH k t), norm_smul,
    norm_neg, Complex.norm_I, one_mul]
  have hY : ‖freeProp hH (k + 1) t * Y * (freeProp hH (k + 1) t)ᴴ‖ = ‖Y‖ := by
    have h := frobenius_norm_conj_unitary (Unitary.star_mem (freeProp_mem_unitary hH (k + 1) t)) Y
    rwa [star_eq_conjTranspose, conjTranspose_conjTranspose] at h
  refine (norm_collision_le k hv0 hv _).trans ?_
  rw [hY]
  have : 0 ≤ v * √(Fintype.card ι) * ‖Y‖ := by positivity
  calc
    _ = 2 * (v * √(Fintype.card ι) * ‖Y‖) * k := by ring
    _ ≤ 2 * (v * √(Fintype.card ι) * ‖Y‖) * (k + 1) := by gcongr; linarith
    _ = _ := by ring

/-- A solution of the Hartree hierarchy, viewed in the interaction picture, moves only through
the collision term. -/
lemma hasDerivAt_interaction {k : ℕ} {γ : ℝ → Matrix (Fin k → ι) (Fin k → ι) ℂ}
    {γ' : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℂ} {t : ℝ}
    (hγ : ∀ x y, HasDerivAt (fun s => γ s x y) (-Complex.I * hierarchyRHS h V (γ t) γ' x y) t)
    (x y : Fin k → ι) :
    HasDerivAt (fun s => interaction hH k s (γ s) x y)
      (collisionMap hH V k t (interaction hH (k + 1) t γ') x y) t := by
  set H := freeHamiltonian h k
  have hU (i j : Fin k → ι) : HasDerivAt (fun s => freeProp hH k s i j)
      ((-Complex.I • (H * freeProp hH k t)) i j) t := by
    simpa [freeProp, H] using hasDerivAt_propagator (freeHamiltonian_isHermitian hH k) t i j
  have hγ' (i j : Fin k → ι) : HasDerivAt (fun s => γ s i j)
      ((-Complex.I • hierarchyRHS h V (γ t) γ') i j) t := by simpa using hγ i j
  have hd := hasDerivAt_mul_apply (hasDerivAt_mul_apply
    (hasDerivAt_conjTranspose_apply hU) hγ') hU x y
  refine hd.congr_deriv (congrArg (fun M : Matrix (Fin k → ι) (Fin k → ι) ℂ => M x y) ?_)
  have hHH : Hᴴ = H := freeHamiltonian_isHermitian hH k
  rw [collisionMap_interaction, hierarchyRHS_eq, BBGKY.commutator]
  simp only [conjTranspose_smul, conjTranspose_mul, hHH, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  module

variable {hH V}

/-- A continuous solution of the Hartree hierarchy is a mild solution in the interaction
picture, in the sense of `ColdAtoms.BoundedHierarchy`. -/
lemma isSolutionOn_interaction {γ : ∀ k, ℝ → Matrix (Fin k → ι) (Fin k → ι) ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hcont : ∀ k x y, ContinuousOn (fun t => γ k t x y) (Icc 0 T))
    (hderiv : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x y, HasDerivAt (fun s => γ k s x y)
      (-Complex.I * hierarchyRHS h V (γ k t) (γ (k + 1) t) x y) t) :
    BoundedHierarchy.IsSolutionOn (X := fun k => Matrix (Fin k → ι) (Fin k → ι) ℂ)
      (collisionMap hH V) (fun k t => interaction hH k t (γ k t)) T := by
  have hP (k : ℕ) (i j : Fin k → ι) : ContinuousOn (fun s => freeProp hH k s i j) (Icc 0 T) :=
    (continuous_propagator _ i j).continuousOn
  have hC (k : ℕ) (i j : Fin k → ι) : ContinuousOn
      (fun s => collisionMap hH V k s (interaction hH (k + 1) s (γ (k + 1) s)) i j) (Icc 0 T) := by
    simp only [collisionMap_interaction]
    refine continuousOn_mul_apply (continuousOn_mul_apply
      (continuousOn_conjTranspose_apply (hP k)) (fun a b => ?_)) (hP k) i j
    simp only [Matrix.smul_apply, collision_apply, smul_eq_mul]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun u _ =>
      continuousOn_const.mul (hcont (k + 1) _ _))
  have hint (k : ℕ) : IntervalIntegrable
      (fun s => collisionMap hH V k s (interaction hH (k + 1) s (γ (k + 1) s))) volume 0 T :=
    (continuousOn_of_apply (hC k)).intervalIntegrable_of_Icc hT
  refine ⟨hint, fun k t ht => ?_⟩
  have hint' := (hint k).mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
  ext x y
  rw [Matrix.add_apply, ← entryCLM_apply x y (∫ _ in _.._, _),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint']
  simp only [entryCLM_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((continuousOn_mul_apply (continuousOn_mul_apply (continuousOn_conjTranspose_apply (hP k))
      (hcont k)) (hP k) x y).mono (Icc_subset_Icc le_rfl ht.2))
    (fun s hs => hasDerivAt_interaction hH V (hderiv k s ⟨hs.1, hs.2.trans_le ht.2⟩) x y)
    (ContinuousOn.intervalIntegrable_of_Icc ht.1 ((hC k x y).mono (Icc_subset_Icc le_rfl ht.2)))]
  simp only [interaction]
  ring

end Interaction

/-!
## F. Mass conservation and the size of Hartree products
-/

section Hartree

open ColdAtoms.BBGKY ColdAtoms.HartreeProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h : Matrix ι ι ℂ}

omit [DecidableEq ι] in
/-- The Hartree energy expectation `⟨φ, (h + W_φ) φ⟩` is real. -/
lemma im_sum_conj_mul_hartreeRHS (hH : h.IsHermitian) (V : ι → ι → ℝ) (φ : ι → ℂ) :
    (∑ x, conj (φ x) * hartreeRHS h V φ x).im = 0 := by
  have hA : conj (∑ x, conj (φ x) * h.mulVec φ x) = ∑ x, conj (φ x) * h.mulVec φ x := by
    simp only [map_sum, map_mul, Complex.conj_conj, Matrix.mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [show conj (h x y) = h y x from hH.apply y x]
    ring
  have hsplit : ∑ x, conj (φ x) * hartreeRHS h V φ x = ∑ x, conj (φ x) * h.mulVec φ x +
      ∑ x, ((meanField V φ x * Complex.normSq (φ x) : ℝ) : ℂ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [hartreeRHS]
    push_cast
    rw [← Complex.mul_conj]
    ring
  rw [hsplit, Complex.add_im, Complex.conj_eq_iff_im.mp hA, ← Complex.ofReal_sum,
    Complex.ofReal_im, add_zero]

omit [DecidableEq ι] in
/-- The Hartree flow conserves the particle number `Σₓ |φ(x)|²`. -/
lemma hasDerivAt_mass (hH : h.IsHermitian) (V : ι → ι → ℝ) {φ : ℝ → ι → ℂ} {t : ℝ}
    (hφ : ∀ x, HasDerivAt (fun s => φ s x) (-Complex.I * hartreeRHS h V (φ t) x) t) :
    HasDerivAt (fun s => ∑ x, ‖φ s x‖ ^ 2) 0 t := by
  refine (HasDerivAt.fun_sum fun x _ => (hφ x).norm_sq).congr_deriv ?_
  have h0 := im_sum_conj_mul_hartreeRHS hH V (φ t)
  rw [Complex.im_sum] at h0
  rw [← mul_sum, mul_eq_zero]
  right
  rw [← h0]
  refine sum_congr rfl fun x _ => ?_
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

omit [DecidableEq ι] in
/-- The Hartree flow keeps the particle number at its initial value. -/
lemma mass_eq (hH : h.IsHermitian) (V : ι → ι → ℝ) {φ : ℝ → ι → ℂ}
    (hφ : ∀ t x, HasDerivAt (fun s => φ s x) (-Complex.I * hartreeRHS h V (φ t) x) t) (t : ℝ) :
    ∑ x, ‖φ t x‖ ^ 2 = ∑ x, ‖φ 0 x‖ ^ 2 :=
  is_const_of_deriv_eq_zero (fun s => (hasDerivAt_mass hH V (hφ s)).differentiableAt)
    (fun s => (hasDerivAt_mass hH V (hφ s)).deriv) t 0

/-- The Hilbert–Schmidt norm of `|ψ⟩⟨ψ|` is `‖ψ‖²`. -/
lemma frobenius_norm_rankOne (ψ : ι → ℂ) : ‖rankOne ψ‖ = ∑ x, ‖ψ x‖ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq, sq, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [rankOne, Matrix.of_apply, norm_mul, norm_star, mul_pow]

omit [DecidableEq ι] in
/-- The squared norm of `φ^{⊗k}` is the `k`-th power of the squared norm of `φ`. -/
lemma sum_norm_sq_productVec (φ : ι → ℂ) (k : ℕ) :
    ∑ x, ‖productVec φ k x‖ ^ 2 = (∑ u, ‖φ u‖ ^ 2) ^ k := by
  rw [Fintype.sum_pow]
  refine sum_congr rfl fun x _ => ?_
  rw [productVec, norm_prod, ← Finset.prod_pow]

end Hartree

/-!
## G. Uniqueness of factorized solutions
-/

section Uniqueness

open ColdAtoms.BBGKY ColdAtoms.HartreeProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h : Matrix ι ι ℂ}

private lemma norm_le_of_sum_le {k : ℕ} {A : Matrix (Fin k → ι) (Fin k → ι) ℂ} {M R : ℝ}
    (hA : ∑ x, ∑ y, ‖A x y‖ ^ 2 ≤ (M * R ^ k) ^ 2) (n₀ : ℝ) :
    ‖A‖ ≤ max |M| 1 * max |R| n₀ ^ k := by
  have h1 : ‖A‖ ≤ |M| * |R| ^ k := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [frobenius_norm_sq, ← abs_pow, ← abs_mul, sq_abs]
    exact hA
  exact h1.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (abs_nonneg _)
    (le_max_left _ _) k) (by positivity) (by positivity))

/-- **Factorized solutions of the Hartree hierarchy are unique.** Let `φ` solve the Hartree
equation `i φ' = hφ + (Σᵤ V(·,u)|φ(u)|²) φ` on a finite mode space. A continuous family of
`k`-particle kernels that solves the Hartree hierarchy on `[0, T]`, grows at most geometrically
in `k` in Hilbert–Schmidt norm and starts from `|φ(0)⟩⟨φ(0)|^{⊗k}` stays equal to the Hartree
product `|φ(t)⟩⟨φ(t)|^{⊗k}` at every level and every time. -/
lemma hierarchy_eq_hartreeProduct (hH : h.IsHermitian) (V : ι → ι → ℝ) {φ : ℝ → ι → ℂ}
    (hφ : ∀ t x, HasDerivAt (fun s => φ s x) (-Complex.I * hartreeRHS h V (φ t) x) t)
    {γ : ∀ k, ℝ → Matrix (Fin k → ι) (Fin k → ι) ℂ} {T M R : ℝ}
    (hcont : ∀ k x y, ContinuousOn (fun t => γ k t x y) (Icc 0 T))
    (hderiv : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x y, HasDerivAt (fun s => γ k s x y)
      (-Complex.I * hierarchyRHS h V (γ k t) (γ (k + 1) t) x y) t)
    (hsize : ∀ k, ∀ t ∈ Icc 0 T, ∑ x, ∑ y, ‖γ k t x y‖ ^ 2 ≤ (M * R ^ k) ^ 2)
    (hinit : ∀ k, γ k 0 = rankOne (productVec (φ 0) k)) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ k t = rankOne (productVec (φ t) k) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hρ (k : ℕ) (s : ℝ) (x y : Fin k → ι) : HasDerivAt
      (fun r => rankOne (productVec (φ r) k) x y) (-Complex.I * hierarchyRHS h V
        (rankOne (productVec (φ s) k)) (rankOne (productVec (φ s) (k + 1))) x y) s :=
    hasDerivAt_rankOne_productVec hH V (hφ s) k x y
  have hsolγ := isSolutionOn_interaction (hH := hH) hT hcont hderiv
  have hsolρ := isSolutionOn_interaction (hH := hH) (γ := fun k s => rankOne (productVec (φ s) k))
    hT (fun k x y => (continuous_iff_continuousAt.mpr fun s =>
      (hρ k s x y).continuousAt).continuousOn) (fun k s _ x y => hρ k s x y)
  set n₀ := ∑ u, ‖φ 0 u‖ ^ 2
  set v := ∑ x, ∑ u, |V x u|
  have hv (x u : ι) : |V x u| ≤ v :=
    (single_le_sum (f := fun u => |V x u|) (fun _ _ => abs_nonneg _) (Finset.mem_univ u)).trans
      (single_le_sum (f := fun x => ∑ u, |V x u|) (fun _ _ => by positivity) (Finset.mem_univ x))
  have hρsize (k : ℕ) (s : ℝ) : ‖interaction hH k s (rankOne (productVec (φ s) k))‖ ≤
      max |M| 1 * max |R| n₀ ^ k := by
    rw [norm_interaction, frobenius_norm_rankOne, sum_norm_sq_productVec, mass_eq hH V hφ s,
      ← one_mul (n₀ ^ k)]
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k)
      (by positivity) (by positivity)
  have heq := BoundedHierarchy.unique_on hsolγ hsolρ (C := 2 * v * √(Fintype.card ι))
    (by positivity) (by positivity) (by positivity)
    (fun k s _ => norm_collisionMap_le hH V (by positivity) hv k s)
    (fun k s hs => by rw [norm_interaction]; exact norm_le_of_sum_le (hsize k s hs) n₀)
    (fun k s _ => hρsize k s) (fun k => by simp only [hinit]) k ht
  have := congrArg (fun A => freeProp hH k t * A * (freeProp hH k t)ᴴ) heq
  simpa only [freeProp_mul_interaction] using this

end Uniqueness

end ColdAtoms.HartreeUniqueness
