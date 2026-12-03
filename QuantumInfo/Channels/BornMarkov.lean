/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import QuantumInfo.Channels.DaviesGenerator
public import QuantumInfo.Channels.WeakCoupling
public import Mathlib.Analysis.Matrix.Normed

/-!
# The Born–Markov limit

The Born master equation of a finite-dimensional system weakly coupled to a bath converges, on the
van Hove time scale, to the Davies semigroup.

## i. Overview

Let a system with Hamiltonian `H = diag E` be coupled through Hermitian operators `S_α` to a bath,
`H_I = Σ_α S_α ⊗ B_α`, and write `h_{αβ}(u) = Tr(ρ_B B_α(u) B_β(0))` for the bath correlation
functions. In the interaction picture the second-order (Born) master equation reads
`x'(t) = κ² ∫_0^t L(t, s) x(s) ds` with
`L(t, s) ρ = Σ_{αβ} h_{αβ}(t - s) [S_β(s) ρ S_α(t) - S_α(t) S_β(s) ρ] + h.c.`, where
`S(t) = e^{iHt} S e^{-iHt}`.

Splitting `S_α(t) = Σ_ω e^{-iωt} A_α(ω)` by Bohr frequencies turns `L(t, s)` into
`Σ_{ω, ω'} e^{i(ω - ω')t} K_{ω ω'}(t - s)`. This is the setting of
`WeakCoupling.tendstoUniformlyOn_weakCoupling`, so at `t = τ / κ²` the solution converges to
`e^{τ K♮}`, where `K♮ = Σ_ω ∫_0^∞ K_{ω ω}` keeps only the non-oscillating terms. With the
one-sided Fourier transform `Γ_{αβ}(ω) = ∫_0^∞ e^{iωu} h_{αβ}(u) du`, this secular generator is the
Davies generator with rate matrices `γ(ω) = Γ(ω) + Γ(ω)ᴴ` and Lamb-shift matrices
`σ(ω) = (Γ(ω) - Γ(ω)ᴴ) / 2i`. When every `γ(ω)` is positive semidefinite (as it is for a
stationary bath state) the limit semigroup consists of quantum channels.

States are handled as arrays `d → d → ℂ`, which carry the sup norm; `MatrixMap.toPi` transports
matrix maps to operators on arrays.

## ii. Key results

- `MatrixMap.exp_toPi_apply` : the operator exponential on arrays is the semigroup `e^{tL}`.
- `MatrixMap.bornIntegrand_eq` : the Born integrand splits into phases and memory kernels.
- `MatrixMap.secularGenerator_born` : the secular generator is a Davies generator.
- `MatrixMap.tendstoUniformlyOn_bornMarkov` : the Born–Markov limit.
- `MatrixMap.bornMarkov_evolution` : the limit semigroup consists of quantum channels.

## iii. Table of contents

- A. Matrix maps acting on arrays
- B. Bohr frequencies and the interaction picture
- C. The Born kernel
- D. The secular generator is a Davies generator
- E. The Born–Markov limit

## iv. References

- E. B. Davies, *Markovian master equations*, Commun. Math. Phys. 39, 91 (1974).
  https://doi.org/10.1007/BF01608389
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems*, Oxford University Press
  (2002), §3.3.
- H. Spohn, *Kinetic equations from Hamiltonian dynamics: Markovian limits*, Rev. Mod. Phys. 52,
  569 (1980). https://doi.org/10.1103/RevModPhys.52.569
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix Filter Topology Set MeasureTheory

namespace MatrixMap

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ## A. Matrix maps acting on arrays -/

/-- A matrix map acting on arrays `d → d → ℂ`, which carry the sup norm. -/
noncomputable def toPi : MatrixMap d d ℂ →ₗ[ℂ] (d → d → ℂ) →L[ℂ] (d → d → ℂ) where
  toFun L := LinearMap.toContinuousLinearMap
    ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ L ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)
  map_add' L M := by ext; simp
  map_smul' c L := by ext; simp

omit [DecidableEq d] in
@[simp]
lemma toPi_apply (L : MatrixMap d d ℂ) (x : d → d → ℂ) :
    toPi L x = Matrix.of.symm (L (Matrix.of x)) := rfl

section Derivative

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The orbit `t ↦ e^{tL} ρ`, as arrays, solves `x' = L x`. -/
lemma hasDerivAt_evolution_toPi (L : MatrixMap d d ℂ) (x₀ : d → d → ℂ) (t : ℝ) :
    HasDerivAt (fun s => Matrix.of.symm (evolution L s (Matrix.of x₀)))
      (toPi L (Matrix.of.symm (evolution L t (Matrix.of x₀)))) t := by
  let Ψ : Matrix (d × d) (d × d) ℂ →L[ℝ] (d → d → ℂ) := LinearMap.toContinuousLinearMap
    ((((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ LinearMap.applyₗ (Matrix.of x₀)) ∘ₗ
      (toMatrix : MatrixMap d d ℂ ≃ₗ[ℂ] _).symm.toLinearMap).restrictScalars ℝ)
  have h := Ψ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (toMatrix L) t)
  refine h.congr_deriv ?_
  change Matrix.of.symm ((toMatrix.symm (toMatrix L * NormedSpace.exp (t • toMatrix L)) :
    MatrixMap d d ℂ) (Matrix.of x₀)) = _
  rw [toMatrix_symm_mul, LinearEquiv.symm_apply_apply]
  rfl

end Derivative

/-- The semigroup `e^{tL}` agrees with the exponential of `t L` acting on arrays. -/
lemma exp_toPi_apply (L : MatrixMap d d ℂ) (x₀ : d → d → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    NormedSpace.exp ((t : ℂ) • toPi L) x₀ = Matrix.of.symm (evolution L t (Matrix.of x₀)) := by
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := t)
    (f := fun s => NormedSpace.exp ((s : ℂ) • toPi L) x₀ -
      Matrix.of.symm (evolution L s (Matrix.of x₀)))
    (f' := fun s => toPi L (NormedSpace.exp ((s : ℂ) • toPi L) x₀ -
      Matrix.of.symm (evolution L s (Matrix.of x₀)))) (K := ‖toPi L‖) ?_ ?_ ?_ ?_ t ⟨ht, le_rfl⟩
  · exact sub_eq_zero.mp h
  · exact fun s _ => ((WeakCoupling.hasDerivAt_exp_apply _ x₀ s).sub
      (hasDerivAt_evolution_toPi L x₀ s)).continuousAt.continuousWithinAt
  · intro s _
    refine (((WeakCoupling.hasDerivAt_exp_apply _ x₀ s).sub
      (hasDerivAt_evolution_toPi L x₀ s)).congr_deriv ?_).hasDerivWithinAt
    rw [map_sub]
  · simp only [Complex.ofReal_zero, evolution_zero]
    rw [show (0 : ℂ) • toPi L = 0 by ext; simp, NormedSpace.exp_zero]
    simp
  · exact fun s _ => (toPi L).le_opNorm _

/-! ## B. Bohr frequencies and the interaction picture -/

open WeakCoupling (phase)

lemma phase_mul_phase {a b c e x y z w : ℝ} (h : a * x + b * y = c * z + e * w) :
    phase a x * phase b y = phase c z * phase e w := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, h]

/-- The Bohr frequencies `E_j - E_i` of a Hamiltonian with energies `E`. -/
noncomputable def bohrFreqs (E : d → ℝ) : Finset ℝ :=
  Finset.univ.image fun p : d × d => E p.2 - E p.1

/-- The part `A(ω)` of `S` that lowers the energy by `ω`. -/
noncomputable def bohrPart (E : d → ℝ) (S : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  Matrix.of fun i j => if E j - E i = ω then S i j else 0

/-- The interaction-picture operator `e^{iHt} S e^{-iHt}` for `H = diag E`. -/
noncomputable def interaction (E : d → ℝ) (S : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  Matrix.of fun i j => phase (E i - E j) t * S i j

omit [DecidableEq d] in
lemma mem_bohrFreqs (E : d → ℝ) (i j : d) : E j - E i ∈ bohrFreqs E :=
  Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩

omit [DecidableEq d] in
/-- `S(t) = Σ_ω e^{-iωt} A(ω)`. -/
lemma interaction_eq_sum (E : d → ℝ) (S : Matrix d d ℂ) (t : ℝ) :
    interaction E S t = ∑ ω : bohrFreqs E, phase (-ω) t • bohrPart E S ω := by
  refine Matrix.ext fun i j => ?_
  simp only [interaction, bohrPart, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_coe_sort (bohrFreqs E)
    (fun ω => phase (-ω) t * if E j - E i = ω then S i j else 0)]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq (bohrFreqs E) (E j - E i), ite_eq_left (mem_bohrFreqs E i j), neg_sub]

omit [DecidableEq d] in
/-- `S(t) = Σ_ω e^{iωt} A(ω)ᴴ` for Hermitian `S`. -/
lemma interaction_eq_sum_conj (E : d → ℝ) {S : Matrix d d ℂ} (hS : S.IsHermitian) (t : ℝ) :
    interaction E S t = ∑ ω : bohrFreqs E, phase ω t • (bohrPart E S ω)ᴴ := by
  refine Matrix.ext fun i j => ?_
  simp only [interaction, bohrPart, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_apply]
  have h : ∀ ω : ℝ, star (if E i - E j = ω then S j i else 0) =
      if E i - E j = ω then S i j else 0 := fun ω => by
    split_ifs
    · exact hS.apply i j
    · exact star_zero _
  simp_rw [h]
  rw [Finset.sum_coe_sort (bohrFreqs E)
    (fun ω => phase ω t * if E i - E j = ω then S i j else 0)]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq (bohrFreqs E) (E i - E j), ite_eq_left (mem_bohrFreqs E j i)]

/-! ## C. The Born kernel -/

lemma sandwich_sum_left {κ : Type*} (t : Finset κ) (X : κ → Matrix d d ℂ) (Y : Matrix d d ℂ) :
    sandwich (∑ i ∈ t, X i) Y = ∑ i ∈ t, sandwich (X i) Y := by
  apply LinearMap.ext
  intro ρ
  simp [Matrix.sum_mul]

lemma sandwich_sum_right {κ : Type*} (t : Finset κ) (X : Matrix d d ℂ) (Y : κ → Matrix d d ℂ) :
    sandwich X (∑ i ∈ t, Y i) = ∑ i ∈ t, sandwich X (Y i) := by
  apply LinearMap.ext
  intro ρ
  simp [Matrix.mul_sum]

lemma sandwich_smul_left (c : ℂ) (X Y : Matrix d d ℂ) :
    sandwich (c • X) Y = c • sandwich X Y := by
  apply LinearMap.ext
  intro ρ
  simp

lemma sandwich_smul_right (c : ℂ) (X Y : Matrix d d ℂ) :
    sandwich X (c • Y) = c • sandwich X Y := by
  apply LinearMap.ext
  intro ρ
  simp

lemma sandwich_sum_smul {κ κ' : Type*} [Fintype κ] [Fintype κ'] (a : κ → ℂ)
    (X : κ → Matrix d d ℂ) (b : κ' → ℂ) (Y : κ' → Matrix d d ℂ) :
    sandwich (∑ i, a i • X i) (∑ j, b j • Y j) = ∑ i, ∑ j, (a i * b j) • sandwich (X i) (Y j) := by
  simp only [sandwich_sum_left, sandwich_sum_right, sandwich_smul_left, sandwich_smul_right,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

omit [DecidableEq d] in
lemma sum_smul_mul_sum_smul {κ κ' : Type*} [Fintype κ] [Fintype κ'] (a : κ → ℂ)
    (X : κ → Matrix d d ℂ) (b : κ' → ℂ) (Y : κ' → Matrix d d ℂ) :
    (∑ i, a i • X i) * (∑ j, b j • Y j) = ∑ i, ∑ j, (a i * b j) • (X i * Y j) := by
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

lemma sum_comm4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
  calc _ = ∑ a, ∑ c, ∑ e, ∑ b, F a b c e := Finset.sum_congr rfl fun a _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

variable {ι : Type*} [Fintype ι]

/-- The integrand of the Born master equation in the interaction picture,
`-Tr_B [H_I(t), [H_I(s), · ⊗ ρ_B]]` for `H_I = Σ_α S_α ⊗ B_α`, written with the bath correlation
functions `h_{αβ}(t - s) = Tr(ρ_B B_α(t) B_β(s))`. -/
noncomputable def bornIntegrand (E : d → ℝ) (S : ι → Matrix d d ℂ) (h : ι → ι → ℝ → ℂ)
    (t s : ℝ) : MatrixMap d d ℂ :=
  ∑ α, ∑ β, (h α β (t - s) • (sandwich (interaction E (S β) s) (interaction E (S α) t) -
      sandwich (interaction E (S α) t * interaction E (S β) s) 1) +
    star (h α β (t - s)) • (sandwich (interaction E (S α) t) (interaction E (S β) s) -
      sandwich 1 (interaction E (S β) s * interaction E (S α) t)))

/-- The Bohr-frequency differences `ω - ω'` labelling the oscillating terms. -/
def bornFreq (E : d → ℝ) (j : bohrFreqs E × bohrFreqs E) : ℝ := j.1 - j.2

/-- The memory kernel of the Born equation at the pair of Bohr frequencies `(ω, ω')`. -/
noncomputable def bornKernel (E : d → ℝ) (S : ι → Matrix d d ℂ) (h : ι → ι → ℝ → ℂ)
    (j : bohrFreqs E × bohrFreqs E) (u : ℝ) : MatrixMap d d ℂ :=
  ∑ α, ∑ β, ((h α β u * phase j.2 u) •
      (sandwich (bohrPart E (S β) j.2) (bohrPart E (S α) j.1)ᴴ -
        sandwich ((bohrPart E (S α) j.1)ᴴ * bohrPart E (S β) j.2) 1) +
    (star (h α β u) * phase (-j.1) u) •
      (sandwich (bohrPart E (S α) j.2) (bohrPart E (S β) j.1)ᴴ -
        sandwich 1 ((bohrPart E (S β) j.1)ᴴ * bohrPart E (S α) j.2)))

/-- The Born integrand splits into oscillating phases times the memory kernel. -/
lemma bornIntegrand_eq (E : d → ℝ) {S : ι → Matrix d d ℂ} (hS : ∀ α, (S α).IsHermitian)
    (h : ι → ι → ℝ → ℂ) (t s : ℝ) :
    bornIntegrand E S h t s = ∑ j, phase (bornFreq E j) t • bornKernel E S h j (t - s) := by
  have hp1 : ∀ ω ω' : ℝ, phase (-ω') s * phase ω t = phase (ω - ω') t * phase ω' (t - s) :=
    fun ω ω' => phase_mul_phase (by ring)
  have hp2 : ∀ ω ω' : ℝ, phase ω t * phase (-ω') s = phase (ω - ω') t * phase ω' (t - s) :=
    fun ω ω' => phase_mul_phase (by ring)
  have hp3 : ∀ ω ω' : ℝ, phase (-ω') t * phase ω s = phase (ω - ω') t * phase (-ω) (t - s) :=
    fun ω ω' => phase_mul_phase (by ring)
  have hp4 : ∀ ω ω' : ℝ, phase ω s * phase (-ω') t = phase (ω - ω') t * phase (-ω) (t - s) :=
    fun ω ω' => phase_mul_phase (by ring)
  have L1 : ∀ α β, sandwich (interaction E (S β) s) (interaction E (S α) t) =
      ∑ ω : bohrFreqs E, ∑ ω' : bohrFreqs E, (phase (ω - ω') t * phase ω' (t - s)) •
        sandwich (bohrPart E (S β) ω') (bohrPart E (S α) ω)ᴴ := fun α β => by
    rw [interaction_eq_sum E (S β) s, interaction_eq_sum_conj E (hS α) t, sandwich_sum_smul,
      Finset.sum_comm]
    simp only [hp1]
  have L2 : ∀ α β, sandwich (interaction E (S α) t * interaction E (S β) s) 1 =
      ∑ ω : bohrFreqs E, ∑ ω' : bohrFreqs E, (phase (ω - ω') t * phase ω' (t - s)) •
        sandwich ((bohrPart E (S α) ω)ᴴ * bohrPart E (S β) ω') 1 := fun α β => by
    rw [interaction_eq_sum_conj E (hS α) t, interaction_eq_sum E (S β) s,
      sum_smul_mul_sum_smul]
    simp only [sandwich_sum_left, sandwich_smul_left, hp2]
  have L3 : ∀ α β, sandwich (interaction E (S α) t) (interaction E (S β) s) =
      ∑ ω : bohrFreqs E, ∑ ω' : bohrFreqs E, (phase (ω - ω') t * phase (-ω) (t - s)) •
        sandwich (bohrPart E (S α) ω') (bohrPart E (S β) ω)ᴴ := fun α β => by
    rw [interaction_eq_sum E (S α) t, interaction_eq_sum_conj E (hS β) s, sandwich_sum_smul,
      Finset.sum_comm]
    simp only [hp3]
  have L4 : ∀ α β, sandwich 1 (interaction E (S β) s * interaction E (S α) t) =
      ∑ ω : bohrFreqs E, ∑ ω' : bohrFreqs E, (phase (ω - ω') t * phase (-ω) (t - s)) •
        sandwich 1 ((bohrPart E (S β) ω)ᴴ * bohrPart E (S α) ω') := fun α β => by
    rw [interaction_eq_sum_conj E (hS β) s, interaction_eq_sum E (S α) t,
      sum_smul_mul_sum_smul]
    simp only [sandwich_sum_right, sandwich_smul_right, hp4]
  rw [bornIntegrand]
  simp only [L1, L2, L3, L4, bornKernel, bornFreq, Fintype.sum_prod_type, Finset.smul_sum]
  rw [← sum_comm4]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  simp only [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
  module

/-! ## D. The secular generator is a Davies generator -/

section Davies

variable {Ω : Type*} [Fintype Ω]

/-- A Davies generator whose rate and Lamb-shift matrices are the Hermitian and anti-Hermitian
parts of one matrix `Γ(ω)`, written out term by term. -/
lemma davies_eq_sum (A : Ω → ι → Matrix d d ℂ) (Γ : Ω → Matrix ι ι ℂ) :
    davies A (fun ω => Γ ω + (Γ ω)ᴴ) (fun ω => (2 * Complex.I)⁻¹ • (Γ ω - (Γ ω)ᴴ)) =
      ∑ ω, ∑ α, ∑ β, (Γ ω α β • (sandwich (A ω β) (A ω α)ᴴ - sandwich ((A ω α)ᴴ * A ω β) 1) +
        star (Γ ω α β) • (sandwich (A ω α) (A ω β)ᴴ - sandwich 1 ((A ω β)ᴴ * A ω α))) := by
  have hc : ∀ a b : ℂ, -Complex.I * ((2 * Complex.I)⁻¹ * (a - b)) - 2⁻¹ * (a + b) = -a :=
    fun a b => by field_simp; ring
  have hK : -Complex.I • lambShift A (fun ω => (2 * Complex.I)⁻¹ • (Γ ω - (Γ ω)ᴴ)) -
      (2 : ℂ)⁻¹ • decayMatrix A (fun ω => Γ ω + (Γ ω)ᴴ) =
        -∑ ω, ∑ α, ∑ β, Γ ω α β • ((A ω α)ᴴ * A ω β) := by
    simp only [lambShift, decayMatrix, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, ← sub_smul, ← neg_smul]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, hc]
  rw [davies, hK]
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.add_apply, leftRight_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, sandwich_apply, LinearMap.sub_apply, conjTranspose_neg,
    conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.neg_mul, Matrix.mul_neg,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, add_smul, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs : ∑ ω, ∑ α, ∑ β, star (Γ ω β α) • (A ω β * ρ * (A ω α)ᴴ) =
      ∑ ω, ∑ α, ∑ β, star (Γ ω α β) • (A ω α * ρ * (A ω β)ᴴ) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hs, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
  simp only [Matrix.mul_one, Matrix.one_mul]

end Davies

lemma continuous_phase (ν : ℝ) : Continuous (phase ν) := by
  unfold phase
  fun_prop

lemma star_phase (ν t : ℝ) : star (phase ν t) = phase (-ν) t := by
  change (starRingEnd ℂ) _ = _
  rw [phase, phase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The one-sided Fourier transform `Γ_{αβ}(ω) = ∫_0^∞ e^{iωu} h_{αβ}(u) du` of the bath
correlation functions. -/
noncomputable def halfFourier (h : ι → ι → ℝ → ℂ) (ω : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun α β => ∫ u in Ioi (0 : ℝ), h α β u * phase ω u

/-- The rate matrix `γ(ω) = Γ(ω) + Γ(ω)ᴴ`. -/
noncomputable def rateMatrix (h : ι → ι → ℝ → ℂ) (ω : ℝ) : Matrix ι ι ℂ :=
  halfFourier h ω + (halfFourier h ω)ᴴ

/-- The Lamb-shift matrix `σ(ω) = (Γ(ω) - Γ(ω)ᴴ) / 2i`. -/
noncomputable def lambMatrix (h : ι → ι → ℝ → ℂ) (ω : ℝ) : Matrix ι ι ℂ :=
  (2 * Complex.I)⁻¹ • (halfFourier h ω - (halfFourier h ω)ᴴ)

omit [Fintype ι] in
lemma isHermitian_lambMatrix (h : ι → ι → ℝ → ℂ) (ω : ℝ) : (lambMatrix h ω).IsHermitian := by
  have h2 : star ((2 * Complex.I)⁻¹) = -(2 * Complex.I)⁻¹ := by
    simp [star_inv₀]
  unfold IsHermitian lambMatrix
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, h2, neg_smul,
    ← smul_neg, neg_sub]

/-- The coupling operators split by Bohr frequency, `A_α(ω)`. -/
noncomputable def bohrOps (E : d → ℝ) (S : ι → Matrix d d ℂ) (ω : bohrFreqs E) (α : ι) :
    Matrix d d ℂ :=
  bohrPart E (S α) ω

lemma integrableOn_mul_phase {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) (ω : ℝ) :
    IntegrableOn (fun u => f u * phase ω u) (Ioi 0) :=
  Integrable.mono hf (hf.aestronglyMeasurable.mul (continuous_phase ω).aestronglyMeasurable)
    (ae_of_all _ fun u => by simp [WeakCoupling.norm_phase])

lemma integrableOn_star_mul_phase {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) (ω : ℝ) :
    IntegrableOn (fun u => star (f u) * phase ω u) (Ioi 0) :=
  Integrable.mono hf (hf.aestronglyMeasurable.star.mul (continuous_phase ω).aestronglyMeasurable)
    (ae_of_all _ fun u => by simp [WeakCoupling.norm_phase])

/-- The Born kernels are integrable when the correlation functions are. -/
lemma integrableOn_bornKernel (E : d → ℝ) (S : ι → Matrix d d ℂ) {h : ι → ι → ℝ → ℂ}
    (hh : ∀ α β, IntegrableOn (h α β) (Ioi 0)) (j : bohrFreqs E × bohrFreqs E) :
    IntegrableOn (fun u => toPi (bornKernel E S h j u)) (Ioi 0) := by
  have hsum : ∀ {f : ι → ι → ℝ → (d → d → ℂ) →L[ℂ] (d → d → ℂ)},
      (∀ α β, IntegrableOn (f α β) (Ioi 0)) → IntegrableOn (fun u => ∑ α, ∑ β, f α β u) (Ioi 0) :=
    fun hf => integrable_finsetSum (ε' := (d → d → ℂ) →L[ℂ] (d → d → ℂ)) _ fun α _ =>
      integrable_finsetSum (ε' := (d → d → ℂ) →L[ℂ] (d → d → ℂ)) _ fun β _ => hf α β
  simp only [bornKernel, map_sum, map_add, map_smul]
  refine hsum fun α β => ?_
  have p1 := (integrableOn_mul_phase (hh α β) j.2).smul_const
    (toPi (sandwich (bohrPart E (S β) j.2) (bohrPart E (S α) j.1)ᴴ -
        sandwich ((bohrPart E (S α) j.1)ᴴ * bohrPart E (S β) j.2) 1))
  have p2 := (integrableOn_star_mul_phase (hh α β) (-j.1)).smul_const
    (toPi (sandwich (bohrPart E (S α) j.2) (bohrPart E (S β) j.1)ᴴ -
        sandwich 1 ((bohrPart E (S β) j.1)ᴴ * bohrPart E (S α) j.2)))
  exact p1.add p2

/-- The time integral of the Born kernel at a pair of equal Bohr frequencies. -/
lemma kernelIntegral_bornKernel (E : d → ℝ) (S : ι → Matrix d d ℂ) {h : ι → ι → ℝ → ℂ}
    (hh : ∀ α β, IntegrableOn (h α β) (Ioi 0)) (ω : bohrFreqs E) :
    WeakCoupling.kernelIntegral (fun u => toPi (bornKernel E S h (ω, ω) u)) =
      toPi (∑ α, ∑ β, (halfFourier h ω α β •
          (sandwich (bohrOps E S ω β) (bohrOps E S ω α)ᴴ -
            sandwich ((bohrOps E S ω α)ᴴ * bohrOps E S ω β) 1) +
        star (halfFourier h ω α β) • (sandwich (bohrOps E S ω α) (bohrOps E S ω β)ᴴ -
          sandwich 1 ((bohrOps E S ω β)ᴴ * bohrOps E S ω α)))) := by
  have h1 := fun α β => (integrableOn_mul_phase (hh α β) ω).smul_const
    (toPi (sandwich (bohrOps E S ω β) (bohrOps E S ω α)ᴴ -
      sandwich ((bohrOps E S ω α)ᴴ * bohrOps E S ω β) 1))
  have h2 := fun α β => (integrableOn_star_mul_phase (hh α β) (-ω)).smul_const
    (toPi (sandwich (bohrOps E S ω α) (bohrOps E S ω β)ᴴ -
      sandwich 1 ((bohrOps E S ω β)ᴴ * bohrOps E S ω α)))
  have hconj : ∀ α β, ∫ u in Ioi (0 : ℝ), star (h α β u) * phase (-ω) u =
      star (halfFourier h ω α β) := fun α β => by
    have : ∀ u, star (h α β u) * phase (-(ω : ℝ)) u = (starRingEnd ℂ) (h α β u * phase ω u) :=
      fun u => by rw [← star_phase, map_mul]; rfl
    simp_rw [this]
    rw [integral_conj]
    rfl
  simp only [WeakCoupling.kernelIntegral, bornKernel, map_sum, map_add, map_smul]
  refine (integral_finsetSum _ fun α _ =>
    integrable_finsetSum (ε' := (d → d → ℂ) →L[ℂ] (d → d → ℂ)) _ fun β _ =>
    (h1 α β).add (h2 α β)).trans (Finset.sum_congr rfl fun α _ => ?_)
  refine (integral_finsetSum _ fun β _ => (h1 α β).add (h2 α β)).trans
    (Finset.sum_congr rfl fun β _ => ?_)
  simp only [Pi.add_apply]
  rw [integral_add (h1 α β) (h2 α β), integral_smul_const, integral_smul_const, hconj]
  rfl

/-- **The secular generator of the Born equation is a Davies generator**, with rate matrices
`γ(ω) = Γ(ω) + Γ(ω)ᴴ` and Lamb-shift matrices `σ(ω) = (Γ(ω) - Γ(ω)ᴴ) / 2i`. -/
lemma secularGenerator_born (E : d → ℝ) (S : ι → Matrix d d ℂ) {h : ι → ι → ℝ → ℂ}
    (hh : ∀ α β, IntegrableOn (h α β) (Ioi 0)) :
    WeakCoupling.secularGenerator (bornFreq E) (fun j u => toPi (bornKernel E S h j u)) =
      toPi (davies (bohrOps E S) (fun ω => rateMatrix h ω) (fun ω => lambMatrix h ω)) := by
  rw [show davies (bohrOps E S) (fun ω : bohrFreqs E => rateMatrix h ω)
      (fun ω => lambMatrix h ω) = davies (bohrOps E S)
        (fun ω => halfFourier h ω + (halfFourier h ω)ᴴ)
        (fun ω => (2 * Complex.I)⁻¹ • (halfFourier h ω - (halfFourier h ω)ᴴ)) from rfl,
    davies_eq_sum, map_sum]
  simp only [WeakCoupling.secularGenerator, Fintype.sum_prod_type, bornFreq, sub_eq_zero,
    Subtype.val_inj]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), kernelIntegral_bornKernel E S hh ω]

lemma intervalIntegrable_apply_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℝ → F →L[ℂ] F} (hg : IntegrableOn g (Ioi 0)) {X : ℝ → F} {t : ℝ} (ht : 0 ≤ t)
    (hX : ContinuousOn X (Icc 0 t)) :
    IntervalIntegrable (fun s => g (t - s) (X s)) volume 0 t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  have hg' : IntervalIntegrable (fun s => g (t - s)) volume 0 t := by
    have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      (hg.mono_set Ioc_subset_Ioi_self)).comp_sub_left t
    simpa using this.symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hg' ⊢
  refine Integrable.mono' (hg'.norm.mul_const C) ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      hg'.aestronglyMeasurable
      ((hX.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_)
    exact (g (t - u)).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_left (hC _ (Ioc_subset_Icc_self hu)) (norm_nonneg _))

/-! ## E. The Born–Markov limit -/

/-- **The Born–Markov (weak-coupling) limit.** Let a system with energies `E` be coupled through
Hermitian operators `S_α` to a bath with integrable correlation functions `h_{αβ}`, and let `x_κ`
solve the Born master equation `x' = κ² ∫_0^t L(t, s) x(s) ds` in the interaction picture. Then
at the rescaled time `t = τ / κ²` the solution converges, uniformly for `τ ∈ [0, T]`, to the
Davies semigroup `e^{τ L_D} ρ₀`, whose rate and Lamb-shift matrices are the Hermitian and
anti-Hermitian parts of the one-sided Fourier transform of the correlation functions at the Bohr
frequencies. -/
theorem tendstoUniformlyOn_bornMarkov (E : d → ℝ) {S : ι → Matrix d d ℂ}
    (hS : ∀ α, (S α).IsHermitian) {h : ι → ι → ℝ → ℂ}
    (hh : ∀ α β, IntegrableOn (h α β) (Ioi 0)) {x : ℝ → ℝ → d → d → ℂ} {x₀ : d → d → ℂ}
    (hx0 : ∀ κ ≠ 0, x κ 0 = x₀)
    (hx : ∀ κ ≠ 0, ∀ t ≥ 0, HasDerivWithinAt (x κ)
      ((κ ^ 2 : ℂ) • ∫ s in (0 : ℝ)..t, toPi (bornIntegrand E S h t s) (x κ s)) (Ici 0) t)
    (T : ℝ) :
    TendstoUniformlyOn (fun κ τ => x κ (τ / κ ^ 2))
      (fun τ => Matrix.of.symm (evolution (davies (bohrOps E S) (fun ω => rateMatrix h ω)
        (fun ω => lambMatrix h ω)) τ (Matrix.of x₀))) (𝓝[≠] 0) (Icc 0 T) := by
  have key := WeakCoupling.tendstoUniformlyOn_weakCoupling (ν := bornFreq E)
    (G := fun j u => toPi (bornKernel E S h j u)) (integrableOn_bornKernel E S hh) hx0 ?_ T
  · rw [secularGenerator_born E S hh] at key
    exact key.congr_right fun τ hτ => exp_toPi_apply _ _ hτ.1
  · intro κ hκ t ht
    refine (hx κ hκ t ht).congr_deriv ?_
    have hX : ContinuousOn (x κ) (Icc 0 t) := fun s hs =>
      (hx κ hκ s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
    have hI : ∀ j, IntervalIntegrable (fun s => toPi (bornKernel E S h j (t - s)) (x κ s))
        volume 0 t := fun j => intervalIntegrable_apply_sub (integrableOn_bornKernel E S hh j) ht hX
    unfold WeakCoupling.bornTerm
    congr 1
    simp only [bornIntegrand_eq E hS, map_sum, map_smul, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    refine (intervalIntegral.integral_finsetSum fun j _ =>
      (hI j).smul (phase (bornFreq E j) t)).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact intervalIntegral.integral_smul (phase (bornFreq E j) t)
      (fun s => toPi (bornKernel E S h j (t - s)) (x κ s))

/-- **The Born–Markov semigroup consists of quantum channels** when the rate matrices `γ(ω)` at
the Bohr frequencies are positive semidefinite. -/
theorem bornMarkov_evolution (E : d → ℝ) (S : ι → Matrix d d ℂ) {h : ι → ι → ℝ → ℂ}
    (hγ : ∀ ω ∈ bohrFreqs E, (rateMatrix h ω).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (evolution (davies (bohrOps E S) (fun ω => rateMatrix h ω) (fun ω => lambMatrix h ω))
      t).IsCompletelyPositive ∧
    (evolution (davies (bohrOps E S) (fun ω => rateMatrix h ω) (fun ω => lambMatrix h ω))
      t).IsTracePreserving :=
  davies_evolution _ (fun ω : bohrFreqs E => hγ ω ω.2)
    (fun ω : bohrFreqs E => isHermitian_lambMatrix h ω) ht

end MatrixMap
