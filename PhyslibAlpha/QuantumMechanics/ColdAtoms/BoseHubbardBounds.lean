/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PhyslibAlpha.QuantumMechanics.ColdAtoms.BoseHubbardMeanField

/-!
# Lattice-size-uniform bounds on the Bose–Hubbard ground energy

Rigorous many-body bounds that bracket the ground energy per site on every finite lattice.

## i. Overview

We build the many-body Bose–Hubbard Hamiltonian on an arbitrary finite graph, with at most `N`
bosons per site, as a matrix on occupation configurations. Its hopping term is the sum of
`b_i† b_j` over ordered pairs of neighbours, and its on-site term is the atomic energy of
`BoseHubbard.lean`. The truncated operators have the same matrix elements as the untruncated
ones between configurations with at most `N` bosons per site. This holds because `b_j` never
raises an occupation. This compression property is a remark and is not formalized.

On a `z`-regular graph the energy of a homogeneous product (Gutzwiller) state is exactly the
number of sites times the one-site mean-field functional with `J = z t`. With the
Rayleigh–Ritz principle, the lowest eigenvalue per site is therefore bounded above by that
functional, for every lattice size. On the three-level family of `BoseHubbardMeanField.lean`
the functional is `MeanField.trialEnergy`. Beyond the mean-field lobe boundary there is a
`δ > 0` that does not depend on the lattice, such that the ground energy per site is at most
the atomic Mott energy minus `δ`. This shows that the atomic product state is not variationally
optimal there. It does not show that a Mott phase is absent, because hopping fluctuations also
lower the energy of a Mott ground state.

For a lower bound, positivity of `(b_i ± b_j)† (b_i ± b_j)` gives `|Re⟨∑ b_i† b_j⟩| ≤ z ⟨∑ n_i⟩`.
Hence the Hamiltonian is bounded below by the zero-hopping Hamiltonian at chemical potential
`μ + z t`. Whenever `n` stays an atomic ground occupation at `μ + z t`, the ground energy per
site lies in `[energy U μ n - z t n, energy U μ n]` on every finite `z`-regular lattice. At
zero hopping we also prove a lattice-size-uniform Mott gap. Each occupation configuration costs
at least `min (μ - U (n-1), U n - μ)` per site that differs from uniform filling `n`.

What remains open: these results bracket the ground energy, but they do not locate the
thermodynamic Mott–superfluid critical point `t_c / U` in any dimension. Proving that the charge
gap persists at small `t > 0` uniformly in the volume needs a convergent strong-coupling
(cluster) expansion. Proving off-diagonal long-range order at large `t` is open even in the
mathematical-physics literature for this model. The accepted values of `t_c / U` are numerical
(quantum Monte Carlo) and are not formalizable at present.

## ii. Key results

- `expect_hamiltonian_prodState`: exact product-state energy as an extensive mean-field energy.
- `groundEnergy_le_gutzwiller`: variational upper bound for every finite `z`-regular lattice.
- `gutzwillerEnergy_threeLevelState`: consistency with `MeanField.trialEnergy`.
- `groundEnergy_lt_mott_of_boundary_lt`: a lattice-independent energy gain beyond the lobe.
- `re_expect_hamiltonian_ge`: operator lower bound by the atomic energy at `μ + z t`.
- `groundEnergy_mem_Icc`: two-sided bracket on the ground energy per site.
- `gap_mul_card_le_latticeEnergy_sub`: lattice-size-uniform atomic Mott gap.

## iii. Table of contents

- A. Truncated one-site operators
- B. Product operators
- C. Product-state energy
- D. The variational principle
- E. Size-uniform bounds on the ground-state energy
- F. The atomic Mott gap
- G. The three-level mean-field family

## iv. References

- M. P. A. Fisher, P. B. Weichman, G. Grinstein and D. S. Fisher, *Boson localization and the
  superfluid-insulator transition*, Phys. Rev. B 40, 546 (1989).
  https://doi.org/10.1103/PhysRevB.40.546
- D. van Oosten, P. van der Straten and H. T. C. Stoof, *Quantum phases in an optical lattice*,
  Phys. Rev. A 63, 053601 (2001). https://arxiv.org/abs/cond-mat/0011108
-/

@[expose] public noncomputable section

namespace ColdAtoms.BoseHubbard.Bounds

open Matrix Finset
open scoped ComplexOrder

/-! ## A. Truncated one-site operators -/

/-- Truncated annihilation operator on the occupations `0, …, N` of one site. -/
def ann (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun a a' => if (a : ℕ) + 1 = a' then (Real.sqrt a' : ℂ) else 0

/-- On-site interaction energy minus chemical work, as a diagonal one-site matrix. -/
def onsite (U μ : ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  diagonal fun a => (energy U μ a : ℂ)

/-- In the truncated space `b† b` is exactly the number operator. -/
lemma number_eq (N : ℕ) :
    (ann N)ᴴ * ann N = diagonal fun a : Fin (N + 1) => (((a : ℕ) : ℝ) : ℂ) := by
  refine Matrix.ext fun a a' => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, ann, diagonal_apply]
  rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | hpos
  · simp [h0]
  · rw [Finset.sum_eq_single ⟨(a : ℕ) - 1, by omega⟩]
    · have ha : (a : ℕ) - 1 + 1 = a := by omega
      by_cases h : a = a'
      · subst h
        simp only [ha, ite_true]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · have : ¬ ((a : ℕ) - 1 + 1 = a') := fun h' => h (Fin.ext (by omega))
        simp [h, this]
    · intro c _ hc
      have : ¬ ((c : ℕ) + 1 = a) := fun h' => hc (Fin.ext (by simp; omega))
      simp [this]
    · simp

/-! ## B. Product operators -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Tensor product of one-site operators, as a matrix on occupation configurations. -/
def tensorOp (A : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (ι → Fin (N + 1)) (ι → Fin (N + 1)) ℂ :=
  fun s s' => ∏ i, A i (s i) (s' i)

/-- Product operators multiply site by site. -/
lemma tensorOp_mul (A B : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    tensorOp A * tensorOp B = tensorOp (A * B) := by
  refine Matrix.ext fun s s' => ?_
  simp only [tensorOp, Matrix.mul_apply, Pi.mul_apply, Fintype.prod_sum, ← prod_mul_distrib]

omit [DecidableEq ι] in
/-- The adjoint of a product operator is the product of the adjoints. -/
lemma conjTranspose_tensorOp (A : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    (tensorOp A)ᴴ = tensorOp fun i => (A i)ᴴ := by
  refine Matrix.ext fun s s' => ?_
  simp [tensorOp, conjTranspose_apply, star_prod]

omit [DecidableEq ι] in
/-- The product of identities is the identity. -/
lemma tensorOp_one : tensorOp (fun _ : ι => (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) = 1 := by
  refine Matrix.ext fun s s' => ?_
  simp only [tensorOp, Matrix.one_apply, Fintype.prod_boole, funext_iff]

/-- The one-site operator `A` acting on site `i` of the lattice. -/
def siteOp (i : ι) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (ι → Fin (N + 1)) (ι → Fin (N + 1)) ℂ :=
  tensorOp (Function.update 1 i A)

/-- Embedding at one site commutes with taking adjoints. -/
lemma conjTranspose_siteOp (i : ι) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    (siteOp i A)ᴴ = siteOp i Aᴴ := by
  rw [siteOp, siteOp, conjTranspose_tensorOp]
  congr 1
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

/-- Operators at the same site multiply as one-site operators. -/
lemma siteOp_mul_siteOp (i : ι) (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  rw [siteOp, siteOp, siteOp, tensorOp_mul]
  congr 1
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

/-- Two different sites carry independent factors of a tensor product. -/
lemma siteOp_mul_siteOp_of_ne {i j : ι} (hij : i ≠ j) (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    siteOp i A * siteOp j B = tensorOp (Function.update (Function.update 1 i A) j B) := by
  rw [siteOp, siteOp, tensorOp_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst hi; simp [hij]
  · by_cases hj : k = j
    · subst hj; simp [hi]
    · simp [hi, hj]

/-- An operator diagonal in the occupation of one site is diagonal in the configuration basis. -/
lemma siteOp_diagonal (i : ι) (f : Fin (N + 1) → ℂ) :
    siteOp i (diagonal f) = diagonal fun s : ι → Fin (N + 1) => f (s i) := by
  refine Matrix.ext fun s s' => ?_
  by_cases h : s = s'
  · subst h
    rw [diagonal_apply_eq, siteOp, tensorOp, Fintype.prod_eq_single i fun k hk => by simp [hk]]
    simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h, siteOp, tensorOp]
    refine prod_eq_zero (mem_univ k) ?_
    by_cases hki : k = i
    · subst hki; simp [hk]
    · simp [hki, hk]

/-- Product (Gutzwiller) state with the same local amplitudes `φ` on every site. -/
def prodState (φ : Fin (N + 1) → ℂ) : (ι → Fin (N + 1)) → ℂ := fun s => ∏ i, φ (s i)

/-- Product states factorize the expectation of every product operator. -/
lemma expect_tensorOp (A : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (φ : Fin (N + 1) → ℂ) :
    star (prodState φ) ⬝ᵥ (tensorOp A *ᵥ prodState φ) = ∏ i, star φ ⬝ᵥ (A i *ᵥ φ) := by
  simp only [dotProduct, mulVec, prodState, tensorOp, Pi.star_apply, star_prod, mul_sum,
    Fintype.prod_sum, ← prod_mul_distrib]

end Product

/-! ## C. Product-state energy -/

section Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The expectation `⟨v, M v⟩`, linear in the matrix `M`. -/
def expect {σ : Type*} [Fintype σ] (v : σ → ℂ) : Matrix σ σ ℂ →ₗ[ℂ] ℂ where
  toFun M := star v ⬝ᵥ (M *ᵥ v)
  map_add' M M' := by simp [add_mulVec, dotProduct_add]
  map_smul' c M := by simp [smul_mulVec, dotProduct_smul]

/-- The expectation of an adjoint is the complex conjugate. -/
lemma expect_conjTranspose {σ : Type*} [Fintype σ] (v : σ → ℂ) (M : Matrix σ σ ℂ) :
    expect v Mᴴ = star (expect v M) := by
  simp only [expect, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, mulVec, conjTranspose_apply,
    star_sum, star_mul', Pi.star_apply, star_star, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Expectation of a real diagonal matrix in terms of occupation probabilities. -/
lemma expect_diagonal {σ : Type*} [Fintype σ] [DecidableEq σ] (v : σ → ℂ) (f : σ → ℝ) :
    expect v (diagonal fun a => (f a : ℂ)) = ((∑ a, ‖v a‖ ^ 2 * f a : ℝ) : ℂ) := by
  simp only [expect, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, mulVec_diagonal, Pi.star_apply]
  push_cast
  refine sum_congr rfl fun a _ => ?_
  rw [← Complex.conj_mul', Complex.star_def]
  ring

/-- A product of normalized local factors where only site `i` is nontrivial. -/
private lemma prod_update_one {g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ → ℂ} (h1 : g 1 = 1)
    (i : ι) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    ∏ k, g (Function.update (1 : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i A k) = g A := by
  rw [Fintype.prod_eq_single i fun k hk => by simp [hk, h1]]
  simp

private lemma prod_update_two {g : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ → ℂ} (h1 : g 1 = 1)
    {i j : ι} (hij : i ≠ j) (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    ∏ k, g (Function.update
      (Function.update (1 : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i A) j B k) = g A * g B := by
  rw [prod_eq_mul i j hij (fun k _ hk => by simp [hk.1, hk.2, h1]) (by simp) (by simp)]
  simp [hij]

/-- In a normalized product state a one-site operator has its one-site expectation. -/
lemma expect_siteOp {φ : Fin (N + 1) → ℂ} (hφ : star φ ⬝ᵥ φ = 1) (i : ι)
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    expect (prodState φ) (siteOp i A) = expect φ A := by
  simp only [expect, LinearMap.coe_mk, AddHom.coe_mk, siteOp, expect_tensorOp]
  exact prod_update_one (g := fun M => star φ ⬝ᵥ (M *ᵥ φ)) (by simpa only [one_mulVec] using hφ) i A

/-- In a normalized product state the hopping correlator factorizes as `conj ⟨b⟩ ⟨b⟩`. -/
lemma expect_hop {φ : Fin (N + 1) → ℂ} (hφ : star φ ⬝ᵥ φ = 1) {i j : ι} (hij : i ≠ j)
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    expect (prodState φ) ((siteOp i A)ᴴ * siteOp j A) = ((‖expect φ A‖ ^ 2 : ℝ) : ℂ) := by
  rw [conjTranspose_siteOp, siteOp_mul_siteOp_of_ne hij]
  simp only [expect, LinearMap.coe_mk, AddHom.coe_mk, expect_tensorOp]
  rw [prod_update_two (g := fun M => star φ ⬝ᵥ (M *ᵥ φ)) (by simpa only [one_mulVec] using hφ) hij]
  have h := expect_conjTranspose φ A
  simp only [expect, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [h, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- A product of normalized local states is normalized. -/
lemma expect_prodState_one {φ : Fin (N + 1) → ℂ} (hφ : star φ ⬝ᵥ φ = 1) :
    star (prodState φ : (ι → Fin (N + 1)) → ℂ) ⬝ᵥ prodState φ = 1 := by
  have h := expect_tensorOp (ι := ι) (fun _ => 1) φ
  simp only [tensorOp_one, one_mulVec, hφ, prod_const_one] at h
  exact h

variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- The hopping sum `∑ b_i† b_j` over ordered pairs of neighbouring sites. -/
def hopping (N : ℕ) : Matrix (ι → Fin (N + 1)) (ι → Fin (N + 1)) ℂ :=
  ∑ i, ∑ j, if G.Adj i j then (siteOp i (ann N))ᴴ * siteOp j (ann N) else 0

/-- The Bose–Hubbard Hamiltonian on the graph `G`, truncated at `N` bosons per site. -/
def hamiltonian (U μ t : ℝ) (N : ℕ) : Matrix (ι → Fin (N + 1)) (ι → Fin (N + 1)) ℂ :=
  ∑ i, siteOp i (onsite U μ N) - (t : ℂ) • hopping G N

omit [DecidableEq ι] in
/-- Exchanging the two sites of each ordered bond leaves a sum over bonds unchanged. -/
lemma sum_adj_swap {M : Type*} [AddCommMonoid M] (f : ι → ι → M) :
    ∑ i, ∑ j, (if G.Adj i j then f j i else 0) = ∑ i, ∑ j, if G.Adj i j then f i j else 0 := by
  rw [sum_comm]
  simp only [G.adj_comm]

omit [DecidableEq ι] in
/-- On a `z`-regular graph a site term counted once per bond is counted `z` times. -/
lemma sum_adj_left {z : ℕ} (hG : G.IsRegularOfDegree z) (f : ι → ℝ) :
    ∑ i, ∑ j, (if G.Adj i j then f i else 0) = z * ∑ i, f i := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, ← G.neighborFinset_eq_filter,
    G.card_neighborFinset_eq_degree, hG.degree_eq, nsmul_eq_mul]

/-- Per site, the product-state energy is the Gutzwiller mean-field functional. -/
def gutzwillerEnergy (U μ J : ℝ) (φ : Fin (N + 1) → ℂ) : ℝ :=
  ∑ a, ‖φ a‖ ^ 2 * energy U μ a - J * ‖expect φ (ann N)‖ ^ 2

/-- The exact energy of a homogeneous product state on a `z`-regular lattice is extensive:
it equals the number of sites times the one-site mean-field functional with `J = z t`. -/
lemma expect_hamiltonian_prodState {z : ℕ} (hG : G.IsRegularOfDegree z) (U μ t : ℝ)
    {φ : Fin (N + 1) → ℂ} (hφ : star φ ⬝ᵥ φ = 1) :
    expect (prodState φ) (hamiltonian G U μ t N) =
      ((Fintype.card ι * gutzwillerEnergy U μ (z * t) φ : ℝ) : ℂ) := by
  have hK : expect (prodState φ) (hopping G N) =
      ((z * (Fintype.card ι * ‖expect φ (ann N)‖ ^ 2) : ℝ) : ℂ) := by
    have hz := sum_adj_left G hG fun _ => ‖expect φ (ann N)‖ ^ 2
    simp only [sum_const, card_univ, nsmul_eq_mul] at hz
    rw [← hz, hopping]
    push_cast
    simp only [map_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact expect_hop hφ (G.ne_of_adj h) _
    · exact map_zero _
  simp only [hamiltonian, map_sub, map_smul, map_sum, hK, expect_siteOp hφ, onsite,
    expect_diagonal, sum_const, card_univ, nsmul_eq_mul, smul_eq_mul, gutzwillerEnergy]
  push_cast
  ring

end Energy

/-! ## D. The variational principle -/

section Variational

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] {A : Matrix σ σ ℂ}

/-- The lowest eigenvalue of a Hermitian matrix. -/
def groundEnergy (hA : A.IsHermitian) : ℝ := univ.inf' univ_nonempty hA.eigenvalues

/-- `groundEnergy` is the least point of the real spectrum. -/
lemma groundEnergy_isLeast (hA : A.IsHermitian) : IsLeast (spectrum ℝ A) (groundEnergy hA) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty hA.eigenvalues
  exact ⟨⟨i, hi.symm⟩, by rintro _ ⟨j, rfl⟩; exact inf'_le _ (mem_univ j)⟩

/-- Shifting a Hermitian matrix by its lowest eigenvalue leaves a positive semidefinite matrix. -/
lemma posSemidef_sub_groundEnergy (hA : A.IsHermitian) :
    (A - (groundEnergy hA : ℂ) • 1).PosSemidef := by
  set c := groundEnergy hA
  set U : Matrix σ σ ℂ := (hA.eigenvectorUnitary : Matrix σ σ ℂ)
  have hs : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [U] using hA.spectral_theorem
  have hUU : U * star U = 1 := mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hD : diagonal (fun i => ((hA.eigenvalues i - c : ℝ) : ℂ)) =
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) - (c : ℂ) • 1 := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hP := (PosSemidef.diagonal (d := fun i => ((hA.eigenvalues i - c : ℝ) : ℂ))
    fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (inf'_le _ (mem_univ i)))
    ).mul_mul_conjTranspose_same U
  rw [hD, ← star_eq_conjTranspose, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
    hUU, ← hs] at hP
  exact hP

/-- Rayleigh–Ritz: the lowest eigenvalue bounds every expectation from below. -/
lemma groundEnergy_mul_le (hA : A.IsHermitian) (v : σ → ℂ) :
    groundEnergy hA * (star v ⬝ᵥ v).re ≤ (expect v A).re := by
  have h := (posSemidef_sub_groundEnergy hA).re_dotProduct_nonneg v
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, RCLike.re_to_complex, Complex.sub_re, Complex.re_ofReal_mul] at h
  simp only [expect, LinearMap.coe_mk, AddHom.coe_mk]
  linarith

/-- A uniform lower bound on all expectations bounds the lowest eigenvalue from below. -/
lemma le_groundEnergy (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ v : σ → ℂ, c * (star v ⬝ᵥ v).re ≤ (expect v A).re) : c ≤ groundEnergy hA := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty hA.eigenvalues
  have hn : star ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hA.eigenvectorBasis.orthonormal.1 i]
    simp
  have := h (hA.eigenvectorBasis i)
  rw [hn, Complex.one_re, mul_one] at this
  rw [groundEnergy, hi, hA.eigenvalues_eq i]
  exact this

end Variational

/-! ## E. Size-uniform bounds on the ground-state energy -/

section Bounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- The truncated Bose–Hubbard Hamiltonian is Hermitian for real parameters. -/
lemma hamiltonian_isHermitian (U μ t : ℝ) (N : ℕ) : (hamiltonian G U μ t N).IsHermitian := by
  have hon : ∀ i : ι, (siteOp i (onsite U μ N))ᴴ = siteOp i (onsite U μ N) := fun i => by
    rw [conjTranspose_siteOp, onsite, diagonal_conjTranspose]
    congr 2
    funext a
    simp
  have hhop : (hopping G N)ᴴ = hopping G N := by
    rw [hopping, conjTranspose_sum]
    simp only [conjTranspose_sum, apply_ite conjTranspose, conjTranspose_zero, conjTranspose_mul,
      conjTranspose_conjTranspose]
    exact sum_adj_swap G fun i j => (siteOp i (ann N))ᴴ * siteOp j (ann N)
  rw [IsHermitian, hamiltonian, conjTranspose_sub, conjTranspose_sum, conjTranspose_smul, hhop]
  simp [hon]

/-- **Variational upper bound.** On every finite `z`-regular lattice, the lowest eigenvalue of the
truncated Bose–Hubbard Hamiltonian is at most the number of sites times the Gutzwiller
mean-field energy of any normalized local state. -/
lemma groundEnergy_le_gutzwiller [Nonempty ι] {z : ℕ} (hG : G.IsRegularOfDegree z) (U μ t : ℝ)
    {φ : Fin (N + 1) → ℂ} (hφ : star φ ⬝ᵥ φ = 1) :
    groundEnergy (hamiltonian_isHermitian G U μ t N) ≤
      Fintype.card ι * gutzwillerEnergy U μ (z * t) φ := by
  have h := groundEnergy_mul_le (hamiltonian_isHermitian G U μ t N) (prodState φ)
  rw [expect_prodState_one hφ, expect_hamiltonian_prodState G hG U μ t hφ, Complex.one_re,
    mul_one, Complex.ofReal_re] at h
  exact h

/-- Positivity of `(P + ε Q)† (P + ε Q)` for `ε = ±1` bounds the real part of the cross terms. -/
lemma cross_le {σ : Type*} [Fintype σ] (v : σ → ℂ) (P Q : Matrix σ σ ℂ) {ε : ℝ}
    (hε : ε * ε = 1) :
    0 ≤ (expect v (Pᴴ * P)).re + (expect v (Qᴴ * Q)).re +
      ε * ((expect v (Pᴴ * Q)).re + (expect v (Qᴴ * P)).re) := by
  have h := (posSemidef_conjTranspose_mul_self (P + (ε : ℂ) • Q)).re_dotProduct_nonneg v
  have e : (P + (ε : ℂ) • Q)ᴴ * (P + (ε : ℂ) • Q) =
      Pᴴ * P + (ε : ℂ) • (Pᴴ * Q + Qᴴ * P) + ((ε * ε : ℝ) : ℂ) • (Qᴴ * Q) := by
    simp only [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    push_cast
    abel
  rw [e, hε] at h
  change 0 ≤ (expect v _).re at h
  simp only [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.ofReal_one, one_mul] at h
  linarith

/-- The occupation of site `i`. -/
lemma siteOp_number (i : ι) : (siteOp i (ann N))ᴴ * siteOp i (ann N) =
    diagonal fun s : ι → Fin (N + 1) => ((((s i : ℕ) : ℝ)) : ℂ) := by
  rw [conjTranspose_siteOp, siteOp_mul_siteOp, number_eq, siteOp_diagonal]

/-- On a `z`-regular graph the hopping energy is bounded by `z` times the total number of
bosons: `|Re ⟨∑ b_i† b_j⟩| ≤ z ⟨∑ n_i⟩`, for every state. -/
lemma re_expect_hopping_le {z : ℕ} (hG : G.IsRegularOfDegree z) (v : (ι → Fin (N + 1)) → ℂ)
    {ε : ℝ} (hε : ε * ε = 1) :
    -(ε * (expect v (hopping G N)).re) ≤
      z * ∑ i, (expect v ((siteOp i (ann N))ᴴ * siteOp i (ann N))).re := by
  set n : ι → ℝ := fun i => (expect v ((siteOp i (ann N))ᴴ * siteOp i (ann N))).re
  set x : ι → ι → ℝ := fun i j => (expect v ((siteOp i (ann N))ᴴ * siteOp j (ann N))).re
  have hK : (expect v (hopping G N)).re = ∑ i, ∑ j, if G.Adj i j then x i j else 0 := by
    simp only [hopping, map_sum, Complex.re_sum, apply_ite (expect v), map_zero,
      apply_ite Complex.re, Complex.zero_re, x]
  have hsum := sum_nonneg fun i (_ : i ∈ univ) => sum_nonneg fun j (_ : j ∈ univ) =>
    (show 0 ≤ (if G.Adj i j then n i else 0) + (if G.Adj i j then n j else 0) +
        ε * ((if G.Adj i j then x i j else 0) + (if G.Adj i j then x j i else 0)) by
      split_ifs
      · exact cross_le v _ _ hε
      · simp)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [sum_adj_left G hG, sum_adj_swap G (fun i j => n i), sum_adj_left G hG,
    sum_adj_swap G (fun i j => x i j), ← hK] at hsum
  linarith

/-- Expectations of on-site observables are averages over occupation configurations. -/
lemma re_expect_siteOp_diagonal (v : (ι → Fin (N + 1)) → ℂ) (i : ι) (f : Fin (N + 1) → ℝ) :
    (expect v (siteOp i (diagonal fun a => (f a : ℂ)))).re = ∑ s, ‖v s‖ ^ 2 * f (s i) := by
  rw [siteOp_diagonal, expect_diagonal, Complex.ofReal_re]

/-- **Operator lower bound.** For nonnegative hopping, the Bose–Hubbard energy of any state is at
least the zero-hopping energy at the chemical potential shifted by `z t`. -/
lemma re_expect_hamiltonian_ge {z : ℕ} (hG : G.IsRegularOfDegree z) (U μ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (v : (ι → Fin (N + 1)) → ℂ) :
    ∑ s, ‖v s‖ ^ 2 * ∑ i, energy U (μ + z * t) (s i) ≤
      (expect v (hamiltonian G U μ t N)).re := by
  have hK := re_expect_hopping_le G hG v (ε := -1) (by norm_num)
  simp only [siteOp_number, expect_diagonal, Complex.ofReal_re, neg_mul, one_mul, neg_neg] at hK
  simp only [hamiltonian, map_sub, map_sum, map_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_sum, Complex.re_ofReal_mul, onsite, re_expect_siteOp_diagonal]
  have he : ∀ s : ι → Fin (N + 1), ∀ i, energy U (μ + z * t) (s i) =
      energy U μ (s i) - z * t * ((s i : ℕ) : ℝ) := fun s i => by unfold energy; ring
  have hz : ∑ s : ι → Fin (N + 1), ∑ i, ‖v s‖ ^ 2 * (z * t * ((s i : ℕ) : ℝ)) =
      t * (z * ∑ i, ∑ s : ι → Fin (N + 1), ‖v s‖ ^ 2 * ((s i : ℕ) : ℝ)) := by
    rw [sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [he, mul_sub, sum_sub_distrib, ← mul_sum]
  have hK' := mul_le_mul_of_nonneg_left hK ht
  simp only [mul_sum] at hz hK' ⊢
  rw [sum_comm (f := fun s i => ‖v s‖ ^ 2 * energy U μ (s i))]
  linarith

/-- The squared norm of a state as a sum of configuration probabilities. -/
lemma re_star_dotProduct_self {σ : Type*} [Fintype σ] [DecidableEq σ] (v : σ → ℂ) :
    (star v ⬝ᵥ v).re = ∑ s, ‖v s‖ ^ 2 := by
  have h := expect_diagonal v fun _ => 1
  simp only [Complex.ofReal_one, diagonal_one, mul_one] at h
  simp only [expect, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec] at h
  rw [h, Complex.ofReal_re]

/-- **Size-uniform lower bound.** If `n` is an atomic ground occupation at the shifted chemical
potential `μ + z t`, every finite `z`-regular lattice has ground energy per site at least
`energy U (μ + z t) n = energy U μ n - z t n`. -/
lemma card_mul_energy_le_groundEnergy [Nonempty ι] {z : ℕ} (hG : G.IsRegularOfDegree z)
    (U μ : ℝ) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : IsGround U (μ + z * t) n) :
    Fintype.card ι * energy U (μ + z * t) n ≤
      groundEnergy (hamiltonian_isHermitian G U μ t N) := by
  refine le_groundEnergy _ fun v => le_trans ?_ (re_expect_hamiltonian_ge G hG U μ ht v)
  rw [re_star_dotProduct_self, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h : Fintype.card ι * energy U (μ + z * t) n ≤ ∑ i, energy U (μ + z * t) (s i) := by
    simpa [mul_comm] using sum_le_sum fun i (_ : i ∈ univ) => hn (s i)
  nlinarith [sq_nonneg ‖v s‖]

/-- The local number state `|n⟩` inside the truncated one-site space. -/
def numberState {N : ℕ} (n : Fin (N + 1)) : Fin (N + 1) → ℂ := Pi.single n 1

/-- Local number states are normalized. -/
lemma numberState_normalized (n : Fin (N + 1)) : star (numberState n) ⬝ᵥ numberState n = 1 := by
  simp [numberState]

/-- A number state has no coherence, so its Gutzwiller energy is the atomic energy. -/
lemma gutzwillerEnergy_numberState (U μ J : ℝ) (n : Fin (N + 1)) :
    gutzwillerEnergy U μ J (numberState n) = energy U μ n := by
  have hc : expect (numberState n) (ann N) = 0 := by
    simp [expect, numberState, ann]
  rw [gutzwillerEnergy, hc, norm_zero, Fintype.sum_eq_single n fun a ha => by
    simp [numberState, ha]]
  simp [numberState]

/-- **Two-sided size-uniform bound.** On every finite `z`-regular lattice with `t ≥ 0`, if `n`
remains an atomic ground occupation after the chemical potential is raised by `z t`, the ground
energy per site lies between `energy U μ n - z t n` and `energy U μ n`. -/
lemma groundEnergy_mem_Icc [Nonempty ι] {z : ℕ} (hG : G.IsRegularOfDegree z) (U μ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hnN : n ≤ N) (hn : IsGround U (μ + z * t) n) :
    groundEnergy (hamiltonian_isHermitian G U μ t N) ∈
      Set.Icc (Fintype.card ι * (energy U μ n - z * t * n)) (Fintype.card ι * energy U μ n) := by
  have he : energy U (μ + z * t) n = energy U μ n - z * t * n := by unfold energy; ring
  refine ⟨he ▸ card_mul_energy_le_groundEnergy G hG U μ ht hn, ?_⟩
  have h := groundEnergy_le_gutzwiller G hG U μ t
    (numberState_normalized (N := N) ⟨n, Nat.lt_succ_of_le hnN⟩)
  rwa [gutzwillerEnergy_numberState] at h

end Bounds

/-! ## F. The atomic Mott gap -/

section Atomic

/-- Away from filling `k + 1`, the atomic energy costs at least the smaller of the hole and
particle gaps. -/
lemma gap_le_energy_sub {U μ : ℝ} (hU : 0 ≤ U) {k m : ℕ} (hm : m ≠ k + 1)
    (hH : 0 ≤ μ - U * k) (hP : 0 ≤ U * ((k : ℝ) + 1) - μ) :
    min (μ - U * k) (U * ((k : ℝ) + 1) - μ) ≤ energy U μ m - energy U μ (k + 1) := by
  rcases Nat.lt_or_gt_of_ne hm with h | h
  · have e : energy U μ m - energy U μ (k + 1) =
        ((k : ℝ) + 1 - m) * ((μ - U * k) + U * ((k : ℝ) - m) / 2) := by
      unfold energy; push_cast; ring
    have hx : (m : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp h
    rw [e]
    nlinarith [min_le_left (μ - U * k) (U * ((k : ℝ) + 1) - μ), mul_nonneg hU (sub_nonneg.2 hx),
      mul_nonneg (sub_nonneg.2 hx) (add_nonneg hH (div_nonneg (mul_nonneg hU (sub_nonneg.2 hx))
        zero_le_two))]
  · have e : energy U μ m - energy U μ (k + 1) =
        ((m : ℝ) - k - 1) * ((U * ((k : ℝ) + 1) - μ) + U * ((m : ℝ) - k - 2) / 2) := by
      unfold energy; push_cast; ring
    have hx : (k : ℝ) + 2 ≤ m := by exact_mod_cast h
    rw [e]
    nlinarith [min_le_right (μ - U * k) (U * ((k : ℝ) + 1) - μ),
      mul_nonneg hU (by linarith : (0 : ℝ) ≤ m - k - 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ m - k - 2) (add_nonneg hP
        (div_nonneg (mul_nonneg hU (by linarith : (0 : ℝ) ≤ m - k - 2)) zero_le_two))]

/-- **Size-uniform atomic gap.** At zero hopping, every occupation configuration costs at least
the gap times the number of sites where it differs from uniform filling `k + 1`. -/
lemma gap_mul_card_le_latticeEnergy_sub {ι : Type*} [Fintype ι] {U μ : ℝ} (hU : 0 ≤ U) {k : ℕ}
    (hH : 0 ≤ μ - U * k) (hP : 0 ≤ U * ((k : ℝ) + 1) - μ) (s : ι → ℕ) :
    min (μ - U * k) (U * ((k : ℝ) + 1) - μ) * #{i | s i ≠ k + 1} ≤
      latticeEnergy U μ s - latticeEnergy U μ (fun _ : ι => k + 1) := by
  rw [latticeEnergy, latticeEnergy, ← sum_sub_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const,
    ← sum_filter_add_sum_filter_not univ fun i => s i ≠ k + 1]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) (sum_nonneg fun i hi => ?_)
  · exact gap_le_energy_sub hU (mem_filter.mp hi).2 hH hP
  · rw [not_not.mp (mem_filter.mp hi).2, sub_self]

end Atomic

/-! ## G. The three-level mean-field family -/

section ThreeLevel

open MeanField

/-- Unnormalized real amplitudes `(h, 1, p)` on the occupations `m, m + 1, m + 2`. -/
def amplitude (m : ℕ) (h p : ℝ) (a : ℕ) : ℝ :=
  if a = m then h else if a = m + 1 then 1 else if a = m + 2 then p else 0

/-- The normalized three-level Gutzwiller state of `BoseHubbardMeanField`, embedded in the
truncated one-site space. -/
def threeLevelState (N m : ℕ) (h p : ℝ) : Fin (N + 1) → ℂ :=
  fun a => ((amplitude m h p a / Real.sqrt (1 + h ^ 2 + p ^ 2) : ℝ) : ℂ)

private lemma amplitude_sq (m : ℕ) (h p : ℝ) (a : ℕ) : amplitude m h p a ^ 2 =
    (if a = m then h ^ 2 else 0) + (if a = m + 1 then 1 else 0) +
      (if a = m + 2 then p ^ 2 else 0) := by
  unfold amplitude
  split_ifs <;> first | omega | ring

private lemma amplitude_mul_succ (m : ℕ) (h p : ℝ) (a : ℕ) :
    amplitude m h p a * amplitude m h p (a + 1) =
      (if a = m then h else 0) + (if a = m + 1 then p else 0) := by
  unfold amplitude
  split_ifs <;> first | omega | ring

/-- Weighted occupation probabilities of the three-level amplitudes. -/
private lemma sum_amplitude_sq {N m : ℕ} (hm : m + 2 ≤ N) (h p : ℝ) (g : ℕ → ℝ) :
    ∑ a : Fin (N + 1), amplitude m h p a ^ 2 * g a =
      h ^ 2 * g m + g (m + 1) + p ^ 2 * g (m + 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun a => amplitude m h p a ^ 2 * g a)]
  have h0 : m < N + 1 := by omega
  have h1 : m + 1 < N + 1 := by omega
  have h2 : m + 2 < N + 1 := by omega
  simp only [amplitude_sq, add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib, sum_ite_eq',
    mem_range, h0, h1, h2, ite_true]

private lemma ann_mulVec_real {N : ℕ} (c : ℕ → ℝ) (a : Fin (N + 1)) :
    ∑ a' : Fin (N + 1), ann N a a' * ((c a' : ℝ) : ℂ) =
      ((if (a : ℕ) < N then Real.sqrt (((a : ℕ) : ℝ) + 1) * c ((a : ℕ) + 1) else 0 : ℝ) : ℂ) := by
  by_cases ha : (a : ℕ) < N
  · rw [Finset.sum_eq_single ⟨(a : ℕ) + 1, by omega⟩]
    · simp [ann, ha]
    · intro b _ hb
      have : ¬ ((a : ℕ) + 1 = b) := fun h' => hb (Fin.ext h'.symm)
      simp [ann, this]
    · simp
  · simp only [ha, ite_false, Complex.ofReal_zero]
    refine sum_eq_zero fun b _ => ?_
    have : ¬ ((a : ℕ) + 1 = b) := by omega
    simp [ann, this]

/-- For real amplitudes, the coherence `⟨b⟩` couples neighbouring occupations. -/
private lemma expect_ann_real {N : ℕ} (c : ℕ → ℝ) :
    expect (fun a : Fin (N + 1) => ((c a : ℝ) : ℂ)) (ann N) =
      ((∑ a ∈ range N, c a * (Real.sqrt ((a : ℝ) + 1) * c (a + 1)) : ℝ) : ℂ) := by
  simp only [expect, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, mulVec, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, ann_mulVec_real, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun a => c a * if a < N then
    Real.sqrt ((a : ℝ) + 1) * c (a + 1) else 0), sum_range_succ]
  simp only [lt_self_iff_false, ite_false, mul_zero, add_zero]
  exact sum_congr rfl fun a ha => by simp [mem_range.mp ha]

private lemma sum_amplitude_mul_succ {N m : ℕ} (hm : m + 2 ≤ N) (h p : ℝ) :
    ∑ a ∈ range N, amplitude m h p a * (Real.sqrt ((a : ℝ) + 1) * amplitude m h p (a + 1)) =
      coherence (m + 1) h p := by
  have h0 : m < N := by omega
  have h1 : m + 1 < N := by omega
  have e : ∀ a : ℕ, amplitude m h p a * (Real.sqrt ((a : ℝ) + 1) * amplitude m h p (a + 1)) =
      Real.sqrt ((a : ℝ) + 1) * (amplitude m h p a * amplitude m h p (a + 1)) := fun _ => by ring
  simp only [e, amplitude_mul_succ, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    mem_range, h0, h1, ite_true, coherence]
  push_cast
  ring

private lemma norm_threeLevelState_sq {N m : ℕ} (h p : ℝ) (a : Fin (N + 1)) :
    ‖threeLevelState N m h p a‖ ^ 2 = amplitude m h p a ^ 2 / (1 + h ^ 2 + p ^ 2) := by
  unfold threeLevelState
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by positivity)]

/-- The three-level state is normalized when the truncation contains `m + 2`. -/
lemma threeLevelState_normalized {N m : ℕ} (hm : m + 2 ≤ N) (h p : ℝ) :
    star (threeLevelState N m h p) ⬝ᵥ threeLevelState N m h p = 1 := by
  have h1 := expect_diagonal (threeLevelState N m h p) fun _ => 1
  simp only [Complex.ofReal_one, diagonal_one, mul_one, norm_threeLevelState_sq] at h1
  simp only [expect, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec] at h1
  have h2 := sum_amplitude_sq hm h p fun _ => 1 / (1 + h ^ 2 + p ^ 2)
  simp only [← div_eq_mul_one_div] at h2
  have hD : 0 < 1 + h ^ 2 + p ^ 2 := by positivity
  have h3 : h ^ 2 / (1 + h ^ 2 + p ^ 2) + 1 / (1 + h ^ 2 + p ^ 2) +
      p ^ 2 / (1 + h ^ 2 + p ^ 2) = 1 := by
    field_simp
    ring
  rw [h1, h2, h3, Complex.ofReal_one]

/-- **Consistency with the mean-field file.** On the three-level family the Gutzwiller functional
is the normalized trial energy `MeanField.trialEnergy`. -/
lemma gutzwillerEnergy_threeLevelState {N m : ℕ} (hm : m + 2 ≤ N) (U μ J h p : ℝ) :
    gutzwillerEnergy U μ J (threeLevelState N m h p) = trialEnergy U μ J m h p := by
  have hD : 0 < 1 + h ^ 2 + p ^ 2 := by positivity
  have hs := Real.sq_sqrt hD.le
  have hc : expect (threeLevelState N m h p) (ann N) =
      ((coherence (m + 1) h p / (1 + h ^ 2 + p ^ 2) : ℝ) : ℂ) := by
    change expect (fun a : Fin (N + 1) =>
      ((amplitude m h p a / Real.sqrt (1 + h ^ 2 + p ^ 2) : ℝ) : ℂ)) (ann N) = _
    rw [expect_ann_real (fun a => amplitude m h p a / Real.sqrt (1 + h ^ 2 + p ^ 2)),
      ← sum_amplitude_mul_succ hm, sum_div]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    field_simp
    rw [hs]
  have he : ∀ a : Fin (N + 1), ‖threeLevelState N m h p a‖ ^ 2 * energy U μ a =
      amplitude m h p a ^ 2 * (energy U μ a / (1 + h ^ 2 + p ^ 2)) := fun a => by
    rw [norm_threeLevelState_sq]
    ring
  rw [gutzwillerEnergy, hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, sum_congr rfl
    fun a _ => he a, sum_amplitude_sq hm h p fun a => energy U μ a / (1 + h ^ 2 + p ^ 2),
    trialEnergy]
  ring

/-- The three-level trial energy bounds the ground energy per site on every finite lattice. -/
lemma groundEnergy_le_trialEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {z : ℕ} (hG : G.IsRegularOfDegree z)
    (U μ t : ℝ) {m N : ℕ} (hm : m + 2 ≤ N) (h p : ℝ) :
    groundEnergy (hamiltonian_isHermitian G U μ t N) ≤
      Fintype.card ι * trialEnergy U μ (z * t) m h p := by
  have hle := groundEnergy_le_gutzwiller G hG U μ t (threeLevelState_normalized hm h p)
  rwa [gutzwillerEnergy_threeLevelState hm] at hle

/-- **Beyond the mean-field Mott boundary.** If `z t` exceeds the inverse one-site
susceptibility, a single `δ > 0` works for every finite `z`-regular lattice and every
truncation `N ≥ m + 2`: the ground energy per site is at most the atomic Mott energy minus `δ`. -/
lemma groundEnergy_lt_mott_of_boundary_lt {z : ℕ} {U μ t : ℝ} {m : ℕ} (hH : 0 < μ - U * m)
    (hP : 0 < U * ((m : ℝ) + 1) - μ)
    (hJ : (susceptibility (m + 1) (μ - U * m) (U * ((m : ℝ) + 1) - μ))⁻¹ < z * t) :
    ∃ δ > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : SimpleGraph ι)
      [DecidableRel G.Adj], G.IsRegularOfDegree z → ∀ {N : ℕ}, m + 2 ≤ N →
        groundEnergy (hamiltonian_isHermitian G U μ t N) ≤
          Fintype.card ι * (energy U μ (m + 1) - δ) := by
  obtain ⟨h, p, hv⟩ := energy_lowering_above_boundary m hH hP hJ
  obtain ⟨r, hr⟩ := hv.exists
  refine ⟨energy U μ (m + 1) - trialEnergy U μ (z * t) m (r * h) (r * p), by linarith,
    fun G _ hG N hm => ?_⟩
  simpa using groundEnergy_le_trialEnergy G hG U μ t hm (r * h) (r * p)

end ThreeLevel

end ColdAtoms.BoseHubbard.Bounds
