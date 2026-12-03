/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Physlib.QuantumMechanics.Operators.SpectralTheory.EssentialSpectrum
public import Physlib.QuantumMechanics.Operators.SpectralTheory.MinMax
public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint

/-!
# The HVZ theorem

The essential spectrum of an operator that decomposes into cluster operators at infinity starts
at the lowest cluster threshold.

## i. Overview

The Hunziker–van Winter–Zhislin (HVZ) theorem says that the essential spectrum of an `N`-body
Schrödinger operator `H` is the half-line `[Σ, ∞)`, where `Σ` is the lowest threshold: the
infimum of the spectra of the cluster Hamiltonians `H_a`, obtained from `H` by switching off
the interactions between different clusters of a decomposition `a` with at least two clusters.
Its proof has two halves, which we state for an abstract operator `T` and cluster operators
`T_a`.

**Lower bound (localisation).** Given a partition of unity `∑ₐ ‖Jₐ ψ‖² = ‖ψ‖²` by bounded
operators such that the form of `T` agrees with `∑ₐ ⟪Jₐ ψ, T_a Jₐ ψ⟫` up to an error that
vanishes along weakly null sequences bounded in the graph norm, every point of the essential
spectrum of `T` has real part at least `Σ`, provided each `T_a ≥ Σ`. For Schrödinger operators
this hypothesis is the IMS localisation formula (the error is `∑ₐ |∇Jₐ|²`) together with the
decay of the inter-cluster interactions on the support of `Jₐ`, which makes them relatively
compact there.

**Upper bound (escape to infinity).** If isometries `Uₙ` (translations of the clusters away from
each other) send the domain of a self-adjoint `T_a` into the domain of `T`, converge weakly to
zero, and asymptotically intertwine, `‖T Uₙ x - Uₙ T_a x‖ → 0`, then the spectrum of `T_a` lies
in the essential spectrum of `T`. This half uses the Weyl criterion in its approximate form,
which needs a separable Hilbert space.

Together with the fact that the spectra of the cluster operators cover `[Σ, ∞)` (the kinetic
energy of the relative motion of the clusters fills a half-line), the two halves give
`σ_ess(T) = [Σ, ∞)` for symmetric `T`.

## ii. Key results

- `LinearPMap.mem_essentialSpectrum_of_forall` : the Weyl criterion from approximate
  eigenvectors almost orthogonal to any finite set.
- `LinearPMap.essentialSpectrum_subset_real` : the essential spectrum of a symmetric operator is
  real.
- `LinearPMap.le_re_of_mem_essentialSpectrum` : the localisation lower bound.
- `LinearPMap.IsEscapeAtInfinity.spectrum_subset` : the escape-to-infinity upper bound.
- `LinearPMap.essentialSpectrum_eq_Ici` : **the HVZ theorem**.

## iii. Table of contents

- A. The approximate Weyl criterion
- B. Reality of the essential spectrum
- C. The lower bound by localisation
- D. The upper bound by escape to infinity
- E. The HVZ theorem

## iv. References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Section XIII.5.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Section 3.2.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Section 14.3.

-/

@[expose] public noncomputable section

open Filter Topology Complex
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-!
## A. The approximate Weyl criterion
-/

/-- **Weyl's criterion, approximate form.** In a separable Hilbert space, if for every `ε > 0`
and every finite set of vectors there is a unit vector `u` of the domain with
`‖T u - z u‖ < ε` and `|⟪v, u⟫| < ε` for the given vectors `v`, then `z` is in the essential
spectrum of `T`. -/
lemma mem_essentialSpectrum_of_forall [TopologicalSpace.SeparableSpace H] {T : H →ₗ.[ℂ] H}
    {z : ℂ} (h : ∀ ε > 0, ∀ s : Finset H, ∃ u : T.domain, ‖(u : H)‖ = 1 ∧
      ‖T u - z • (u : H)‖ < ε ∧ ∀ v ∈ s, ‖⟪v, (u : H)⟫_ℂ‖ < ε) :
    z ∈ T.essentialSpectrum := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  choose u hu1 hu2 hu3 using fun k : ℕ =>
    h (1 / ((k : ℝ) + 1)) (by positivity) ((Finset.range (k + 1)).image d)
  refine ⟨u, hu1, fun v => ?_, squeeze_zero (fun _ => norm_nonneg _) (fun k => (hu2 k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨j, hj⟩ := hd.exists_dist_lt v (half_pos hδ)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine ⟨max j N, fun n hn => ?_⟩
  rw [dist_zero_right]
  have h1 : ‖⟪d j, (u n : H)⟫_ℂ‖ < 1 / ((n : ℝ) + 1) :=
    hu3 n _ (Finset.mem_image_of_mem d (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_trans (le_max_left _ _) hn))))
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr; exact_mod_cast le_of_max_le_right hn)
  have h3 : ‖⟪v - d j, (u n : H)⟫_ℂ‖ ≤ ‖v - d j‖ := by
    simpa [hu1 n] using norm_inner_le_norm (𝕜 := ℂ) (v - d j) (u n : H)
  rw [dist_eq_norm] at hj
  calc ‖⟪v, (u n : H)⟫_ℂ‖ = ‖⟪v - d j, (u n : H)⟫_ℂ + ⟪d j, (u n : H)⟫_ℂ‖ := by
        rw [inner_sub_left, sub_add_cancel]
    _ ≤ ‖⟪v - d j, (u n : H)⟫_ℂ‖ + ‖⟪d j, (u n : H)⟫_ℂ‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := by linarith
    _ = δ := add_halves δ

/-!
## B. Reality of the essential spectrum
-/

/-- Along a unit vector, `Re ⟪u, T u⟫` is within `‖T u - z u‖` of `Re z`. -/
lemma abs_formValue_sub_re_le {T : H →ₗ.[ℂ] H} (z : ℂ) (u : T.domain) (hu : ‖(u : H)‖ = 1) :
    |T.formValue u - z.re| ≤ ‖T u - z • (u : H)‖ := by
  have hz : ⟪(u : H), z • (u : H)⟫_ℂ = z := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp
  have : T.formValue u - z.re = re ⟪(u : H), T u - z • (u : H)⟫_ℂ := by
    rw [inner_sub_right, hz, sub_re]; rfl
  rw [this]
  calc |re ⟪(u : H), T u - z • (u : H)⟫_ℂ| ≤ ‖⟪(u : H), T u - z • (u : H)⟫_ℂ‖ := abs_re_le_norm _
    _ ≤ ‖(u : H)‖ * ‖T u - z • (u : H)‖ := norm_inner_le_norm _ _
    _ = _ := by rw [hu, one_mul]

/-- Along a Weyl sequence at `z`, the form converges to `Re z`. -/
lemma IsWeylSequence.tendsto_formValue {T : H →ₗ.[ℂ] H} {z : ℂ} {u : ℕ → T.domain}
    (hu : T.IsWeylSequence z u) : Tendsto (fun n => T.formValue (u n)) atTop (𝓝 z.re) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => abs_formValue_sub_re_le z (u n) (hu.norm_eq_one n)) hu.tendsto_zero

/-- The essential spectrum of a symmetric operator is real. -/
lemma essentialSpectrum_subset_real {T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric) {z : ℂ}
    (hz : z ∈ T.essentialSpectrum) : z.im = 0 := by
  obtain ⟨u, hu⟩ := hz
  have hreal : ∀ n, (⟪(u n : H), T (u n)⟫_ℂ).im = 0 := fun n => by
    have h := (isSymmetric_iff_inner_map_self_real.mp hT) (u n)
    rw [← inner_conj_symm, Complex.conj_im, Complex.conj_eq_iff_im.mp h, neg_zero]
  have hle : ∀ n, |z.im| ≤ ‖T (u n) - z • (u n : H)‖ := fun n => by
    have hz : ⟪(u n : H), z • (u n : H)⟫_ℂ = z := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu.norm_eq_one n]; simp
    have him : (⟪(u n : H), T (u n) - z • (u n : H)⟫_ℂ).im = -z.im := by
      rw [inner_sub_right, hz, sub_im, hreal, zero_sub]
    calc |z.im| = |(⟪(u n : H), T (u n) - z • (u n : H)⟫_ℂ).im| := by rw [him, abs_neg]
      _ ≤ ‖⟪(u n : H), T (u n) - z • (u n : H)⟫_ℂ‖ := abs_im_le_norm _
      _ ≤ ‖(u n : H)‖ * ‖T (u n) - z • (u n : H)‖ := norm_inner_le_norm _ _
      _ = _ := by rw [hu.norm_eq_one, one_mul]
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hu.tendsto_zero hle) (abs_nonneg _))

/-!
## C. The lower bound by localisation
-/

section Localisation

variable {ι : Type*} [Fintype ι] {T : H →ₗ.[ℂ] H} {Tc : ι → H →ₗ.[ℂ] H} {J : ι → H →L[ℂ] H}

/-- A localisation of `T` into cluster operators `T_a` by a partition of unity `Jₐ`:
`∑ₐ ‖Jₐ ψ‖² = ‖ψ‖²`, each `Jₐ` maps the domain of `T` into the domain of `T_a`, and the form of
`T` differs from `∑ₐ Re ⟪Jₐ ψ, T_a Jₐ ψ⟫` by an error that tends to zero along every weakly null
sequence of the unit ball bounded in the graph norm of `T`. For Schrödinger operators this is
the IMS localisation formula together with the relative compactness of the inter-cluster
interactions on the support of `Jₐ`. -/
structure IsClusterLocalisation (T : H →ₗ.[ℂ] H) (Tc : ι → H →ₗ.[ℂ] H) (J : ι → H →L[ℂ] H) :
    Prop where
  sum_norm_sq : ∀ ψ, ∑ a, ‖J a ψ‖ ^ 2 = ‖ψ‖ ^ 2
  mem_domain : ∀ a, ∀ x : T.domain, J a x ∈ (Tc a).domain
  tendsto_error : ∀ u : ℕ → T.domain, (∀ n, ‖(u n : H)‖ ≤ 1) →
    BddAbove (Set.range fun n => ‖T (u n)‖) →
    (∀ v : H, Tendsto (fun n => ⟪v, (u n : H)⟫_ℂ) atTop (𝓝 0)) →
    Tendsto (fun n => T.formValue (u n) -
      ∑ a, (Tc a).formValue ⟨J a (u n), mem_domain a (u n)⟩) atTop (𝓝 0)

/-- **The localisation lower bound.** If every cluster operator is bounded below by `Σ`, every
point of the essential spectrum of `T` has real part at least `Σ`. -/
lemma le_re_of_mem_essentialSpectrum (hloc : IsClusterLocalisation T Tc J) {E₀ : ℝ}
    (hthr : ∀ a, (Tc a).IsFormBoundedBelow E₀) {z : ℂ} (hz : z ∈ T.essentialSpectrum) :
    E₀ ≤ z.re := by
  obtain ⟨u, hu⟩ := hz
  have herr := hloc.tendsto_error u (fun n => (hu.norm_eq_one n).le) hu.bddAbove_norm_apply
    hu.weak_tendsto_zero
  have hsum : ∀ n, E₀ ≤ ∑ a, (Tc a).formValue ⟨J a (u n), hloc.mem_domain a (u n)⟩ := fun n => by
    calc E₀ = ∑ a, E₀ * ‖J a (u n)‖ ^ 2 := by
          rw [← Finset.mul_sum, hloc.sum_norm_sq, hu.norm_eq_one, one_pow, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun a _ => hthr a ⟨J a (u n), hloc.mem_domain a (u n)⟩
  have hlim : Tendsto (fun n => T.formValue (u n) - (T.formValue (u n) -
      ∑ a, (Tc a).formValue ⟨J a (u n), hloc.mem_domain a (u n)⟩)) atTop (𝓝 (z.re - 0)) :=
    hu.tendsto_formValue.sub herr
  simp only [sub_sub_cancel, sub_zero] at hlim
  exact ge_of_tendsto' hlim hsum

end Localisation

/-!
## D. The upper bound by escape to infinity
-/

/-- A self-adjoint operator has approximate eigenvectors at every point of its spectrum. -/
lemma IsSelfAdjoint.exists_approx_eigenvector [CompleteSpace H] {S : H →ₗ.[ℂ] H}
    (hS : IsSelfAdjoint S) {z : ℂ} (hz : z ∈ S.spectrum) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : S.domain, ‖(x : H)‖ = 1 ∧ ‖S x - z • (x : H)‖ < ε := by
  have hz' : z ∉ S.regularityDomain := by
    rw [← LinearPMap.IsSelfAdjoint.resolventSet_eq_regularityDomain hS]; exact hz
  simp only [regularityDomain, Set.mem_ofPred_eq, not_exists, not_and] at hz'
  have : ¬ S.IsLowerBound z ε := hz' ε hε
  simp only [IsLowerBound, not_forall, not_le] at this
  obtain ⟨x, hx⟩ := this
  have hx0 : (x : H) ≠ 0 := by
    intro h
    have hx0 : x = 0 := Subtype.ext h
    simp [hx0] at hx
  have hn : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖(x : H)‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
  · simp [norm_smul, hn.ne']
  · rw [map_smul, Submodule.coe_smul, smul_comm z, ← smul_sub, norm_smul]
    simp only [norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    rw [inv_mul_lt_iff₀ hn]
    exact (by simpa [mul_comm] using hx)

/-- `T` escapes at infinity into `S` along isometries `Uₙ`: they map the domain of `S` into the
domain of `T`, converge weakly to zero, and asymptotically intertwine,
`‖T Uₙ x - Uₙ S x‖ → 0`. For Schrödinger operators `Uₙ` translates the clusters of a
decomposition away from each other and `S` is the cluster Hamiltonian. -/
structure IsEscapeAtInfinity (T S : H →ₗ.[ℂ] H) (U : ℕ → H →L[ℂ] H) : Prop where
  norm_apply : ∀ n x, ‖U n x‖ = ‖x‖
  mem_domain : ∀ n, ∀ x : S.domain, U n x ∈ T.domain
  weak_tendsto_zero : ∀ x v : H, Tendsto (fun n => ⟪v, U n x⟫_ℂ) atTop (𝓝 0)
  tendsto_intertwine : ∀ x : S.domain,
    Tendsto (fun n => ‖T ⟨U n x, mem_domain n x⟩ - U n (S x)‖) atTop (𝓝 0)

/-- **The escape-to-infinity upper bound.** If `T` escapes at infinity into a self-adjoint `S`,
the spectrum of `S` lies in the essential spectrum of `T`. -/
lemma IsEscapeAtInfinity.spectrum_subset [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {T S : H →ₗ.[ℂ] H} {U : ℕ → H →L[ℂ] H} (hU : IsEscapeAtInfinity T S U)
    (hS : IsSelfAdjoint S) : S.spectrum ⊆ T.essentialSpectrum := by
  intro z hz
  refine mem_essentialSpectrum_of_forall fun ε hε s => ?_
  obtain ⟨x, hx1, hx⟩ := LinearPMap.IsSelfAdjoint.exists_approx_eigenvector hS hz (half_pos hε)
  have hev : ∀ᶠ n in atTop, ‖T ⟨U n x, hU.mem_domain n x⟩ - U n (S x)‖ < ε / 2 ∧
      ∀ v ∈ s, ‖⟪v, U n x⟫_ℂ‖ < ε := by
    refine (tendsto_order.mp (hU.tendsto_intertwine x)).2 _ (half_pos hε) |>.and ?_
    refine (Filter.eventually_all_finset s).mpr fun v _ => ?_
    exact (tendsto_order.mp ((hU.weak_tendsto_zero x v).norm.trans (by simp))).2 _ hε
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  refine ⟨⟨U n x, hU.mem_domain n x⟩, by simpa [hx1] using hU.norm_apply n x, ?_, hn2⟩
  calc ‖T ⟨U n x, hU.mem_domain n x⟩ - z • U n x‖
      = ‖(T ⟨U n x, hU.mem_domain n x⟩ - U n (S x)) + U n (S x - z • (x : H))‖ := by
        rw [(U n).map_sub, (U n).map_smul]; congr 1; abel
    _ ≤ ‖T ⟨U n x, hU.mem_domain n x⟩ - U n (S x)‖ + ‖U n (S x - z • (x : H))‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := by rw [hU.norm_apply]; exact add_lt_add hn1 hx
    _ = ε := add_halves ε

/-!
## E. The HVZ theorem
-/

/-- **The HVZ theorem.** Let `T` be symmetric, localised into self-adjoint cluster operators
`T_a` that are bounded below by the threshold `Σ`, and let `T` escape at infinity into each
`T_a`. If the spectra of the `T_a` cover `[Σ, ∞)`, then the essential spectrum of `T` is the
half-line `[Σ, ∞)`. -/
theorem essentialSpectrum_eq_Ici [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ι : Type*} [Fintype ι] {T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric) {Tc : ι → H →ₗ.[ℂ] H}
    {J : ι → H →L[ℂ] H} (hloc : IsClusterLocalisation T Tc J) {E₀ : ℝ}
    (hthr : ∀ a, (Tc a).IsFormBoundedBelow E₀) (hsa : ∀ a, IsSelfAdjoint (Tc a))
    {U : ι → ℕ → H →L[ℂ] H} (hesc : ∀ a, IsEscapeAtInfinity T (Tc a) (U a))
    (hcover : ∀ r : ℝ, E₀ ≤ r → ∃ a, (r : ℂ) ∈ (Tc a).spectrum) :
    T.essentialSpectrum = Complex.ofReal '' Set.Ici E₀ := by
  ext z
  constructor
  · intro hz
    refine ⟨z.re, Set.mem_Ici.mpr (le_re_of_mem_essentialSpectrum hloc hthr hz), ?_⟩
    exact Complex.ext (by simp) (by simp [essentialSpectrum_subset_real hT hz])
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨a, ha⟩ := hcover r hr
    exact (hesc a).spectrum_subset (hsa a) ha

end LinearPMap
