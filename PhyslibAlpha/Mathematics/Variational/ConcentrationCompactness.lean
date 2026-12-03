/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Strict subadditivity and the concentration-compactness method

Strict subadditivity of a constrained ground-state energy rules out vanishing and splitting
of minimizing sequences, which then converge modulo symmetry to a minimizer.

## i. Overview

Let `E` be an energy and `M` a conserved mass on a space `X` on which a symmetry group
(translations of `ℝ^d` in the applications) acts. The ground-state energy at mass `m` is
`I m = inf {E u | M u = m}`. Lions' concentration-compactness principle says that, after
passing to a subsequence, a minimizing sequence either converges modulo symmetry, or
vanishes, or splits into two pieces of masses `α` and `m - α` drifting apart. Vanishing costs
at least zero energy and splitting costs at least `I α + I (m - α)`. Hence negative energy
`I m < 0` together with the strict subadditivity condition
`I m < I α + I (m - α)` for `0 < α < m` forces convergence modulo symmetry. Lions' scaling
criterion derives strict subadditivity from `I (θ μ) < θ I μ`, and this holds whenever the
energy is a nonnegative quadratic part plus a quartic part, as for attractive
Gross–Pitaevskii or dipolar functionals at negative energy.

The trichotomy for the mass densities is Lions' concentration lemma, proved for sequences of
measures in `ConcentrationFunction`. Turning it into the energy bounds of
`LionsAlternative` for a given functional on `H¹(ℝ^d)` needs localization estimates that are
specific to the functional, so `LionsAlternative` is taken as a hypothesis here; the results
are the parts of the method that do not depend on the function space.

## ii. Key results

- `StrictSubadditiveAt` : strict subadditivity of a ground-state energy at a given mass.
- `strictSubadditiveAt_of_scaling` : Lions' scaling criterion.
- `scaling_lt_of_quadratic_quartic` : the scaling inequality for energies whose mass scaling
  multiplies a nonnegative part by `θ` and the remaining part by `θ ^ 2`.
- `LionsAlternative.exists_subseq_tendsto` : minimizing sequences converge modulo symmetry.
- `LionsAlternative.exists_minimizer` : existence of a constrained minimizer.

## iii. Table of contents

- A. Strict subadditivity
  - A.1. Lions' scaling criterion
  - A.2. Quadratic plus quartic energies
- B. Ground-state energies and minimizing sequences
- C. Compactness modulo symmetry

## iv. References

- P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The
  locally compact case. Part I*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984), 109–145.
- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001), Ch. 11.
-/

@[expose] public noncomputable section

namespace ConcentrationCompactness

open Filter Topology

/-! ## A. Strict subadditivity -/

/-- Strict subadditivity of `I` at mass `m`: splitting the mass strictly raises the energy. -/
def StrictSubadditiveAt (I : ℝ → ℝ) (m : ℝ) : Prop :=
  ∀ α, 0 < α → α < m → I m < I α + I (m - α)

/-! ### A.1. Lions' scaling criterion -/

/-- One half of the scaling criterion: the energy per unit mass at `m` lies strictly below
that at any smaller mass. -/
lemma div_mul_lt_of_scaling {I : ℝ → ℝ} {m : ℝ}
    (h : ∀ μ θ, 0 < μ → 1 < θ → θ * μ ≤ m → I (θ * μ) < θ * I μ) {α : ℝ} (hα : 0 < α)
    (hαm : α < m) : α / m * I m < I α := by
  have hm : 0 < m := hα.trans hαm
  have hθ : 1 < m / α := (one_lt_div hα).2 hαm
  have key := h α (m / α) hα hθ (by rw [div_mul_cancel₀ _ hα.ne'])
  rw [div_mul_cancel₀ _ hα.ne'] at key
  calc α / m * I m < α / m * (m / α * I α) := mul_lt_mul_of_pos_left key (div_pos hα hm)
    _ = I α := by field_simp

/-- Lions' scaling criterion: if `I (θ μ) < θ I μ` whenever `θ > 1` and `θ μ ≤ m`, then `I` is
strictly subadditive at `m`. -/
theorem strictSubadditiveAt_of_scaling {I : ℝ → ℝ} {m : ℝ}
    (h : ∀ μ θ, 0 < μ → 1 < θ → θ * μ ≤ m → I (θ * μ) < θ * I μ) :
    StrictSubadditiveAt I m := by
  intro α hα hαm
  have h₁ := div_mul_lt_of_scaling h hα hαm
  have h₂ := div_mul_lt_of_scaling h (sub_pos.2 hαm) (sub_lt_self m hα)
  have hm : m ≠ 0 := (hα.trans hαm).ne'
  calc I m = α / m * I m + (m - α) / m * I m := by field_simp; ring
    _ < I α + I (m - α) := add_lt_add h₁ h₂

/-! ### A.2. Quadratic plus quartic energies -/

/-- The scaling inequality for an energy `E = T + V` with `T ≥ 0`, when a scaling map `S θ`
multiplies, for `θ > 0`, the mass by `θ`, `T` by `θ` and `V` by `θ ^ 2` (for instance
`u ↦ √θ u` for a kinetic plus quartic interaction energy with mass `‖u‖²`). At negative ground-state energy
the mass-`θ μ` ground state lies strictly below `θ` times the mass-`μ` one. -/
lemma scaling_lt_of_quadratic_quartic {X : Type*} {T V M : X → ℝ} (S : ℝ → X → X)
    (hT : ∀ u, 0 ≤ T u) (hM : ∀ θ, 0 < θ → ∀ u, M (S θ u) = θ * M u)
    (hE : ∀ θ, 0 < θ → ∀ u, T (S θ u) + V (S θ u) = θ * T u + θ ^ 2 * V u)
    {μ θ : ℝ} (hθ : 1 < θ) (hne : (M ⁻¹' {μ}).Nonempty)
    (hbdd' : BddBelow ((fun u => T u + V u) '' (M ⁻¹' {θ * μ})))
    (hneg : sInf ((fun u => T u + V u) '' (M ⁻¹' {μ})) < 0) :
    sInf ((fun u => T u + V u) '' (M ⁻¹' {θ * μ})) <
      θ * sInf ((fun u => T u + V u) '' (M ⁻¹' {μ})) := by
  set I := sInf ((fun u => T u + V u) '' (M ⁻¹' {μ}))
  have hθ0 : 0 < θ := one_pos.trans hθ
  -- a trial state with energy below `I / θ`, which exceeds `I` since `I < 0`
  have hIθ : I < I / θ := by rw [lt_div_iff₀ hθ0]; nlinarith
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image _) hIθ
  have hmem : S θ u ∈ M ⁻¹' {θ * μ} := by simp [hM θ hθ0, show M u = μ from hu]
  have hle := csInf_le hbdd' ⟨S θ u, hmem, rfl⟩
  simp only [hE θ hθ0] at hle
  -- since `T ≥ 0`, the quartic part lies below the energy
  have hV : (θ ^ 2 - θ) * V u ≤ (θ ^ 2 - θ) * (T u + V u) :=
    mul_le_mul_of_nonneg_left (by linarith [hT u]) (by nlinarith)
  have key : θ * T u + θ ^ 2 * V u < θ * I := by
    have h4 : θ ^ 2 * (T u + V u) < θ ^ 2 * (I / θ) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    have h5 : θ ^ 2 * (I / θ) = θ * I := by field_simp
    nlinarith
  exact hle.trans_lt key

/-! ## B. Ground-state energies and minimizing sequences -/

variable {X : Type*} [TopologicalSpace X] {G : Type*} [SMul G X]

/-- The ground-state energy of `E` at mass `m`: the infimum of `E` on the constraint set
`M u = m`. -/
def groundEnergy (E M : X → ℝ) (m : ℝ) : ℝ := sInf (E '' (M ⁻¹' {m}))

/-- A minimizing sequence at mass `m`: admissible states whose energies tend to the
ground-state energy. -/
def IsMinimizingSeq (E M : X → ℝ) (m : ℝ) (u : ℕ → X) : Prop :=
  (∀ n, M (u n) = m) ∧ Tendsto (fun n => E (u n)) atTop (𝓝 (groundEnergy E M m))

omit [TopologicalSpace X] in
/-- A bounded-below constraint problem with an admissible state has a minimizing sequence. -/
lemma exists_isMinimizingSeq {E M : X → ℝ} {m : ℝ} (hne : (M ⁻¹' {m}).Nonempty)
    (hbdd : BddBelow (E '' (M ⁻¹' {m}))) : ∃ u, IsMinimizingSeq E M m u := by
  obtain ⟨e, -, he, hmem⟩ := exists_seq_tendsto_sInf (hne.image E) hbdd
  choose u hu hEu using hmem
  refine ⟨u, hu, ?_⟩
  simp only [hEu]
  exact he

/-- Lions' alternative at mass `m`, the analytic input of the method: every minimizing
sequence has a subsequence that converges modulo symmetry, or vanishes (and then its
energies have nonnegative liminf), or splits into masses `α` and `m - α` (and then its
energies have liminf at least `I α + I (m - α)`). -/
def LionsAlternative (E M : X → ℝ) (G : Type*) [SMul G X] (m : ℝ) : Prop :=
  ∀ u, IsMinimizingSeq E M m u → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ((∃ (g : ℕ → G) (a : X), Tendsto (fun k => g k • u (φ k)) atTop (𝓝 a)) ∨
      0 ≤ liminf (fun k => E (u (φ k))) atTop ∨
      ∃ α, 0 < α ∧ α < m ∧
        groundEnergy E M α + groundEnergy E M (m - α) ≤ liminf (fun k => E (u (φ k))) atTop)

/-! ## C. Compactness modulo symmetry -/

/-- Under Lions' alternative, negative energy and strict subadditivity, every minimizing
sequence has a subsequence that converges modulo symmetry. -/
theorem LionsAlternative.exists_subseq_tendsto {E M : X → ℝ} {m : ℝ}
    (hL : LionsAlternative E M G m) (hneg : groundEnergy E M m < 0)
    (hsub : StrictSubadditiveAt (groundEnergy E M) m) {u : ℕ → X}
    (hu : IsMinimizingSeq E M m u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (g : ℕ → G) (a : X),
      Tendsto (fun k => g k • u (φ k)) atTop (𝓝 a) := by
  obtain ⟨φ, hφ, h⟩ := hL u hu
  have hlim : liminf (fun k => E (u (φ k))) atTop = groundEnergy E M m :=
    (hu.2.comp hφ.tendsto_atTop).liminf_eq
  rcases h with h | h | ⟨α, hα, hαm, h⟩
  · exact ⟨φ, hφ, h⟩
  · exact absurd (hlim ▸ h) (not_le.2 hneg)
  · exact absurd (hlim ▸ h) (not_le.2 (hsub α hα hαm))

/-- Under Lions' alternative, negative energy and strict subadditivity, the constrained
problem has a minimizer, provided the energy and mass are invariant under the symmetry, the
energy is lower semicontinuous and the mass is continuous. -/
theorem LionsAlternative.exists_minimizer {E M : X → ℝ} {m : ℝ}
    (hL : LionsAlternative E M G m) (hneg : groundEnergy E M m < 0)
    (hsub : StrictSubadditiveAt (groundEnergy E M) m) (hne : (M ⁻¹' {m}).Nonempty)
    (hbdd : BddBelow (E '' (M ⁻¹' {m}))) (hEg : ∀ (g : G) u, E (g • u) = E u)
    (hMg : ∀ (g : G) u, M (g • u) = M u) (hE : LowerSemicontinuous E) (hM : Continuous M) :
    ∃ a, M a = m ∧ E a = groundEnergy E M m := by
  obtain ⟨u, hu⟩ := exists_isMinimizingSeq hne hbdd
  obtain ⟨φ, hφ, g, a, ha⟩ := hL.exists_subseq_tendsto hneg hsub hu
  have hMa : M a = m :=
    tendsto_nhds_unique ((hM.tendsto a).comp ha) (by simp [Function.comp_def, hMg, hu.1])
  have hEv : Tendsto (fun k => E (g k • u (φ k))) atTop (𝓝 (groundEnergy E M m)) := by
    simpa only [hEg, Function.comp_def] using hu.2.comp hφ.tendsto_atTop
  refine ⟨a, hMa, le_antisymm ?_ (csInf_le hbdd ⟨a, hMa, rfl⟩)⟩
  by_contra hlt
  obtain ⟨y, hy₁, hy₂⟩ := exists_between (not_le.1 hlt)
  have hev : ∀ᶠ k in atTop, y < E (g k • u (φ k)) := ha.eventually (hE a y hy₂)
  exact (not_le.2 hy₁) (ge_of_tendsto hEv (hev.mono fun _ h => h.le))

end ConcentrationCompactness
