/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: anko9801
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Physlib.QuantumMechanics.Operators.SpectralTheory.BoundaryTriple

/-!
# Point interactions and the scattering length

The coupling constant of a point interaction fixes the scattering length `a = -1 / (4 π α)`.

## i. Overview

A point interaction in three dimensions is a self-adjoint extension of the Laplacian on functions
vanishing near the origin. On a boundary triple with boundary space `ℂ`, the extensions are the
boundary conditions `Γ₁ f = α Γ₀ f` with `α` real, and these are self-adjoint. Krein's formula
for them involves the scalar `(α - M(z))⁻¹`, which is finite for non-real `z`.

For an `s`-wave `ψ(x) = c₀ / (4 π |x|) + c₁ + o(1)` the boundary values are `Γ₀ ψ = c₀` and
`Γ₁ ψ = c₁`. The zero-energy solution `1 - a / r` has `(Γ₀, Γ₁) = (-4 π a, 1)`, so it satisfies
the boundary condition exactly when `a = -1 / (4 π α)`. At energy `k²` the solution
`sin (k r + δ) / (k r)` has `(Γ₀, Γ₁) = (4 π sin δ / k, cos δ)`, which gives the zero-range
effective-range law `k cot δ = 4 π α = -1 / a`.

## ii. Key results

- `LinearPMap.BoundaryTriple.isSelfAdjoint_pointInteraction` : the point interaction with real
  coupling constant is self-adjoint.
- `LinearPMap.BoundaryTriple.weyl_ne_coupling` : `α - M(z) ≠ 0` for non-real `z`.
- `PointInteraction.zeroEnergy_iff` : **the scattering length** `a = -1 / (4 π α)`.
- `PointInteraction.phaseShift_iff` : the phase shift obeys `k cot δ = 4 π α`.

## iii. Table of contents

- A. Point interactions on a boundary triple
- B. The `s`-wave boundary values
- C. Scattering length and phase shift

## iv. References

* S. Albeverio, F. Gesztesy, R. Høegh-Krohn and H. Holden, *Solvable Models in Quantum
  Mechanics*, Chapter I.1.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

/-! ## A. Point interactions on a boundary triple -/

namespace LinearPMap
namespace BoundaryTriple

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : H →ₗ.[ℂ] H} (T : BoundaryTriple S ℂ) (hS : S.IsSymmetric) (hdense : S.HasDenseDomain)

/-- Multiplication by the coupling constant `α` on the boundary space `ℂ`. -/
def coupling (α : ℝ) : ℂ →ₗ[ℂ] ℂ := (α : ℂ) • LinearMap.id

lemma coupling_isSymmetric (α : ℝ) : (coupling α).IsSymmetric := fun x y => by
  simp [coupling]
  ring

/-- The point interaction with coupling constant `α`: the boundary condition `Γ₁ f = α Γ₀ f`. -/
def pointInteraction (α : ℝ) : H →ₗ.[ℂ] H := T.restrict (coupling α)

include hS hdense in
/-- A point interaction with real coupling constant is self-adjoint. -/
lemma isSelfAdjoint_pointInteraction (α : ℝ) : IsSelfAdjoint (T.pointInteraction α) :=
  T.isSelfAdjoint_restrict hS hdense (coupling_isSymmetric α)

/-- For non-real `z`, the scalar Weyl function never equals a real coupling constant, so
Krein's formula for the point interaction involves the finite scalar `(α - M(z))⁻¹`. -/
lemma weyl_ne_coupling {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) : T.weyl hS hdense hz 1 ≠ α := by
  intro h
  have h1 := T.sub_weyl_injective hS hdense hz (coupling_isSymmetric α)
    (a₁ := 1) (a₂ := 0) (by simp [coupling, h])
  exact one_ne_zero h1

end BoundaryTriple
end LinearPMap

namespace PointInteraction

open Real

/-! ## B. The `s`-wave boundary values -/

/-- A radial profile `ψ(r) = c₀ / (4 π r) + c₁ + o(1)` as `r → 0⁺`. -/
def HasBoundaryValues (ψ : ℝ → ℝ) (c₀ c₁ : ℝ) : Prop :=
  Tendsto (fun r => 4 * π * r * ψ r) (𝓝[>] 0) (𝓝 c₀) ∧
    Tendsto (fun r => ψ r - c₀ / (4 * π * r)) (𝓝[>] 0) (𝓝 c₁)

/-- The radial profile `ψ` satisfies the point-interaction boundary condition `Γ₁ ψ = α Γ₀ ψ`. -/
def SatisfiesCondition (α : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∃ c₀ c₁, HasBoundaryValues ψ c₀ c₁ ∧ c₁ = α * c₀

lemma HasBoundaryValues.unique {ψ : ℝ → ℝ} {c₀ c₁ d₀ d₁ : ℝ} (h : HasBoundaryValues ψ c₀ c₁)
    (h' : HasBoundaryValues ψ d₀ d₁) : c₀ = d₀ ∧ c₁ = d₁ := by
  have h0 := tendsto_nhds_unique h.1 h'.1
  subst h0
  exact ⟨rfl, tendsto_nhds_unique h.2 h'.2⟩

lemma satisfiesCondition_iff {α : ℝ} {ψ : ℝ → ℝ} {c₀ c₁ : ℝ} (h : HasBoundaryValues ψ c₀ c₁) :
    SatisfiesCondition α ψ ↔ c₁ = α * c₀ := by
  refine ⟨fun ⟨d₀, d₁, hd, hα⟩ => ?_, fun hα => ⟨c₀, c₁, h, hα⟩⟩
  obtain ⟨rfl, rfl⟩ := h.unique hd
  exact hα

/-- The zero-energy solution `1 - a / r` has boundary values `(-4 π a, 1)`. -/
lemma hasBoundaryValues_zeroEnergy (a : ℝ) :
    HasBoundaryValues (fun r => 1 - a / r) (-4 * π * a) 1 := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≠ 0 := eventually_nhdsWithin_of_forall fun r hr => hr.ne'
  constructor
  · have hc : Tendsto (fun r : ℝ => 4 * π * r - 4 * π * a) (𝓝[>] 0) (𝓝 (-4 * π * a)) := by
      have : Continuous fun r : ℝ => 4 * π * r - 4 * π * a := by fun_prop
      convert (this.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      ring
    refine hc.congr' (hev.mono fun r hr => ?_)
    field_simp
  · refine tendsto_const_nhds.congr' (hev.mono fun r hr => ?_)
    field_simp
    ring

/-- At energy `k²`, the solution `sin (k r + δ) / (k r)` has boundary values
`(4 π sin δ / k, cos δ)`. -/
lemma hasBoundaryValues_phaseShift {k : ℝ} (hk : k ≠ 0) (δ : ℝ) :
    HasBoundaryValues (fun r => sin (k * r + δ) / (k * r)) (4 * π * sin δ / k) (cos δ) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≠ 0 := eventually_nhdsWithin_of_forall fun r hr => hr.ne'
  constructor
  · have hc : Tendsto (fun r : ℝ => 4 * π * sin (k * r + δ) / k) (𝓝[>] 0)
        (𝓝 (4 * π * sin δ / k)) := by
      have : Continuous fun r : ℝ => 4 * π * sin (k * r + δ) / k := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hc.congr' (hev.mono fun r hr => ?_)
    field_simp
  · -- the slope of `r ↦ sin (k r + δ)` at `0` is `k cos δ`
    have hd : HasDerivAt (fun r : ℝ => sin (k * r + δ)) (k * cos δ) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul k).add_const δ |>.sin
      simpa [mul_comm] using this
    have hs := (hd.tendsto_slope_zero.mono_left (nhdsWithin_mono _
      (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun r hr => (Set.mem_Ioi.mp hr).ne'))).div_const k
    rw [mul_div_cancel_left₀ _ hk] at hs
    refine hs.congr' (hev.mono fun r hr => ?_)
    simp only [zero_add, mul_zero, smul_eq_mul]
    field_simp

/-! ## C. Scattering length and phase shift -/

/-- **Scattering length of a point interaction.** The zero-energy solution `1 - a / r` obeys the
boundary condition with coupling constant `α ≠ 0` exactly when `a = -1 / (4 π α)`. -/
theorem zeroEnergy_iff {α : ℝ} (hα : α ≠ 0) (a : ℝ) :
    SatisfiesCondition α (fun r => 1 - a / r) ↔ a = -1 / (4 * π * α) := by
  rw [satisfiesCondition_iff (hasBoundaryValues_zeroEnergy a), eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Zero-range phase shift.** At energy `k²`, the solution `sin (k r + δ) / (k r)` obeys the
boundary condition with coupling constant `α` exactly when `k cot δ = 4 π α`. -/
lemma phaseShift_iff {α k δ : ℝ} (hk : k ≠ 0) (hδ : sin δ ≠ 0) :
    SatisfiesCondition α (fun r => sin (k * r + δ) / (k * r)) ↔ k * cot δ = 4 * π * α := by
  rw [satisfiesCondition_iff (hasBoundaryValues_phaseShift hk δ), cot_eq_cos_div_sin]
  constructor <;> intro h
  · rw [h]
    field_simp
  · field_simp at h
    rw [mul_div_assoc', eq_div_iff hk]
    linear_combination h

end PointInteraction
