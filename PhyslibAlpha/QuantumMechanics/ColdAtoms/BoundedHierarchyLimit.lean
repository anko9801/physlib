/-
Copyright (c) 2026 Physlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import PhyslibAlpha.QuantumMechanics.ColdAtoms.BoundedHierarchy
import Mathlib.Tactic.Linarith

/-!
# Stability of bounded hierarchies under finite-particle truncation

## i. Overview

Let `w N k t` be the error of a finite-particle marginal against a candidate limit. At
levels `k < N` its Duhamel equation can have a defect `e N k`, measured uniformly in time.
This defect may include initial mismatch, internal interactions and an error in the
coupling coefficient. Each fixed-level defect must vanish as `N` increases. No equation
is needed beyond the truncation, and the exponential norm bound only extends to level `N`.

## ii. Key results

- `finite_error_bound` bounds the marginal error by defects from a finite prefix and the
  influence of its terminal level.
- `finite_error_tendstoUniformlyOn` gives fixed-level uniform convergence on a short interval.
- `scaled_meanField_tendstoUniformlyOn` applies this to the finite BBGKY prefactor and
  bounded internal interactions with inverse-particle-number scaling.

## iii. Table of contents

- A. Propagated defects
- B. Convergence of finite hierarchies
- C. Finite mean-field coupling coefficients

## iv. References

- H. Spohn, *Kinetic equations from Hamiltonian dynamics: Markovian limits*,
  Rev. Mod. Phys. 52, 569 (1980). https://doi.org/10.1103/RevModPhys.52.569
-/

@[expose] public noncomputable section

namespace ColdAtoms.BoundedHierarchy

open MeasureTheory Set Filter
open scoped Topology

universe u

variable {X : ℕ → Type u} [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)]
variable {B : ∀ k : ℕ, ℝ → X (k + 1) →L[ℝ] X k}

/-! ## A. Propagated defects -/

/-- A bound on the first `j` Duhamel defects propagated back to level `k`. -/
def propagatedDefect (C T : ℝ) (e : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => e k + C * (k + 1 : ℝ) * T * propagatedDefect C T e (k + 1) j

private lemma propagatedDefect_nonneg {C T : ℝ} {e : ℕ → ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (he : ∀ i, 0 ≤ e i) (k j : ℕ) : 0 ≤ propagatedDefect C T e k j := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [propagatedDefect]
    exact add_nonneg (he k) (mul_nonneg (by positivity) (ih (k + 1)))

/-- A finite number of propagated defects vanish if each fixed-level defect vanishes. -/
lemma propagatedDefect_tendsto_zero (C T : ℝ) {e : ℕ → ℕ → ℝ}
    (he : ∀ k, Tendsto (fun N => e N k) atTop (𝓝 0)) (k j : ℕ) :
    Tendsto (fun N => propagatedDefect C T (e N) k j) atTop (𝓝 0) := by
  induction j generalizing k with
  | zero => exact tendsto_const_nhds
  | succ j ih =>
    simpa only [propagatedDefect, mul_zero, add_zero] using
      (he k).add ((ih (k + 1)).const_mul (C * (k + 1 : ℝ) * T))

/-! ## B. Convergence of finite hierarchies -/

/-- A finite hierarchy error with uniformly bounded defects, ending at level `N`. -/
structure HasDefectOn (B : ∀ k : ℕ, ℝ → X (k + 1) →L[ℝ] X k) (w : ∀ k : ℕ, ℝ → X k)
    (N : ℕ) (T : ℝ) (e : ℕ → ℝ) : Prop where
  /-- The collision terms below the truncation are Bochner integrable. -/
  integrable (k : ℕ) (hk : k < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => B k s (w (k + 1) s)) volume 0 t
  /-- The error left after one collision is bounded uniformly on the time interval. -/
  defect (k : ℕ) (hk : k < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖w k t - ∫ s in 0..t, B k s (w (k + 1) s)‖ ≤ e k

/-- Explicit finite-depth estimate with initial and dynamical errors in the Duhamel residual. -/
lemma finite_error_bound {w : ∀ k : ℕ, ℝ → X k} {N : ℕ} {e : ℕ → ℝ} {C T M R : ℝ}
    (hw : HasDefectOn B w N T e) (hC : 0 ≤ C) (he : ∀ i, 0 ≤ e i)
    (hB : ∀ k t, t ∈ Icc 0 T → ‖B k t‖ ≤ C * (k + 1 : ℝ))
    (hsize : ∀ k ≤ N, ∀ t ∈ Icc 0 T, ‖w k t‖ ≤ M * R ^ k)
    (k j : ℕ) (hkj : k + j ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖w k t‖ ≤ propagatedDefect C T e k j + collisionTail C M R k j t := by
  induction j generalizing k t with
  | zero => simpa [propagatedDefect, collisionTail] using hsize k (by omega) t ht
  | succ j ih =>
    let K := C * (k + 1 : ℝ)
    let E := propagatedDefect C T e (k + 1) j
    have hK : 0 ≤ K := by unfold K; positivity
    have hE : 0 ≤ E := propagatedDefect_nonneg hC (ht.1.trans ht.2) he _ _
    have htail : Continuous (fun s : ℝ => K * collisionTail C M R (k + 1) j s) := by
      unfold collisionTail
      fun_prop
    have hpoint (s : ℝ) (hs : s ∈ Icc 0 t) :
        ‖B k s (w (k + 1) s)‖ ≤ K * E + K * collisionTail C M R (k + 1) j s := by
      rw [← mul_add]
      exact ((B k s).le_opNorm _).trans (mul_le_mul (hB k s ⟨hs.1, hs.2.trans ht.2⟩)
        (ih (k + 1) (by omega) ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _) hK)
    have heq := integral_collisionTail C M R 0 t k j
    simp only [sub_zero] at heq
    have hint := hw.integrable k (by omega) ht
    let I := ∫ s in 0..t, B k s (w (k + 1) s)
    calc
      ‖w k t‖ ≤ ‖w k t - I‖ + ‖I‖ := by simpa using norm_add_le (w k t - I) I
      _ ≤ e k + ∫ s in 0..t, ‖B k s (w (k + 1) s)‖ :=
        add_le_add (hw.defect k (by omega) ht)
          (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ e k + ∫ s in 0..t, (K * E + K * collisionTail C M R (k + 1) j s) := by
        exact add_le_add le_rfl (intervalIntegral.integral_mono_on ht.1 hint.norm
          ((continuous_const.add htail).intervalIntegrable _ _) hpoint)
      _ = e k + (t * (K * E) + collisionTail C M R k (j + 1) t) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (htail.intervalIntegrable _ _)]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, K, heq]
      _ ≤ _ := by
        change _ ≤ (e k + K * T * E) + _
        nlinarith [mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hK hE)]

/-- Fixed-level convergence is uniform in time if every fixed-level defect tends to zero
and the comparison families satisfy a common exponential bound. -/
lemma finite_error_tendstoUniformlyOn {w : ℕ → ∀ k : ℕ, ℝ → X k} {e : ℕ → ℕ → ℝ}
    {C T M R : ℝ} (hw : ∀ N, HasDefectOn B (w N) N T (e N))
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hshort : C * R * T < 1) (he : ∀ N i, 0 ≤ e N i)
    (helim : ∀ k, Tendsto (fun N => e N k) atTop (𝓝 0))
    (hB : ∀ k t, t ∈ Icc 0 T → ‖B k t‖ ≤ C * (k + 1 : ℝ))
    (hsize : ∀ N k, k ≤ N → ∀ t ∈ Icc 0 T, ‖w N k t‖ ≤ M * R ^ k)
    (k : ℕ) : TendstoUniformlyOn (fun N t => w N k t) 0 atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨j, hj⟩ := ((collisionTail_tendsto_zero hM hR (mul_nonneg (mul_nonneg hC hR) hT)
    hshort k).eventually_lt_const hhalf).exists
  filter_upwards [eventually_ge_atTop (k + j),
    (propagatedDefect_tendsto_zero C T helim k j).eventually_lt_const hhalf] with N hN hsmall
  intro t ht
  have htmono : collisionTail C M R k j t ≤ collisionTail C M R k j T := by
    unfold collisionTail
    gcongr
    · exact mul_nonneg (mul_nonneg hC hR) ht.1
    · exact ht.2
  have hb := finite_error_bound (hw N) hC (he N) hB (hsize N) k j hN ht
  simpa [dist_comm] using (show ‖w N k t‖ < ε by linarith)

/-! ## C. Finite mean-field coupling coefficients -/

/-- The finite interaction-picture hierarchy for `N+1` particles. There are `k+1` retained
particles at level `k` and `N-k` external collision partners. `F` collects the internal
interactions before the mean-field factor `1/(N+1)`. -/
structure IsFiniteMeanFieldOn (B : ∀ k : ℕ, ℝ → X (k + 1) →L[ℝ] X k)
    (u F : ∀ k : ℕ, ℝ → X k) (N : ℕ) (T : ℝ) : Prop where
  /-- Integrability of collisions below the terminal level. -/
  integrable (k : ℕ) (hk : k < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => B k s (u (k + 1) s)) volume 0 t
  /-- Internal interactions have a Bochner integral. -/
  internal_integrable (k : ℕ) (hk : k < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (F k) volume 0 t
  /-- The finite Duhamel equation with the reduced number of external collision partners. -/
  duhamel (k : ℕ) (hk : k < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u k t = u k 0 +
      (1 - (k + 1 : ℝ) / (N + 1 : ℝ)) • (∫ s in 0..t, B k s (u (k + 1) s)) +
      (1 / (N + 1 : ℝ)) • (∫ s in 0..t, F k s)

private lemma integral_norm_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} {T t L : ℝ} (ht : t ∈ Icc 0 T) (hL : 0 ≤ L)
    (h : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ L) : ‖∫ s in 0..t, f s‖ ≤ L * T := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := L) ?_).trans
  · rw [sub_zero, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 hL
  · intro s hs
    rw [uIoc_of_le ht.1] at hs
    exact h s ⟨hs.1.le, hs.2.trans ht.2⟩

/-- The BBGKY external coefficient and the internal term produce an inverse-particle-number
defect at every fixed level. `L` and `D` bound the unscaled collision and internal term. -/
lemma IsFiniteMeanFieldOn.hasDefectOn {u v F : ∀ k : ℕ, ℝ → X k} {N : ℕ} {T : ℝ}
    {L D : ℕ → ℝ} (hu : IsFiniteMeanFieldOn B u F N T) (hv : IsSolutionOn B v T)
    (hL : ∀ k, 0 ≤ L k) (hD : ∀ k, 0 ≤ D k)
    (hcol : ∀ k < N, ∀ t ∈ Icc 0 T, ‖B k t (u (k + 1) t)‖ ≤ L k)
    (hint : ∀ k < N, ∀ t ∈ Icc 0 T, ‖F k t‖ ≤ D k) :
    HasDefectOn B (fun k s => u k s - v k s) N T (fun k => ‖u k 0 - v k 0‖ +
      (1 / (N + 1 : ℝ)) * (((k + 1 : ℝ) * L k + D k) * T)) where
  integrable k hk t ht := by
    simpa only [map_sub] using
      (hu.integrable k hk ht).sub (hv.integrable_between k le_rfl ht.1 ht.2)
  defect k hk t ht := by
    let I := ∫ s in 0..t, B k s (u (k + 1) s)
    let J := ∫ s in 0..t, F k s
    let z := u k 0 - v k 0
    let r : ℝ := (k + 1 : ℝ) / (N + 1 : ℝ)
    let q : ℝ := 1 / (N + 1 : ℝ)
    have hr : 0 ≤ r := by unfold r; positivity
    have hq : 0 ≤ q := by unfold q; positivity
    have hrq : r = q * (k + 1 : ℝ) := by unfold r q; ring
    have hI : ‖I‖ ≤ L k * T := integral_norm_bound ht (hL k) (hcol k hk)
    have hJ : ‖J‖ ≤ D k * T := integral_norm_bound ht (hD k) (hint k hk)
    simp_rw [map_sub, intervalIntegral.integral_sub (hu.integrable k hk ht)
      (hv.integrable_between k le_rfl ht.1 ht.2)]
    rw [hu.duhamel k hk ht, hv.duhamel k ht]
    change ‖u k 0 + (1 - r) • I + q • J - (v k 0 + _) - (I - _)‖ ≤ _
    rw [sub_smul, one_smul]
    calc
      _ = ‖(z - r • I) + q • J‖ := by unfold z; congr 1; abel
      _ ≤ (‖z‖ + ‖r • I‖) + ‖q • J‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖z‖ + r * (L k * T)) + q * (D k * T) := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hq]
        gcongr
      _ = _ := by unfold z; rw [hrq]; unfold q; ring

/-- Uniform fixed-level convergence of finite mean-field solutions to a solution of the limiting
hierarchy on a short interval. The unscaled internal force need only be bounded at each fixed
level, uniformly in particle number and time. -/
lemma scaled_meanField_tendstoUniformlyOn {u F : ℕ → ∀ k : ℕ, ℝ → X k}
    {v : ∀ k : ℕ, ℝ → X k} {C M R T : ℝ} {D : ℕ → ℝ}
    (hu : ∀ N, IsFiniteMeanFieldOn B (u N) (F N) N T) (hv : IsSolutionOn B v T)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hM : 0 ≤ M) (hR : 0 ≤ R) (hshort : C * R * T < 1)
    (hB : ∀ k t, t ∈ Icc 0 T → ‖B k t‖ ≤ C * (k + 1 : ℝ))
    (hsizeU : ∀ N k, k ≤ N → ∀ t ∈ Icc 0 T, ‖u N k t‖ ≤ M * R ^ k)
    (hsizeV : ∀ k t, t ∈ Icc 0 T → ‖v k t‖ ≤ M * R ^ k)
    (hD : ∀ k, 0 ≤ D k) (hint : ∀ N k, k < N → ∀ t ∈ Icc 0 T, ‖F N k t‖ ≤ D k)
    (hinit : ∀ k, Tendsto (fun N => ‖u N k 0 - v k 0‖) atTop (𝓝 0))
    (k : ℕ) : TendstoUniformlyOn (fun N t => u N k t) (v k) atTop (Icc 0 T) := by
  let L (i : ℕ) := C * (i + 1 : ℝ) * (M * R ^ (i + 1))
  have hL (i : ℕ) : 0 ≤ L i := by unfold L; positivity
  have hcol N i (hi : i < N) t (ht : t ∈ Icc 0 T) :
      ‖B i t (u N (i + 1) t)‖ ≤ L i :=
    ((B i t).le_opNorm _).trans (mul_le_mul (hB i t ht) (hsizeU N (i + 1) hi t ht)
      (norm_nonneg _) (by positivity))
  have hconv := finite_error_tendstoUniformlyOn
    (fun N => (hu N).hasDefectOn hv hL hD (hcol N) (hint N)) hC hT (add_nonneg hM hM) hR hshort
    (fun N i => by positivity [(hD i), (hL i)]) (fun i => by
      simpa using (hinit i).add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
        (((i + 1 : ℝ) * L i + D i) * T))) hB (fun N i hi t ht => by
      apply (norm_sub_le _ _).trans
      rw [add_mul]
      exact add_le_add (hsizeU N i hi t ht) (hsizeV i t ht)) k
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  simpa [dist_eq_norm_sub, norm_sub_rev] using hconv

end ColdAtoms.BoundedHierarchy
