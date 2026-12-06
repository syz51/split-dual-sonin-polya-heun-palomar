/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic
public import SplitDualSoninPolya.Core.MatrixSplitDualSoninPolya
public import SplitDualSoninPolya.Foundations.JacobiDetDeriv
public import SplitDualSoninPolya.Defs

@[expose] public section

/-!
# End-to-End Closure for Canonical Matrix Split-DSP & Weighted Matrix SL (Lemma 13, Theorem 14, Corollary 15)

Eliminates every residual inverse-derivative and local-only proxy in `MatrixSplitDualSoninPolya.lean`
(Section 5):

1. **Pure-Mathlib Matrix-Inverse Derivative (`hasDerivAt_matrix_inv_of_posDef`):**
   From `H.PosDef` at `t` and entrywise `HasDerivAt H H' t`, proves unconditionally that
   `(H⁻¹)'(t) = -H(t)⁻¹ H'(t) H(t)⁻¹` via `Matrix.inv_def`, `Matrix.adjugate_apply`, and
   `hasDerivAt_det_adjugate_entries`.
2. **Unconditional Global Dual Determinant Monotonicity (`matrix_sdsp_dual_det_monotonicity_unconditional`):**
   Eliminates the assumed `Hinv`/`hHinv_d` hypotheses in `canonical_dual_split_dsp_deriv`, proving
   finite-interval monotonicity `(det G₋(t) / det G₋(t₀)) Re(y(t)ᴴ Jᴴ H(t)⁻¹ J y(t)) ≤ ...` on `[t₀, t]`.
3. **Primal Eigenvalue-Product Amplitude Bound (`matrix_sdsp_primal_det_eigenvalue_bound`):**
   Extracts `‖y(t)‖² ≤ ((∏_{j ≠ j₀} μ_j(t)) / det G₊(t₀)) * ℱ₀` from the primal determinant bound
   via `PosDef.isHermitian.spectral_theorem`.
4. **Global Weighted Matrix Sturm–Liouville Monotonicity (`weighted_sl_primal_monotonicity_A_nondecreasing`,
   `weighted_sl_primal_monotonicity_A_nonincreasing`):**
   Global finite-interval monotonicity on `[t₀, t]` for `(A w')' + P w = 0` covering both `A' ⪰ 0`
   (no `det A` factor) and `A' ⪯ 0` (with `det A(t) / det A(t₀)`).
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open Set Filter Topology Matrix

namespace SplitDualSoninPolya

section MatrixInverseAndDual

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Pure-Mathlib Matrix-Inverse Derivative Formula (`(H⁻¹)' = -H⁻¹ H' H⁻¹`):**
For ANY matrix path `H : ℝ → Matrix m m ℂ` invertible at `t` (`(H t).det ≠ 0`) with entrywise
derivative `H'` at `t`, the pointwise inverse `s ↦ (H s)⁻¹` is entrywise differentiable at `t`
with exact derivative `-(H t)⁻¹ * H' * (H t)⁻¹`. -/
theorem hasDerivAt_matrix_inv_of_det_ne_zero
    {H : ℝ → Matrix m m ℂ} {H' : Matrix m m ℂ} {t : ℝ}
    (hdet : (H t).det ≠ 0)
    (hH_d : ∀ i j : m, HasDerivAt (fun s => H s i j) (H' i j) t) :
    ∀ i j : m, HasDerivAt (fun s => (H s)⁻¹ i j) ((-((H t)⁻¹ * H' * (H t)⁻¹)) i j) t := by
  have hunit : IsUnit (H t).det := isUnit_iff_ne_zero.mpr hdet
  have hdet_d : HasDerivAt (fun s => (H s).det) ((H t).adjugate * H').trace t :=
    hasDerivAt_det_adjugate_entries hH_d
  have hadj_diff : ∀ i j : m, DifferentiableAt ℝ (fun s => (H s).adjugate i j) t := by
    intro i j
    let G : ℝ → Matrix m m ℂ := fun s => (H s).updateRow j (Pi.single i (1 : ℂ) : m → ℂ)
    let G' : Matrix m m ℂ := H'.updateRow j 0
    have hG_d : ∀ r c : m, HasDerivAt (fun s => G s r c) (G' r c) t := by
      intro r c
      by_cases hr : r = j
      · subst hr
        simpa [G, G', Matrix.updateRow_self] using hasDerivAt_const t ((Pi.single i (1 : ℂ) : m → ℂ) c)
      · simpa [G, G', Matrix.updateRow_ne hr] using hH_d r c
    have hdetG := hasDerivAt_det_adjugate_entries hG_d
    have heq : (fun s => (H s).adjugate i j) = fun s => (G s).det := by
      funext s; exact Matrix.adjugate_apply (H s) i j
    rw [heq]
    exact hdetG.differentiableAt
  have hinv_diff : ∀ i j : m, DifferentiableAt ℝ (fun s => (H s)⁻¹ i j) t := by
    intro i j
    have hev : (fun s => (H s)⁻¹ i j) =ᶠ[𝓝 t] fun s => (H s).det⁻¹ * (H s).adjugate i j := by
      filter_upwards [hdet_d.continuousAt.eventually_ne hdet] with s hs
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (hdet_d.differentiableAt.inv hdet).mul (hadj_diff i j)
  let K' : Matrix m m ℂ := Matrix.of fun i j => deriv (fun s => (H s)⁻¹ i j) t
  have hK_d : ∀ i j : m, HasDerivAt (fun s => (H s)⁻¹ i j) (K' i j) t :=
    fun i j => (hinv_diff i j).hasDerivAt
  have hprod_zero : H' * (H t)⁻¹ + H t * K' = 0 := by
    ext i j
    have hev_prod : (fun s => (H s * (H s)⁻¹) i j) =ᶠ[𝓝 t] fun _ => (1 : Matrix m m ℂ) i j := by
      filter_upwards [hdet_d.continuousAt.eventually_ne hdet] with s hs
      rw [Matrix.mul_nonsing_inv (H s) (isUnit_iff_ne_zero.mpr hs)]
    have hd_zero : HasDerivAt (fun s => (H s * (H s)⁻¹) i j) 0 t :=
      (hasDerivAt_const t ((1 : Matrix m m ℂ) i j)).congr_of_eventuallyEq hev_prod
    have hd_rule : HasDerivAt (fun s => (H s * (H s)⁻¹) i j) ((H' * (H t)⁻¹ + H t * K') i j) t := by
      have hfun : (fun s => (H s * (H s)⁻¹) i j) = fun s => ∑ k : m, H s i k * (H s)⁻¹ k j := by
        funext s; rfl
      rw [hfun]
      have hsum : HasDerivAt (fun s => ∑ k : m, H s i k * (H s)⁻¹ k j)
          (∑ k : m, (H' i k * (H t)⁻¹ k j + H t i k * K' k j)) t :=
        HasDerivAt.fun_sum fun k _ => (hH_d i k).fun_mul (hK_d k j)
      refine hsum.congr_deriv ?_
      simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    exact hd_rule.unique hd_zero
  have hK_eq : K' = -((H t)⁻¹ * H' * (H t)⁻¹) := by
    have hmul := congrArg ((H t)⁻¹ * ·) hprod_zero
    rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc (H t)⁻¹ (H t) K',
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul, ← Matrix.mul_assoc] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  intro i j
  rw [← hK_eq]
  exact hK_d i j

/-- Positive-definite specialization of `hasDerivAt_matrix_inv_of_det_ne_zero`. -/
theorem hasDerivAt_matrix_inv_of_posDef
    {H : ℝ → Matrix m m ℂ} {H' : Matrix m m ℂ} {t : ℝ}
    (hH : (H t).PosDef)
    (hH_d : ∀ i j : m, HasDerivAt (fun s => H s i j) (H' i j) t) :
    ∀ i j : m, HasDerivAt (fun s => (H s)⁻¹ i j) ((-((H t)⁻¹ * H' * (H t)⁻¹)) i j) t :=
  hasDerivAt_matrix_inv_of_det_ne_zero (ne_of_gt hH.det_pos) hH_d

/-- **Unconditional Primal Determinant Split-DSP Monotonicity:**
Global finite-interval monotonicity
`(det(H₊(t₀) + Λ₋).re / det(H₊(t) + Λ₋).re) Re(y(t)ᴴ (H₋(t) + H₊(t)) y(t)) ≤ Re(y(t₀)ᴴ (H₋(t₀) + H₊(t₀)) y(t₀))`
directly from entrywise `HasDerivAt`, Jacobi's determinant formula, and PSD congruence trace dominance,
with zero commutativity between `H₋` and `H₊`. -/
theorem matrix_sdsp_determinant_monotonicity_unconditional
    (J Λm : Matrix m m ℂ) (hJ : Jᴴ = -J)
    (Hm Hp Hm' Hp' : ℝ → Matrix m m ℂ) (y y' : ℝ → m → ℂ)
    (t₀ t : ℝ) (ht₀_le : t₀ ≤ t)
    (hHm_h : ∀ s ∈ Icc t₀ t, (Hm s).IsHermitian)
    (hHp_h : ∀ s ∈ Icc t₀ t, (Hp s).IsHermitian)
    (hGp_pd : ∀ s ∈ Icc t₀ t, (Hp s + Λm).PosDef)
    (hHm_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Hm u i j) (Hm' s i j) s)
    (hHp_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Hp u i j) (Hp' s i j) s)
    (hy_d : ∀ s ∈ Icc t₀ t, ∀ i, HasDerivAt (fun u => y u i) (y' s i) s)
    (hode : ∀ s ∈ Icc t₀ t, J *ᵥ y' s = -((Hm s + Hp s) *ᵥ y s))
    (hHm'_le : ∀ s ∈ Icc t₀ t, (-(Hm' s)).PosSemidef)
    (hHp'_ge : ∀ s ∈ Icc t₀ t, (Hp' s).PosSemidef)
    (hHm_ge : ∀ s ∈ Icc t₀ t, (Hm s - Λm).PosSemidef) :
    (((Hp t₀ + Λm).det).re / ((Hp t + Λm).det).re) * sdspQuadFormRe (Hm t + Hp t) (y t) ≤
      sdspQuadFormRe (Hm t₀ + Hp t₀) (y t₀) := by
  let detG : ℝ → ℝ := fun s => ((Hp s + Λm).det).re
  let ω : ℝ → ℝ := fun s => detG t₀ / detG s
  let M : ℝ → ℝ := fun s => ω s * sdspQuadFormRe (Hm s + Hp s) (y s)
  have ht₀_mem : t₀ ∈ Icc t₀ t := ⟨le_rfl, ht₀_le⟩
  have ht_mem : t ∈ Icc t₀ t := ⟨ht₀_le, le_rfl⟩
  have hdet0_pos : 0 < detG t₀ := (Complex.lt_def.mp (hGp_pd t₀ ht₀_mem).det_pos).1
  have hM_deriv : ∀ s ∈ Icc t₀ t, ∃ d : ℝ, HasDerivAt M d s ∧ d ≤ 0 := by
    intro s hs
    have hGp_d : ∀ i j, HasDerivAt (fun u => (Hp u + Λm) i j) (Hp' s i j) s := fun i j => by
      simpa using (hHp_d s hs i j).add_const (Λm i j)
    have hjac := hasDerivAt_re_det_posDef (hGp_pd s hs) hGp_d
    have hcong := posSemidef_congruence_trace_bound (hGp_pd s hs) (hHp'_ge s hs)
    set τ : ℝ := (((Hp s + Λm)⁻¹ * Hp' s).trace).re
    have hω_pos : 0 < ω s := div_pos hdet0_pos hjac.1
    have hω_d : HasDerivAt ω (-(τ * ω s)) s := by
      have hd := (hjac.2.2.inv (ne_of_gt hjac.1)).const_mul (detG t₀)
      refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [ω, detG, div_eq_mul_inv])
        |>.congr_deriv ?_
      dsimp only [ω, detG, τ]
      have hne : ((Hp s + Λm).det).re ≠ 0 := ne_of_gt hjac.1
      field_simp [hne]
    have hstep := canonical_primal_split_dsp_deriv hJ (hHm_h s hs) (hHp_h s hs)
      (hHm_d s hs) (hHp_d s hs) (hy_d s hs) (hode s hs)
      hω_pos hω_d hcong.1 (hHm'_le s hs) hcong.2 (hHm_ge s hs)
    exact ⟨_, hstep.1, hstep.2⟩
  have hanti : AntitoneOn M (Icc t₀ t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hM_deriv s hs; exact hd.continuousAt.continuousWithinAt)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hM_deriv s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs => by obtain ⟨d, hd, hle⟩ := hM_deriv s (interior_subset hs); rw [hd.deriv]; exact hle)
  have hle := hanti ht₀_mem ht_mem ht₀_le
  have hω0 : ω t₀ = 1 := div_self (ne_of_gt hdet0_pos)
  simpa [M, ω, hω0] using hle

/-- **Unconditional Global Dual Determinant Split-DSP Monotonicity:**
Eliminates the assumed `Hinv`/`hHinv_d` hypotheses in `canonical_dual_split_dsp_deriv`, proving
directly from `J y' = -(H₋ + H₊) y` (`Jᴴ = -J`, `H = H₋ + H₊ ≻ 0`, `G₋ = H₋ + Λ₊ ≻ 0`,
`H₋' ⪯ 0 ⪯ H₊'`, `H₊ ⪰ Λ₊`) on `[t₀, t]` that:
`((det G₋(t)).re / (det G₋(t₀)).re) * Re(y(t)ᴴ Jᴴ H(t)⁻¹ J y(t)) ≤ Re(y(t₀)ᴴ Jᴴ H(t₀)⁻¹ J y(t₀))`. -/
theorem matrix_sdsp_dual_det_monotonicity_unconditional
    (J Λp : Matrix m m ℂ) (hJ : Jᴴ = -J)
    (Hm Hp Hm' Hp' : ℝ → Matrix m m ℂ) (y y' : ℝ → m → ℂ)
    (t₀ t : ℝ) (ht₀_le : t₀ ≤ t)
    (hH_pd : ∀ s ∈ Icc t₀ t, (Hm s + Hp s).PosDef)
    (hGm_pd : ∀ s ∈ Icc t₀ t, (Hm s + Λp).PosDef)
    (hHm_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Hm u i j) (Hm' s i j) s)
    (hHp_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Hp u i j) (Hp' s i j) s)
    (hy_d : ∀ s ∈ Icc t₀ t, ∀ i, HasDerivAt (fun u => y u i) (y' s i) s)
    (hode : ∀ s ∈ Icc t₀ t, J *ᵥ y' s = -((Hm s + Hp s) *ᵥ y s))
    (hHm'_le : ∀ s ∈ Icc t₀ t, (-(Hm' s)).PosSemidef)
    (hHp'_ge : ∀ s ∈ Icc t₀ t, (Hp' s).PosSemidef)
    (hHp_ge : ∀ s ∈ Icc t₀ t, (Hp s - Λp).PosSemidef) :
    (((Hm t + Λp).det).re / ((Hm t₀ + Λp).det).re) *
        sdspQuadFormRe (Jᴴ * (Hm t + Hp t)⁻¹ * J) (y t) ≤
      sdspQuadFormRe (Jᴴ * (Hm t₀ + Hp t₀)⁻¹ * J) (y t₀) := by
  let detGm : ℝ → ℝ := fun s => ((Hm s + Λp).det).re
  let ω : ℝ → ℝ := fun s => detGm s / detGm t₀
  let N : ℝ → ℝ := fun s => ω s * sdspQuadFormRe (Jᴴ * (Hm s + Hp s)⁻¹ * J) (y s)
  have ht₀_mem : t₀ ∈ Icc t₀ t := ⟨le_rfl, ht₀_le⟩
  have ht_mem : t ∈ Icc t₀ t := ⟨ht₀_le, le_rfl⟩
  have hdet0_pos : 0 < detGm t₀ := (Complex.lt_def.mp (hGm_pd t₀ ht₀_mem).det_pos).1
  have hN_deriv : ∀ s ∈ Icc t₀ t, ∃ d : ℝ, HasDerivAt N d s ∧ d ≤ 0 := by
    intro s hs
    have hGm_d : ∀ i j, HasDerivAt (fun u => (Hm u + Λp) i j) (Hm' s i j) s := fun i j => by
      simpa using (hHm_d s hs i j).add_const (Λp i j)
    have hjac := hasDerivAt_re_det_posDef (hGm_pd s hs) hGm_d
    have hcong := posSemidef_congruence_trace_bound (hGm_pd s hs) (hHm'_le s hs)
    set τ : ℝ := (((Hm s + Λp)⁻¹ * (-(Hm' s))).trace).re
    have hτ_neg : (((Hm s + Λp)⁻¹ * Hm' s).trace).re = -τ := by
      dsimp only [τ]
      rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, neg_neg]
    have hω_pos : 0 < ω s := div_pos hjac.1 hdet0_pos
    have hω_d : HasDerivAt ω (-(τ * ω s)) s := by
      have hd := hjac.2.2.div_const (detGm t₀)
      refine hd.congr_deriv ?_
      rw [hτ_neg]
      dsimp only [ω, detGm]; ring
    have hH_d : ∀ i j, HasDerivAt (fun u => (Hm u + Hp u) i j) ((Hm' s + Hp' s) i j) s :=
      fun i j => (hHm_d s hs i j).add (hHp_d s hs i j)
    have hHinv_d := hasDerivAt_matrix_inv_of_posDef (hH_pd s hs) hH_d
    have hHm'_bound : (τ • (Hm s + Λp) + Hm' s).PosSemidef := by
      have heq : τ • (Hm s + Λp) + Hm' s = τ • (Hm s + Λp) - (-(Hm' s)) := by simp [sub_neg_eq_add]
      rw [heq]; exact hcong.2
    have hstep := canonical_dual_split_dsp_deriv (Hinv := fun u => (Hm u + Hp u)⁻¹)
      hJ (hH_pd s hs) rfl hHinv_d (hy_d s hs) (hode s hs)
      hω_pos hω_d hcong.1 (hHp'_ge s hs) hHm'_bound (hHp_ge s hs)
    exact ⟨_, hstep.1, hstep.2⟩
  have hanti : AntitoneOn N (Icc t₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hN_deriv s hs; exact hd.continuousAt.continuousWithinAt)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hN_deriv s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs => by obtain ⟨d, hd, hle⟩ := hN_deriv s (interior_subset hs); rw [hd.deriv]; exact hle)
  have hle := hanti ht₀_mem ht_mem ht₀_le
  have hω0 : ω t₀ = 1 := div_self (ne_of_gt hdet0_pos)
  simpa [N, ω, detGm, hω0] using hle

/-- **Primal Eigenvalue-Product Amplitude Bound:**
If `G₊(t) ≻ 0` with eigenvalues `μ_j > 0`, `j₀` achieves `min_j μ_j`, `H(t) ⪰ G₊(t)`, and
`(det G₊(t₀) / det G₊(t)) * Re(yᴴ H(t) y) ≤ ℱ₀` (`det G₊(t₀) > 0`), then
`‖y‖² ≤ ((∏ j ∈ univ.erase j₀, μ_j) / det G₊(t₀)) * ℱ₀`. -/
theorem matrix_sdsp_primal_det_eigenvalue_bound
    {H Gp : Matrix m m ℂ} {y : m → ℂ} {det0 F0 : ℝ} {j₀ : m}
    (hGp : Gp.PosDef) (hH_ge : (H - Gp).PosSemidef) (hdet0 : 0 < det0)
    (hmin : ∀ j : m, hGp.isHermitian.eigenvalues j₀ ≤ hGp.isHermitian.eigenvalues j)
    (hmono : (det0 / (Gp.det).re) * sdspQuadFormRe H y ≤ F0) :
    sdspQuadFormRe 1 y ≤
      ((∏ j ∈ Finset.univ.erase j₀, hGp.isHermitian.eigenvalues j) / det0) * F0 := by
  set U := hGp.isHermitian.eigenvectorUnitary
  set μ : m → ℝ := hGp.isHermitian.eigenvalues
  have hμ_pos : ∀ j : m, 0 < μ j := fun j => hGp.eigenvalues_pos j
  have hdet_prod : (Gp.det).re = ∏ j : m, μ j := by
    have hspec := hGp.isHermitian.spectral_theorem
    have hdetC : Gp.det = ∏ j : m, (μ j : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul,
        mul_right_comm, ← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self,
        Matrix.det_one, one_mul, Matrix.det_diagonal]
      rfl
    rw [hdetC, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hdet_pos : 0 < (Gp.det).re := (Complex.lt_def.mp hGp.det_pos).1
  have hquad_Gp : μ j₀ * sdspQuadFormRe 1 y ≤ sdspQuadFormRe Gp y := by
    have hsub : (Gp - (μ j₀) • (1 : Matrix m m ℂ)).PosSemidef := by
      have hdiag : (Matrix.diagonal (fun j : m => ((μ j - μ j₀ : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro j
        rw [Complex.zero_le_real]
        linarith [hmin j]
      have hconj : (Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal (fun j : m => ((μ j - μ j₀ : ℝ) : ℂ)))).PosSemidef := by
        rw [Unitary.conjStarAlgAut_apply]
        exact hdiag.mul_mul_conjTranspose_same _
      have heq : Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal (fun j : m => ((μ j - μ j₀ : ℝ) : ℂ))) =
          Gp - (μ j₀) • (1 : Matrix m m ℂ) := by
        have hsplit : Matrix.diagonal (fun j : m => ((μ j - μ j₀ : ℝ) : ℂ)) =
            Matrix.diagonal (RCLike.ofReal ∘ μ) - ((μ j₀ : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_sub]
          · simp [hij]
        rw [hsplit, map_sub, map_smul, map_one, ← hGp.isHermitian.spectral_theorem]
        rfl
      rwa [heq] at hconj
    have hq := quadFormRe_nonneg hsub y
    rw [quadFormRe_sub, quadFormRe_smul_real] at hq
    linarith
  have hquad_H : μ j₀ * sdspQuadFormRe 1 y ≤ sdspQuadFormRe H y := by
    have hq := quadFormRe_nonneg hH_ge y
    rw [quadFormRe_sub] at hq
    linarith
  have hfac_eq : (Gp.det).re = μ j₀ * (∏ j ∈ Finset.univ.erase j₀, μ j) := by
    rw [hdet_prod, Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ j₀)]
  have hstep1 : (det0 / (Gp.det).re) * (μ j₀ * sdspQuadFormRe 1 y) ≤ F0 :=
    le_trans (mul_le_mul_of_nonneg_left hquad_H (le_of_lt (div_pos hdet0 hdet_pos))) hmono
  have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase j₀, μ j :=
    Finset.prod_pos fun j _ => hμ_pos j
  have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt (div_pos hprod_pos hdet0))
  have hlhs : ((∏ j ∈ Finset.univ.erase j₀, μ j) / det0) *
      ((det0 / (Gp.det).re) * (μ j₀ * sdspQuadFormRe 1 y)) = sdspQuadFormRe 1 y := by
    rw [hfac_eq]
    field_simp [ne_of_gt hdet0, ne_of_gt (hμ_pos j₀), ne_of_gt hprod_pos]
  linarith

end MatrixInverseAndDual

/-! ## Part 2: Global Weighted Matrix Sturm–Liouville Monotonicity -/

section WeightedMatrixSL

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma fromBlocks_posSemidef_diag {X Y : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (Matrix.fromBlocks X 0 0 Y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hX.isHermitian.eq, hY.isHermitian.eq], fun v => ?_⟩
  let v1 : n → ℂ := v ∘ Sum.inl
  let v2 : n → ℂ := v ∘ Sum.inr
  have hv : v = Sum.elim v1 v2 := by ext x; cases x <;> rfl
  rw [hv, star_sum_elim, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sum_elim_dotProduct_elim]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v1)
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hY).2 v2)

omit [DecidableEq n] in
private lemma fromBlocks_posDef_diag {X Y : Matrix n n ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (Matrix.fromBlocks X 0 0 Y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hX.isHermitian.eq, hY.isHermitian.eq], fun v hv => ?_⟩
  let v1 : n → ℂ := v ∘ Sum.inl
  let v2 : n → ℂ := v ∘ Sum.inr
  have hveq : v = Sum.elim v1 v2 := by ext x; cases x <;> rfl
  rw [hveq, star_sum_elim, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sum_elim_dotProduct_elim]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  by_cases h1 : v1 = 0
  · have h2 : v2 ≠ 0 := by
      intro h2; apply hv; rw [hveq, h1, h2]; ext x; cases x <;> rfl
    rw [h1, Matrix.mulVec_zero, dotProduct_zero, zero_add]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hY).2 h2
  · exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 h1)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hY.posSemidef).2 v2)

/-- **Global Weighted Matrix SL Monotonicity (Case 1: `A' ⪰ 0`, NO `det A` factor):**
For `(A w')' + (P₋ + P₊) w = 0` on `[t₀, t]` with `A ≻ 0`, `A' ⪰ 0`, `P₋' ⪯ 0 ⪯ P₊'`,
`P₋ ⪰ Λ₋`, `G₊ = P₊ + Λ₋ ≻ 0`:
`((det G₊(t₀)).re / (det G₊(t)).re) * (Re(w(t)ᴴ P(t) w(t)) + Re(w'(t)ᴴ A(t) w'(t))) ≤ Re(w(t₀)ᴴ P(t₀) w(t₀)) + Re(w'(t₀)ᴴ A(t₀) w'(t₀))`. -/
theorem weighted_sl_primal_monotonicity_A_nondecreasing
    (Λm : Matrix n n ℂ) (A A' Pm Pp Pm' Pp' : ℝ → Matrix n n ℂ)
    (w w' v' : ℝ → n → ℂ) (t₀ t : ℝ) (ht₀_le : t₀ ≤ t)
    (hA_pd : ∀ s ∈ Icc t₀ t, (A s).PosDef)
    (hA'_ge : ∀ s ∈ Icc t₀ t, (A' s).PosSemidef)
    (hPm_h : ∀ s ∈ Icc t₀ t, (Pm s).IsHermitian)
    (hPp_h : ∀ s ∈ Icc t₀ t, (Pp s).IsHermitian)
    (hGp_pd : ∀ s ∈ Icc t₀ t, (Pp s + Λm).PosDef)
    (hA_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => A u i j) (A' s i j) s)
    (hPm_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Pm u i j) (Pm' s i j) s)
    (hPp_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Pp u i j) (Pp' s i j) s)
    (hw_d : ∀ s ∈ Icc t₀ t, ∀ i, HasDerivAt (fun u => w u i) (w' s i) s)
    (hv_d : ∀ s ∈ Icc t₀ t, ∀ i, HasDerivAt (fun u => (A u *ᵥ w' u) i) (v' s i) s)
    (hode : ∀ s ∈ Icc t₀ t, v' s = -((Pm s + Pp s) *ᵥ w s))
    (hPm'_le : ∀ s ∈ Icc t₀ t, (-(Pm' s)).PosSemidef)
    (hPp'_ge : ∀ s ∈ Icc t₀ t, (Pp' s).PosSemidef)
    (hPm_ge : ∀ s ∈ Icc t₀ t, (Pm s - Λm).PosSemidef) :
    (((Pp t₀ + Λm).det).re / ((Pp t + Λm).det).re) *
        (sdspQuadFormRe (Pm t + Pp t) (w t) + sdspQuadFormRe (A t) (w' t)) ≤
      sdspQuadFormRe (Pm t₀ + Pp t₀) (w t₀) + sdspQuadFormRe (A t₀) (w' t₀) := by
  let J : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 1 (-1) 0
  let Hm : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pm s) 0 0 (A s)⁻¹
  let Hp : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pp s) 0 0 0
  let Hm' : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s =>
    Matrix.fromBlocks (Pm' s) 0 0 (-((A s)⁻¹ * A' s * (A s)⁻¹))
  let Hp' : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pp' s) 0 0 0
  let ΛM : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks Λm 0 0 0
  let y : ℝ → (n ⊕ n) → ℂ := fun s => Sum.elim (w s) (A s *ᵥ w' s)
  let y' : ℝ → (n ⊕ n) → ℂ := fun s => Sum.elim (w' s) (v' s)
  let detG : ℝ → ℝ := fun s => ((Pp s + Λm).det).re
  let ω : ℝ → ℝ := fun s => detG t₀ / detG s
  let M : ℝ → ℝ := fun s => ω s * sdspQuadFormRe (Hm s + Hp s) (y s)
  have ht₀_mem : t₀ ∈ Icc t₀ t := ⟨le_rfl, ht₀_le⟩
  have ht_mem : t ∈ Icc t₀ t := ⟨ht₀_le, le_rfl⟩
  have hdet0_pos : 0 < detG t₀ := (Complex.lt_def.mp (hGp_pd t₀ ht₀_mem).det_pos).1
  have hM_deriv : ∀ s ∈ Icc t₀ t, ∃ d : ℝ, HasDerivAt M d s ∧ d ≤ 0 := by
    intro s hs
    have hemb := weighted_sl_canonical_embedding (P := Pm s + Pp s) (hA_pd s hs) (w s) (w' s) (v' s)
    have hGp_d : ∀ i j, HasDerivAt (fun u => (Pp u + Λm) i j) (Pp' s i j) s := fun i j => by
      simpa using (hPp_d s hs i j).add_const (Λm i j)
    have hjac := hasDerivAt_re_det_posDef (hGp_pd s hs) hGp_d
    have hcong := posSemidef_congruence_trace_bound (hGp_pd s hs) (hPp'_ge s hs)
    set τ : ℝ := (((Pp s + Λm)⁻¹ * Pp' s).trace).re
    have hω_pos : 0 < ω s := div_pos hdet0_pos hjac.1
    have hω_d : HasDerivAt ω (-(τ * ω s)) s := by
      have hd := (hjac.2.2.inv (ne_of_gt hjac.1)).const_mul (detG t₀)
      refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp [ω, detG, div_eq_mul_inv])
        |>.congr_deriv ?_
      dsimp only [ω, detG, τ]
      have hne : ((Pp s + Λm).det).re ≠ 0 := ne_of_gt hjac.1
      field_simp [hne]
    have hAinv_d := hasDerivAt_matrix_inv_of_posDef (hA_pd s hs) (hA_d s hs)
    have hAinv_h : ((A s)⁻¹).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, (hA_pd s hs).isHermitian.eq]
    have hAinv_psd : ((A s)⁻¹).PosSemidef := (Matrix.posDef_inv_iff.mpr (hA_pd s hs)).posSemidef
    have hAinv'_neg : (-(-((A s)⁻¹ * A' s * (A s)⁻¹))).PosSemidef := by
      rw [neg_neg]
      have h1 : (A s)⁻¹ * A' s * (A s)⁻¹ = ((A s)⁻¹)ᴴ * A' s * (A s)⁻¹ := by rw [hAinv_h.eq]
      rw [h1]
      exact (hA'_ge s hs).conjTranspose_mul_mul_same _
    have hH_sum : Hm s + Hp s = Matrix.fromBlocks (Pm s + Pp s) 0 0 (A s)⁻¹ := by
      dsimp only [Hm, Hp]; rw [Matrix.fromBlocks_add]; simp
    have hstep := canonical_primal_split_dsp_deriv (J := J) (Λm := ΛM)
      (Hm := Hm) (Hp := Hp) (Hm' := Hm') (Hp' := Hp') (y := y) (y' := y') (ω := ω) (τ := τ)
      hemb.1
      (by dsimp only [Hm]; rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
            Matrix.conjTranspose_zero, (hPm_h s hs).eq, hAinv_h.eq])
      (by dsimp only [Hp]; rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
            Matrix.conjTranspose_zero, (hPp_h s hs).eq])
      (fun i j => by
        cases i <;> cases j
        · simpa [Hm, Hm'] using hPm_d s hs _ _
        · simpa [Hm, Hm'] using hasDerivAt_const s (0 : ℂ)
        · simpa [Hm, Hm'] using hasDerivAt_const s (0 : ℂ)
        · simpa [Hm, Hm'] using hAinv_d _ _)
      (fun i j => by cases i <;> cases j <;> simp [Hp, Hp', hPp_d s hs, hasDerivAt_const])
      (fun i => by cases i <;> simp [y, y', hw_d s hs, hv_d s hs])
      (by rw [hH_sum]; exact hemb.2.1.mpr (hode s hs))
      hω_pos hω_d hcong.1
      (by
        have heq : -(Hm' s) = Matrix.fromBlocks (-(Pm' s)) 0 0 (-(-((A s)⁻¹ * A' s * (A s)⁻¹))) := by
          dsimp only [Hm']; rw [Matrix.fromBlocks_neg]; simp
        rw [heq]; exact fromBlocks_posSemidef_diag (hPm'_le s hs) hAinv'_neg)
      (by
        have heq : τ • (Hp s + ΛM) - Hp' s = Matrix.fromBlocks (τ • (Pp s + Λm) - Pp' s) 0 0 0 := by
          dsimp only [Hp, ΛM, Hp']; ext i j; cases i <;> cases j <;> simp
        rw [heq]; exact fromBlocks_posSemidef_diag hcong.2 Matrix.PosSemidef.zero)
      (by
        have heq : Hm s - ΛM = Matrix.fromBlocks (Pm s - Λm) 0 0 (A s)⁻¹ := by
          dsimp only [Hm, ΛM]; ext i j; cases i <;> cases j <;> simp
        rw [heq]; exact fromBlocks_posSemidef_diag (hPm_ge s hs) hAinv_psd)
    exact ⟨_, hstep.1, hstep.2⟩
  have hanti : AntitoneOn M (Icc t₀ t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hM_deriv s hs; exact hd.continuousAt.continuousWithinAt)
      (fun s hs => by obtain ⟨_, hd, _⟩ := hM_deriv s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs => by obtain ⟨d, hd, hle⟩ := hM_deriv s (interior_subset hs); rw [hd.deriv]; exact hle)
  have hle := hanti ht₀_mem ht_mem ht₀_le
  have hω0 : ω t₀ = 1 := div_self (ne_of_gt hdet0_pos)
  have hEt := (weighted_sl_canonical_embedding (P := Pm t + Pp t) (hA_pd t ht_mem) (w t) (w' t) (v' t)).2.2.1
  have hE0 := (weighted_sl_canonical_embedding (P := Pm t₀ + Pp t₀) (hA_pd t₀ ht₀_mem) (w t₀) (w' t₀) (v' t₀)).2.2.1
  have hHt : Hm t + Hp t = Matrix.fromBlocks (Pm t + Pp t) 0 0 (A t)⁻¹ := by
    dsimp only [Hm, Hp]; rw [Matrix.fromBlocks_add]; simp
  have hH0 : Hm t₀ + Hp t₀ = Matrix.fromBlocks (Pm t₀ + Pp t₀) 0 0 (A t₀)⁻¹ := by
    dsimp only [Hm, Hp]; rw [Matrix.fromBlocks_add]; simp
  dsimp only [M, ω, detG] at hle
  rw [hHt, hH0, hEt, hE0, div_self (ne_of_gt hdet0_pos), one_mul] at hle
  exact hle

/-- **Global Weighted Matrix SL Monotonicity (Case 2: `A' ⪯ 0`, with `det A(t) / det A(t₀)`):**
For `(A w')' + (P₋ + P₊) w = 0` on `[t₀, t]` with `A ≻ 0`, `A' ⪯ 0`, `P₋' ⪯ 0 ⪯ P₊'`,
`P₋ ⪰ Λ₋`, `G₊ = P₊ + Λ₋ ≻ 0`:
`(((det G₊(t₀)).re / (det G₊(t)).re) * ((det A(t)).re / (det A(t₀)).re)) * (Re(w(t)ᴴ P(t) w(t)) + Re(w'(t)ᴴ A(t) w'(t))) ≤ ...`. -/
theorem weighted_sl_primal_monotonicity_A_nonincreasing
    (Λm : Matrix n n ℂ) (A A' Pm Pp Pm' Pp' : ℝ → Matrix n n ℂ)
    (w w' v' : ℝ → n → ℂ) (t₀ t : ℝ) (ht₀_le : t₀ ≤ t)
    (hA_pd : ∀ s ∈ Icc t₀ t, (A s).PosDef)
    (hA'_le : ∀ s ∈ Icc t₀ t, (-(A' s)).PosSemidef)
    (hPm_h : ∀ s ∈ Icc t₀ t, (Pm s).IsHermitian)
    (hPp_h : ∀ s ∈ Icc t₀ t, (Pp s).IsHermitian)
    (hGp_pd : ∀ s ∈ Icc t₀ t, (Pp s + Λm).PosDef)
    (hA_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => A u i j) (A' s i j) s)
    (hPm_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Pm u i j) (Pm' s i j) s)
    (hPp_d : ∀ s ∈ Icc t₀ t, ∀ i j, HasDerivAt (fun u => Pp u i j) (Pp' s i j) s)
    (hw_d : ∀ s ∈ Icc t₀ t, ∀ i, HasDerivAt (fun u => w u i) (w' s i) s)
    (hv_d : ∀ s ∈ Icc t₀ t, ∀ i, HasDerivAt (fun u => (A u *ᵥ w' u) i) (v' s i) s)
    (hode : ∀ s ∈ Icc t₀ t, v' s = -((Pm s + Pp s) *ᵥ w s))
    (hPm'_le : ∀ s ∈ Icc t₀ t, (-(Pm' s)).PosSemidef)
    (hPp'_ge : ∀ s ∈ Icc t₀ t, (Pp' s).PosSemidef)
    (hPm_ge : ∀ s ∈ Icc t₀ t, (Pm s - Λm).PosSemidef) :
    ((((Pp t₀ + Λm).det).re / ((Pp t + Λm).det).re) * (((A t).det).re / ((A t₀).det).re)) *
        (sdspQuadFormRe (Pm t + Pp t) (w t) + sdspQuadFormRe (A t) (w' t)) ≤
      sdspQuadFormRe (Pm t₀ + Pp t₀) (w t₀) + sdspQuadFormRe (A t₀) (w' t₀) := by
  let J : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 1 (-1) 0
  let Hm : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pm s) 0 0 0
  let Hp : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pp s) 0 0 (A s)⁻¹
  let Hm' : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => Matrix.fromBlocks (Pm' s) 0 0 0
  let Hp' : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s =>
    Matrix.fromBlocks (Pp' s) 0 0 (-((A s)⁻¹ * A' s * (A s)⁻¹))
  let ΛM : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks Λm 0 0 0
  let y : ℝ → (n ⊕ n) → ℂ := fun s => Sum.elim (w s) (A s *ᵥ w' s)
  let y' : ℝ → (n ⊕ n) → ℂ := fun s => Sum.elim (w' s) (v' s)
  have hmono := matrix_sdsp_determinant_monotonicity_unconditional J ΛM
    (by dsimp only [J]; rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]; simp)
    Hm Hp Hm' Hp' y y' t₀ t ht₀_le
    (fun s hs => by dsimp only [Hm]; rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, (hPm_h s hs).eq])
    (fun s hs => by
      have hAinv_h : ((A s)⁻¹).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, (hA_pd s hs).isHermitian.eq]
      dsimp only [Hp]; rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
        Matrix.conjTranspose_zero, (hPp_h s hs).eq, hAinv_h.eq])
    (fun s hs => by
      have heq : Hp s + ΛM = Matrix.fromBlocks (Pp s + Λm) 0 0 (A s)⁻¹ := by
        dsimp only [Hp, ΛM]; rw [Matrix.fromBlocks_add]; simp
      rw [heq]; exact fromBlocks_posDef_diag (hGp_pd s hs) (Matrix.posDef_inv_iff.mpr (hA_pd s hs)))
    (fun s hs i j => by cases i <;> cases j <;> simp [Hm, Hm', hPm_d s hs, hasDerivAt_const])
    (fun s hs i j => by
      cases i <;> cases j
      · simpa [Hp, Hp'] using hPp_d s hs _ _
      · simpa [Hp, Hp'] using hasDerivAt_const s (0 : ℂ)
      · simpa [Hp, Hp'] using hasDerivAt_const s (0 : ℂ)
      · simpa [Hp, Hp'] using hasDerivAt_matrix_inv_of_posDef (hA_pd s hs) (hA_d s hs) _ _)
    (fun s hs i => by cases i <;> simp [y, y', hw_d s hs, hv_d s hs])
    (fun s hs => by
      have hH_sum : Hm s + Hp s = Matrix.fromBlocks (Pm s + Pp s) 0 0 (A s)⁻¹ := by
        dsimp only [Hm, Hp]; rw [Matrix.fromBlocks_add]; simp
      rw [hH_sum]
      exact (weighted_sl_canonical_embedding (P := Pm s + Pp s) (hA_pd s hs) (w s) (w' s) (v' s)).2.1.mpr (hode s hs))
    (fun s hs => by
      have heq : -(Hm' s) = Matrix.fromBlocks (-(Pm' s)) 0 0 0 := by
        dsimp only [Hm']; rw [Matrix.fromBlocks_neg]; simp
      rw [heq]; exact fromBlocks_posSemidef_diag (hPm'_le s hs) Matrix.PosSemidef.zero)
    (fun s hs => by
      have hAinv_h : ((A s)⁻¹)ᴴ = (A s)⁻¹ := by
        rw [Matrix.conjTranspose_nonsing_inv, (hA_pd s hs).isHermitian.eq]
      have hpos : (-((A s)⁻¹ * A' s * (A s)⁻¹)).PosSemidef := by
        have h1 : -((A s)⁻¹ * A' s * (A s)⁻¹) = ((A s)⁻¹)ᴴ * (-(A' s)) * (A s)⁻¹ := by
          rw [hAinv_h, Matrix.mul_neg, Matrix.neg_mul]
        rw [h1]; exact (hA'_le s hs).conjTranspose_mul_mul_same _
      exact fromBlocks_posSemidef_diag (hPp'_ge s hs) hpos)
    (fun s hs => by
      have heq : Hm s - ΛM = Matrix.fromBlocks (Pm s - Λm) 0 0 0 := by
        dsimp only [Hm, ΛM]; ext i j; cases i <;> cases j <;> simp
      rw [heq]; exact fromBlocks_posSemidef_diag (hPm_ge s hs) Matrix.PosSemidef.zero)
  have hdet_eq : ∀ s ∈ Icc t₀ t,
      ((Hp s + ΛM).det).re = ((Pp s + Λm).det).re / ((A s).det).re := by
    intro s hs
    have heq : Hp s + ΛM = Matrix.fromBlocks (Pp s + Λm) 0 0 (A s)⁻¹ := by
      dsimp only [Hp, ΛM]; rw [Matrix.fromBlocks_add]; simp
    rw [heq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_nonsing_inv]
    have hGpos := Complex.lt_def.mp (hGp_pd s hs).det_pos
    have hApos := Complex.lt_def.mp (hA_pd s hs).det_pos
    have hAne : (A s).det ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hApos; linarith
    rw [Ring.inverse_eq_inv', Complex.mul_re, Complex.inv_re, Complex.inv_im,
      ← hGpos.2, ← hApos.2, Complex.normSq_apply, ← hApos.2]
    simp only [Complex.zero_im, neg_zero, zero_div, mul_zero, add_zero, sub_zero]
    have hAne_re : ((A s).det).re ≠ 0 := ne_of_gt hApos.1
    field_simp [hAne_re]
  have ht₀_mem : t₀ ∈ Icc t₀ t := ⟨le_rfl, ht₀_le⟩
  have ht_mem : t ∈ Icc t₀ t := ⟨ht₀_le, le_rfl⟩
  rw [hdet_eq t₀ ht₀_mem, hdet_eq t ht_mem] at hmono
  have hEt := (weighted_sl_canonical_embedding (P := Pm t + Pp t) (hA_pd t ht_mem) (w t) (w' t) (v' t)).2.2.1
  have hE0 := (weighted_sl_canonical_embedding (P := Pm t₀ + Pp t₀) (hA_pd t₀ ht₀_mem) (w t₀) (w' t₀) (v' t₀)).2.2.1
  have hHt : Hm t + Hp t = Matrix.fromBlocks (Pm t + Pp t) 0 0 (A t)⁻¹ := by
    dsimp only [Hm, Hp]; rw [Matrix.fromBlocks_add]; simp
  have hH0 : Hm t₀ + Hp t₀ = Matrix.fromBlocks (Pm t₀ + Pp t₀) 0 0 (A t₀)⁻¹ := by
    dsimp only [Hm, Hp]; rw [Matrix.fromBlocks_add]; simp
  rw [hHt, hH0, hEt, hE0] at hmono
  have hfac : (((Pp t₀ + Λm).det).re / ((A t₀).det).re) / (((Pp t + Λm).det).re / ((A t).det).re) =
      (((Pp t₀ + Λm).det).re / ((Pp t + Λm).det).re) * (((A t).det).re / ((A t₀).det).re) := by
    have hA0 : ((A t₀).det).re ≠ 0 := ne_of_gt (Complex.lt_def.mp (hA_pd t₀ ht₀_mem).det_pos).1
    have hAt : ((A t).det).re ≠ 0 := ne_of_gt (Complex.lt_def.mp (hA_pd t ht_mem).det_pos).1
    have hGt : ((Pp t + Λm).det).re ≠ 0 := ne_of_gt (Complex.lt_def.mp (hGp_pd t ht_mem).det_pos).1
    field_simp [hA0, hAt, hGt]
  rwa [hfac] at hmono

end WeightedMatrixSL

/-! ## Concrete Non-Vacuity Witness -/

/-- **Witness (Unconditional Dual Determinant Monotonicity on Constant `2 × 2` Canonical Oscillator):**
Certifies `matrix_sdsp_dual_det_monotonicity_unconditional` with ZERO assumed `Hinv`/`hHinv_d`. -/
example :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let H : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) + 1
    let y : ℝ → Fin 2 → ℂ := fun s => ![(Real.cos (2 * s) : ℂ), -(Real.sin (2 * s) : ℂ)]
    ((((1 : Matrix (Fin 2) (Fin 2) ℂ) + 0).det).re / (((1 : Matrix (Fin 2) (Fin 2) ℂ) + 0).det).re) *
        sdspQuadFormRe (Jᴴ * H⁻¹ * J) (y 1) ≤
      sdspQuadFormRe (Jᴴ * H⁻¹ * J) (y 0) := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  let y : ℝ → Fin 2 → ℂ := fun s => ![(Real.cos (2 * s) : ℂ), -(Real.sin (2 * s) : ℂ)]
  let y' : ℝ → Fin 2 → ℂ := fun s => ![(-2 * Real.sin (2 * s) : ℂ), (-2 * Real.cos (2 * s) : ℂ)]
  exact matrix_sdsp_dual_det_monotonicity_unconditional J 0
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [J])
    (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) y y' 0 1 zero_le_one
    (fun _ _ => (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).add Matrix.PosDef.one)
    (fun _ _ => by simpa using Matrix.PosDef.one (n := Fin 2) (R := ℂ))
    (fun s _ i j => by simpa using hasDerivAt_const s ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))
    (fun s _ i j => by simpa using hasDerivAt_const s ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))
    (fun s _ i => by
      fin_cases i
      · have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        have h1 : HasDerivAt (fun u : ℝ => Real.cos (2 * u)) (-2 * Real.sin (2 * s)) s := by
          refine ((Real.hasDerivAt_cos (2 * s)).comp s hlin).congr_deriv ?_; ring
        simpa [y, y'] using h1.ofReal_comp
      · have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        have h1 : HasDerivAt (fun u : ℝ => -(Real.sin (2 * u))) (-2 * Real.cos (2 * s)) s := by
          refine (((Real.hasDerivAt_sin (2 * s)).comp s hlin).neg).congr_deriv ?_; ring
        simpa [y, y'] using h1.ofReal_comp)
    (fun s _ => by
      ext i
      fin_cases i <;>
        (simp only [J, y, y', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply,
          Matrix.add_apply, Matrix.one_apply]; simp; exact Or.inl (by norm_num)))
    (fun _ _ => by simpa using Matrix.PosSemidef.zero (n := Fin 2) (R := ℂ))
    (fun _ _ => Matrix.PosSemidef.zero)
    (fun _ _ => by simpa using Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))

end SplitDualSoninPolya
