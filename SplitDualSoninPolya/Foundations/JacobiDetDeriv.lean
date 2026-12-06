/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
public import SplitDualSoninPolya.Defs

@[expose] public section

/-!
# Jacobi Determinant-Derivative Formula & Liouville–Jacobi Integral Formula (`Foundations`)

Pure-Mathlib formalization of Jacobi's determinant-derivative formula and Liouville's integral
determinant identity for differentiable / `C¹` real and complex matrix paths:

1. **Adjugate Jacobi Formula (`hasDerivAt_det_adjugate`, `hasDerivAt_det_adjugate_entries`):**
   Valid for ALL differentiable matrix paths `G : ℝ → Matrix m m 𝕜` (`[RCLike 𝕜]`, covering both
   `ℝ` and `ℂ`) WITHOUT invertibility:
   `d/dt det(G(t)) = Tr(adj(G(t)) * G'(t))`.
2. **Invertible Jacobi Formula (`hasDerivAt_det_inv_trace`, `hasDerivAt_det_inv_trace_entries`):**
   Whenever `IsUnit (G t).det`:
   `d/dt det(G(t)) = det(G(t)) * Tr(G(t)⁻¹ * G'(t))`.
3. **Positive-Definite Real-Part Specialization (`hasDerivAt_re_det_posDef`):**
   For complex `PosDef` paths `G(s)`, `(det G(s)).re > 0`, `(det G(s)).im = 0`, and
   `d/dt (det G(t)).re = (Tr(G(t)⁻¹ * G'(t))).re * (det G(t)).re` (exact bridge for `this paper`).
4. **Liouville–Jacobi Integral Formula (`det_eq_det_mul_exp_integral_trace_complex`,
   `det_eq_det_mul_exp_integral_trace_real`):**
   For `C¹` invertible matrix paths on `[t₀, t]`:
   `det(G(t)) = det(G(t₀)) * exp(∫ s in t₀..t, Tr(G(s)⁻¹ * G'(s)))`.
5. **Liouville Linear ODE Formula (`hasDerivAt_det_of_linear_ode`, `liouville_det_ode_formula_complex`,
   `liouville_det_ode_formula_real`, `det_ne_zero_of_linear_ode`):**
   For `X'(s) = A(s) * X(s)` (NO invertibility required on `[t₀, t]`):
   `det(X(t)) = det(X(t₀)) * exp(∫ s in t₀..t, Tr(A(s)))`.
6. **General `[RCLike 𝕜]` Determinant Derivative at Identity (`hasDerivAt_det_of_eq_one_general`):**
   Proves `HasDerivAt (fun s => (A s).det) (A'.trace) t` when `A t = 1` over `ℝ` or `ℂ`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open Matrix Set Filter MeasureTheory intervalIntegral

namespace SplitDualSoninPolya

section AdjugateAndInvertibleJacobi

variable {m : Type*} [Fintype m] [DecidableEq m]
variable {𝕜 : Type*} [RCLike 𝕜]

omit [DecidableEq m] in
/-- Entrywise differentiability of a matrix path `G : ℝ → Matrix m m 𝕜` is equivalent to
matrix-valued differentiability `HasDerivAt G G' t` in the product topology. -/
theorem hasDerivAt_matrix_iff {G : ℝ → Matrix m m 𝕜} {G' : Matrix m m 𝕜} {t : ℝ} :
    HasDerivAt G G' t ↔ ∀ i j : m, HasDerivAt (fun s => G s i j) (G' i j) t := by
  constructor
  · intro hG i j
    have hi : HasDerivAt (fun s => G s i) (G' i) t := (hasDerivAt_pi.mp hG) i
    exact (hasDerivAt_pi.mp hi) j
  · intro hEntries
    refine hasDerivAt_pi.mpr fun i => ?_
    exact hasDerivAt_pi.mpr fun j => hEntries i j

/-- Algebraic Laplace row-sum identity: summing `det (A.updateRow i (B i))` over all rows `i`
equals `Tr (A.adjugate * B)`, with NO invertibility assumption on `A`. -/
theorem sum_det_updateRow_eq_trace_adjugate_mul (A B : Matrix m m 𝕜) :
    (∑ i : m, (A.updateRow i (B i)).det) = (A.adjugate * B).trace := by
  have hrow : ∀ i : m, (A.updateRow i (B i)).det = ∑ j : m, A.adjugate j i * B i j := by
    intro i
    have htr : (A.updateRow i (B i))ᵀ = Aᵀ.updateCol i (B i) := by
      ext r c
      by_cases h : c = i
      · subst h; simp [Matrix.updateRow_apply]
      · simp [Matrix.updateRow_apply, h]
    have h1 : (A.updateRow i (B i)).det = (Aᵀ.updateCol i (B i)).det := by
      rw [← Matrix.det_transpose, htr]
    rw [h1]
    have h2 : (Aᵀ.updateCol i (B i)).det = Aᵀ.cramer (B i) i := rfl
    rw [h2, Matrix.cramer_eq_adjugate_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hadj : Aᵀ.adjugate = A.adjugateᵀ := (Matrix.adjugate_transpose A).symm
    rw [hadj]
    rfl
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- **Adjugate Jacobi Determinant-Derivative Formula (No Invertibility Required):**
For any matrix path `G : ℝ → Matrix m m 𝕜` (`𝕜 = ℝ` or `ℂ`) differentiable at `t` with derivative
`G'`, `(det ∘ G)'(t) = Tr(adj(G(t)) * G')`. -/
theorem hasDerivAt_det_adjugate {G : ℝ → Matrix m m 𝕜} {G' : Matrix m m 𝕜} {t : ℝ}
    (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s : ℝ => (G s).det) ((G t).adjugate * G').trace t := by
  let D : ContinuousMultilinearMap ℝ (fun _ : m => m → 𝕜) 𝕜 :=
    ⟨(Matrix.detRowAlternating (n := m) (R := 𝕜)).toMultilinearMap.restrictScalars ℝ,
      continuous_id.matrix_det⟩
  have hcomp := (D.hasFDerivAt (G t)).comp_hasDerivAt t hG
  refine hcomp.congr_deriv ?_
  calc D.linearDeriv (G t) G' = ∑ i : m, ((G t).updateRow i (G' i)).det :=
        sum_apply ..
    _ = ((G t).adjugate * G').trace := sum_det_updateRow_eq_trace_adjugate_mul (G t) G'

/-- Entrywise form of the Adjugate Jacobi Determinant-Derivative Formula (no invertibility). -/
theorem hasDerivAt_det_adjugate_entries {G : ℝ → Matrix m m 𝕜} {G' : Matrix m m 𝕜} {t : ℝ}
    (hG : ∀ i j : m, HasDerivAt (fun s => G s i j) (G' i j) t) :
    HasDerivAt (fun s : ℝ => (G s).det) ((G t).adjugate * G').trace t :=
  hasDerivAt_det_adjugate (hasDerivAt_matrix_iff.mpr hG)

/-- Determinant derivative at the identity matrix over any `[RCLike 𝕜]` (`ℝ` or `ℂ`). -/
theorem hasDerivAt_det_of_eq_one_general {G : ℝ → Matrix m m 𝕜} {G' : Matrix m m 𝕜} {t : ℝ}
    (h1 : G t = 1) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s : ℝ => (G s).det) G'.trace t := by
  simpa [h1, Matrix.adjugate_one] using hasDerivAt_det_adjugate hG

/-- For any invertible matrix `A`, `A.adjugate = A.det • A⁻¹`. -/
lemma adjugate_eq_det_smul_inv {A : Matrix m m 𝕜} (hA : IsUnit A.det) :
    A.adjugate = A.det • A⁻¹ := by
  obtain ⟨u, hu⟩ := hA
  rw [Matrix.inv_def, smul_smul, ← hu, Ring.inverse_unit, Units.mul_inv, one_smul]

/-- **Invertible Jacobi Determinant-Derivative Formula (`𝕜 = ℝ` or `ℂ`):**
If `G` is differentiable at `t` with derivative `G'` and `IsUnit (G t).det`, then
`(det ∘ G)'(t) = det(G(t)) * Tr(G(t)⁻¹ * G')`. -/
theorem hasDerivAt_det_inv_trace {G : ℝ → Matrix m m 𝕜} {G' : Matrix m m 𝕜} {t : ℝ}
    (hG : HasDerivAt G G' t) (hunit : IsUnit (G t).det) :
    HasDerivAt (fun s : ℝ => (G s).det) ((G t).det * ((G t)⁻¹ * G').trace) t := by
  refine (hasDerivAt_det_adjugate hG).congr_deriv ?_
  rw [adjugate_eq_det_smul_inv hunit, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Entrywise Invertible Jacobi Determinant-Derivative Formula (`𝕜 = ℝ` or `ℂ`). -/
theorem hasDerivAt_det_inv_trace_entries {G : ℝ → Matrix m m 𝕜} {G' : Matrix m m 𝕜} {t : ℝ}
    (hG : ∀ i j : m, HasDerivAt (fun s => G s i j) (G' i j) t) (hunit : IsUnit (G t).det) :
    HasDerivAt (fun s : ℝ => (G s).det) ((G t).det * ((G t)⁻¹ * G').trace) t :=
  hasDerivAt_det_inv_trace (hasDerivAt_matrix_iff.mpr hG) hunit

/-- Real-matrix specialization of the Invertible Jacobi Determinant-Derivative Formula. -/
theorem hasDerivAt_det_real {G : ℝ → Matrix m m ℝ} {G' : Matrix m m ℝ} {t : ℝ}
    (hG : HasDerivAt G G' t) (hdet : (G t).det ≠ 0) :
    HasDerivAt (fun s : ℝ => (G s).det) ((G t).det * ((G t)⁻¹ * G').trace) t :=
  hasDerivAt_det_inv_trace hG (isUnit_iff_ne_zero.mpr hdet)

/-- Complex-matrix specialization of the Invertible Jacobi Determinant-Derivative Formula. -/
theorem hasDerivAt_det_complex {G : ℝ → Matrix m m ℂ} {G' : Matrix m m ℂ} {t : ℝ}
    (hG : HasDerivAt G G' t) (hdet : (G t).det ≠ 0) :
    HasDerivAt (fun s : ℝ => (G s).det) ((G t).det * ((G t)⁻¹ * G').trace) t :=
  hasDerivAt_det_inv_trace hG (isUnit_iff_ne_zero.mpr hdet)

/-- **Positive-Definite Complex Hermitian Jacobi Formula (Exact `this paper` Bridge):**
For a complex matrix path `G` that is positive definite at `t` with entrywise derivatives `G'`,
`0 < ((G t).det).re`, `((G t).det).im = 0`, and the real-part determinant `s ↦ ((G s).det).re`
satisfies `HasDerivAt (fun s => ((G s).det).re) ((((G t)⁻¹ * G').trace).re * ((G t).det).re) t`. -/
theorem hasDerivAt_re_det_posDef {G : ℝ → Matrix m m ℂ} {G' : Matrix m m ℂ} {t : ℝ}
    (hpd : (G t).PosDef)
    (hG : ∀ i j : m, HasDerivAt (fun s => G s i j) (G' i j) t) :
    0 < ((G t).det).re ∧ ((G t).det).im = 0 ∧
      HasDerivAt (fun s : ℝ => ((G s).det).re)
        ((((G t)⁻¹ * G').trace).re * ((G t).det).re) t := by
  have hpos : (0 : ℂ) < (G t).det := hpd.det_pos
  have hre_pos : 0 < ((G t).det).re := (Complex.lt_def.mp hpos).1
  have him_zero : ((G t).det).im = 0 := ((Complex.lt_def.mp hpos).2).symm
  have hdet_ne : (G t).det ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have hC := hasDerivAt_det_inv_trace_entries hG (isUnit_iff_ne_zero.mpr hdet_ne)
  have hRe : HasDerivAt (fun s => Complex.reCLM ((G s).det))
      (Complex.reCLM ((G t).det * ((G t)⁻¹ * G').trace)) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC
  refine ⟨hre_pos, him_zero, hRe.congr_deriv ?_⟩
  simp only [Complex.reCLM_apply, Complex.mul_re, him_zero]
  ring

end AdjugateAndInvertibleJacobi

section LiouvilleJacobiIntegral

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma eq_of_hasDerivAt_zero_Icc_real {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  have hanti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
      (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x (by simpa [interior_Icc] using hx)).deriv])
  have hmono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x (by simpa [interior_Icc] using hx)).deriv])
  exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab) (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

private lemma eq_of_hasDerivAt_zero_Icc_complex {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  apply Complex.ext
  · exact eq_of_hasDerivAt_zero_Icc_real hab
      (Complex.continuous_re.comp_continuousOn hcont)
      (fun x hx => by
        simpa using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x hx))
  · exact eq_of_hasDerivAt_zero_Icc_real hab
      (Complex.continuous_im.comp_continuousOn hcont)
      (fun x hx => by
        simpa using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x hx))

omit [DecidableEq m] in
private lemma continuousOn_of_hasDerivAt_matrix {𝕜 : Type*} [RCLike 𝕜]
    {G G' : ℝ → Matrix m m 𝕜} {s : Set ℝ}
    (hG : ∀ t ∈ s, HasDerivAt G (G' t) t) :
    ContinuousOn G s :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => fun t ht =>
    ((hasDerivAt_matrix_iff.mp (hG t ht)) i j).continuousAt.continuousWithinAt

private lemma continuousOn_finset_sum_helper {α : Type*} {𝕜 : Type*} [RCLike 𝕜]
    {s : Finset α} {f : α → ℝ → 𝕜} {t : Set ℝ}
    (hf : ∀ a ∈ s, ContinuousOn (f a) t) :
    ContinuousOn (fun x => ∑ a ∈ s, f a x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_trace_inv_mul {𝕜 : Type*} [RCLike 𝕜]
    {G G' : ℝ → Matrix m m 𝕜} {t₀ t : ℝ}
    (hG_cont : ContinuousOn G (Icc t₀ t))
    (hG'_cont : ContinuousOn G' (Icc t₀ t))
    (hdet : ∀ s ∈ Icc t₀ t, (G s).det ≠ 0) :
    ContinuousOn (fun s => ((G s)⁻¹ * G' s).trace) (Icc t₀ t) := by
  have hdet_cont : ContinuousOn (fun s => (G s).det) (Icc t₀ t) :=
    continuous_id.matrix_det.comp_continuousOn hG_cont
  have hadj_entry : ∀ i j : m, ContinuousOn (fun s => (G s).adjugate i j) (Icc t₀ t) := by
    intro i j
    have hcont_adj : Continuous (fun A : Matrix m m 𝕜 => A.adjugate i j) := by
      simp only [Matrix.adjugate_apply]
      have hupd : Continuous (fun A : Matrix m m 𝕜 => A.updateRow j (Pi.single i (1 : 𝕜))) := by
        refine continuous_pi fun r => continuous_pi fun c => ?_
        by_cases hr : r = j
        · subst hr
          have heq : (fun A : Matrix m m 𝕜 => A.updateRow r (Pi.single i (1 : 𝕜)) r c) =
              fun _ : Matrix m m 𝕜 => (Pi.single i (1 : 𝕜) : m → 𝕜) c := by
            funext A; simp [Matrix.updateRow_apply]
          rw [heq]; exact continuous_const
        · have heq : (fun A : Matrix m m 𝕜 => A.updateRow j (Pi.single i (1 : 𝕜)) r c) =
              fun A : Matrix m m 𝕜 => A r c := by
            funext A; simp [Matrix.updateRow_apply, hr]
          rw [heq]; exact (continuous_apply c).comp (continuous_apply r)
      exact continuous_id.matrix_det.comp hupd
    exact hcont_adj.comp_continuousOn hG_cont
  have hinv_entry : ∀ i j : m, ContinuousOn (fun s => (G s)⁻¹ i j) (Icc t₀ t) := by
    intro i j
    have heq : (fun s => (G s)⁻¹ i j) = fun s => ((G s).det)⁻¹ * (G s).adjugate i j := by
      funext s
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdet_cont.inv₀ hdet).mul (hadj_entry i j)
  have hG'_entry : ∀ i j : m, ContinuousOn (fun s => G' s i j) (Icc t₀ t) :=
    fun i j =>
      (show Continuous (fun A : Matrix m m 𝕜 => A i j) from
        (continuous_apply j).comp (continuous_apply i)).comp_continuousOn hG'_cont
  have heq_tr : (fun s => ((G s)⁻¹ * G' s).trace) =
      fun s => ∑ i : m, ∑ k : m, (G s)⁻¹ i k * G' s k i := by
    funext s
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [heq_tr]
  exact continuousOn_finset_sum_helper fun i _ =>
    continuousOn_finset_sum_helper fun k _ => (hinv_entry i k).mul (hG'_entry k i)

private lemma eq_mul_exp_integral_of_hasDerivAt_complex
    {d a : ℝ → ℂ} {t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    (hd_cont : ContinuousOn d (Icc t₀ t))
    (ha_cont : ContinuousOn a (Icc t₀ t))
    (hd : ∀ u ∈ Ioo t₀ t, HasDerivAt d (d u * a u) u) :
    d t = d t₀ * Complex.exp (∫ s in t₀..t, a s) := by
  let I : ℝ → ℂ := fun u => ∫ s in t₀..u, a s
  have hI_cont : ContinuousOn I (Icc t₀ t) := by
    have hint : IntervalIntegrable a volume t₀ t := ha_cont.intervalIntegrable_of_Icc ht₀t
    have hc := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le ht₀t]; exact ⟨le_rfl, ht₀t⟩)
    rwa [uIcc_of_le ht₀t] at hc
  let F : ℝ → ℂ := fun u => d u * Complex.exp (-I u)
  have hF_cont : ContinuousOn F (Icc t₀ t) :=
    hd_cont.mul (Complex.continuous_exp.comp_continuousOn hI_cont.neg)
  have hF_deriv : ∀ u ∈ Ioo t₀ t, HasDerivAt F 0 u := by
    intro u hu
    have hu_icc := Ioo_subset_Icc_self hu
    have ha_ca : ContinuousAt a u := ha_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have ha_int : IntervalIntegrable a volume t₀ u :=
      (ha_cont.intervalIntegrable_of_Icc ht₀t).mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht₀t]; exact hu_icc))
    have hmeas : StronglyMeasurableAtFilter a (nhds u) volume :=
      ⟨Ioo t₀ t, Ioo_mem_nhds hu.1 hu.2,
        (ha_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hI_d : HasDerivAt I (a u) u :=
      intervalIntegral.integral_hasDerivAt_right ha_int hmeas ha_ca
    have hexp_d : HasDerivAt (fun x => Complex.exp (-I x)) (Complex.exp (-I u) * (-a u)) u := by
      simpa using hI_d.neg.cexp
    exact ((hd u hu).fun_mul hexp_d).congr_deriv (by ring)
  have hF_eq : F t = F t₀ := eq_of_hasDerivAt_zero_Icc_complex ht₀t hF_cont hF_deriv
  have hFt₀ : F t₀ = d t₀ := by simp [F, I, intervalIntegral.integral_same]
  rw [hFt₀] at hF_eq
  calc d t = d t * (Complex.exp (-I t) * Complex.exp (I t)) := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = F t * Complex.exp (I t) := by simp [F, mul_assoc]
    _ = d t₀ * Complex.exp (I t) := by rw [hF_eq]

private lemma eq_mul_exp_integral_of_hasDerivAt_real
    {d a : ℝ → ℝ} {t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    (hd_cont : ContinuousOn d (Icc t₀ t))
    (ha_cont : ContinuousOn a (Icc t₀ t))
    (hd : ∀ u ∈ Ioo t₀ t, HasDerivAt d (d u * a u) u) :
    d t = d t₀ * Real.exp (∫ s in t₀..t, a s) := by
  let I : ℝ → ℝ := fun u => ∫ s in t₀..u, a s
  have hI_cont : ContinuousOn I (Icc t₀ t) := by
    have hint : IntervalIntegrable a volume t₀ t := ha_cont.intervalIntegrable_of_Icc ht₀t
    have hc := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le ht₀t]; exact ⟨le_rfl, ht₀t⟩)
    rwa [uIcc_of_le ht₀t] at hc
  let F : ℝ → ℝ := fun u => d u * Real.exp (-I u)
  have hF_cont : ContinuousOn F (Icc t₀ t) :=
    hd_cont.mul (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  have hF_deriv : ∀ u ∈ Ioo t₀ t, HasDerivAt F 0 u := by
    intro u hu
    have hu_icc := Ioo_subset_Icc_self hu
    have ha_ca : ContinuousAt a u := ha_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have ha_int : IntervalIntegrable a volume t₀ u :=
      (ha_cont.intervalIntegrable_of_Icc ht₀t).mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht₀t]; exact hu_icc))
    have hmeas : StronglyMeasurableAtFilter a (nhds u) volume :=
      ⟨Ioo t₀ t, Ioo_mem_nhds hu.1 hu.2,
        (ha_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hI_d : HasDerivAt I (a u) u :=
      intervalIntegral.integral_hasDerivAt_right ha_int hmeas ha_ca
    have hexp_d : HasDerivAt (fun x => Real.exp (-I x)) (Real.exp (-I u) * (-a u)) u := by
      simpa using hI_d.neg.exp
    exact ((hd u hu).fun_mul hexp_d).congr_deriv (by ring)
  have hF_eq : F t = F t₀ := eq_of_hasDerivAt_zero_Icc_real ht₀t hF_cont hF_deriv
  have hFt₀ : F t₀ = d t₀ := by simp [F, I, intervalIntegral.integral_same]
  rw [hFt₀] at hF_eq
  calc d t = d t * (Real.exp (-I t) * Real.exp (I t)) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = F t * Real.exp (I t) := by simp [F, mul_assoc]
    _ = d t₀ * Real.exp (I t) := by rw [hF_eq]

/-- **Liouville–Jacobi Integral Formula (Complex Case):**
For any `C¹` invertible complex matrix path `G : ℝ → Matrix m m ℂ` on `[t₀, t]` (`t₀ ≤ t`) with
continuous derivative `G'`, `det(G(t)) = det(G(t₀)) * exp (∫ s in t₀..t, Tr(G(s)⁻¹ * G'(s)))`. -/
theorem det_eq_det_mul_exp_integral_trace_complex
    {G G' : ℝ → Matrix m m ℂ} {t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    (hG : ∀ s ∈ Icc t₀ t, HasDerivAt G (G' s) s)
    (hG'_cont : ContinuousOn G' (Icc t₀ t))
    (hdet : ∀ s ∈ Icc t₀ t, (G s).det ≠ 0) :
    (G t).det = (G t₀).det * Complex.exp (∫ s in t₀..t, ((G s)⁻¹ * G' s).trace) := by
  have hG_cont : ContinuousOn G (Icc t₀ t) := continuousOn_of_hasDerivAt_matrix hG
  exact eq_mul_exp_integral_of_hasDerivAt_complex ht₀t
    (continuous_id.matrix_det.comp_continuousOn hG_cont)
    (continuousOn_trace_inv_mul hG_cont hG'_cont hdet)
    (fun u hu => hasDerivAt_det_complex (hG u (Ioo_subset_Icc_self hu))
      (hdet u (Ioo_subset_Icc_self hu)))

/-- **Liouville–Jacobi Integral Formula (Real Case):**
For any `C¹` invertible real matrix path `G : ℝ → Matrix m m ℝ` on `[t₀, t]` (`t₀ ≤ t`) with
continuous derivative `G'`, `det(G(t)) = det(G(t₀)) * exp (∫ s in t₀..t, Tr(G(s)⁻¹ * G'(s)))`. -/
theorem det_eq_det_mul_exp_integral_trace_real
    {G G' : ℝ → Matrix m m ℝ} {t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    (hG : ∀ s ∈ Icc t₀ t, HasDerivAt G (G' s) s)
    (hG'_cont : ContinuousOn G' (Icc t₀ t))
    (hdet : ∀ s ∈ Icc t₀ t, (G s).det ≠ 0) :
    (G t).det = (G t₀).det * Real.exp (∫ s in t₀..t, ((G s)⁻¹ * G' s).trace) := by
  have hG_cont : ContinuousOn G (Icc t₀ t) := continuousOn_of_hasDerivAt_matrix hG
  exact eq_mul_exp_integral_of_hasDerivAt_real ht₀t
    (continuous_id.matrix_det.comp_continuousOn hG_cont)
    (continuousOn_trace_inv_mul hG_cont hG'_cont hdet)
    (fun u hu => hasDerivAt_det_real (hG u (Ioo_subset_Icc_self hu))
      (hdet u (Ioo_subset_Icc_self hu)))

/-- **Pointwise Liouville Derivative Identity for Linear Matrix ODEs `X'(s) = A(s) * X(s)`:**
Valid WITHOUT assuming `X(s)` is invertible! Proof uses `Tr(adj(X) * A * X) = Tr(A * (X * adj(X)))
= Tr(A * (det(X) • 1)) = det(X) * Tr(A)`. -/
theorem hasDerivAt_det_of_linear_ode {𝕜 : Type*} [RCLike 𝕜]
    {X : ℝ → Matrix m m 𝕜} {A : Matrix m m 𝕜} {t : ℝ}
    (hX : HasDerivAt X (A * X t) t) :
    HasDerivAt (fun s : ℝ => (X s).det) ((X t).det * A.trace) t := by
  refine (hasDerivAt_det_adjugate hX).congr_deriv ?_
  calc ((X t).adjugate * (A * X t)).trace
      = ((X t).adjugate * A * X t).trace := by rw [Matrix.mul_assoc]
    _ = (X t * (X t).adjugate * A).trace := by rw [Matrix.trace_mul_cycle]
    _ = (((X t).det • (1 : Matrix m m 𝕜)) * A).trace := by rw [Matrix.mul_adjugate]
    _ = (X t).det * A.trace := by rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Abel–Liouville Integral Formula for Complex Linear Matrix ODEs `X'(s) = A(s) * X(s)`:**
Holds WITHOUT assuming invertibility of `X(s)` on `[t₀, t]`. -/
theorem liouville_det_ode_formula_complex
    {X A : ℝ → Matrix m m ℂ} {t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    (hX : ∀ s ∈ Icc t₀ t, HasDerivAt X (A s * X s) s)
    (hA_cont : ContinuousOn A (Icc t₀ t)) :
    (X t).det = (X t₀).det * Complex.exp (∫ s in t₀..t, (A s).trace) :=
  eq_mul_exp_integral_of_hasDerivAt_complex ht₀t
    (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_of_hasDerivAt_matrix (G' := fun s => A s * X s) hX))
    (continuous_id.matrix_trace.comp_continuousOn hA_cont)
    (fun u hu => hasDerivAt_det_of_linear_ode (hX u (Ioo_subset_Icc_self hu)))

/-- **Abel–Liouville Integral Formula for Real Linear Matrix ODEs `X'(s) = A(s) * X(s)`:**
Holds WITHOUT assuming invertibility of `X(s)` on `[t₀, t]`. -/
theorem liouville_det_ode_formula_real
    {X A : ℝ → Matrix m m ℝ} {t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    (hX : ∀ s ∈ Icc t₀ t, HasDerivAt X (A s * X s) s)
    (hA_cont : ContinuousOn A (Icc t₀ t)) :
    (X t).det = (X t₀).det * Real.exp (∫ s in t₀..t, (A s).trace) :=
  eq_mul_exp_integral_of_hasDerivAt_real ht₀t
    (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_of_hasDerivAt_matrix (G' := fun s => A s * X s) hX))
    (continuous_id.matrix_trace.comp_continuousOn hA_cont)
    (fun u hu => hasDerivAt_det_of_linear_ode (hX u (Ioo_subset_Icc_self hu)))

/-- **Abel–Liouville Non-Vanishing:** If `X'(s) = A(s) X(s)` on `[t₀, t]` with continuous `A`
and `det(X t₀) ≠ 0`, then `det(X t) ≠ 0`. -/
theorem det_ne_zero_of_linear_ode
    {X A : ℝ → Matrix m m ℂ} {t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    (hX : ∀ s ∈ Icc t₀ t, HasDerivAt X (A s * X s) s)
    (hA_cont : ContinuousOn A (Icc t₀ t))
    (h0 : (X t₀).det ≠ 0) :
    (X t).det ≠ 0 := by
  rw [liouville_det_ode_formula_complex ht₀t hX hA_cont]
  exact mul_ne_zero h0 (Complex.exp_ne_zero _)

end LiouvilleJacobiIntegral

/-! ## Concrete Non-Vacuity Witnesses -/

/-- **Concrete `2 × 2` Non-Constant Matrix-Flow Jacobi Derivative Witness:**
For `G(s) = !![3 + 2 s, s; s, 3 + 2 s]` (eigenvalues `3 + s, 3 + 3s > 0`, `det G(s) = 3 s^2 + 12 s + 9`),
Jacobi's formula `det'(s) = det(G(s)) * Tr(G(s)⁻¹ G'(s))` certifies `HasDerivAt (det ∘ G) 18 1`
and `det G(1) = 24`. -/
example :
    let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s => !![3 + 2 * s, s; s, 3 + 2 * s]
    let G' : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    HasDerivAt (fun s => (G s).det) ((G 1).det * ((G 1)⁻¹ * G').trace) 1 ∧
      (G 1).det = 24 ∧ ((G 1).det * ((G 1)⁻¹ * G').trace) = 18 := by
  intro G G'
  have hG : ∀ i j : Fin 2, HasDerivAt (fun s => G s i j) (G' i j) 1 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [G, G'] using ((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_add 3
    · simpa [G, G'] using hasDerivAt_id' (1 : ℝ)
    · simpa [G, G'] using hasDerivAt_id' (1 : ℝ)
    · simpa [G, G'] using ((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_add 3
  have hdet1 : (G 1).det = 24 := by
    simp [G, Matrix.det_fin_two]
    norm_num
  have hne : (G 1).det ≠ 0 := by rw [hdet1]; norm_num
  have hjac := hasDerivAt_det_real (hasDerivAt_matrix_iff.mpr hG) hne
  have hval : (G 1).det * ((G 1)⁻¹ * G').trace = 18 := by
    have hdirect : HasDerivAt (fun s => (G s).det) 18 1 := by
      have heq : (fun s => (G s).det) = fun s => 3 * s ^ 2 + 12 * s + 9 := by
        funext s
        simp [G, Matrix.det_fin_two]
        ring
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => 3 * s ^ 2) (6 * 1) 1 := by
        refine ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3).congr_deriv ?_; ring
      have h2 : HasDerivAt (fun s : ℝ => 12 * s) 12 1 := by
        simpa using (hasDerivAt_id' (1 : ℝ)).const_mul 12
      refine ((h1.add h2).add_const 9).congr_deriv ?_; norm_num
    exact hjac.unique hdirect
  exact ⟨hjac, hdet1, hval⟩

end SplitDualSoninPolya
