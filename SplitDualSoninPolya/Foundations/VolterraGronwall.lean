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
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
public import SplitDualSoninPolya.Core.SplitDualSoninPolya
public import SplitDualSoninPolya.Defs

@[expose] public section

/-!
# Volterra–Gronwall & Liouville–Green `C²` Comparison Bounds (`Foundations`)

Pure-Mathlib differential/integral Volterra–Gronwall inequalities, finite-interval Sonin–Pólya /
Sturm–Liouville `C²` energy bounds, and exact Liouville–Green (WKB) Schwarzian `C²` identities on
compact intervals `[a, b]`:

1. **Differential Gronwall Inequalities (`diff_gronwall_le`, `diff_gronwall_ge`,
   `diff_gronwall_inhom_le`):**
   From `u'(t) ≤ α(t) u(t) + β(t)` on `(a, b)` with continuous `α, β`, derive explicit exponential
   integral enclosures on `[a, b]`.
2. **Integral Volterra–Gronwall Inequalities (`volterra_gronwall_le`,
   `volterra_gronwall_monotone_forcing_le`):**
   From `u(t) ≤ f(t) + ∫ s in a..t, k(s) u(s)` (`k ≥ 0`, `f` nondecreasing) on `[a, b]`, prove
   `u(t) ≤ f(t) * exp (∫ s in a..t, k(s))`.
3. **Finite-Interval Split-DSP & Perturbed Sturm–Liouville `C²` Energy Bounds
   (`sonin_polya_split_Icc_bound`, `sturm_liouville_perturbed_energy_gronwall`,
   `hyperbolic_perturbed_energy_gronwall`):**
   Integrates `SplitDualSoninPolya.split_dual_sonin_polya_deriv` on `[a, b]` and certifies
   Gronwall energy bounds for perturbed oscillatory `w'' + (Q + R) w = 0` and hyperbolic
   `w'' = (Q + R) w` `C²` solutions.
4. **Liouville–Green (WKB) `C²` Schwarzian Residual Identities (`lgSchwarzian`,
   `liouville_green_amp_second_deriv`, `liouville_green_hyperbolic_ode`,
   `liouville_green_hyperbolic_decay_ode`, `liouville_green_oscillatory_ode`):**
   Certifies exact cancellation `2 √Q A' + (√Q)' A = 0` for `A(t) = Q(t)^{-1/4}`, yielding
   `u'' = (±Q + 5 (Q')²/(16 Q²) - Q''/(4 Q)) u` for `u = Q^{-1/4} exp(±Φ)` and `Q^{-1/4} cos(Φ)`.
-/

set_option autoImplicit false

open Set Filter MeasureTheory intervalIntegral

namespace SplitDualSoninPolya

/-! ## Part 1: Differential & Integral Volterra–Gronwall Inequalities on `[a, b]` -/

section Gronwall

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun u => ∫ s in a..u, f s) (Icc a b) := by
  have hint : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
  rwa [uIcc_of_le hab] at hcont

private lemma hasDerivAt_primitive_Ioo {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun u => ∫ s in a..u, f s) (f t) t := by
  have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hint : IntervalIntegrable f volume a t :=
    (hf.intervalIntegrable_of_Icc hab).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ht_icc))
  have hmeas : StronglyMeasurableAtFilter f (nhds t) volume :=
    ⟨Ioo a b, Ioo_mem_nhds ht.1 ht.2,
      (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hca : ContinuousAt f t := hf.continuousAt (Icc_mem_nhds ht.1 ht.2)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hca

/-- **Homogeneous Differential Gronwall Upper Bound on `[a, b]`:**
If `u` is continuous on `[a, b]` and satisfies `u'(t) ≤ α(t) * u(t)` on `(a, b)` for continuous
`α`, then `u(t) ≤ u(a) * exp (∫ s in a..t, α s)` for all `t ∈ [a, b]`. -/
theorem diff_gronwall_le {u α : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hα : ContinuousOn α (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_d : ∀ t ∈ Ioo a b, ∃ u' : ℝ, HasDerivAt u u' t ∧ u' ≤ α t * u t) :
    ∀ t ∈ Icc a b, u t ≤ u a * Real.exp (∫ s in a..t, α s) := by
  let I : ℝ → ℝ := fun t => ∫ s in a..t, α s
  let F : ℝ → ℝ := fun t => u t * Real.exp (-I t)
  have hI_cont : ContinuousOn I (Icc a b) := continuousOn_primitive_Icc hab hα
  have hF_cont : ContinuousOn F (Icc a b) :=
    hu_cont.mul (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  have hF_d : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0 := by
    intro t ht
    obtain ⟨u', hu', hle⟩ := hu_d t ht
    have hI_d : HasDerivAt I (α t) t := hasDerivAt_primitive_Ioo hab hα ht
    have hexp_d : HasDerivAt (fun s => Real.exp (-I s)) (Real.exp (-I t) * (-α t)) t := by
      simpa using hI_d.neg.exp
    refine ⟨(u' - α t * u t) * Real.exp (-I t), ?_, ?_⟩
    · exact (hu'.fun_mul hexp_d).congr_deriv (by ring)
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
  have hanti : AntitoneOn F (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hF_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, hd, _⟩ := hF_d t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hle⟩ := hF_d t ht
      rw [hd.deriv]
      exact hle
  intro t ht
  have hFa : F a = u a := by simp [F, I, intervalIntegral.integral_same]
  have hle : F t ≤ u a := by
    rw [← hFa]
    exact hanti ⟨le_rfl, hab⟩ ht ht.1
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (I t)))
  have hcancel : F t * Real.exp (I t) = u t := by
    simp only [F, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- **Homogeneous Differential Gronwall Lower Bound on `[a, b]`:**
If `u` is continuous on `[a, b]` and satisfies `α(t) * u(t) ≤ u'(t)` on `(a, b)`, then
`u(a) * exp (∫ s in a..t, α s) ≤ u(t)` for all `t ∈ [a, b]`. -/
theorem diff_gronwall_ge {u α : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hα : ContinuousOn α (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_d : ∀ t ∈ Ioo a b, ∃ u' : ℝ, HasDerivAt u u' t ∧ α t * u t ≤ u') :
    ∀ t ∈ Icc a b, u a * Real.exp (∫ s in a..t, α s) ≤ u t := by
  have hneg := diff_gronwall_le (u := fun t => -u t) hab hα hu_cont.neg (by
    intro t ht
    obtain ⟨u', hu', hge⟩ := hu_d t ht
    exact ⟨-u', hu'.neg, by linarith⟩)
  intro t ht
  have h := hneg t ht
  linarith

/-- **Inhomogeneous Differential Gronwall Bound on `[a, b]`:**
If `u'(t) ≤ α(t) * u(t) + β(t)` on `(a, b)` with continuous `α, β`, then for all `t ∈ [a, b]`,
`u(t) ≤ (u(a) + ∫ s in a..t, β(s) * exp(-∫ r in a..s, α r)) * exp(∫ s in a..t, α s)`. -/
theorem diff_gronwall_inhom_le {u α β : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hα : ContinuousOn α (Icc a b))
    (hβ : ContinuousOn β (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_d : ∀ t ∈ Ioo a b, ∃ u' : ℝ, HasDerivAt u u' t ∧ u' ≤ α t * u t + β t) :
    ∀ t ∈ Icc a b,
      u t ≤ (u a + ∫ s in a..t, β s * Real.exp (-(∫ r in a..s, α r))) *
        Real.exp (∫ s in a..t, α s) := by
  let I : ℝ → ℝ := fun t => ∫ s in a..t, α s
  have hI_cont : ContinuousOn I (Icc a b) := continuousOn_primitive_Icc hab hα
  let g : ℝ → ℝ := fun s => β s * Real.exp (-I s)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hβ.mul (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  let J : ℝ → ℝ := fun t => ∫ s in a..t, g s
  have hJ_cont : ContinuousOn J (Icc a b) := continuousOn_primitive_Icc hab hg_cont
  let F : ℝ → ℝ := fun t => u t * Real.exp (-I t) - J t
  have hF_cont : ContinuousOn F (Icc a b) :=
    (hu_cont.mul (Real.continuous_exp.comp_continuousOn hI_cont.neg)).sub hJ_cont
  have hF_d : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0 := by
    intro t ht
    obtain ⟨u', hu', hle⟩ := hu_d t ht
    have hI_d : HasDerivAt I (α t) t := hasDerivAt_primitive_Ioo hab hα ht
    have hJ_d : HasDerivAt J (g t) t := hasDerivAt_primitive_Ioo hab hg_cont ht
    have hexp_d : HasDerivAt (fun s => Real.exp (-I s)) (Real.exp (-I t) * (-α t)) t := by
      simpa using hI_d.neg.exp
    refine ⟨(u' - α t * u t - β t) * Real.exp (-I t), ?_, ?_⟩
    · refine ((hu'.fun_mul hexp_d).fun_sub hJ_d).congr_deriv ?_
      dsimp only [g]; ring
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
  have hanti : AntitoneOn F (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hF_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, hd, _⟩ := hF_d t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hle⟩ := hF_d t ht
      rw [hd.deriv]
      exact hle
  intro t ht
  have hFa : F a = u a := by simp [F, I, J, intervalIntegral.integral_same]
  have hle : F t ≤ u a := by
    rw [← hFa]
    exact hanti ⟨le_rfl, hab⟩ ht ht.1
  have hle' : u t * Real.exp (-I t) ≤ u a + J t := by dsimp only [F] at hle; linarith
  have hmul := mul_le_mul_of_nonneg_right hle' (le_of_lt (Real.exp_pos (I t)))
  have hcancel : u t * Real.exp (-I t) * Real.exp (I t) = u t := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- **Integral Volterra–Gronwall Inequality (Constant Forcing):**
If `u, k` are continuous on `[a, b]`, `0 ≤ k` on `[a, b]`, and `u(t) ≤ c + ∫ s in a..t, k(s) u(s)`
for all `t ∈ [a, b]`, then `u(t) ≤ c * exp (∫ s in a..t, k(s))` for all `t ∈ [a, b]`. -/
theorem volterra_gronwall_le {u k : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b))
    (hk : ContinuousOn k (Icc a b))
    (hk_nn : ∀ s ∈ Icc a b, 0 ≤ k s)
    (hvol : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, k s * u s) :
    ∀ t ∈ Icc a b, u t ≤ c * Real.exp (∫ s in a..t, k s) := by
  let v : ℝ → ℝ := fun t => c + ∫ s in a..t, k s * u s
  have hku : ContinuousOn (fun s => k s * u s) (Icc a b) := hk.mul hu
  have hv_cont : ContinuousOn v (Icc a b) :=
    continuousOn_const.add (continuousOn_primitive_Icc hab hku)
  have hv_d : ∀ t ∈ Ioo a b, ∃ v' : ℝ, HasDerivAt v v' t ∧ v' ≤ k t * v t := by
    intro t ht
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hd : HasDerivAt v (k t * u t) t := by
      simpa [v] using (hasDerivAt_primitive_Ioo hab hku ht).const_add c
    refine ⟨k t * u t, hd, mul_le_mul_of_nonneg_left (hvol t ht_icc) (hk_nn t ht_icc)⟩
  have hgron := diff_gronwall_le hab hk hv_cont hv_d
  have hva : v a = c := by simp [v, intervalIntegral.integral_same]
  intro t ht
  exact le_trans (hvol t ht) (by simpa [hva] using hgron t ht)

/-- **Integral Volterra–Gronwall Inequality (Monotone Forcing):**
If `u, k` are continuous on `[a, b]`, `0 ≤ k` on `[a, b]`, `f` is nondecreasing on `[a, b]`, and
`u(t) ≤ f(t) + ∫ s in a..t, k(s) u(s)` on `[a, b]`, then
`u(t) ≤ f(t) * exp (∫ s in a..t, k(s))` for all `t ∈ [a, b]`. -/
theorem volterra_gronwall_monotone_forcing_le {u f k : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b))
    (hk : ContinuousOn k (Icc a b))
    (hk_nn : ∀ s ∈ Icc a b, 0 ≤ k s)
    (hf_mono : MonotoneOn f (Icc a b))
    (hvol : ∀ t ∈ Icc a b, u t ≤ f t + ∫ s in a..t, k s * u s) :
    ∀ t ∈ Icc a b, u t ≤ f t * Real.exp (∫ s in a..t, k s) := by
  intro t₀ ht₀
  have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
  have h := volterra_gronwall_le (a := a) (b := t₀) (c := f t₀) ht₀.1
    (hu.mono hsub) (hk.mono hsub) (fun s hs => hk_nn s (hsub hs)) (by
      intro s hs
      have hfs : f s ≤ f t₀ := hf_mono (hsub hs) ht₀ hs.2
      linarith [hvol s (hsub hs)])
    t₀ ⟨ht₀.1, le_rfl⟩
  exact h

end Gronwall

/-! ## Part 2: Finite-Interval Sonin–Pólya & Perturbed Sturm–Liouville `C²` Energy Bounds -/

section SturmLiouvilleC2

/-- **Finite-Interval Split-Potential Dual Sonin–Pólya Theorem on `[a, b]`:**
Integrates `SplitDualSoninPolya.split_dual_sonin_polya_deriv` across `[a, b]` to certify both
global monotonicity `ℳ_a(t) ≤ ℳ_a(a)` and the uniform amplitude bound
`w(t)^2 ≤ ((P₋(a) + P₊(a)) w(a)^2 + w'(a)^2) / (P₊(a) + Λ)` for all `t ∈ [a, b]`. -/
theorem sonin_polya_split_Icc_bound
    {Pminus Pplus Pminus' Pplus' w w' : ℝ → ℝ} {Λ a b : ℝ} (hab : a ≤ b)
    (hPm : ∀ t ∈ Icc a b, HasDerivAt Pminus (Pminus' t) t)
    (hPp : ∀ t ∈ Icc a b, HasDerivAt Pplus (Pplus' t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc a b, HasDerivAt w' (-(Pminus t + Pplus t) * w t) t)
    (hPm'_le : ∀ t ∈ Icc a b, Pminus' t ≤ 0)
    (hPp'_ge : ∀ t ∈ Icc a b, 0 ≤ Pplus' t)
    (hPm_ge : ∀ t ∈ Icc a b, Λ ≤ Pminus t)
    (hD_pos : ∀ t ∈ Icc a b, 0 < Pplus t + Λ) :
    ∀ t ∈ Icc a b,
      splitEnergy (fun x => Pminus x + Pplus x) Pplus Λ a w w' t ≤
        splitEnergy (fun x => Pminus x + Pplus x) Pplus Λ a w w' a ∧
      (w t) ^ 2 ≤ ((Pminus a + Pplus a) * (w a) ^ 2 + (w' a) ^ 2) / (Pplus a + Λ) := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hstep := fun t (ht : t ∈ Icc a b) =>
    split_dual_sonin_polya_deriv (hPm t ht) (hPp t ht) (hw t ht) (hw' t ht)
      (hPm'_le t ht) (hPp'_ge t ht) (hPm_ge t ht) (hD_pos t ht) (hD_pos a ha_mem)
  have hanti : AntitoneOn (splitEnergy (fun x => Pminus x + Pplus x) Pplus Λ a w w') (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => (hstep t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hstep t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hstep t (interior_subset ht)).1.deriv]
        exact (hstep t (interior_subset ht)).2)
  intro t ht
  have hmono := hanti ha_mem ht ht.1
  exact ⟨hmono, split_dual_sonin_polya_amplitude_bound (hPm_ge t ht) (hD_pos t ht)
    (hD_pos a ha_mem) hmono⟩

/-- **Perturbed Oscillatory Sturm–Liouville `C²` Gronwall Energy Bound on `[a, b]`:**
For any `C²` solution of `w''(t) + (Q(t) + R(t)) w(t) = 0` on `[a, b]` with `Q > 0` `C¹` and
continuous perturbation `R`, the Sturm–Liouville energy `E(t) := Q(t) w(t)^2 + w'(t)^2` obeys
`E(t) ≤ E(a) * exp (∫ s in a..t, (max (Q'(s) / Q(s)) 0 + |R(s)| / √(Q(s))))`. -/
theorem sturm_liouville_perturbed_energy_gronwall
    {Q Q' R w w' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hQ_pos : ∀ t ∈ Icc a b, 0 < Q t)
    (hQ : ∀ t ∈ Icc a b, HasDerivAt Q (Q' t) t)
    (hQ'_cont : ContinuousOn Q' (Icc a b))
    (hR_cont : ContinuousOn R (Icc a b))
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc a b, HasDerivAt w' (-((Q t + R t) * w t)) t) :
    let E : ℝ → ℝ := fun t => Q t * (w t) ^ 2 + (w' t) ^ 2
    let α : ℝ → ℝ := fun s => max (Q' s / Q s) 0 + |R s| / Real.sqrt (Q s)
    ∀ t ∈ Icc a b, E t ≤ E a * Real.exp (∫ s in a..t, α s) := by
  intro E α
  have hQ_cont : ContinuousOn Q (Icc a b) := fun t ht => (hQ t ht).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Icc a b) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hw'_cont : ContinuousOn w' (Icc a b) := fun t ht => (hw' t ht).continuousAt.continuousWithinAt
  have hE_cont : ContinuousOn E (Icc a b) :=
    (hQ_cont.mul (hw_cont.pow 2)).add (hw'_cont.pow 2)
  have hα_cont : ContinuousOn α (Icc a b) := by
    have h1 : ContinuousOn (fun s => Q' s / Q s) (Icc a b) :=
      hQ'_cont.div hQ_cont (fun s hs => ne_of_gt (hQ_pos s hs))
    have h2 : ContinuousOn (fun s => |R s| / Real.sqrt (Q s)) (Icc a b) :=
      hR_cont.abs.div (Real.continuous_sqrt.comp_continuousOn hQ_cont)
        (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (hQ_pos s hs)))
    exact (h1.sup continuousOn_const).add h2
  refine diff_gronwall_le hab hα_cont hE_cont ?_
  intro t ht
  have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hQt : 0 < Q t := hQ_pos t ht_icc
  have hsqQ : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQt)
  have hsq_pos : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr hQt
  have hw2 : HasDerivAt (fun s => (w s) ^ 2) (2 * w t * w' t) t := by
    refine ((hw t ht_icc).fun_pow 2).congr_deriv ?_; ring
  have hw'2 : HasDerivAt (fun s => (w' s) ^ 2) (2 * w' t * (-((Q t + R t) * w t))) t := by
    refine ((hw' t ht_icc).fun_pow 2).congr_deriv ?_; ring
  have hEd : HasDerivAt E (Q' t * (w t) ^ 2 - 2 * R t * w t * w' t) t := by
    refine (((hQ t ht_icc).fun_mul hw2).fun_add hw'2).congr_deriv ?_; ring
  refine ⟨Q' t * (w t) ^ 2 - 2 * R t * w t * w' t, hEd, ?_⟩
  have hE_nn : 0 ≤ E t := by dsimp only [E]; positivity
  have hterm1 : Q' t * (w t) ^ 2 ≤ max (Q' t / Q t) 0 * E t := by
    have h1 : Q' t / Q t ≤ max (Q' t / Q t) 0 := le_max_left _ _
    have h2 : Q' t * (w t) ^ 2 = (Q' t / Q t) * (Q t * (w t) ^ 2) := by
      field_simp [ne_of_gt hQt]
    have h3 : (Q' t / Q t) * (Q t * (w t) ^ 2) ≤ max (Q' t / Q t) 0 * (Q t * (w t) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : max (Q' t / Q t) 0 * (Q t * (w t) ^ 2) ≤ max (Q' t / Q t) 0 * E t :=
      mul_le_mul_of_nonneg_left (by dsimp only [E]; linarith [sq_nonneg (w' t)]) (le_max_right _ _)
    linarith
  have hterm2 : -(2 * R t * w t * w' t) ≤ (|R t| / Real.sqrt (Q t)) * E t := by
    have hamgm : 2 * Real.sqrt (Q t) * |w t| * |w' t| ≤ E t := by
      have hsq : 0 ≤ (Real.sqrt (Q t) * |w t| - |w' t|) ^ 2 := sq_nonneg _
      have habsw : |w t| ^ 2 = (w t) ^ 2 := sq_abs _
      have habsw' : |w' t| ^ 2 = (w' t) ^ 2 := sq_abs _
      dsimp only [E]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hamgm (div_nonneg (abs_nonneg (R t)) (le_of_lt hsq_pos))
    have hrew : |R t| / Real.sqrt (Q t) * (2 * Real.sqrt (Q t) * |w t| * |w' t|) =
        2 * |R t| * |w t| * |w' t| := by
      field_simp [ne_of_gt hsq_pos]
    have habs : -(2 * R t * w t * w' t) ≤ 2 * |R t| * |w t| * |w' t| := by
      have h1 : -(2 * R t * w t * w' t) ≤ |2 * R t * w t * w' t| := neg_le_abs _
      have h2 : |2 * R t * w t * w' t| = 2 * |R t| * |w t| * |w' t| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  dsimp only [α]
  nlinarith

/-- **Perturbed Hyperbolic `C²` Gronwall Energy Bound on `[a, b]`:**
For any `C²` solution of `w''(t) = (Q(t) + R(t)) w(t)` on `[a, b]` (`Q > 0` `C¹`, `R` continuous),
`H(t) := Q(t) w(t)^2 + w'(t)^2` satisfies
`H(t) ≤ H(a) * exp (∫ s in a..t, (max (Q'(s) / Q(s)) 0 + 2 √(Q(s)) + |R(s)| / √(Q(s))))`. -/
theorem hyperbolic_perturbed_energy_gronwall
    {Q Q' R w w' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hQ_pos : ∀ t ∈ Icc a b, 0 < Q t)
    (hQ : ∀ t ∈ Icc a b, HasDerivAt Q (Q' t) t)
    (hQ'_cont : ContinuousOn Q' (Icc a b))
    (hR_cont : ContinuousOn R (Icc a b))
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc a b, HasDerivAt w' ((Q t + R t) * w t) t) :
    let H : ℝ → ℝ := fun t => Q t * (w t) ^ 2 + (w' t) ^ 2
    let α : ℝ → ℝ := fun s => max (Q' s / Q s) 0 + 2 * Real.sqrt (Q s) + |R s| / Real.sqrt (Q s)
    ∀ t ∈ Icc a b, H t ≤ H a * Real.exp (∫ s in a..t, α s) := by
  intro H α
  have hQ_cont : ContinuousOn Q (Icc a b) := fun t ht => (hQ t ht).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Icc a b) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hw'_cont : ContinuousOn w' (Icc a b) := fun t ht => (hw' t ht).continuousAt.continuousWithinAt
  have hH_cont : ContinuousOn H (Icc a b) :=
    (hQ_cont.mul (hw_cont.pow 2)).add (hw'_cont.pow 2)
  have hα_cont : ContinuousOn α (Icc a b) := by
    have h1 : ContinuousOn (fun s => Q' s / Q s) (Icc a b) :=
      hQ'_cont.div hQ_cont (fun s hs => ne_of_gt (hQ_pos s hs))
    have hsq_cont : ContinuousOn (fun s => Real.sqrt (Q s)) (Icc a b) :=
      Real.continuous_sqrt.comp_continuousOn hQ_cont
    have h2 : ContinuousOn (fun s => |R s| / Real.sqrt (Q s)) (Icc a b) :=
      hR_cont.abs.div hsq_cont (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (hQ_pos s hs)))
    exact ((h1.sup continuousOn_const).add (continuousOn_const.mul hsq_cont)).add h2
  refine diff_gronwall_le hab hα_cont hH_cont ?_
  intro t ht
  have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hQt : 0 < Q t := hQ_pos t ht_icc
  have hsqQ : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQt)
  have hsq_pos : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr hQt
  have hw2 : HasDerivAt (fun s => (w s) ^ 2) (2 * w t * w' t) t := by
    refine ((hw t ht_icc).fun_pow 2).congr_deriv ?_; ring
  have hw'2 : HasDerivAt (fun s => (w' s) ^ 2) (2 * w' t * ((Q t + R t) * w t)) t := by
    refine ((hw' t ht_icc).fun_pow 2).congr_deriv ?_; ring
  have hHd : HasDerivAt H (Q' t * (w t) ^ 2 + 4 * Q t * w t * w' t + 2 * R t * w t * w' t) t := by
    refine (((hQ t ht_icc).fun_mul hw2).fun_add hw'2).congr_deriv ?_; ring
  refine ⟨Q' t * (w t) ^ 2 + 4 * Q t * w t * w' t + 2 * R t * w t * w' t, hHd, ?_⟩
  have hterm1 : Q' t * (w t) ^ 2 ≤ max (Q' t / Q t) 0 * H t := by
    have h1 : Q' t / Q t ≤ max (Q' t / Q t) 0 := le_max_left _ _
    have h2 : Q' t * (w t) ^ 2 = (Q' t / Q t) * (Q t * (w t) ^ 2) := by
      field_simp [ne_of_gt hQt]
    have h3 : (Q' t / Q t) * (Q t * (w t) ^ 2) ≤ max (Q' t / Q t) 0 * (Q t * (w t) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : max (Q' t / Q t) 0 * (Q t * (w t) ^ 2) ≤ max (Q' t / Q t) 0 * H t :=
      mul_le_mul_of_nonneg_left (by dsimp only [H]; linarith [sq_nonneg (w' t)]) (le_max_right _ _)
    linarith
  have hamgm : 2 * Real.sqrt (Q t) * |w t| * |w' t| ≤ H t := by
    have hsq : 0 ≤ (Real.sqrt (Q t) * |w t| - |w' t|) ^ 2 := sq_nonneg _
    have habsw : |w t| ^ 2 = (w t) ^ 2 := sq_abs _
    have habsw' : |w' t| ^ 2 = (w' t) ^ 2 := sq_abs _
    dsimp only [H]
    nlinarith
  have hterm2 : 4 * Q t * w t * w' t ≤ 2 * Real.sqrt (Q t) * H t := by
    have hmul := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ 2 * Real.sqrt (Q t))
    have hrew : 2 * Real.sqrt (Q t) * (2 * Real.sqrt (Q t) * |w t| * |w' t|) =
        4 * Q t * |w t| * |w' t| := by
      calc 2 * Real.sqrt (Q t) * (2 * Real.sqrt (Q t) * |w t| * |w' t|)
          = 4 * (Real.sqrt (Q t)) ^ 2 * |w t| * |w' t| := by ring
        _ = 4 * Q t * |w t| * |w' t| := by rw [hsqQ]
    have habs : 4 * Q t * w t * w' t ≤ 4 * Q t * |w t| * |w' t| := by
      have h1 : w t * w' t ≤ |w t| * |w' t| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith
    linarith
  have hterm3 : 2 * R t * w t * w' t ≤ (|R t| / Real.sqrt (Q t)) * H t := by
    have hmul := mul_le_mul_of_nonneg_left hamgm (div_nonneg (abs_nonneg (R t)) (le_of_lt hsq_pos))
    have hrew : |R t| / Real.sqrt (Q t) * (2 * Real.sqrt (Q t) * |w t| * |w' t|) =
        2 * |R t| * |w t| * |w' t| := by
      field_simp [ne_of_gt hsq_pos]
    have habs : 2 * R t * w t * w' t ≤ 2 * |R t| * |w t| * |w' t| := by
      have h1 : 2 * R t * w t * w' t ≤ |2 * R t * w t * w' t| := le_abs_self _
      have h2 : |2 * R t * w t * w' t| = 2 * |R t| * |w t| * |w' t| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  dsimp only [α]
  nlinarith

end SturmLiouvilleC2

/-! ## Part 3: Liouville–Green (WKB) `C²` Exact Schwarzian Residual Identities -/

section LiouvilleGreen

/-- First derivative of the Liouville–Green amplitude: `A'(t) = -(Q'(t) / (4 Q(t))) A(t)`. -/
theorem hasDerivAt_lgAmp {Q : ℝ → ℝ} {q' t : ℝ}
    (hQ_pos : 0 < Q t) (hQ : HasDerivAt Q q' t) :
    HasDerivAt (lgAmp Q) (-(q' / (4 * Q t)) * lgAmp Q t) t := by
  have hsq1_pos : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr hQ_pos
  have hsq2_pos : 0 < Real.sqrt (Real.sqrt (Q t)) := Real.sqrt_pos.mpr hsq1_pos
  have h1 : HasDerivAt (fun s => Real.sqrt (Q s)) (q' / (2 * Real.sqrt (Q t))) t :=
    hQ.sqrt (ne_of_gt hQ_pos)
  have h2 : HasDerivAt (fun s => Real.sqrt (Real.sqrt (Q s)))
      ((q' / (2 * Real.sqrt (Q t))) / (2 * Real.sqrt (Real.sqrt (Q t)))) t :=
    h1.sqrt (ne_of_gt hsq1_pos)
  have h3 := h2.inv (ne_of_gt hsq2_pos)
  refine h3.congr_deriv ?_
  have hsq2_sq : (Real.sqrt (Real.sqrt (Q t))) ^ 2 = Real.sqrt (Q t) :=
    Real.sq_sqrt (le_of_lt hsq1_pos)
  have hsq1_sq : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQ_pos)
  unfold lgAmp
  field_simp [ne_of_gt hQ_pos, ne_of_gt hsq1_pos, ne_of_gt hsq2_pos]
  rw [hsq2_sq, show q' * 2 ^ 2 * Real.sqrt (Q t) * Real.sqrt (Q t) =
      q' * 4 * (Real.sqrt (Q t)) ^ 2 by ring, hsq1_sq]

/-- Second derivative of the Liouville–Green amplitude:
`A''(t) = lgSchwarzian(Q(t), Q'(t), Q''(t)) * A(t)`. -/
theorem liouville_green_amp_second_deriv {Q Q' : ℝ → ℝ} {q'' t : ℝ}
    (hQ_pos : 0 < Q t)
    (hQ : HasDerivAt Q (Q' t) t)
    (hQ' : HasDerivAt Q' q'' t) :
    HasDerivAt (fun s => -(Q' s / (4 * Q s)) * lgAmp Q s)
      (lgSchwarzian (Q t) (Q' t) q'' * lgAmp Q t) t := by
  have hA_d := hasDerivAt_lgAmp hQ_pos hQ
  have h4Q_d : HasDerivAt (fun s => 4 * Q s) (4 * Q' t) t := hQ.const_mul 4
  have hq_d : HasDerivAt (fun s => -(Q' s / (4 * Q s)))
      (-((q'' * (4 * Q t) - Q' t * (4 * Q' t)) / (4 * Q t) ^ 2)) t :=
    (hQ'.fun_div h4Q_d (by positivity)).neg
  refine (hq_d.fun_mul hA_d).congr_deriv ?_
  unfold lgSchwarzian
  field_simp [ne_of_gt hQ_pos]
  ring

/-- **Exact Hyperbolic Liouville–Green (WKB) `C²` ODE Identity:**
For `Q > 0` `C²` and phase `Φ'(s) = √(Q s)` on a neighborhood of `t`, `u(s) = Q(s)^{-1/4} exp(Φ(s))`
satisfies exact first-order derivative cancellation `2 √Q A' + (√Q)' A = 0` and
`u''(t) = (Q(t) + lgSchwarzian (Q t) (Q' t) q'') * u(t)`. -/
theorem liouville_green_hyperbolic_ode {Q Q' Φ : ℝ → ℝ} {q'' t : ℝ}
    (hQ_pos : 0 < Q t)
    (hQ : HasDerivAt Q (Q' t) t)
    (hQ' : HasDerivAt Q' q'' t)
    (hΦ : HasDerivAt Φ (Real.sqrt (Q t)) t) :
    let u : ℝ → ℝ := fun s => lgAmp Q s * Real.exp (Φ s)
    let u' : ℝ → ℝ := fun s => (-(Q' s / (4 * Q s)) + Real.sqrt (Q s)) * lgAmp Q s * Real.exp (Φ s)
    HasDerivAt u (u' t) t ∧
      HasDerivAt u' ((Q t + lgSchwarzian (Q t) (Q' t) q'') * u t) t := by
  intro u u'
  have hsq_pos : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr hQ_pos
  have hsq_sq : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQ_pos)
  have hA_d := hasDerivAt_lgAmp hQ_pos hQ
  have hExp_d : HasDerivAt (fun s => Real.exp (Φ s)) (Real.exp (Φ t) * Real.sqrt (Q t)) t :=
    hΦ.exp
  have hu_d : HasDerivAt u (u' t) t := by
    refine (hA_d.fun_mul hExp_d).congr_deriv ?_
    dsimp only [u']; ring
  have hcoeff_d : HasDerivAt (fun s => -(Q' s / (4 * Q s)) + Real.sqrt (Q s))
      (-((q'' * (4 * Q t) - Q' t * (4 * Q' t)) / (4 * Q t) ^ 2) +
        Q' t / (2 * Real.sqrt (Q t))) t := by
    have h4Q_d : HasDerivAt (fun s => 4 * Q s) (4 * Q' t) t := hQ.const_mul 4
    exact (hQ'.fun_div h4Q_d (by positivity)).neg.fun_add (hQ.sqrt (ne_of_gt hQ_pos))
  have hu'_d : HasDerivAt u' ((Q t + lgSchwarzian (Q t) (Q' t) q'') * u t) t := by
    refine ((hcoeff_d.fun_mul hA_d).fun_mul hExp_d).congr_deriv ?_
    dsimp only [u, lgSchwarzian]
    have hsq_cube : Real.sqrt (Q t) ^ 3 = Q t * Real.sqrt (Q t) := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hsq_sq]
    field_simp [ne_of_gt hQ_pos, ne_of_gt hsq_pos]
    ring_nf
    rw [hsq_cube, hsq_sq]
    ring
  exact ⟨hu_d, hu'_d⟩

/-- **Exact Decaying Hyperbolic Liouville–Green (WKB) `C²` ODE Identity:**
For `Q > 0` `C²` and phase `Φ'(s) = √(Q s)`, the decaying branch `u(s) = Q(s)^{-1/4} exp(-Φ(s))`
also satisfies exact first-order derivative cancellation and
`u''(t) = (Q(t) + lgSchwarzian (Q t) (Q' t) q'') * u(t)`. -/
theorem liouville_green_hyperbolic_decay_ode {Q Q' Φ : ℝ → ℝ} {q'' t : ℝ}
    (hQ_pos : 0 < Q t)
    (hQ : HasDerivAt Q (Q' t) t)
    (hQ' : HasDerivAt Q' q'' t)
    (hΦ : HasDerivAt Φ (Real.sqrt (Q t)) t) :
    let u : ℝ → ℝ := fun s => lgAmp Q s * Real.exp (-Φ s)
    let u' : ℝ → ℝ := fun s => (-(Q' s / (4 * Q s)) - Real.sqrt (Q s)) * lgAmp Q s * Real.exp (-Φ s)
    HasDerivAt u (u' t) t ∧
      HasDerivAt u' ((Q t + lgSchwarzian (Q t) (Q' t) q'') * u t) t := by
  intro u u'
  have hsq_pos : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr hQ_pos
  have hsq_sq : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQ_pos)
  have hA_d := hasDerivAt_lgAmp hQ_pos hQ
  have hExp_d : HasDerivAt (fun s => Real.exp (-Φ s)) (Real.exp (-Φ t) * (-Real.sqrt (Q t))) t :=
    hΦ.neg.exp
  have hu_d : HasDerivAt u (u' t) t := by
    refine (hA_d.fun_mul hExp_d).congr_deriv ?_
    dsimp only [u']; ring
  have hcoeff_d : HasDerivAt (fun s => -(Q' s / (4 * Q s)) - Real.sqrt (Q s))
      (-((q'' * (4 * Q t) - Q' t * (4 * Q' t)) / (4 * Q t) ^ 2) -
        Q' t / (2 * Real.sqrt (Q t))) t := by
    have h4Q_d : HasDerivAt (fun s => 4 * Q s) (4 * Q' t) t := hQ.const_mul 4
    exact (hQ'.fun_div h4Q_d (by positivity)).neg.fun_sub (hQ.sqrt (ne_of_gt hQ_pos))
  have hu'_d : HasDerivAt u' ((Q t + lgSchwarzian (Q t) (Q' t) q'') * u t) t := by
    refine ((hcoeff_d.fun_mul hA_d).fun_mul hExp_d).congr_deriv ?_
    dsimp only [u, lgSchwarzian]
    have hsq_cube : Real.sqrt (Q t) ^ 3 = Q t * Real.sqrt (Q t) := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hsq_sq]
    field_simp [ne_of_gt hQ_pos, ne_of_gt hsq_pos]
    ring_nf
    rw [hsq_cube, hsq_sq]
    ring
  exact ⟨hu_d, hu'_d⟩

/-- **Exact Oscillatory Liouville–Green (WKB) `C²` ODE Identity:**
For `Q > 0` `C²` and `Φ'(s) = √(Q s)`, `u(s) = Q(s)^{-1/4} cos(Φ(s))` satisfies
`u''(t) = (-Q(t) + lgSchwarzian (Q t) (Q' t) q'') * u(t)`. -/
theorem liouville_green_oscillatory_ode {Q Q' Φ : ℝ → ℝ} {q'' t : ℝ}
    (hQ_pos : 0 < Q t)
    (hQ : HasDerivAt Q (Q' t) t)
    (hQ' : HasDerivAt Q' q'' t)
    (hΦ : HasDerivAt Φ (Real.sqrt (Q t)) t) :
    let u : ℝ → ℝ := fun s => lgAmp Q s * Real.cos (Φ s)
    let u' : ℝ → ℝ := fun s =>
      (-(Q' s / (4 * Q s)) * Real.cos (Φ s) - Real.sqrt (Q s) * Real.sin (Φ s)) * lgAmp Q s
    HasDerivAt u (u' t) t ∧
      HasDerivAt u' ((-Q t + lgSchwarzian (Q t) (Q' t) q'') * u t) t := by
  intro u u'
  have hsq_pos : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr hQ_pos
  have hsq_sq : (Real.sqrt (Q t)) ^ 2 = Q t := Real.sq_sqrt (le_of_lt hQ_pos)
  have hA_d := hasDerivAt_lgAmp hQ_pos hQ
  have hCos_d : HasDerivAt (fun s => Real.cos (Φ s)) (-Real.sin (Φ t) * Real.sqrt (Q t)) t :=
    hΦ.cos
  have hSin_d : HasDerivAt (fun s => Real.sin (Φ s)) (Real.cos (Φ t) * Real.sqrt (Q t)) t :=
    hΦ.sin
  have hu_d : HasDerivAt u (u' t) t := by
    refine (hA_d.fun_mul hCos_d).congr_deriv ?_
    dsimp only [u']; ring
  have h4Q_d : HasDerivAt (fun s => 4 * Q s) (4 * Q' t) t := hQ.const_mul 4
  have h1_d : HasDerivAt (fun s => -(Q' s / (4 * Q s)) * Real.cos (Φ s))
      (-((q'' * (4 * Q t) - Q' t * (4 * Q' t)) / (4 * Q t) ^ 2) * Real.cos (Φ t) +
        -(Q' t / (4 * Q t)) * (-Real.sin (Φ t) * Real.sqrt (Q t))) t :=
    (hQ'.fun_div h4Q_d (by positivity)).neg.fun_mul hCos_d
  have h2_d : HasDerivAt (fun s => Real.sqrt (Q s) * Real.sin (Φ s))
      ((Q' t / (2 * Real.sqrt (Q t))) * Real.sin (Φ t) +
        Real.sqrt (Q t) * (Real.cos (Φ t) * Real.sqrt (Q t))) t :=
    (hQ.sqrt (ne_of_gt hQ_pos)).fun_mul hSin_d
  have hu'_d : HasDerivAt u' ((-Q t + lgSchwarzian (Q t) (Q' t) q'') * u t) t := by
    refine ((h1_d.fun_sub h2_d).fun_mul hA_d).congr_deriv ?_
    dsimp only [u, lgSchwarzian]
    have hsq_cube : Real.sqrt (Q t) ^ 3 = Q t * Real.sqrt (Q t) := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hsq_sq]
    field_simp [ne_of_gt hQ_pos, ne_of_gt hsq_pos]
    ring_nf
    rw [hsq_cube, hsq_sq]
    ring
  exact ⟨hu_d, hu'_d⟩

end LiouvilleGreen

/-! ## Concrete Non-Vacuity Witnesses -/

/-- **Witness 1 (Volterra–Gronwall on `[0, 1]`):**
For `u(t) = exp(t)` and `k(t) = 1`, `u(t) = 1 + ∫_0^t u(s) ds ≤ 1 + ∫_0^t 1 * u(s) ds` yields
the sharp bound `u(1) ≤ 1 * exp(∫_0^1 1) = exp(1)`. -/
example : Real.exp 1 ≤ 1 * Real.exp (∫ _ in (0 : ℝ)..1, (1 : ℝ)) := by
  refine volterra_gronwall_le (u := Real.exp) (k := fun _ => 1) (a := 0) (b := 1) (c := 1)
    zero_le_one Real.continuous_exp.continuousOn continuousOn_const (fun _ _ => zero_le_one) ?_
    1 ⟨zero_le_one, le_rfl⟩
  intro t _
  have hftc : (∫ s in (0 : ℝ)..t, 1 * Real.exp s) = Real.exp t - Real.exp 0 := by
    simp only [one_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_exp x)
      (Real.continuous_exp.intervalIntegrable 0 t)
  rw [hftc, Real.exp_zero]
  linarith

/-- **Witness 2 (Liouville–Green `C²` Schwarzian Identity on `Q(t) = (1 + t)^2` at `t = 1`):**
Here `Q(1) = 4, Q'(1) = 4, Q''(1) = 2`, giving exact Schwarzian residual
`lgSchwarzian 4 4 2 = 5 * 16 / 256 - 2 / 16 = 3 / 16`. -/
example :
    lgSchwarzian 4 4 2 = 3 / 16 ∧
      HasDerivAt (fun s => lgAmp (fun x => (1 + x) ^ 2) s * Real.exp (s + s ^ 2 / 2))
        ((-(4 / (4 * 4)) + Real.sqrt 4) * lgAmp (fun x => (1 + x) ^ 2) 1 * Real.exp (1 + 1 ^ 2 / 2)) 1 := by
  refine ⟨by unfold lgSchwarzian; norm_num, ?_⟩
  have hQ : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + 1)) 1 := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 1 := (hasDerivAt_id (1 : ℝ)).const_add 1
    refine (h1.pow 2).congr_deriv ?_; ring
  have hQ' : HasDerivAt (fun x : ℝ => 2 * (1 + x)) 2 1 := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 1 := (hasDerivAt_id (1 : ℝ)).const_add 1
    refine (h1.const_mul 2).congr_deriv ?_; ring
  have hΦ : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (Real.sqrt ((1 + (1 : ℝ)) ^ 2)) 1 := by
    have h1 := (hasDerivAt_id (1 : ℝ)).add ((hasDerivAt_pow 2 (1 : ℝ)).div_const 2)
    refine h1.congr_deriv ?_
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 + 1)]
    norm_num
  have h := liouville_green_hyperbolic_ode (Q := fun x => (1 + x) ^ 2) (Q' := fun x => 2 * (1 + x))
    (Φ := fun x => x + x ^ 2 / 2) (q'' := 2) (t := 1) (by norm_num) hQ hQ' hΦ
  simpa [show (1 + (1 : ℝ)) ^ 2 = 4 by norm_num, show 2 * (1 + (1 : ℝ)) = 4 by norm_num] using h.1

end SplitDualSoninPolya
