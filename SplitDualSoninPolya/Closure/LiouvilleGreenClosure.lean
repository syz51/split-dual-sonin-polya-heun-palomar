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
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import SplitDualSoninPolya.Core.ProlateExteriorDecay
public import SplitDualSoninPolya.Closure.ScalarConfluentHeunClosure
public import SplitDualSoninPolya.Defs

@[expose] public section

/-!
# End-to-End C² ODE Closure for Elementary Liouville–Green Decay (Theorem 4)

Replaces the raw-scalar stitching proxy `ProlateExteriorDecay.lg_gronwall_decay_stitch` with the
genuine `C²([1, ∞))` Liouville–Green transformation `W_LG, V_LG, E_LG`, exact derivative
`E_LG' = 2 Q_LG W_LG V_LG`, Gronwall integration via `antitoneOn_of_deriv_nonpos` on
`E_LG * exp (-Φ)`, and exact `t = 2` initial matching to `E₀(2) ≤ ψ(1)^2`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace SplitDualSoninPolya

/-- Pure algebraic reduction for `V_LG'`: cancels the `ψ'` term and extracts the Liouville–Green
remainder `((qr' - qr^2 / u) / A^2) * (A * ψ)` whenever `A^4 = u * Q`. -/
private lemma lg_V_deriv_alg {u Q A qr qr' p p' : ℝ}
    (hu : u ≠ 0) (hA : A ≠ 0) (hA4 : A ^ 4 = u * Q) :
    (((-Q * p + (qr' * p + qr * p')) * A - (u * p' + qr * p) * (qr / u * A)) / A ^ 2) =
      -(A ^ 2 / u) * (A * p) + ((qr' - qr ^ 2 / u) / A ^ 2) * (A * p) := by
  field_simp [hu, hA]
  rw [hA4]
  ring

/-- Pure algebraic identity for `A' = (q_ratio / (x^2 - 1)) * A` when `A^2 = √W` and `W = (x^2-1) c^2 (x^2-s)`. -/
private lemma lg_A_deriv_alg {x c s sqW A : ℝ}
    (hu : x ^ 2 - 1 ≠ 0) (hxs : x ^ 2 - s ≠ 0) (hsqW : sqW ≠ 0) (hA : A ≠ 0)
    (hkey : sqW * A ^ 2 = (x ^ 2 - 1) * (c ^ 2 * (x ^ 2 - s))) :
    2 * x * c ^ 2 * (2 * x ^ 2 - 1 - s) / (2 * sqW) / (2 * A) =
      (x / 2 + x * (x ^ 2 - 1) / (2 * (x ^ 2 - s))) / (x ^ 2 - 1) * A := by
  field_simp [hu, hxs, hsqW, hA]
  rw [mul_assoc x sqW, hkey]
  ring

/-- Pure algebraic identity matching the Liouville–Green remainder coefficient to `lgPotential`. -/
private lemma lg_coeff_alg {x c s squ sqs : ℝ}
    (hc : c ≠ 0) (hu : x ^ 2 - 1 ≠ 0) (hxs : x ^ 2 - s ≠ 0) (hsqu : squ ≠ 0) (hsqs : sqs ≠ 0) :
    ((1 / 2 + ((3 * x ^ 2 - 1) * (2 * (x ^ 2 - s)) - x * (x ^ 2 - 1) * (4 * x)) /
        (2 * (x ^ 2 - s)) ^ 2) - (x / 2 + x * (x ^ 2 - 1) / (2 * (x ^ 2 - s))) ^ 2 / (x ^ 2 - 1)) /
      (c * sqs * squ) =
      (s ^ 2 * (x ^ 2 - 2) - 2 * s * (3 * x ^ 4 - 5 * x ^ 2 + 1) + x ^ 2 * (2 * x ^ 2 - 3)) /
        (4 * c * ((x ^ 2 - s) ^ 2 * sqs) * ((x ^ 2 - 1) * squ)) := by
  field_simp [hc, hu, hxs, hsqu, hsqs]
  ring

/-- **Theorem 1.4 (End-to-End `C²` Elementary Liouville–Green Exterior Decay):**
Independently of Dual Sonin–Pólya, for ANY `C²([1, ∞))` solution `ψ` of the 1D prolate ODE
`((t^2 - 1) ψ')' + (c^2 t^2 - c^2 s) ψ = 0` (`c > 0`, `0 ≤ s ≤ 1`) and ANY `t ≥ 2`:
`|ψ(t)| ≤ 2 * (1 + 2 / (3 * c)) * exp (25 / (243 * c)) / t * |ψ(1)|`. -/
theorem lg_exterior_decay_c2 {c s t : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 2 ≤ t)
    (hsol : SolvesConfluentHeunODE c (c ^ 2 * s) 0 0 ψ) :
    |ψ t| ≤ 2 * (1 + 2 / (3 * c)) * Real.exp (25 / (243 * c)) / t * |ψ 1| := by
  let ψ' : ℝ → ℝ := derivWithin ψ (Set.Ici 1)
  have hΔ : 0 ≤ heunDelta c (c ^ 2 * s) 0 0 := by unfold heunDelta; nlinarith [sq_pos_of_pos hc]
  have hσ : 0 ≤ heunSigma c 0 0 := by unfold heunSigma; simp
  have hE0 := heun_stage1_E0_le hc hΔ hσ hsol
  have ⟨_, _, _, _, hderiv_gt⟩ := contDiffOn_Ici_two_props hsol.1
  let W : ℝ → ℝ := fun x => (x ^ 2 - 1) * (c ^ 2 * (x ^ 2 - s))
  let A : ℝ → ℝ := fun x => Real.sqrt (Real.sqrt (W x))
  let q_ratio : ℝ → ℝ := fun x => x / 2 + x * (x ^ 2 - 1) / (2 * (x ^ 2 - s))
  let W_LG : ℝ → ℝ := fun x => A x * ψ x
  let V_LG : ℝ → ℝ := fun x => ((x ^ 2 - 1) * ψ' x + q_ratio x * ψ x) / A x
  let E_LG : ℝ → ℝ := fun x => W_LG x ^ 2 + V_LG x ^ 2
  let Φ : ℝ → ℝ := fun x => 50 / (243 * c) - 400 / (243 * c * x ^ 3)
  have hW_pos : ∀ x : ℝ, 1 < x → 0 < W x := fun x hx => by
    have h1 : 0 < x ^ 2 - 1 := by nlinarith
    have h2 : 0 < x ^ 2 - s := by nlinarith
    dsimp only [W]; positivity
  have hA_pos : ∀ x : ℝ, 1 < x → 0 < A x := fun x hx =>
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hW_pos x hx))
  have hA_sq : ∀ x : ℝ, 1 < x → A x ^ 2 = Real.sqrt (W x) := fun x hx =>
    Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mpr (hW_pos x hx)))
  have hA_pow4 : ∀ x : ℝ, 1 < x → A x ^ 4 = W x := fun x hx => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA_sq x hx, Real.sq_sqrt (le_of_lt (hW_pos x hx))]
  have hW_d : ∀ x : ℝ, 1 < x →
      HasDerivAt W (2 * x * c ^ 2 * (2 * x ^ 2 - 1 - s)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => c ^ 2 * (u ^ 2 - s)) (c ^ 2 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).sub_const s).const_mul (c ^ 2)
    refine (h1.fun_mul h2).congr_deriv ?_; ring
  have hA_d : ∀ x : ℝ, 1 < x →
      HasDerivAt A (q_ratio x / (x ^ 2 - 1) * A x) x := by
    intro x hx
    have hWp : 0 < W x := hW_pos x hx
    have hsq1 : 0 < Real.sqrt (W x) := Real.sqrt_pos.mpr hWp
    have hAp : 0 < A x := hA_pos x hx
    have h1 := (hW_d x hx).sqrt (ne_of_gt hWp)
    have h2 := h1.sqrt (ne_of_gt hsq1)
    refine h2.congr_deriv ?_
    have hkey : Real.sqrt (W x) * A x ^ 2 = (x ^ 2 - 1) * (c ^ 2 * (x ^ 2 - s)) := by
      rw [hA_sq x hx, Real.mul_self_sqrt (le_of_lt hWp)]
    exact lg_A_deriv_alg (by nlinarith) (by nlinarith) (ne_of_gt hsq1) (ne_of_gt hAp) hkey
  have hELG_d : ∀ x : ℝ, 1 < x →
      HasDerivAt E_LG (2 * lgPotential x c s * W_LG x * V_LG x) x := by
    intro x hx
    have hu_pos : 0 < x ^ 2 - 1 := by nlinarith
    have hxs_pos : 0 < x ^ 2 - s := by nlinarith
    have hu_ne : x ^ 2 - 1 ≠ 0 := ne_of_gt hu_pos
    have hxs_ne : x ^ 2 - s ≠ 0 := ne_of_gt hxs_pos
    have hAp : 0 < A x := hA_pos x hx
    have hA_ne : A x ≠ 0 := ne_of_gt hAp
    have ⟨hψx, hψ'x⟩ := hderiv_gt x hx
    have hAd := hA_d x hx
    have hWLG_d : HasDerivAt W_LG (A x ^ 2 / (x ^ 2 - 1) * V_LG x) x := by
      refine (hAd.fun_mul hψx).congr_deriv ?_
      dsimp only [V_LG]
      field_simp [hu_ne, hA_ne]
      ring
    set qr' : ℝ := 1 / 2 + ((3 * x ^ 2 - 1) * (2 * (x ^ 2 - s)) - x * (x ^ 2 - 1) * (4 * x)) /
      (2 * (x ^ 2 - s)) ^ 2
    have hqr_d : HasDerivAt q_ratio qr' x := by
      have h1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) x := by
        simpa using (hasDerivAt_id' x).div_const 2
      have hnum : HasDerivAt (fun u : ℝ => u * (u ^ 2 - 1)) (3 * x ^ 2 - 1) x := by
        have ha := (hasDerivAt_id' x).fun_mul ((hasDerivAt_pow 2 x).sub_const (1 : ℝ))
        refine ha.congr_deriv ?_; ring
      have hden : HasDerivAt (fun u : ℝ => 2 * (u ^ 2 - s)) (4 * x) x := by
        refine (((hasDerivAt_pow 2 x).sub_const s).const_mul 2).congr_deriv ?_; ring
      exact h1.fun_add (hnum.fun_div hden (by positivity))
    have hode_x : HasDerivAt (fun u => (u ^ 2 - 1) * ψ' u) (-(c ^ 2 * (x ^ 2 - s)) * ψ x) x := by
      have hu_d : HasDerivAt (fun u : ℝ => u ^ 2 - 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
      refine (hu_d.fun_mul hψ'x).congr_deriv ?_
      have h1 := hsol.2 x (le_of_lt hx)
      unfold heunQ at h1
      simp only [zero_mul, add_zero, zero_div] at h1
      linarith
    have hnum_d := hode_x.fun_add (hqr_d.fun_mul hψx)
    have hVLG_d : HasDerivAt V_LG (-(A x ^ 2 / (x ^ 2 - 1)) * W_LG x + lgPotential x c s * W_LG x) x := by
      refine (hnum_d.fun_div hAd hA_ne).congr_deriv ?_
      have hsq_split : A x ^ 2 = c * Real.sqrt (x ^ 2 - s) * Real.sqrt (x ^ 2 - 1) := by
        rw [hA_sq x hx]
        dsimp only [W]
        rw [Real.sqrt_mul (le_of_lt hu_pos), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]
        ring
      have hsq_u_ne : Real.sqrt (x ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
      have hsq_s_ne : Real.sqrt (x ^ 2 - s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxs_pos)
      have hcoeff_eq : (qr' - q_ratio x ^ 2 / (x ^ 2 - 1)) / A x ^ 2 = lgPotential x c s := by
        rw [hsq_split]
        dsimp only [qr', q_ratio]
        unfold lgPotential lgNumerator
        exact lg_coeff_alg (x := x) (c := c) (s := s)
          (squ := Real.sqrt (x ^ 2 - 1)) (sqs := Real.sqrt (x ^ 2 - s))
          (ne_of_gt hc) hu_ne hxs_ne hsq_u_ne hsq_s_ne
      dsimp only [W_LG]
      rw [← hcoeff_eq]
      exact lg_V_deriv_alg hu_ne hA_ne (hA_pow4 x hx)
    refine ((hWLG_d.fun_pow 2).fun_add (hVLG_d.fun_pow 2)).congr_deriv ?_
    ring
  -- Integrating factor `E_LG * exp (-Φ)` on `[2, t]`
  have hanti : AntitoneOn (fun x => E_LG x * Real.exp (-Φ x)) (Set.Icc 2 t) := by
    have hstep : ∀ x ∈ Set.Icc 2 t, ∃ d : ℝ,
        HasDerivAt (fun u => E_LG u * Real.exp (-Φ u)) d x ∧ d ≤ 0 := by
      intro x hx
      have hx1 : 1 < x := by linarith [hx.1]
      have hΦd := (lg_integral_antideriv hc hx.1).2.1
      have hexp_d : HasDerivAt (fun u => Real.exp (-Φ u))
          (Real.exp (-Φ x) * (-(400 / (81 * c * x ^ 4)))) x := by
        simpa [Φ] using hΦd.fun_neg.exp
      have hd := (hELG_d x hx1).fun_mul hexp_d
      refine ⟨_, hd, ?_⟩
      have hQ_le : |lgPotential x c s| ≤ 400 / (81 * c * x ^ 4) := by
        have hpb := lg_potential_bound hc hs0 hs1 hx1
        have h1 := le_trans hpb.1 (hpb.2 hx.1)
        rw [abs_mul, abs_of_pos hc] at h1
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hc)
        have hlhs : c * |lgPotential x c s| / c = |lgPotential x c s| := mul_div_cancel_left₀ _ (ne_of_gt hc)
        have hrhs : 400 / (81 * x ^ 4) / c = 400 / (81 * c * x ^ 4) := by ring
        linarith
      have hamgm : 2 * lgPotential x c s * W_LG x * V_LG x ≤ |lgPotential x c s| * E_LG x := by
        have hsq : 0 ≤ (|W_LG x| - |V_LG x|) ^ 2 := sq_nonneg _
        have h2WV : 2 * |W_LG x| * |V_LG x| ≤ E_LG x := by
          dsimp only [E_LG]; nlinarith [sq_abs (W_LG x), sq_abs (V_LG x)]
        have habs : 2 * lgPotential x c s * W_LG x * V_LG x ≤
            |lgPotential x c s| * (2 * |W_LG x| * |V_LG x|) := by
          have h1 : 2 * lgPotential x c s * W_LG x * V_LG x ≤
              |2 * lgPotential x c s * W_LG x * V_LG x| := le_abs_self _
          have h2 : |2 * lgPotential x c s * W_LG x * V_LG x| =
              2 * |lgPotential x c s| * |W_LG x| * |V_LG x| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        exact le_trans habs (mul_le_mul_of_nonneg_left h2WV (abs_nonneg _))
      have hE_nn : 0 ≤ E_LG x := by dsimp only [E_LG]; positivity
      have hbound : 2 * lgPotential x c s * W_LG x * V_LG x ≤ 400 / (81 * c * x ^ 4) * E_LG x :=
        le_trans hamgm (mul_le_mul_of_nonneg_right hQ_le hE_nn)
      have hfac : 0 < Real.exp (-Φ x) := Real.exp_pos _
      nlinarith
    refine antitoneOn_of_deriv_nonpos (convex_Icc 2 t) ?_ ?_ ?_
    · intro x hx; obtain ⟨_, hd, _⟩ := hstep x hx; exact hd.continuousAt.continuousWithinAt
    · intro x hx; obtain ⟨_, hd, _⟩ := hstep x (interior_subset hx); exact hd.differentiableAt.differentiableWithinAt
    · intro x hx; obtain ⟨d, hd, hle⟩ := hstep x (interior_subset hx); rw [hd.deriv]; exact hle
  have hgronwall : E_LG t ≤ E_LG 2 * Real.exp (50 / (243 * c)) := by
    have hΦ2 : Φ 2 = 0 := (lg_integral_antideriv hc le_rfl).1
    have hΦt_le : Φ t ≤ 50 / (243 * c) := (lg_integral_antideriv hc ht).2.2.2
    have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only at hle
    rw [hΦ2, neg_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (Φ t)))
    have hcancel : E_LG t * Real.exp (-Φ t) * Real.exp (Φ t) = E_LG t := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hE2_nn : 0 ≤ E_LG 2 := by dsimp only [E_LG]; positivity
    have hexp_le : Real.exp (Φ t) ≤ Real.exp (50 / (243 * c)) := Real.exp_le_exp.mpr hΦt_le
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_left hexp_le hE2_nn)
  have hW_le_E : Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s))) * ψ t ^ 2 ≤ E_LG t := by
    have ht1 : 1 < t := by linarith
    have hWsq : W_LG t ^ 2 = Real.sqrt (W t) * ψ t ^ 2 := by
      dsimp only [W_LG]; rw [mul_pow, hA_sq t ht1]
    dsimp only [E_LG, W] at hWsq ⊢
    linarith [sq_nonneg (V_LG t)]
  -- Initial matching at t = 2: E_LG(2) ≤ √(3 c^2 (4 - s)) * ((1 + 2/(3c)) * |ψ(1)|)^2
  have hE2_init : E_LG 2 ≤ Real.sqrt (3 * (c ^ 2 * (4 - s))) * ((1 + 2 / (3 * c)) * |ψ 1|) ^ 2 := by
    have h2gt : (1 : ℝ) < 2 := by norm_num
    have hA2_pos : 0 < A 2 := hA_pos 2 h2gt
    have hW2_eq : W 2 = 3 * (c ^ 2 * (4 - s)) := by dsimp only [W]; ring
    have hA2_sq : A 2 ^ 2 = Real.sqrt (3 * (c ^ 2 * (4 - s))) := by rw [hA_sq 2 h2gt, hW2_eq]
    have h4s_pos : 0 < 4 - s := by linarith
    have hα_le : (7 - s) / (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s))) ≤ 2 / (3 * c) :=
      (lg_gronwall_decay_stitch hc hs0 hs1 ht (E2 := 0) (Et := 0) (ψ1 := 1) (ψt := 0)
        (by positivity) (by simp) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))).1
    set X : ℝ := ψ 2
    set Y : ℝ := Real.sqrt 3 / (c * Real.sqrt (4 - s)) * ψ' 2
    set α : ℝ := (7 - s) / (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s)))
    have h7s : 0 ≤ 7 - s := by linarith
    have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
    have hXY : X ^ 2 + Y ^ 2 ≤ (ψ 1) ^ 2 := by
      have hE02 := hE0 2 h2gt
      have hQ2 : heunQ c (c ^ 2 * s) 0 0 2 = c ^ 2 * (4 - s) := by unfold heunQ; ring
      rw [hQ2] at hE02
      have hYsq : Y ^ 2 = (2 ^ 2 - 1) / (c ^ 2 * (4 - s)) * (ψ' 2) ^ 2 := by
        dsimp only [Y]
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (le_of_lt h4s_pos)]
        ring
      dsimp only [X]; linarith
    have hV2_eq : V_LG 2 = A 2 * (Y + α * X) := by
      have hA2_split : A 2 ^ 2 = c * Real.sqrt 3 * Real.sqrt (4 - s) := by
        rw [hA2_sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]
        ring
      have hq2 : q_ratio 2 = (7 - s) / (4 - s) := by
        dsimp only [q_ratio]
        have h2sq : (2 : ℝ) ^ 2 - s = 4 - s := by ring
        rw [h2sq]
        field_simp [ne_of_gt h4s_pos]; ring
      dsimp only [V_LG, X, Y, α]
      rw [hq2]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hnum_eq : A 2 * (Real.sqrt 3 / (c * Real.sqrt (4 - s)) * ψ' 2 +
          (7 - s) / (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s))) * ψ 2) * A 2 =
          (2 ^ 2 - 1) * ψ' 2 + (7 - s) / (4 - s) * ψ 2 := by
        have hAA : A 2 * (Real.sqrt 3 / (c * Real.sqrt (4 - s)) * ψ' 2 +
            (7 - s) / (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s))) * ψ 2) * A 2 =
            A 2 ^ 2 * (Real.sqrt 3 / (c * Real.sqrt (4 - s)) * ψ' 2 +
            (7 - s) / (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s))) * ψ 2) := by ring
        rw [hAA, hA2_split]
        field_simp [ne_of_gt hc, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
          ne_of_gt (Real.sqrt_pos.mpr h4s_pos), ne_of_gt h4s_pos]
        rw [hsq3]
        ring
      rw [div_eq_iff (ne_of_gt hA2_pos)]
      exact hnum_eq.symm
    have hE2_eq : E_LG 2 = A 2 ^ 2 * (X ^ 2 + (Y + α * X) ^ 2) := by
      dsimp only [E_LG, W_LG, X]; rw [hV2_eq]; ring
    have hquad_le : X ^ 2 + (Y + α * X) ^ 2 ≤ (1 + α) ^ 2 * (X ^ 2 + Y ^ 2) := by
      have h1 : 0 ≤ α * (X - Y) ^ 2 + α ^ 2 * Y ^ 2 + α * (X ^ 2 + Y ^ 2) := by positivity
      nlinarith
    have hstep1 : (1 + α) ^ 2 ≤ (1 + 2 / (3 * c)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [hE2_eq, hA2_sq, mul_pow, sq_abs]
    have h1 : X ^ 2 + (Y + α * X) ^ 2 ≤ (1 + 2 / (3 * c)) ^ 2 * (ψ 1) ^ 2 :=
      le_trans hquad_le (mul_le_mul hstep1 hXY (by positivity) (by positivity))
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  exact (lg_gronwall_decay_stitch hc hs0 hs1 ht hgronwall hW_le_E hE2_init).2.2

/-! ## Concrete Non-Vacuity Witness -/

/-- **Witness (End-to-End `C²` Liouville–Green Exterior Decay at `c = 2, s = 1, t = 2`):**
Certifies `lg_exterior_decay_c2` on the trivial `C²([1, ∞))` solution `ψ ≡ 0`. -/
example :
    |(0 : ℝ)| ≤ 2 * (1 + 2 / (3 * (2 : ℝ))) * Real.exp (25 / (243 * 2)) / 2 * |(0 : ℝ)| := by
  have hsol : SolvesConfluentHeunODE 2 (2 ^ 2 * 1) 0 0 (fun _ => 0) := by
    refine ⟨contDiffOn_const, fun t _ => ?_⟩
    simp
  exact lg_exterior_decay_c2 (c := 2) (s := 1) (t := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsol

end SplitDualSoninPolya
