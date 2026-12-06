module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import SplitDualSoninPolya.Defs

@[expose] public section

/-!
# Uniform Prolate Exterior Decay: Dual Sonin–Pólya & Liouville–Green Core

Establishes the Dual Sonin–Pólya and elementary Liouville–Green analytic core for 1D PSWFs
(uniform exterior decay of prolate spheroidal wave functions for `((t^2 - 1) ψ')' + (c^2 t^2 - χ) ψ = 0`
on `t > 1`, uniformly for all `c > 0` and `0 ≤ χ ≤ c^2`, including the coalescing turning point
`χ = c^2`, i.e., `s_* = χ / c^2 ∈ [0, 1]`):

1. **Part 1 (Dual Sonin–Pólya Exterior Decay Theorem):**
   - `sonin_polya_E0_deriv`: Exact derivative `E₀'(t) = -W'(t) / W(t)^2 * ((t^2 - 1) ψ'(t))^2 ≤ 0`
     for the first-stage Sonin–Pólya Lyapunov functional `E₀(t) = ψ(t)^2 + ((t^2 - 1) / (c^2 t^2 - χ)) ψ'(t)^2`.
   - `dual_sonin_polya_P_props` and `dual_sonin_polya_w_ode`: Exact transformation
     `w(t) = √(t^2 - 1) * ψ(t) ⟹ w''(t) + P(t) w(t) = 0` with
     `P(t) = c^2 + (c^2 - χ) / (t^2 - 1) + 1 / (t^2 - 1)^2 > c^2`, `P'(t) < 0`,
     and exact dual energy derivative `ℱ'(t) = P'(t) w(t)^2 ≤ 0` for `ℱ(t) = P(t) w(t)^2 + (w'(t))^2`.
   - `dual_sonin_polya_quadratic_bound`, `dual_sonin_polya_constant_bounds`, and
     `dual_sonin_polya_exterior_decay`: Exact algebraic matching at `t₀ = √(1 + c⁻¹)` yielding
     `|ψ(t)| ≤ C_DSP(c, s_*) / √(t^2 - 1) * |ψ(1)|` for all `t > 1`, with explicit non-asymptotic
     constants `C_DSP(c, 0) ≤ 1.832`, `C_DSP(c, 1) ≤ 2 / √c`, and `|ψ(t)| ≤ 2.116 / t * |ψ(1)|`
     on `t ≥ 2` for all `c ≥ 2` and `s_* ∈ [0, 1]`.

2. **Part 2 (Elementary Liouville–Green Potential Bound & Gronwall Decay Stitching):**
   - `lg_numerator_bound` and `lg_potential_bound`: Closed-form numerator bound
     `|c * Q_LG(t; s_*)| ≤ (t^2 + 1)^2 / (t^2 - 1)^4 ≤ 400 / (81 * t^4)` for all `s_* ∈ [0, 1]` and `t ≥ 2`.
   - `lg_integral_antideriv` and `lg_gronwall_decay_stitch`: Exact antiderivative integral bound
     `∫_2^t 400 / (81 c τ^4) dτ ≤ 50 / (243 c)`, initial-value matching `α(2) ≤ 2 / (3 c)`,
     exact 4th-root amplitude ratio `≤ 2 / t`, and stitched decay
     `|ψ(t)| ≤ (2 * (1 + 2 / (3 * c)) * exp (25 / (243 * c)) / t) * |ψ(1)|` for all `c > 0`, `s_* ∈ [0, 1]`, `t ≥ 2`.
-/

namespace SplitDualSoninPolya

/-! ## Part 1: Dual Sonin–Pólya Exterior Decay Theorem -/

/-- **Lemma 1a (Positivity and Monotonicity of `W(t) = (t^2 - 1)(c^2 t^2 - χ)`):**
For `c > 0`, `χ ≤ c^2`, and `t > 1`, both `W(t)` and `W'(t) = 2 t (2 c^2 t^2 - c^2 - χ)` are
strictly positive. -/
theorem sonin_polya_W_deriv_pos {c χ t : ℝ} (hc : 0 < c) (hχ : χ ≤ c ^ 2) (ht : 1 < t) :
    0 < (t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ) ∧
      0 < 2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ) := by
  have ht2 : 1 < t ^ 2 := by nlinarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hq : 0 < c ^ 2 * t ^ 2 - χ := by nlinarith
  have hW : 0 < (t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ) := mul_pos (by linarith) hq
  have hWp : 0 < 2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ) := by
    have hinner : 0 < 2 * c ^ 2 * t ^ 2 - c ^ 2 - χ := by nlinarith
    have h2t : 0 < 2 * t := by linarith
    exact mul_pos h2t hinner
  exact ⟨hW, hWp⟩

/-- **Theorem 1b (First-Stage Sonin–Pólya Energy Derivative Identity):**
For any solution of `((t^2 - 1) ψ')' = -(c^2 t^2 - χ) ψ` at `t > 1` with `c > 0` and `χ ≤ c^2`,
the energy `E₀(x) = ψ(x)^2 + ((x^2 - 1) ψ'(x))^2 / ((x^2 - 1)(c^2 x^2 - χ))` satisfies
`E₀'(t) = -(2 t (2 c^2 t^2 - c^2 - χ)) / ((t^2 - 1)(c^2 t^2 - χ))^2 * ((t^2 - 1) ψ'(t))^2 ≤ 0`. -/
theorem sonin_polya_E0_deriv {c χ t : ℝ} {ψ ψ' : ℝ → ℝ}
    (hc : 0 < c) (hχ : χ ≤ c ^ 2) (ht : 1 < t)
    (hψ : HasDerivAt ψ (ψ' t) t)
    (hode : HasDerivAt (fun x => (x ^ 2 - 1) * ψ' x) (-(c ^ 2 * t ^ 2 - χ) * ψ t) t) :
    HasDerivAt
      (fun x => ψ x ^ 2 + ((x ^ 2 - 1) * ψ' x) ^ 2 / ((x ^ 2 - 1) * (c ^ 2 * x ^ 2 - χ)))
      (-(2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ)) /
          ((t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ)) ^ 2 *
        ((t ^ 2 - 1) * ψ' t) ^ 2)
      t ∧
      -(2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ)) /
          ((t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ)) ^ 2 *
        ((t ^ 2 - 1) * ψ' t) ^ 2 ≤ 0 := by
  have ⟨hW_pos, hWp_pos⟩ := sonin_polya_W_deriv_pos hc hχ ht
  have hW_ne : (t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ) ≠ 0 := ne_of_gt hW_pos
  have h1 : HasDerivAt (fun x => ψ x ^ 2) (2 * ψ t * ψ' t) t := by
    refine (hψ.fun_pow 2).congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun x => ((x ^ 2 - 1) * ψ' x) ^ 2)
      (2 * ((t ^ 2 - 1) * ψ' t) * (-(c ^ 2 * t ^ 2 - χ) * ψ t)) t := by
    refine (hode.fun_pow 2).congr_deriv ?_
    ring
  have hW_deriv : HasDerivAt (fun x => (x ^ 2 - 1) * (c ^ 2 * x ^ 2 - χ))
      (2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ)) t := by
    have hp : HasDerivAt (fun x => x ^ 2 - 1) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const (1 : ℝ))
    have hq : HasDerivAt (fun x => c ^ 2 * x ^ 2 - χ) (c ^ 2 * (2 * t)) t := by
      simpa using (((hasDerivAt_pow 2 t).const_mul (c ^ 2)).sub_const χ)
    refine (hp.fun_mul hq).congr_deriv ?_
    ring
  have hquot := hnum.fun_div hW_deriv hW_ne
  have hsum := h1.fun_add hquot
  have hderiv :
      HasDerivAt
        (fun x => ψ x ^ 2 + ((x ^ 2 - 1) * ψ' x) ^ 2 / ((x ^ 2 - 1) * (c ^ 2 * x ^ 2 - χ)))
        (-(2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ)) /
            ((t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ)) ^ 2 *
          ((t ^ 2 - 1) * ψ' t) ^ 2)
        t := by
    refine hsum.congr_deriv ?_
    set W : ℝ := (t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ)
    have hW_ne' : W ≠ 0 := hW_ne
    have hW_def : (t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ) = W := rfl
    have h1_eq :
        2 * ψ t * ψ' t +
            (2 * ((t ^ 2 - 1) * ψ' t) * (-(c ^ 2 * t ^ 2 - χ) * ψ t) * W -
                ((t ^ 2 - 1) * ψ' t) ^ 2 * (2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ))) /
              W ^ 2 =
          (2 * ψ t * ψ' t * W ^ 2 +
              2 * ((t ^ 2 - 1) * ψ' t) * (-(c ^ 2 * t ^ 2 - χ) * ψ t) * W -
              ((t ^ 2 - 1) * ψ' t) ^ 2 * (2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ))) /
            W ^ 2 := by
      field_simp [hW_ne']
      ring
    rw [h1_eq]
    have hcancel :
        2 * ψ t * ψ' t * W ^ 2 +
            2 * ((t ^ 2 - 1) * ψ' t) * (-(c ^ 2 * t ^ 2 - χ) * ψ t) * W = 0 := by
      rw [← hW_def]
      ring
    rw [hcancel]
    ring
  have hnonpos :
      -(2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ)) /
          ((t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ)) ^ 2 *
        ((t ^ 2 - 1) * ψ' t) ^ 2 ≤ 0 := by
    have hpos :
        0 ≤ (2 * t * (2 * c ^ 2 * t ^ 2 - c ^ 2 - χ)) /
            ((t ^ 2 - 1) * (c ^ 2 * t ^ 2 - χ)) ^ 2 *
          ((t ^ 2 - 1) * ψ' t) ^ 2 := by
      positivity
    rw [neg_div, neg_mul]
    linarith
  exact ⟨hderiv, hnonpos⟩

/-- **Lemma 1c (Dual Sonin–Pólya Potential Properties):**
For `c > 0`, `χ ≤ c^2`, and `t > 1`, the transformed potential `P(t)` satisfies
`P(t) > c^2` and `P'(t) = -2 t (c^2 - χ) / (t^2 - 1)^2 - 4 t / (t^2 - 1)^3 < 0`. -/
theorem dual_sonin_polya_P_props {c χ t : ℝ} (_hc : 0 < c) (hχ : χ ≤ c ^ 2) (ht : 1 < t) :
    c ^ 2 < dualSoninPolyaP c χ t ∧
      HasDerivAt (dualSoninPolyaP c χ)
        (-(2 * t * (c ^ 2 - χ) / (t ^ 2 - 1) ^ 2 + 4 * t / (t ^ 2 - 1) ^ 3)) t ∧
      -(2 * t * (c ^ 2 - χ) / (t ^ 2 - 1) ^ 2 + 4 * t / (t ^ 2 - 1) ^ 3) < 0 := by
  have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hu_ne : t ^ 2 - 1 ≠ 0 := ne_of_gt hu_pos
  have hgt : c ^ 2 < dualSoninPolyaP c χ t := by
    unfold dualSoninPolyaP
    have h1 : 0 ≤ (c ^ 2 - χ) / (t ^ 2 - 1) := div_nonneg (by linarith) (le_of_lt hu_pos)
    have h2 : 0 < 1 / (t ^ 2 - 1) ^ 2 := by positivity
    linarith
  have hu_deriv : HasDerivAt (fun x => x ^ 2 - 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).sub_const (1 : ℝ))
  have hterm1 : HasDerivAt (fun x => (c ^ 2 - χ) / (x ^ 2 - 1))
      (-(c ^ 2 - χ) * (2 * t) / (t ^ 2 - 1) ^ 2) t := by
    refine ((hasDerivAt_const t (c ^ 2 - χ)).fun_div hu_deriv hu_ne).congr_deriv ?_
    field_simp [hu_ne]
    ring
  have hu2_deriv : HasDerivAt (fun x => (x ^ 2 - 1) ^ 2) (2 * (t ^ 2 - 1) * (2 * t)) t := by
    refine (hu_deriv.fun_pow 2).congr_deriv ?_
    ring
  have hterm2 : HasDerivAt (fun x => 1 / (x ^ 2 - 1) ^ 2)
      (-(2 * (t ^ 2 - 1) * (2 * t)) / ((t ^ 2 - 1) ^ 2) ^ 2) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_div hu2_deriv (pow_ne_zero 2 hu_ne)).congr_deriv ?_
    ring
  have hP_deriv : HasDerivAt (dualSoninPolyaP c χ)
      (-(2 * t * (c ^ 2 - χ) / (t ^ 2 - 1) ^ 2 + 4 * t / (t ^ 2 - 1) ^ 3)) t := by
    have hsum := ((hasDerivAt_const t (c ^ 2)).fun_add hterm1).fun_add hterm2
    refine hsum.congr_deriv ?_
    field_simp [hu_ne]
    ring
  have hP_neg : -(2 * t * (c ^ 2 - χ) / (t ^ 2 - 1) ^ 2 + 4 * t / (t ^ 2 - 1) ^ 3) < 0 := by
    have ht_pos : 0 < t := by linarith
    have h1 : 0 ≤ 2 * t * (c ^ 2 - χ) / (t ^ 2 - 1) ^ 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have h2 : 0 < 4 * t / (t ^ 2 - 1) ^ 3 := by positivity
    linarith
  exact ⟨hgt, hP_deriv, hP_neg⟩

/-- **Theorem 1d (Dual Sonin–Pólya Substitution ODE & Dual Energy Derivative):**
Setting `w(x) = √(x^2 - 1) * ψ(x)` for a solution of `(t^2 - 1) ψ'' + 2 t ψ' + (c^2 t^2 - χ) ψ = 0`
at `t > 1` (`c > 0`, `χ ≤ c^2`) cancels the coalescing turning point identically:
1. `w'(t) = t / √(t^2 - 1) * ψ(t) + √(t^2 - 1) * ψ'(t)`,
2. `w''(t) = -P(t) * w(t)`,
3. For `ℱ(x) = P(x) * w(x)^2 + (w'(x))^2`, `ℱ'(t) = P'(t) * w(t)^2 ≤ 0`. -/
theorem dual_sonin_polya_w_ode {c χ t : ℝ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hc : 0 < c) (hχ : χ ≤ c ^ 2) (ht : 1 < t)
    (hψ : HasDerivAt ψ (ψ' t) t)
    (hψ' : HasDerivAt ψ' (ψ'' t) t)
    (hode : (t ^ 2 - 1) * ψ'' t + 2 * t * ψ' t + (c ^ 2 * t ^ 2 - χ) * ψ t = 0) :
    let w : ℝ → ℝ := fun x => Real.sqrt (x ^ 2 - 1) * ψ x
    let w' : ℝ → ℝ := fun x => x / Real.sqrt (x ^ 2 - 1) * ψ x + Real.sqrt (x ^ 2 - 1) * ψ' x
    let P't : ℝ := -(2 * t * (c ^ 2 - χ) / (t ^ 2 - 1) ^ 2 + 4 * t / (t ^ 2 - 1) ^ 3)
    HasDerivAt w (w' t) t ∧
      HasDerivAt w' (-(dualSoninPolyaP c χ t) * w t) t ∧
      HasDerivAt (fun x => dualSoninPolyaP c χ x * (w x) ^ 2 + (w' x) ^ 2)
        (P't * (w t) ^ 2) t ∧
      P't * (w t) ^ 2 ≤ 0 := by
  intro w w' P't
  have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hu_ne : t ^ 2 - 1 ≠ 0 := ne_of_gt hu_pos
  have hsq_pos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr hu_pos
  have hsq_ne : Real.sqrt (t ^ 2 - 1) ≠ 0 := ne_of_gt hsq_pos
  have hsq_sq : Real.sqrt (t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (le_of_lt hu_pos)
  have hu_deriv : HasDerivAt (fun x => x ^ 2 - 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).sub_const (1 : ℝ))
  have hsq_deriv : HasDerivAt (fun x => Real.sqrt (x ^ 2 - 1)) (t / Real.sqrt (t ^ 2 - 1)) t := by
    refine (hu_deriv.sqrt hu_ne).congr_deriv ?_
    field_simp [hsq_ne]
  have hw_deriv : HasDerivAt w (w' t) t := hsq_deriv.fun_mul hψ
  have hcoef1_deriv : HasDerivAt (fun x => x / Real.sqrt (x ^ 2 - 1))
      ((1 * Real.sqrt (t ^ 2 - 1) - t * (t / Real.sqrt (t ^ 2 - 1))) / Real.sqrt (t ^ 2 - 1) ^ 2) t :=
    (hasDerivAt_id t).fun_div hsq_deriv hsq_ne
  have hterm1_deriv := hcoef1_deriv.fun_mul hψ
  have hterm2_deriv := hsq_deriv.fun_mul hψ'
  have hw'_deriv_raw := hterm1_deriv.fun_add hterm2_deriv
  have hψ''_eq : ψ'' t = -(2 * t * ψ' t + (c ^ 2 * t ^ 2 - χ) * ψ t) / (t ^ 2 - 1) := by
    rw [eq_div_iff hu_ne]
    linarith
  have hw'_deriv : HasDerivAt w' (-(dualSoninPolyaP c χ t) * w t) t := by
    refine hw'_deriv_raw.congr_deriv ?_
    simp only [dualSoninPolyaP, w]
    rw [hψ''_eq]
    have hsq4 : Real.sqrt (t ^ 2 - 1) ^ 4 = (t ^ 2 - 1) ^ 2 := by
      calc Real.sqrt (t ^ 2 - 1) ^ 4 = (Real.sqrt (t ^ 2 - 1) ^ 2) ^ 2 := by ring
        _ = (t ^ 2 - 1) ^ 2 := by rw [hsq_sq]
    field_simp [hsq_ne, hu_ne]
    rw [hsq4, hsq_sq]
    ring
  have ⟨_, hP_deriv, hP_neg⟩ := dual_sonin_polya_P_props hc hχ ht
  have hF_deriv : HasDerivAt (fun x => dualSoninPolyaP c χ x * (w x) ^ 2 + (w' x) ^ 2)
      (P't * (w t) ^ 2) t := by
    have hw2 := hw_deriv.fun_pow 2
    have hw'2 := hw'_deriv.fun_pow 2
    have hPw2 := hP_deriv.fun_mul hw2
    have hsum := hPw2.fun_add hw'2
    refine hsum.congr_deriv ?_
    simp only [P't]
    ring
  have hF_nonpos : P't * (w t) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hP_neg) (sq_nonneg _)
  exact ⟨hw_deriv, hw'_deriv, hF_deriv, hF_nonpos⟩

/-- **Lemma 1e (Exact `2 × 2` Symmetric Quadratic-Form Eigenvalue Upper Bound):**
For `A, D, B, X, Y : ℝ` with `B ≠ 0`, setting `λ = (A + D + √((A - D)^2 + 4 B^2)) / 2`, we have
`A X^2 + 2 B X Y + D Y^2 ≤ λ (X^2 + Y^2)`. -/
theorem two_by_two_sym_quad_le_lmax {A B D X Y : ℝ} (hB : B ≠ 0) :
    A * X ^ 2 + 2 * B * X * Y + D * Y ^ 2 ≤
      ((A + D + Real.sqrt ((A - D) ^ 2 + 4 * B ^ 2)) / 2) * (X ^ 2 + Y ^ 2) := by
  set disc : ℝ := (A - D) ^ 2 + 4 * B ^ 2
  have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hB
  have hdisc_pos : 0 < disc := by positivity
  have hsq_gt : |A - D| < Real.sqrt disc := by
    have h1 : |A - D| ^ 2 < disc := by
      rw [sq_abs]
      linarith
    have h2 : Real.sqrt (|A - D| ^ 2) < Real.sqrt disc := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    simpa [Real.sqrt_sq_eq_abs] using h2
  set lam : ℝ := (A + D + Real.sqrt disc) / 2
  have hlamA : 0 < lam - A := by
    have hle : A - D ≤ |A - D| := le_abs_self _
    have : lam - A = (Real.sqrt disc - (A - D)) / 2 := by simp [lam]; ring
    linarith
  have hprod : (lam - A) * (lam - D) = B ^ 2 := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
    have hcalc : (lam - A) * (lam - D) = (Real.sqrt disc ^ 2 - (A - D) ^ 2) / 4 := by
      simp [lam]; ring
    rw [hcalc, hsq]
    simp [disc]
  have hnonneg : 0 ≤ (lam - A) * (lam * (X ^ 2 + Y ^ 2) - (A * X ^ 2 + 2 * B * X * Y + D * Y ^ 2)) := by
    have hid :
        (lam - A) * (lam * (X ^ 2 + Y ^ 2) - (A * X ^ 2 + 2 * B * X * Y + D * Y ^ 2)) =
          ((lam - A) * X - B * Y) ^ 2 + ((lam - A) * (lam - D) - B ^ 2) * Y ^ 2 := by
      ring
    rw [hid, hprod]
    nlinarith [sq_nonneg ((lam - A) * X - B * Y)]
  nlinarith

/-- **Theorem 1f (Exact Algebraic Matching of `ℱ(t₀)` to `E₀(t₀)` at `t₀ = √(1 + c⁻¹)`):**
For `c > 0`, `0 ≤ s ≤ 1`, `χ = c^2 * s`, `t₀ = √(1 + c⁻¹)`, and arbitrary real values
`ψ₀ = ψ(t₀)`, `ψ'₀ = ψ'(t₀)`, the Dual Sonin–Pólya energy `ℱ(t₀)` satisfies
`ℱ(t₀) ≤ c^2 * C_DSP(c, s)^2 * E₀(t₀)`. -/
theorem dual_sonin_polya_quadratic_bound {c s ψ₀ ψ'₀ : ℝ}
    (hc : 0 < c) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let χ : ℝ := c ^ 2 * s
    let t₀ : ℝ := Real.sqrt (1 + 1 / c)
    let w₀ : ℝ := Real.sqrt (t₀ ^ 2 - 1) * ψ₀
    let w'₀ : ℝ := t₀ / Real.sqrt (t₀ ^ 2 - 1) * ψ₀ + Real.sqrt (t₀ ^ 2 - 1) * ψ'₀
    let E₀ : ℝ := ψ₀ ^ 2 + (t₀ ^ 2 - 1) / (c ^ 2 * t₀ ^ 2 - χ) * ψ'₀ ^ 2
    dualSoninPolyaP c χ t₀ * w₀ ^ 2 + w'₀ ^ 2 ≤
      c ^ 2 * (dualSoninPolyaConst c s) ^ 2 * E₀ := by
  intro χ t₀ w₀ w'₀ E₀
  have h1c_pos : 0 < 1 + 1 / c := by positivity
  have ht0_sq : t₀ ^ 2 = 1 + 1 / c := Real.sq_sqrt (le_of_lt h1c_pos)
  have hu_eq : t₀ ^ 2 - 1 = 1 / c := by linarith
  have hu_pos : 0 < 1 / c := by positivity
  have hsq_u : Real.sqrt (t₀ ^ 2 - 1) ^ 2 = 1 / c := by
    rw [hu_eq, Real.sq_sqrt (le_of_lt hu_pos)]
  have hsq_u_ne : Real.sqrt (t₀ ^ 2 - 1) ≠ 0 := by
    rw [hu_eq]
    exact ne_of_gt (Real.sqrt_pos.mpr hu_pos)
  have hq_eq : c ^ 2 * t₀ ^ 2 - χ = c * (c * (1 - s) + 1) := by
    simp only [χ]
    rw [ht0_sq]
    field_simp [ne_of_gt hc]
    ring
  have hq_pos : 0 < c ^ 2 * t₀ ^ 2 - χ := by
    rw [hq_eq]
    have : 0 < c * (1 - s) + 1 := by nlinarith
    exact mul_pos hc this
  set q : ℝ := c ^ 2 * t₀ ^ 2 - χ
  set X : ℝ := ψ₀
  set Y : ℝ := Real.sqrt (t₀ ^ 2 - 1) / Real.sqrt q * ψ'₀
  have hsq_q : Real.sqrt q ^ 2 = q := Real.sq_sqrt (le_of_lt hq_pos)
  have hsq_q_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hXY_eq : X ^ 2 + Y ^ 2 = E₀ := by
    dsimp only [X, Y, E₀]
    rw [mul_pow, div_pow, hsq_u, hsq_q, hu_eq]
  set A : ℝ := q + 2 * c + 1
  set B : ℝ := t₀ * Real.sqrt q / Real.sqrt (t₀ ^ 2 - 1)
  have hB_ne : B ≠ 0 := by
    have ht0_pos : 0 < t₀ := Real.sqrt_pos.mpr h1c_pos
    exact div_ne_zero (mul_ne_zero (ne_of_gt ht0_pos) hsq_q_ne) hsq_u_ne
  have hF_eq : dualSoninPolyaP c χ t₀ * w₀ ^ 2 + w'₀ ^ 2 =
      A * X ^ 2 + 2 * B * X * Y + q * Y ^ 2 := by
    have hPw : dualSoninPolyaP c χ t₀ * w₀ ^ 2 = (q + c) * ψ₀ ^ 2 := by
      dsimp only [dualSoninPolyaP, w₀]
      rw [mul_pow, hsq_u, hu_eq]
      have hq_def : c ^ 2 * (1 / c) + (c ^ 2 - χ) = q := by
        simp only [q, χ]
        rw [ht0_sq]
        field_simp [ne_of_gt hc]
        ring
      have hstep :
          (c ^ 2 + (c ^ 2 - χ) / (1 / c) + 1 / (1 / c) ^ 2) * (1 / c * ψ₀ ^ 2) =
            (c ^ 2 * (1 / c) + (c ^ 2 - χ) + c) * ψ₀ ^ 2 := by
        field_simp [ne_of_gt hc]
      rw [hstep, hq_def]
    have hw'2 : w'₀ ^ 2 = (c + 1) * ψ₀ ^ 2 + 2 * t₀ * ψ₀ * ψ'₀ + (1 / c) * ψ'₀ ^ 2 := by
      dsimp only [w'₀]
      have hexp :
          (t₀ / Real.sqrt (t₀ ^ 2 - 1) * ψ₀ + Real.sqrt (t₀ ^ 2 - 1) * ψ'₀) ^ 2 =
            t₀ ^ 2 / Real.sqrt (t₀ ^ 2 - 1) ^ 2 * ψ₀ ^ 2 +
              2 * t₀ * (Real.sqrt (t₀ ^ 2 - 1) / Real.sqrt (t₀ ^ 2 - 1)) * ψ₀ * ψ'₀ +
              Real.sqrt (t₀ ^ 2 - 1) ^ 2 * ψ'₀ ^ 2 := by
        ring
      rw [hexp, div_self hsq_u_ne, hsq_u, ht0_sq]
      field_simp [ne_of_gt hc]
    have hrhs : A * X ^ 2 + 2 * B * X * Y + q * Y ^ 2 =
        (q + 2 * c + 1) * ψ₀ ^ 2 + 2 * t₀ * ψ₀ * ψ'₀ + (1 / c) * ψ'₀ ^ 2 := by
      dsimp only [A, B, X, Y]
      have hmid :
          2 * (t₀ * Real.sqrt q / Real.sqrt (t₀ ^ 2 - 1)) * ψ₀ *
            (Real.sqrt (t₀ ^ 2 - 1) / Real.sqrt q * ψ'₀) =
          2 * t₀ * ψ₀ * ψ'₀ := by
        field_simp [hsq_u_ne, hsq_q_ne]
      have hlast : q * (Real.sqrt (t₀ ^ 2 - 1) / Real.sqrt q * ψ'₀) ^ 2 = (1 / c) * ψ'₀ ^ 2 := by
        rw [mul_pow, div_pow, hsq_u, hsq_q]
        field_simp [ne_of_gt hq_pos]
      rw [hmid, hlast]
    rw [hPw, hw'2, hrhs]
    ring
  have hquad := two_by_two_sym_quad_le_lmax (A := A) (B := B) (D := q) (X := X) (Y := Y) hB_ne
  have hdisc_eq : (A - q) ^ 2 + 4 * B ^ 2 =
      (2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - s) + 1) := by
    have hAq : A - q = 2 * c + 1 := by dsimp only [A]; ring
    have hB2 : B ^ 2 = c * (c + 1) * (c * (1 - s) + 1) := by
      dsimp only [B]
      rw [div_pow, mul_pow, hsq_u, hsq_q, ht0_sq, hq_eq]
      field_simp [ne_of_gt hc]
    rw [hAq, hB2]
    ring
  have hC_inner_nonneg :
      0 ≤ 1 - s + 1 / c +
        (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - s) + 1))) /
          (2 * c ^ 2) := by
    have h1 : 0 ≤ 1 - s := by linarith
    have h2 : 0 ≤ 1 / c := by positivity
    have h3 : 0 ≤ (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - s) + 1))) /
        (2 * c ^ 2) := by positivity
    linarith
  have hlam_eq :
      (A + q + Real.sqrt ((A - q) ^ 2 + 4 * B ^ 2)) / 2 =
        c ^ 2 * (dualSoninPolyaConst c s) ^ 2 := by
    rw [hdisc_eq]
    unfold dualSoninPolyaConst
    rw [Real.sq_sqrt hC_inner_nonneg]
    dsimp only [A]
    rw [hq_eq]
    field_simp [ne_of_gt hc]
    ring
  rw [hF_eq, ← hlam_eq, ← hXY_eq]
  exact hquad

/-- **Theorem 1g (Explicit Non-Asymptotic Bounds on `C_DSP(c, s)`):**
For all `c ≥ 2` and `0 ≤ s ≤ 1`:
1. Monotonicity: `C_DSP(c, s) ≤ C_DSP(c, 0)`,
2. Zero-eigenvalue ceiling: `C_DSP(c, 0) ≤ 1.832`,
3. Turning-point ceiling: `C_DSP(c, 1) ≤ 2 / √c`,
4. Exterior `t ≥ 2` ceiling: `C_DSP(c, s) / √(t^2 - 1) ≤ 2.116 / t`. -/
theorem dual_sonin_polya_constant_bounds {c s : ℝ} (hc : 2 ≤ c) (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    dualSoninPolyaConst c s ≤ dualSoninPolyaConst c 0 ∧
      dualSoninPolyaConst c 0 ≤ (1832 : ℝ) / 1000 ∧
      dualSoninPolyaConst c 1 ≤ 2 / Real.sqrt c ∧
      ∀ t : ℝ, 2 ≤ t → dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) ≤ (2116 : ℝ) / 1000 / t := by
  have hc_pos : 0 < c := by linarith
  have hmono : dualSoninPolyaConst c s ≤ dualSoninPolyaConst c 0 := by
    unfold dualSoninPolyaConst
    apply Real.sqrt_le_sqrt
    have hsq : Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - s) + 1)) ≤
        Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 0) + 1)) := by
      apply Real.sqrt_le_sqrt
      have hdiff : 0 ≤ 4 * c * (c + 1) * (c * s) := by positivity
      linarith
    have hdiv :
        (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - s) + 1))) / (2 * c ^ 2) ≤
        (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 0) + 1))) / (2 * c ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hzero_sq : (dualSoninPolyaConst c 0) ^ 2 ≤ (17 + Real.sqrt 97) / 8 := by
    unfold dualSoninPolyaConst
    have hnonneg :
        0 ≤ 1 - 0 + 1 / c +
          (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 0) + 1))) /
            (2 * c ^ 2) := by positivity
    rw [Real.sq_sqrt hnonneg]
    have hr_le : Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 0) + 1)) / (2 * c ^ 2) ≤
        Real.sqrt 97 / 8 := by
      have h1 : Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 0) + 1)) / (2 * c ^ 2) =
          Real.sqrt (((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c + 1)) / (4 * c ^ 4)) := by
        rw [Real.sqrt_div (by positivity)]
        have hden : Real.sqrt (4 * c ^ 4) = 2 * c ^ 2 := by
          have : 4 * c ^ 4 = (2 * c ^ 2) ^ 2 := by ring
          rw [this, Real.sqrt_sq (by positivity)]
        rw [hden]
        ring_nf
      have h2 : Real.sqrt 97 / 8 = Real.sqrt (97 / 64) := by
        rw [Real.sqrt_div (by norm_num)]
        have : Real.sqrt 64 = 8 := by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      rw [h1, h2]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hc2 : 0 ≤ c - 2 := by linarith
      nlinarith [sq_nonneg (c - 2), mul_nonneg hc2 (sq_nonneg (c - 2)),
        mul_nonneg (sq_nonneg (c - 2)) (sq_nonneg (c - 2))]
    have hrat : 1 - 0 + 1 / c + (2 * c + 1) / (2 * c ^ 2) ≤ 17 / 8 := by
      have hrewrite : 1 - 0 + 1 / c + (2 * c + 1) / (2 * c ^ 2) =
          (2 * c ^ 2 + 4 * c + 1) / (2 * c ^ 2) := by
        field_simp [ne_of_gt hc_pos]
        ring
      rw [hrewrite, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsplit :
        (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 0) + 1))) / (2 * c ^ 2) =
        (2 * c + 1) / (2 * c ^ 2) +
          Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 0) + 1)) / (2 * c ^ 2) := by
      ring
    linarith
  have hsqrt97 : Real.sqrt 97 ≤ (9849 / 1000 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hzero : dualSoninPolyaConst c 0 ≤ (1832 : ℝ) / 1000 := by
    have hsq : (dualSoninPolyaConst c 0) ^ 2 ≤ ((1832 : ℝ) / 1000) ^ 2 := by
      calc (dualSoninPolyaConst c 0) ^ 2 ≤ (17 + Real.sqrt 97) / 8 := hzero_sq
        _ ≤ (17 + 9849 / 1000) / 8 := by linarith
        _ ≤ ((1832 : ℝ) / 1000) ^ 2 := by norm_num
    have hnn : 0 ≤ dualSoninPolyaConst c 0 := Real.sqrt_nonneg _
    nlinarith
  have hone : dualSoninPolyaConst c 1 ≤ 2 / Real.sqrt c := by
    have hsq : (dualSoninPolyaConst c 1) ^ 2 ≤ (2 / Real.sqrt c) ^ 2 := by
      unfold dualSoninPolyaConst
      have hnonneg :
          0 ≤ 1 - 1 + 1 / c +
            (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 1) + 1))) /
              (2 * c ^ 2) := by positivity
      rw [Real.sq_sqrt hnonneg, div_pow, Real.sq_sqrt (le_of_lt hc_pos)]
      have hsr : Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 1) + 1)) ≤ 4 * c - 1 := by
        rw [Real.sqrt_le_iff]
        constructor
        · linarith
        · nlinarith
      have h2c2 : 0 < 2 * c ^ 2 := by positivity
      have hstep :
          (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - 1) + 1))) / (2 * c ^ 2) ≤
          (6 * c) / (2 * c ^ 2) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt h2c2)
        linarith
      have hcomb : 1 - 1 + 1 / c + (6 * c) / (2 * c ^ 2) = 2 ^ 2 / c := by
        field_simp [ne_of_gt hc_pos]
        ring
      linarith
    have hnn1 : 0 ≤ dualSoninPolyaConst c 1 := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ 2 / Real.sqrt c := by positivity
    nlinarith
  have ht2 : ∀ t : ℝ, 2 ≤ t →
      dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) ≤ (2116 : ℝ) / 1000 / t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
    have hsq_u_pos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr hu_pos
    have hsq_bound : (dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1)) ^ 2 ≤
        ((2116 : ℝ) / 1000 / t) ^ 2 := by
      have hCs_sq : (dualSoninPolyaConst c s) ^ 2 ≤ (17 + Real.sqrt 97) / 8 := by
        have hnn : 0 ≤ dualSoninPolyaConst c s := Real.sqrt_nonneg _
        have h1 : (dualSoninPolyaConst c s) ^ 2 ≤ (dualSoninPolyaConst c 0) ^ 2 :=
          pow_le_pow_left₀ hnn hmono 2
        exact le_trans h1 hzero_sq
      rw [div_pow, Real.sq_sqrt (le_of_lt hu_pos), div_pow]
      rw [div_le_div_iff₀ hu_pos (by positivity)]
      have h3 : (dualSoninPolyaConst c s) ^ 2 * t ^ 2 ≤
          ((17 + 9849 / 1000) / 8) * ((4 / 3) * (t ^ 2 - 1)) := by
        have ht2_le : t ^ 2 ≤ (4 / 3 : ℝ) * (t ^ 2 - 1) := by nlinarith
        have hCs' : (dualSoninPolyaConst c s) ^ 2 ≤ (17 + 9849 / 1000) / 8 := by linarith
        exact mul_le_mul hCs' ht2_le (sq_nonneg t) (by norm_num)
      have hnum : ((17 + 9849 / 1000) / 8 : ℝ) * (4 / 3) ≤ ((2116 : ℝ) / 1000) ^ 2 := by norm_num
      nlinarith
    have hnn1 : 0 ≤ dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) :=
      div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsq_u_pos)
    have hnn2 : 0 ≤ (2116 : ℝ) / 1000 / t := by positivity
    nlinarith
  exact ⟨hmono, hzero, hone, ht2⟩

/-- **Theorem 1h (End-to-End Dual Sonin–Pólya Exterior Decay Bound):**
Combining Step 1 (`E₀(t) ≤ ψ(1)^2` on `t > 1`) and Step 2 (`ℱ(t) ≤ ℱ(t₀)` for `t ≥ t₀ = √(1 + c⁻¹)`)
yields the uniform non-asymptotic exterior decay bound
`|ψ(t)| ≤ C_DSP(c, s) / √(t^2 - 1) * |ψ(1)|` for ALL `t > 1`, ALL `c > 0`, and ALL `0 ≤ s ≤ 1`;
and for `c ≥ 2` and `t ≥ 2`, `|ψ(t)| ≤ (2.116 / t) * |ψ(1)|`. -/
theorem dual_sonin_polya_exterior_decay {c s t ψ1 : ℝ} {ψ ψ' : ℝ → ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 1 < t)
    (hE0_all : ∀ x : ℝ, 1 < x →
      ψ x ^ 2 + (x ^ 2 - 1) / (c ^ 2 * x ^ 2 - c ^ 2 * s) * ψ' x ^ 2 ≤ ψ1 ^ 2)
    (hF_mono : ∀ x : ℝ, Real.sqrt (1 + 1 / c) ≤ x →
      let t₀ := Real.sqrt (1 + 1 / c)
      dualSoninPolyaP c (c ^ 2 * s) x * (Real.sqrt (x ^ 2 - 1) * ψ x) ^ 2 +
          (x / Real.sqrt (x ^ 2 - 1) * ψ x + Real.sqrt (x ^ 2 - 1) * ψ' x) ^ 2 ≤
        dualSoninPolyaP c (c ^ 2 * s) t₀ * (Real.sqrt (t₀ ^ 2 - 1) * ψ t₀) ^ 2 +
          (t₀ / Real.sqrt (t₀ ^ 2 - 1) * ψ t₀ + Real.sqrt (t₀ ^ 2 - 1) * ψ' t₀) ^ 2) :
    |ψ t| ≤ dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) * |ψ1| := by
  set t₀ : ℝ := Real.sqrt (1 + 1 / c)
  have h1c_pos : 0 < 1 + 1 / c := by positivity
  have ht0_sq : t₀ ^ 2 = 1 + 1 / c := Real.sq_sqrt (le_of_lt h1c_pos)
  have ht0_gt1 : 1 < t₀ := by
    have hinv_pos : 0 < 1 / c := by positivity
    have : 1 < t₀ ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (1 + 1 / c)]
  have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr hu_pos
  have hC_nn : 0 ≤ dualSoninPolyaConst c s := Real.sqrt_nonneg _
  by_cases hle : t ≤ t₀
  · have hE := hE0_all t ht
    have ht2 : 1 < t ^ 2 := by nlinarith
    have hc2 : 0 < c ^ 2 := by positivity
    have hq_pos : 0 < c ^ 2 * t ^ 2 - c ^ 2 * s := by nlinarith
    have hψ_sq : ψ t ^ 2 ≤ ψ1 ^ 2 := by
      have hterm : 0 ≤ (t ^ 2 - 1) / (c ^ 2 * t ^ 2 - c ^ 2 * s) * ψ' t ^ 2 := by positivity
      linarith
    have hψ_abs : |ψ t| ≤ |ψ1| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hψ_sq
    have hC_ge : Real.sqrt (t ^ 2 - 1) ≤ dualSoninPolyaConst c s := by
      unfold dualSoninPolyaConst
      apply Real.sqrt_le_sqrt
      have ht_sq_le : t ^ 2 ≤ 1 + 1 / c := by
        have : t ^ 2 ≤ t₀ ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
        linarith
      have hrest : 0 ≤ 1 - s +
          (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - s) + 1))) /
            (2 * c ^ 2) := by
        have h1 : 0 ≤ 1 - s := by linarith
        have h2 : 0 ≤ (2 * c + 1 + Real.sqrt ((2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - s) + 1))) /
            (2 * c ^ 2) := by positivity
        linarith
      linarith
    have hfac : 1 ≤ dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) := by
      rw [one_le_div hsq_pos]
      exact hC_ge
    calc |ψ t| ≤ |ψ1| := hψ_abs
      _ = 1 * |ψ1| := (one_mul _).symm
      _ ≤ dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) * |ψ1| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  · have hge : t₀ ≤ t := le_of_not_ge hle
    have hP_gt : c ^ 2 < dualSoninPolyaP c (c ^ 2 * s) t :=
      (dual_sonin_polya_P_props hc (by nlinarith) ht).1
    have hFm := hF_mono t hge
    have hQ := dual_sonin_polya_quadratic_bound hc hs0 hs1 (ψ₀ := ψ t₀) (ψ'₀ := ψ' t₀)
    have hEt0 := hE0_all t₀ ht0_gt1
    have hchain : c ^ 2 * (t ^ 2 - 1) * ψ t ^ 2 ≤ c ^ 2 * (dualSoninPolyaConst c s) ^ 2 * ψ1 ^ 2 := by
      have hw_sq : (Real.sqrt (t ^ 2 - 1) * ψ t) ^ 2 = (t ^ 2 - 1) * ψ t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hu_pos)]
      have h1 : c ^ 2 * (t ^ 2 - 1) * ψ t ^ 2 ≤
          dualSoninPolyaP c (c ^ 2 * s) t * (Real.sqrt (t ^ 2 - 1) * ψ t) ^ 2 := by
        rw [hw_sq, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_of_lt hP_gt) (by positivity)
      have h2 : dualSoninPolyaP c (c ^ 2 * s) t * (Real.sqrt (t ^ 2 - 1) * ψ t) ^ 2 ≤
          dualSoninPolyaP c (c ^ 2 * s) t * (Real.sqrt (t ^ 2 - 1) * ψ t) ^ 2 +
            (t / Real.sqrt (t ^ 2 - 1) * ψ t + Real.sqrt (t ^ 2 - 1) * ψ' t) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      have h3 : c ^ 2 * (dualSoninPolyaConst c s) ^ 2 *
          (ψ t₀ ^ 2 + (t₀ ^ 2 - 1) / (c ^ 2 * t₀ ^ 2 - c ^ 2 * s) * ψ' t₀ ^ 2) ≤
          c ^ 2 * (dualSoninPolyaConst c s) ^ 2 * ψ1 ^ 2 :=
        mul_le_mul_of_nonneg_left hEt0 (by positivity)
      exact le_trans h1 (le_trans h2 (le_trans hFm (le_trans hQ h3)))
    have hsq_ψ : ψ t ^ 2 ≤ (dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) * |ψ1|) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hu_pos), sq_abs]
      have hc2_pos : 0 < c ^ 2 := by positivity
      have hdiv : (t ^ 2 - 1) * ψ t ^ 2 ≤ (dualSoninPolyaConst c s) ^ 2 * ψ1 ^ 2 := by
        nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hu_pos]
      linarith
    have hrhs_nn : 0 ≤ dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) * |ψ1| := by positivity
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_ψ

/-! ## Part 2: Elementary Liouville–Green Potential Bound & Gronwall Decay Stitching -/

/-- **Theorem 2a (Exact Polynomial Numerator Envelope):**
For every `0 ≤ s ≤ 1` and every `t : ℝ`, `|N_LG(t, s)| ≤ 4 (t^2 + 1)^2`. -/
theorem lg_numerator_bound {t s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |lgNumerator t s| ≤ 4 * (t ^ 2 + 1) ^ 2 := by
  unfold lgNumerator
  rw [abs_le]
  constructor
  · have h1 : 0 ≤ (6 - 6 * s) * t ^ 4 := by nlinarith [sq_nonneg (t ^ 2)]
    have h2 : 0 ≤ (5 + 10 * s + s ^ 2) * t ^ 2 := by
      have : 0 ≤ 5 + 10 * s + s ^ 2 := by nlinarith
      exact mul_nonneg this (sq_nonneg t)
    have h3 : 0 ≤ 4 - 2 * s - 2 * s ^ 2 := by nlinarith
    linarith
  · have h1 : 0 ≤ (2 + 6 * s) * t ^ 4 := by nlinarith [sq_nonneg (t ^ 2)]
    have h2 : 0 ≤ (11 - 10 * s - s ^ 2) * t ^ 2 := by
      have : 0 ≤ 11 - 10 * s - s ^ 2 := by nlinarith
      exact mul_nonneg this (sq_nonneg t)
    have h3 : 0 ≤ 4 + 2 * s + 2 * s ^ 2 := by nlinarith
    linarith

/-- **Theorem 2b (Uniform Liouville–Green Potential Bounds):**
For all `c > 0`, `0 ≤ s ≤ 1`:
1. On all `t > 1`: `|c * Q_LG(t, c, s)| ≤ (t^2 + 1)^2 / (t^2 - 1)^4`.
2. On all `t ≥ 2`: `(t^2 + 1)^2 / (t^2 - 1)^4 ≤ 400 / (81 * t^4)`. -/
theorem lg_potential_bound {t c s : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 1 < t) :
    |c * lgPotential t c s| ≤ (t ^ 2 + 1) ^ 2 / (t ^ 2 - 1) ^ 4 ∧
      (2 ≤ t → (t ^ 2 + 1) ^ 2 / (t ^ 2 - 1) ^ 4 ≤ 400 / (81 * t ^ 4)) := by
  have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hts_ge : t ^ 2 - 1 ≤ t ^ 2 - s := by linarith
  have hts_pos : 0 < t ^ 2 - s := lt_of_lt_of_le hu_pos hts_ge
  have hden_pos :
      0 < 4 * ((t ^ 2 - s) ^ 2 * Real.sqrt (t ^ 2 - s)) * ((t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1)) := by
    positivity
  have hcQ_eq :
      c * lgPotential t c s =
        lgNumerator t s /
          (4 * ((t ^ 2 - s) ^ 2 * Real.sqrt (t ^ 2 - s)) *
            ((t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1))) := by
    unfold lgPotential
    field_simp [ne_of_gt hc]
  have hden_ge :
      4 * (t ^ 2 - 1) ^ 4 ≤
        4 * ((t ^ 2 - s) ^ 2 * Real.sqrt (t ^ 2 - s)) *
          ((t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1)) := by
    have hsq_le : Real.sqrt (t ^ 2 - 1) ≤ Real.sqrt (t ^ 2 - s) := Real.sqrt_le_sqrt hts_ge
    have hpow_le : (t ^ 2 - 1) ^ 2 ≤ (t ^ 2 - s) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hu_pos) hts_ge 2
    have hmul_le : (t ^ 2 - 1) ^ 2 * Real.sqrt (t ^ 2 - 1) ≤
        (t ^ 2 - s) ^ 2 * Real.sqrt (t ^ 2 - s) :=
      mul_le_mul hpow_le hsq_le (Real.sqrt_nonneg _) (sq_nonneg _)
    have hsq_id : Real.sqrt (t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1) = t ^ 2 - 1 :=
      Real.mul_self_sqrt (le_of_lt hu_pos)
    have hlhs : 4 * (t ^ 2 - 1) ^ 4 =
        4 * ((t ^ 2 - 1) ^ 2 * Real.sqrt (t ^ 2 - 1)) *
          ((t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1)) := by
      calc 4 * (t ^ 2 - 1) ^ 4 = 4 * (t ^ 2 - 1) ^ 3 * (t ^ 2 - 1) := by ring
        _ = 4 * (t ^ 2 - 1) ^ 3 * (Real.sqrt (t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1)) := by rw [hsq_id]
        _ = 4 * ((t ^ 2 - 1) ^ 2 * Real.sqrt (t ^ 2 - 1)) *
              ((t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1)) := by ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul_le (by norm_num))
      (by positivity)
  have hbound1 : |c * lgPotential t c s| ≤ (t ^ 2 + 1) ^ 2 / (t ^ 2 - 1) ^ 4 := by
    rw [hcQ_eq, abs_div, abs_of_pos hden_pos]
    have hnum := lg_numerator_bound (t := t) hs0 hs1
    calc
      |lgNumerator t s| /
          (4 * ((t ^ 2 - s) ^ 2 * Real.sqrt (t ^ 2 - s)) *
            ((t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1)))
          ≤ (4 * (t ^ 2 + 1) ^ 2) / (4 * (t ^ 2 - 1) ^ 4) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      _ = (t ^ 2 + 1) ^ 2 / (t ^ 2 - 1) ^ 4 := by
            field_simp [ne_of_gt hu_pos]
  have hbound2 : 2 ≤ t → (t ^ 2 + 1) ^ 2 / (t ^ 2 - 1) ^ 4 ≤ 400 / (81 * t ^ 4) := by
    intro ht2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    set v : ℝ := t ^ 2 - 4
    have hv : 0 ≤ v := by nlinarith
    have ht2_eq : t ^ 2 = v + 4 := by simp [v]
    have hpoly :
        400 * (t ^ 2 - 1) ^ 4 - 81 * (t ^ 2 + 1) ^ 2 * t ^ 4 =
          319 * v ^ 4 + 3342 * v ^ 3 + 11799 * v ^ 2 + 14040 * v := by
      have : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [this, ht2_eq]
      ring
    nlinarith [sq_nonneg v, mul_nonneg hv (sq_nonneg v), mul_nonneg (sq_nonneg v) (sq_nonneg v)]
  exact ⟨hbound1, hbound2⟩

/-- **Theorem 2c (Exact Antiderivative & Integral Ceiling `50 / (243 c)`):**
The function `Φ(t) = 50 / (243 c) - 400 / (243 c t^3)` vanishes at `t = 2`, has exact derivative
`Φ'(t) = 400 / (81 c t^4)`, and satisfies `0 ≤ Φ(t) ≤ 50 / (243 c)` for all `t ≥ 2` and `c > 0`. -/
theorem lg_integral_antideriv {c t : ℝ} (hc : 0 < c) (ht : 2 ≤ t) :
    let Φ : ℝ → ℝ := fun x => 50 / (243 * c) - 400 / (243 * c * x ^ 3)
    Φ 2 = 0 ∧
      HasDerivAt Φ (400 / (81 * c * t ^ 4)) t ∧
      0 ≤ Φ t ∧ Φ t ≤ 50 / (243 * c) := by
  intro Φ
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have h0 : Φ 2 = 0 := by
    simp only [Φ]
    ring
  have hderiv : HasDerivAt Φ (400 / (81 * c * t ^ 4)) t := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hmul : HasDerivAt (fun x : ℝ => 243 * c * x ^ 3) (243 * c * (3 * t ^ 2)) t :=
      hpow.const_mul (243 * c)
    have hterm : HasDerivAt (fun x : ℝ => 400 / (243 * c * x ^ 3))
        (-(400 * (243 * c * (3 * t ^ 2))) / (243 * c * t ^ 3) ^ 2) t := by
      refine ((hasDerivAt_const t (400 : ℝ)).fun_div hmul (by positivity : 243 * c * t ^ 3 ≠ 0)).congr_deriv ?_
      ring
    have hsub := (hasDerivAt_const t (50 / (243 * c))).fun_sub hterm
    refine hsub.congr_deriv ?_
    have hden_ne : 243 * c * t ^ 3 ≠ 0 := by positivity
    field_simp [hc_ne, ht_ne, hden_ne]
    ring
  have hge0 : 0 ≤ Φ t := by
    simp only [Φ]
    have ht3 : (8 : ℝ) ≤ t ^ 3 := by nlinarith [sq_nonneg t]
    have h1 : 400 / (243 * c * t ^ 3) ≤ 400 / (243 * c * 8) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h2 : 400 / (243 * c * 8) = 50 / (243 * c) := by ring
    linarith
  have hle : Φ t ≤ 50 / (243 * c) := by
    simp only [Φ]
    have : 0 ≤ 400 / (243 * c * t ^ 3) := by positivity
    linarith
  exact ⟨h0, hderiv, hge0, hle⟩

/-- **Theorem 2d (Initial Matching `α(2) ≤ 2/(3c)`, Amplitude `≤ 2/t`, and Full Stitched LG Decay):**
1. Initial-value coupling at `t = 2`: `(7 - s) / (c * √3 * (4 - s) * √(4 - s)) ≤ 2 / (3 * c)`.
2. Exact 4th-root amplitude ratio on `t ≥ 2`: `3 * (4 - s) * t^4 ≤ 16 * (t^2 - 1) * (t^2 - s)`.
3. Gronwall stitching: if `E_LG(t) ≤ E_LG(2) * exp(50 / (243 c))`, `W_LG(t)^2 ≤ E_LG(t)`,
   `E_LG(2) ≤ √(3 * c^2 * (4 - s)) * ((1 + 2 / (3 c)) * |ψ(1)|)^2`, and
   `W_LG(t)^2 = √((t^2 - 1) * (c^2 * (t^2 - s))) * ψ(t)^2`, then
   `|ψ(t)| ≤ (2 * (1 + 2 / (3 * c)) * exp (25 / (243 * c)) / t) * |ψ(1)|`. -/
theorem lg_gronwall_decay_stitch {c s t ψ1 ψt E2 Et : ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 2 ≤ t)
    (hgronwall : Et ≤ E2 * Real.exp (50 / (243 * c)))
    (hW_le_E : Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s))) * ψt ^ 2 ≤ Et)
    (hE2_init : E2 ≤ Real.sqrt (3 * (c ^ 2 * (4 - s))) * ((1 + 2 / (3 * c)) * |ψ1|) ^ 2) :
    (7 - s) / (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s))) ≤ 2 / (3 * c) ∧
      3 * (4 - s) * t ^ 4 ≤ 16 * (t ^ 2 - 1) * (t ^ 2 - s) ∧
      |ψt| ≤ 2 * (1 + 2 / (3 * c)) * Real.exp (25 / (243 * c)) / t * |ψ1| := by
  have ht_pos : 0 < t := by linarith
  have h4s_pos : 0 < 4 - s := by linarith
  have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hts_pos : 0 < t ^ 2 - s := by nlinarith
  have halpha : (7 - s) / (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s))) ≤ 2 / (3 * c) := by
    have hden_pos : 0 < c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s)) := by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hsq_goal : ((7 - s) * (3 * c)) ^ 2 ≤
        (2 * (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s)))) ^ 2 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq4s : Real.sqrt (4 - s) ^ 2 = 4 - s := Real.sq_sqrt (le_of_lt h4s_pos)
      have hcalc : (2 * (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s)))) ^ 2 =
          12 * c ^ 2 * (4 - s) ^ 3 := by
        calc (2 * (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s)))) ^ 2
            = 4 * c ^ 2 * Real.sqrt 3 ^ 2 * (4 - s) ^ 2 * Real.sqrt (4 - s) ^ 2 := by ring
          _ = 4 * c ^ 2 * 3 * (4 - s) ^ 2 * (4 - s) := by rw [hsq3, hsq4s]
          _ = 12 * c ^ 2 * (4 - s) ^ 3 := by ring
      rw [hcalc]
      set u : ℝ := 1 - s
      have hu0 : 0 ≤ u := by linarith
      have hpoly : 12 * (4 - s) ^ 3 - 9 * (7 - s) ^ 2 = 3 * (72 * u + 33 * u ^ 2 + 4 * u ^ 3) := by
        have hs_eq : s = 1 - u := by simp [u]
        rw [hs_eq]
        ring
      have hnonneg : 0 ≤ 12 * (4 - s) ^ 3 - 9 * (7 - s) ^ 2 := by
        rw [hpoly]
        nlinarith [sq_nonneg u, mul_nonneg hu0 (sq_nonneg u)]
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      nlinarith
    have hnn1 : 0 ≤ (7 - s) * (3 * c) := by nlinarith
    have hnn2 : 0 ≤ 2 * (c * Real.sqrt 3 * ((4 - s) * Real.sqrt (4 - s))) := by positivity
    nlinarith
  have hamp : 3 * (4 - s) * t ^ 4 ≤ 16 * (t ^ 2 - 1) * (t ^ 2 - s) := by
    have h1 : (3 / 4 : ℝ) * t ^ 2 ≤ t ^ 2 - 1 := by nlinarith
    have h2 : ((4 - s) / 4) * t ^ 2 ≤ t ^ 2 - s := by nlinarith
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hamp_sqrt :
      Real.sqrt (3 * (c ^ 2 * (4 - s))) / Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s))) ≤
        4 / t ^ 2 := by
    have hden_pos : 0 < Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s))) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hsq : (Real.sqrt (3 * (c ^ 2 * (4 - s))) * t ^ 2) ^ 2 ≤
        (4 * Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s)))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      have hamp_c : c ^ 2 * (3 * (4 - s) * t ^ 4) ≤ c ^ 2 * (16 * (t ^ 2 - 1) * (t ^ 2 - s)) :=
        mul_le_mul_of_nonneg_left hamp hc2
      linarith
    have hnn1 : 0 ≤ Real.sqrt (3 * (c ^ 2 * (4 - s))) * t ^ 2 := by positivity
    have hnn2 : 0 ≤ 4 * Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s))) := by positivity
    nlinarith
  have hdecay : |ψt| ≤ 2 * (1 + 2 / (3 * c)) * Real.exp (25 / (243 * c)) / t * |ψ1| := by
    have hden_pos : 0 < Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s))) :=
      Real.sqrt_pos.mpr (by positivity)
    have hchain :
        Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s))) * ψt ^ 2 ≤
          Real.sqrt (3 * (c ^ 2 * (4 - s))) * ((1 + 2 / (3 * c)) * |ψ1|) ^ 2 *
            Real.exp (50 / (243 * c)) := by
      have h1 : E2 * Real.exp (50 / (243 * c)) ≤
          Real.sqrt (3 * (c ^ 2 * (4 - s))) * ((1 + 2 / (3 * c)) * |ψ1|) ^ 2 *
            Real.exp (50 / (243 * c)) :=
        mul_le_mul_of_nonneg_right hE2_init (le_of_lt (Real.exp_pos _))
      exact le_trans hW_le_E (le_trans hgronwall h1)
    have hψ_sq : ψt ^ 2 ≤ (2 * (1 + 2 / (3 * c)) * Real.exp (25 / (243 * c)) / t * |ψ1|) ^ 2 := by
      have hexp_sq : Real.exp (25 / (243 * c)) ^ 2 = Real.exp (50 / (243 * c)) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have hdiv : ψt ^ 2 ≤
          (Real.sqrt (3 * (c ^ 2 * (4 - s))) / Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s)))) *
            (((1 + 2 / (3 * c)) * |ψ1|) ^ 2 * Real.exp (50 / (243 * c))) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        linarith
      have hstep :
          (Real.sqrt (3 * (c ^ 2 * (4 - s))) / Real.sqrt ((t ^ 2 - 1) * (c ^ 2 * (t ^ 2 - s)))) *
            (((1 + 2 / (3 * c)) * |ψ1|) ^ 2 * Real.exp (50 / (243 * c))) ≤
          (4 / t ^ 2) * (((1 + 2 / (3 * c)) * |ψ1|) ^ 2 * Real.exp (50 / (243 * c))) :=
        mul_le_mul_of_nonneg_right hamp_sqrt (by positivity)
      have hgoal_eq :
          (4 / t ^ 2) * (((1 + 2 / (3 * c)) * |ψ1|) ^ 2 * Real.exp (50 / (243 * c))) =
            (2 * (1 + 2 / (3 * c)) * Real.exp (25 / (243 * c)) / t * |ψ1|) ^ 2 := by
        rw [← hexp_sq]
        field_simp [ne_of_gt ht_pos]
        ring
      linarith
    have hrhs_nn : 0 ≤ 2 * (1 + 2 / (3 * c)) * Real.exp (25 / (243 * c)) / t * |ψ1| := by positivity
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hψ_sq
  exact ⟨halpha, hamp, hdecay⟩

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Witness 1 (`c = 2, s_* = 0, t = 2`): Dual Sonin–Pólya constants `C_DSP(2, 0) ≤ 1.832`
and `C_DSP(2, 0) / √3 ≤ 2.116 / 2`. -/
example :
    dualSoninPolyaConst 2 0 ≤ (1832 : ℝ) / 1000 ∧
      dualSoninPolyaConst 2 0 / Real.sqrt (2 ^ 2 - 1) ≤ (2116 : ℝ) / 1000 / 2 := by
  have h := dual_sonin_polya_constant_bounds (c := 2) (s := 0) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.2.1, h.2.2.2 2 (by norm_num)⟩

/-- Witness 2 (`c = 2, s_* = 1, t = 2`): Coalescing turning-point bound `C_DSP(2, 1) ≤ 2 / √2`
and `|2 * Q_LG(2, 2, 1)| ≤ 400 / (81 * 2^4)`. -/
example :
    dualSoninPolyaConst 2 1 ≤ 2 / Real.sqrt 2 ∧
      |2 * lgPotential 2 2 1| ≤ 400 / (81 * 2 ^ 4) := by
  have h1 := (dual_sonin_polya_constant_bounds (c := 2) (s := 1) (by norm_num) (by norm_num) (by norm_num)).2.2.1
  have h2 := lg_potential_bound (t := 2) (c := 2) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, le_trans h2.1 (h2.2 (by norm_num))⟩

/-- Witness 3 (`c = 2, s_* = 0, t = 2`): Exact quadratic-form matching `dual_sonin_polya_quadratic_bound`
with nonzero state `ψ₀ = 1/2, ψ'₀ = 1/3`. -/
example :
    let t₀ : ℝ := Real.sqrt (1 + 1 / 2)
    let w₀ : ℝ := Real.sqrt (t₀ ^ 2 - 1) * (1 / 2)
    let w'₀ : ℝ := t₀ / Real.sqrt (t₀ ^ 2 - 1) * (1 / 2) + Real.sqrt (t₀ ^ 2 - 1) * (1 / 3)
    let E₀ : ℝ := (1 / 2 : ℝ) ^ 2 + (t₀ ^ 2 - 1) / (2 ^ 2 * t₀ ^ 2 - 2 ^ 2 * 0) * (1 / 3) ^ 2
    dualSoninPolyaP 2 (2 ^ 2 * 0) t₀ * w₀ ^ 2 + w'₀ ^ 2 ≤
      2 ^ 2 * (dualSoninPolyaConst 2 0) ^ 2 * E₀ :=
  dual_sonin_polya_quadratic_bound (c := 2) (s := 0) (ψ₀ := 1 / 2) (ψ'₀ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)

/-- Witness 4 (`c = 2, s_* = 1, t = 2`): Non-vacuity of `lg_gronwall_decay_stitch`
with `ψ1 = 1, ψt = 0, E2 = 0, Et = 0`. -/
example :
    (7 - (1 : ℝ)) / (2 * Real.sqrt 3 * ((4 - 1) * Real.sqrt (4 - 1))) ≤ 2 / (3 * 2) ∧
      3 * (4 - (1 : ℝ)) * 2 ^ 4 ≤ 16 * (2 ^ 2 - 1) * (2 ^ 2 - 1) ∧
      |(0 : ℝ)| ≤ 2 * (1 + 2 / (3 * 2)) * Real.exp (25 / (243 * 2)) / 2 * |1| :=
  lg_gronwall_decay_stitch (c := 2) (s := 1) (t := 2) (ψ1 := 1) (ψt := 0) (E2 := 0) (Et := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp) (by positivity)

end SplitDualSoninPolya
