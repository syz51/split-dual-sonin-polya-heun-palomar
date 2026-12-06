module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import SplitDualSoninPolya.Defs

@[expose] public section

/-!
# Split-Potential Dual Sonin–Pólya & 4-Parameter Confluent Heun Exterior Decay

Establishes the algebraic and analytic core of scalar Split-Potential Dual Sonin–Pólya theory:

1. **Part 1 (Abstract Split-Potential Dual Sonin–Pólya Theorem — Integral-Free, Gronwall-Free):**
   - `split_dual_sonin_polya_deriv`: For any solution of `w'' + P(t) w = 0` with non-monotone
     splitting `P(t) = P₋(t) + P₊(t)` where `P₋'(t) ≤ 0`, `P₊'(t) ≥ 0`, `P₋(t) ≥ Λ`,
     `P₊(t) + Λ > 0`, and `P₊(t₀) + Λ > 0`, the weighted split energy
     `ℳ_{t₀}(t) = ((P₊(t₀) + Λ) / (P₊(t) + Λ)) * (P(t) w(t)^2 + (w'(t))^2)` satisfies the exact
     integral-free identity
     `ℳ_{t₀}'(t) = ((P₊(t₀) + Λ) / (P₊(t) + Λ)^2) * ((P₋'(t) (P₊(t) + Λ) - (P₋(t) - Λ) P₊'(t)) w(t)^2 - P₊'(t) (w'(t))^2) ≤ 0`.
   - `split_dual_sonin_polya_amplitude_bound`: Monotonicity `ℳ_{t₀}(t) ≤ ℳ_{t₀}(t₀)` implies
     `w(t)^2 ≤ (P(t₀) w(t₀)^2 + (w'(t₀))^2) / (P₊(t₀) + Λ)`.
   - `split_dsp_recovers_monotone_dsp` & `split_dsp_recovers_classical_sp`: Recovers the
     monotone Dual Sonin–Pólya functional (`P₊ ≡ 0`) and classical Sonin–Pólya (`P₋ ≡ Λ`) identically.

2. **Part 2 (4-Parameter Confluent Heun / Slepian–Coulomb Splitting & Stage-1/2 ODEs):**
   Unifies 1D PSWFs (`γ = κ = 0`), `d`-dimensional ball Slepian GPSWFs (`1811.02733`,
   `γ = 0, κ = ν^2 - 1/4`), Clifford PSWFs (`2512.20646`, `γ = 0, κ = ν^2 - 1/4`), and
   Two-Center Coulomb `H₂⁺` (`κ = 0, γ ∈ ℝ`) via
   `((t^2 - 1) ψ')' + Q(t) ψ = 0`, `Q(t) = c^2 t^2 + γ t - χ + κ / t^2`:
   - `heun_P_eq_split`: Exact algebraic split `P(t) = P₋(t) + P₊(t)` with
     `P₋(t) = c^2 + γ₊ / (t + 1) + Δ / (t^2 - 1) + 1 / (t^2 - 1)^2 + κ₋ / t^2 > c^2` (`P₋' < 0`)
     and `P₊(t) = -γ₋ / (t + 1) - κ₊ / t^2 ≤ 0` (`P₊' ≥ 0`).
   - `heun_Q_and_W_pos_deriv` & `heun_E0_deriv`: Positivity of `Q(t), Q'(t), W'(t)` and Stage-1
     Lyapunov monotonicity `E₀'(t) ≤ 0`.
   - `heun_split_P_props` & `heun_w_ode_and_split_energy`: Exact `w(t) = √(t^2 - 1) ψ(t)` ODE
     `w'' + P(t) w = 0`, uniform lower bound `P₊(t) + c^2 ≥ c^2 (σ + (1 - σ) (t^2 - 1) / (t + 1)^2) > 0`,
     and `ℳ_{t₀}'(t) ≤ 0`.

3. **Part 3 (General-`t₀` Matching, Uniform Decay, Simple `O(c^{-1/2})` & Double `O(c^{-1/3})`
   Turning-Point Ceilings, and Gamow `Δ < 0` Sharpness):**
   - `general_t0_quadratic_bound` & `heun_sdsp_exterior_decay`: Exact `2 × 2` matching at arbitrary
     `t₀ > 1` giving `|ψ(t)| ≤ C_SDSP(t₀) / √(t^2 - 1) * |ψ₁|` for all `t > 1`.
   - `heun_simple_tp_bound`: `C_SDSP(√(1 + 1/c)) ≤ 2 / √(σ c)` (`O(c^{-1/2})`) for `c ≥ 2, σ > 0`.
   - `heun_double_tp_bound`: `C_SDSP(√(1 + 2 c^{-2/3})) ≤ 3 c^{-1/3}` (`O(c^{-1/3})`) uniformly
     for ALL `c ≥ 2` and ALL `σ ∈ [0, 1]`, including the double coalescing turning point `σ = 0`.
   - `heun_gamow_instability_sign`: For `Δ < 0`, regularity forces `ψ₁ ψ'₁ > 0`, proving `|ψ|`
     strictly increases above `|ψ₁|` at `t = 1⁺` (sharpness of `Δ ≥ 0`).
-/

namespace SplitDualSoninPolya

/-! ## Part 1: Abstract Split-Potential Dual Sonin–Pólya Theorem -/

/-- **Theorem 1a (Abstract Split-Potential Dual Sonin–Pólya Derivative Identity & Monotonicity):**
For any solution of `w''(t) = -P(t) w(t)` with split potential `P = P₋ + P₊` (`P₋' ≤ 0`, `P₊' ≥ 0`,
`P₋(t) ≥ Λ`, `P₊(t) + Λ > 0`, `P₊(t₀) + Λ > 0`), the split energy `ℳ_{t₀}` satisfies the exact
integral-free derivative identity and `ℳ_{t₀}'(t) ≤ 0`. -/
theorem split_dual_sonin_polya_deriv
    {Pminus Pplus w w' : ℝ → ℝ} {Pminus' Pplus' Λ t₀ t : ℝ}
    (hPminus : HasDerivAt Pminus Pminus' t)
    (hPplus : HasDerivAt Pplus Pplus' t)
    (hw : HasDerivAt w (w' t) t)
    (hw' : HasDerivAt w' (-(Pminus t + Pplus t) * w t) t)
    (hPm'_le : Pminus' ≤ 0)
    (hPp'_ge : 0 ≤ Pplus')
    (hPm_ge : Λ ≤ Pminus t)
    (hD_pos : 0 < Pplus t + Λ)
    (hD0_pos : 0 < Pplus t₀ + Λ) :
    let P : ℝ → ℝ := fun x => Pminus x + Pplus x
    let derivVal : ℝ :=
      (Pplus t₀ + Λ) / (Pplus t + Λ) ^ 2 *
        ((Pminus' * (Pplus t + Λ) - (Pminus t - Λ) * Pplus') * (w t) ^ 2 -
          Pplus' * (w' t) ^ 2)
    HasDerivAt (splitEnergy P Pplus Λ t₀ w w') derivVal t ∧ derivVal ≤ 0 := by
  intro P derivVal
  have hD_ne : Pplus t + Λ ≠ 0 := ne_of_gt hD_pos
  have hP_deriv : HasDerivAt P (Pminus' + Pplus') t := hPminus.fun_add hPplus
  have hw2 : HasDerivAt (fun x => (w x) ^ 2) (2 * w t * w' t) t := by
    refine (hw.fun_pow 2).congr_deriv ?_
    ring
  have hw'2 : HasDerivAt (fun x => (w' x) ^ 2) (2 * w' t * (-(P t) * w t)) t := by
    refine (hw'.fun_pow 2).congr_deriv ?_
    simp only [P]
    ring
  have hF_deriv : HasDerivAt (fun x => P x * (w x) ^ 2 + (w' x) ^ 2)
      ((Pminus' + Pplus') * (w t) ^ 2) t := by
    refine ((hP_deriv.fun_mul hw2).fun_add hw'2).congr_deriv ?_
    ring
  have hD_deriv : HasDerivAt (fun x => Pplus x + Λ) Pplus' t := by
    simpa using hPplus.add_const Λ
  have hquot : HasDerivAt (fun x => (P x * (w x) ^ 2 + (w' x) ^ 2) / (Pplus x + Λ))
      ((((Pminus' + Pplus') * (w t) ^ 2) * (Pplus t + Λ) -
          (P t * (w t) ^ 2 + (w' t) ^ 2) * Pplus') / (Pplus t + Λ) ^ 2) t :=
    hF_deriv.fun_div hD_deriv hD_ne
  have hM_eq : splitEnergy P Pplus Λ t₀ w w' =
      fun x => (Pplus t₀ + Λ) * ((P x * (w x) ^ 2 + (w' x) ^ 2) / (Pplus x + Λ)) := by
    funext x
    unfold splitEnergy
    ring
  have hM_deriv : HasDerivAt (splitEnergy P Pplus Λ t₀ w w') derivVal t := by
    rw [hM_eq]
    refine (hquot.const_mul (Pplus t₀ + Λ)).congr_deriv ?_
    simp only [derivVal, P]
    field_simp [hD_ne]
    ring
  have hnonpos : derivVal ≤ 0 := by
    simp only [derivVal]
    have hfac : 0 ≤ (Pplus t₀ + Λ) / (Pplus t + Λ) ^ 2 := by positivity
    have hterm1 : Pminus' * (Pplus t + Λ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hPm'_le (le_of_lt hD_pos)
    have hterm2 : 0 ≤ (Pminus t - Λ) * Pplus' :=
      mul_nonneg (by linarith) hPp'_ge
    have hcoeff : Pminus' * (Pplus t + Λ) - (Pminus t - Λ) * Pplus' ≤ 0 := by linarith
    have hw_term : (Pminus' * (Pplus t + Λ) - (Pminus t - Λ) * Pplus') * (w t) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
    have hw'_term : 0 ≤ Pplus' * (w' t) ^ 2 := mul_nonneg hPp'_ge (sq_nonneg _)
    have hinner : (Pminus' * (Pplus t + Λ) - (Pminus t - Λ) * Pplus') * (w t) ^ 2 -
        Pplus' * (w' t) ^ 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hfac hinner
  exact ⟨hM_deriv, hnonpos⟩

/-- **Theorem 1b (Amplitude Extraction from Split-Potential Monotonicity):**
Whenever `ℳ_{t₀}(t) ≤ ℳ_{t₀}(t₀)` with `P = P₋ + P₊`, `Λ ≤ P₋(t)`, `0 < P₊(t) + Λ`, and
`0 < P₊(t₀) + Λ`, we immediately obtain `w(t)^2 ≤ (P(t₀) w(t₀)^2 + (w'(t₀))^2) / (P₊(t₀) + Λ)`. -/
theorem split_dual_sonin_polya_amplitude_bound
    {Pminus Pplus w w' : ℝ → ℝ} {Λ t₀ t : ℝ}
    (hPm_ge : Λ ≤ Pminus t)
    (hD_pos : 0 < Pplus t + Λ)
    (hD0_pos : 0 < Pplus t₀ + Λ)
    (hmono : splitEnergy (fun x => Pminus x + Pplus x) Pplus Λ t₀ w w' t ≤
      splitEnergy (fun x => Pminus x + Pplus x) Pplus Λ t₀ w w' t₀) :
    (w t) ^ 2 ≤ ((Pminus t₀ + Pplus t₀) * (w t₀) ^ 2 + (w' t₀) ^ 2) / (Pplus t₀ + Λ) := by
  unfold splitEnergy at hmono
  have hD0_ne : Pplus t₀ + Λ ≠ 0 := ne_of_gt hD0_pos
  have hrhs_eq :
      (Pplus t₀ + Λ) / (Pplus t₀ + Λ) * ((Pminus t₀ + Pplus t₀) * (w t₀) ^ 2 + (w' t₀) ^ 2) =
        (Pminus t₀ + Pplus t₀) * (w t₀) ^ 2 + (w' t₀) ^ 2 := by
    rw [div_self hD0_ne, one_mul]
  rw [hrhs_eq] at hmono
  have hP_ge : Pplus t + Λ ≤ Pminus t + Pplus t := by linarith
  have hratio : 1 ≤ (Pminus t + Pplus t) / (Pplus t + Λ) := by
    rw [one_le_div hD_pos]
    exact hP_ge
  have hstep1 :
      (Pplus t₀ + Λ) * (w t) ^ 2 ≤
        (Pplus t₀ + Λ) / (Pplus t + Λ) * ((Pminus t + Pplus t) * (w t) ^ 2 + (w' t) ^ 2) := by
    have h1 : (w t) ^ 2 ≤ (Pminus t + Pplus t) / (Pplus t + Λ) * (w t) ^ 2 := by
      calc (w t) ^ 2 = 1 * (w t) ^ 2 := (one_mul _).symm
        _ ≤ (Pminus t + Pplus t) / (Pplus t + Λ) * (w t) ^ 2 :=
          mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    have h2 : (Pminus t + Pplus t) / (Pplus t + Λ) * (w t) ^ 2 ≤
        ((Pminus t + Pplus t) * (w t) ^ 2 + (w' t) ^ 2) / (Pplus t + Λ) := by
      have : 0 ≤ (w' t) ^ 2 / (Pplus t + Λ) := by positivity
      have heq : ((Pminus t + Pplus t) * (w t) ^ 2 + (w' t) ^ 2) / (Pplus t + Λ) =
          (Pminus t + Pplus t) / (Pplus t + Λ) * (w t) ^ 2 + (w' t) ^ 2 / (Pplus t + Λ) := by
        ring
      linarith
    have h3 : (w t) ^ 2 ≤ ((Pminus t + Pplus t) * (w t) ^ 2 + (w' t) ^ 2) / (Pplus t + Λ) :=
      le_trans h1 h2
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hD0_pos)
    have hrew :
        (Pplus t₀ + Λ) * (((Pminus t + Pplus t) * (w t) ^ 2 + (w' t) ^ 2) / (Pplus t + Λ)) =
          (Pplus t₀ + Λ) / (Pplus t + Λ) * ((Pminus t + Pplus t) * (w t) ^ 2 + (w' t) ^ 2) := by
      ring
    linarith
  have hfin : (Pplus t₀ + Λ) * (w t) ^ 2 ≤ (Pminus t₀ + Pplus t₀) * (w t₀) ^ 2 + (w' t₀) ^ 2 :=
    le_trans hstep1 hmono
  rw [le_div_iff₀ hD0_pos]
  linarith

/-- **Corollary (Monotone Dual Sonin–Pólya Recovery):** Setting `P₊ ≡ 0` recovers the monotone Dual Sonin–Pólya
energy `ℱ(t) = P(t) w(t)^2 + (w'(t))^2` identically. -/
theorem split_dsp_recovers_monotone_dsp
    {P w w' : ℝ → ℝ} {Λ t₀ t : ℝ} (hΛ : Λ ≠ 0) :
    splitEnergy P (fun _ => 0) Λ t₀ w w' t = P t * (w t) ^ 2 + (w' t) ^ 2 := by
  unfold splitEnergy
  simp [hΛ]

/-- **Corollary 1d (Classical Sonin–Pólya Recovery):** Setting `P₋ ≡ Λ` (purely increasing `P`)
recovers the divided classical Sonin–Pólya energy `w(t)^2 + (w'(t))^2 / P(t)` identically. -/
theorem split_dsp_recovers_classical_sp
    {Pplus w w' : ℝ → ℝ} {Λ t₀ t : ℝ} (hD_ne : Pplus t + Λ ≠ 0) (hD0_ne : Pplus t₀ + Λ ≠ 0) :
    splitEnergy (fun x => Λ + Pplus x) Pplus Λ t₀ w w' t / (Pplus t₀ + Λ) =
      (w t) ^ 2 + (w' t) ^ 2 / (Λ + Pplus t) := by
  unfold splitEnergy
  have hsum_ne : Λ + Pplus t ≠ 0 := by
    intro h
    exact hD_ne (by linarith)
  field_simp [hD_ne, hD0_ne, hsum_ne]
  ring

/-! ## Part 2: 4-Parameter Confluent Heun / Slepian–Coulomb Splitting & ODEs -/

/-- **Lemma 2a (Exact Canonical Split Identity):**
For all `c, χ, γ, κ : ℝ` and all `t > 1`, `heunP c χ γ κ t = heunPminus c χ γ κ t + heunPplus γ κ t`. -/
theorem heun_P_eq_split {c χ γ κ t : ℝ} (ht : 1 < t) :
    heunP c χ γ κ t = heunPminus c χ γ κ t + heunPplus γ κ t := by
  have ht_ne : t ≠ 0 := by linarith
  have htp1_ne : t + 1 ≠ 0 := by linarith
  have hu_ne : t ^ 2 - 1 ≠ 0 := by nlinarith
  have hγ : max γ 0 - max (-γ) 0 = γ := by
    by_cases h : 0 ≤ γ
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
  have hκ : max κ 0 - max (-κ) 0 = κ := by
    by_cases h : 0 ≤ κ
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
  unfold heunP heunQ heunPminus heunPplus heunDelta
  have hnum :
      c ^ 2 * t ^ 2 + γ * t - χ + κ / t ^ 2 =
        c ^ 2 * (t ^ 2 - 1) + γ * (t - 1) + (c ^ 2 + γ - χ + κ) - κ * (t ^ 2 - 1) / t ^ 2 := by
    field_simp [ht_ne]
    ring
  rw [hnum]
  have hfrac1 : γ * (t - 1) / (t ^ 2 - 1) = γ / (t + 1) := by
    field_simp [hu_ne, htp1_ne]
    ring
  have hfrac2 : (κ * (t ^ 2 - 1) / t ^ 2) / (t ^ 2 - 1) = κ / t ^ 2 := by
    field_simp [hu_ne, ht_ne]
  have hsplit_γ : γ / (t + 1) = max γ 0 / (t + 1) - max (-γ) 0 / (t + 1) := by
    rw [← sub_div, hγ]
  have hsplit_κ : -(κ / t ^ 2) = max (-κ) 0 / t ^ 2 - max κ 0 / t ^ 2 := by
    rw [← sub_div, ← neg_div]
    congr 1
    linarith
  calc
    (c ^ 2 * (t ^ 2 - 1) + γ * (t - 1) + (c ^ 2 + γ - χ + κ) - κ * (t ^ 2 - 1) / t ^ 2) /
          (t ^ 2 - 1) + 1 / (t ^ 2 - 1) ^ 2
        = c ^ 2 + γ * (t - 1) / (t ^ 2 - 1) + (c ^ 2 + γ - χ + κ) / (t ^ 2 - 1) -
            (κ * (t ^ 2 - 1) / t ^ 2) / (t ^ 2 - 1) + 1 / (t ^ 2 - 1) ^ 2 := by
          field_simp [hu_ne, ht_ne]
    _ = c ^ 2 + γ / (t + 1) + (c ^ 2 + γ - χ + κ) / (t ^ 2 - 1) -
          κ / t ^ 2 + 1 / (t ^ 2 - 1) ^ 2 := by
          rw [hfrac1, hfrac2]
    _ = c ^ 2 + max γ 0 / (t + 1) + (c ^ 2 + γ - χ + κ) / (t ^ 2 - 1) +
          1 / (t ^ 2 - 1) ^ 2 + max (-κ) 0 / t ^ 2 +
          (-(max (-γ) 0 / (t + 1)) - max κ 0 / t ^ 2) := by
          rw [hsplit_γ]
          linarith [hsplit_κ]

/-- **Lemma 2b (Positivity and Monotonicity of `Q(t)` and `W(t) = (t^2 - 1) Q(t)`):**
Under `c > 0`, `Δ = Q(1) ≥ 0`, and `2 c^2 + γ - 2 κ₊ ≥ 0`, for all `t > 1`:
`Q(t) > 0`, `Q'(t) = 2 c^2 t + γ - 2 κ / t^3 > 0`, `W(t) > 0`, and `W'(t) > 0`. -/
theorem heun_Q_and_W_pos_deriv {c χ γ κ t : ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hSig : 0 ≤ 2 * c ^ 2 + γ - 2 * max κ 0)
    (ht : 1 < t) :
    let Q't : ℝ := 2 * c ^ 2 * t + γ - 2 * κ / t ^ 3
    let W't : ℝ := 2 * t * heunQ c χ γ κ t + (t ^ 2 - 1) * Q't
    0 < heunQ c χ γ κ t ∧
      HasDerivAt (heunQ c χ γ κ) Q't t ∧
      0 < Q't ∧
      0 < (t ^ 2 - 1) * heunQ c χ γ κ t ∧
      HasDerivAt (fun x => (x ^ 2 - 1) * heunQ c χ γ κ x) W't t ∧
      0 < W't := by
  intro Q't W't
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hQ_pos : 0 < heunQ c χ γ κ t := by
    unfold heunQ
    unfold heunDelta at hΔ
    have ht1 : 0 < t - 1 := by linarith
    have ht2 : 1 < t ^ 2 := by nlinarith
    have hrew :
        c ^ 2 * t ^ 2 + γ * t - χ + κ / t ^ 2 =
          (c ^ 2 + γ - χ + κ) + (t - 1) * (c ^ 2 * (t + 1) + γ) - κ * (t ^ 2 - 1) / t ^ 2 := by
      field_simp [ht_ne]
      ring
    rw [hrew]
    by_cases hκ : 0 ≤ κ
    · have hSig' : 0 ≤ 2 * c ^ 2 + γ - 2 * κ := by rwa [max_eq_left hκ] at hSig
      have hmid :
          (t - 1) * (c ^ 2 * (t + 1) + γ) - κ * (t ^ 2 - 1) / t ^ 2 =
            (t - 1) * ((2 * c ^ 2 + γ - 2 * κ) + c ^ 2 * (t - 1) +
              κ * ((2 * t ^ 2 - t - 1) / t ^ 2)) := by
        field_simp [ht_ne]
        ring
      have hpoly : 0 < 2 * t ^ 2 - t - 1 := by nlinarith
      have hterm : 0 < (2 * c ^ 2 + γ - 2 * κ) + c ^ 2 * (t - 1) +
          κ * ((2 * t ^ 2 - t - 1) / t ^ 2) := by
        have h1 : 0 < c ^ 2 * (t - 1) := mul_pos hc2 ht1
        have h2 : 0 ≤ κ * ((2 * t ^ 2 - t - 1) / t ^ 2) := by positivity
        linarith
      have hmul : 0 < (t - 1) * ((2 * c ^ 2 + γ - 2 * κ) + c ^ 2 * (t - 1) +
          κ * ((2 * t ^ 2 - t - 1) / t ^ 2)) := mul_pos ht1 hterm
      linarith
    · have hκ' : κ < 0 := lt_of_not_ge hκ
      have hSig' : 0 ≤ 2 * c ^ 2 + γ := by
        rw [max_eq_right (le_of_lt hκ')] at hSig
        linarith
      have h1 : 0 < (t - 1) * (c ^ 2 * (t + 1) + γ) := by
        have : 0 < c ^ 2 * (t + 1) + γ := by nlinarith
        exact mul_pos ht1 this
      have h2 : 0 ≤ -(κ * (t ^ 2 - 1) / t ^ 2) := by
        have hneg : κ * (t ^ 2 - 1) / t ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hκ') (le_of_lt hu_pos))
            (sq_nonneg _)
        linarith
      linarith
  have hQ_deriv : HasDerivAt (heunQ c χ γ κ) Q't t := by
    have h1 : HasDerivAt (fun x => c ^ 2 * x ^ 2) (c ^ 2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (c ^ 2)
    have h2 : HasDerivAt (fun x => γ * x) γ t := by
      simpa using (hasDerivAt_id t).const_mul γ
    have ht2_d : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h3 : HasDerivAt (fun x => κ / x ^ 2) (-(κ * (2 * t)) / (t ^ 2) ^ 2) t := by
      refine ((hasDerivAt_const t κ).fun_div ht2_d (pow_ne_zero 2 ht_ne)).congr_deriv ?_
      ring
    have hsum := (((h1.fun_add h2).sub_const χ).fun_add h3)
    refine hsum.congr_deriv ?_
    simp only [Q't]
    field_simp [ht_ne]
    ring
  have hQ'_pos : 0 < Q't := by
    simp only [Q't]
    have ht3 : 1 < t ^ 3 := by nlinarith [sq_nonneg t]
    by_cases hκ : 0 ≤ κ
    · have hSig' : 0 ≤ 2 * c ^ 2 + γ - 2 * κ := by rwa [max_eq_left hκ] at hSig
      have hrew : 2 * c ^ 2 * t + γ - 2 * κ / t ^ 3 =
          (2 * c ^ 2 + γ - 2 * κ) + 2 * c ^ 2 * (t - 1) + 2 * κ * ((t ^ 3 - 1) / t ^ 3) := by
        field_simp [ht_ne]
        ring
      rw [hrew]
      have h1 : 0 < 2 * c ^ 2 * (t - 1) := by nlinarith
      have h2 : 0 ≤ 2 * κ * ((t ^ 3 - 1) / t ^ 3) := by positivity
      linarith
    · have hκ' : κ < 0 := lt_of_not_ge hκ
      have hSig' : 0 ≤ 2 * c ^ 2 + γ := by
        rw [max_eq_right (le_of_lt hκ')] at hSig
        linarith
      have h1 : 0 < 2 * c ^ 2 * (t - 1) := by nlinarith
      have h2 : 0 < -(2 * κ / t ^ 3) := by
        have : 2 * κ / t ^ 3 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith
      linarith
  have hW_pos : 0 < (t ^ 2 - 1) * heunQ c χ γ κ t := mul_pos hu_pos hQ_pos
  have hW_deriv : HasDerivAt (fun x => (x ^ 2 - 1) * heunQ c χ γ κ x) W't t := by
    have hu_deriv : HasDerivAt (fun x => x ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
    exact hu_deriv.fun_mul hQ_deriv
  have hW'_pos : 0 < W't := by
    simp only [W't]
    have h1 : 0 < 2 * t * heunQ c χ γ κ t := by positivity
    have h2 : 0 < (t ^ 2 - 1) * Q't := mul_pos hu_pos hQ'_pos
    linarith
  exact ⟨hQ_pos, hQ_deriv, hQ'_pos, hW_pos, hW_deriv, hW'_pos⟩

/-- **Theorem 2c (4-Parameter Stage-1 Sonin–Pólya Energy Derivative Identity):**
For any solution of `((t^2 - 1) ψ')' = -heunQ(t) ψ` at `t > 1` under `c > 0`, `Δ ≥ 0`, and
`2 c^2 + γ - 2 κ₊ ≥ 0`, the Stage-1 energy `E₀(t) = ψ(t)^2 + ((t^2 - 1) ψ'(t))^2 / W(t)` satisfies
`E₀'(t) = -W'(t) / W(t)^2 * ((t^2 - 1) ψ'(t))^2 ≤ 0`. -/
theorem heun_E0_deriv {c χ γ κ t : ℝ} {ψ ψ' : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hSig : 0 ≤ 2 * c ^ 2 + γ - 2 * max κ 0)
    (ht : 1 < t)
    (hψ : HasDerivAt ψ (ψ' t) t)
    (hode : HasDerivAt (fun x => (x ^ 2 - 1) * ψ' x) (-(heunQ c χ γ κ t) * ψ t) t) :
    let W : ℝ → ℝ := fun x => (x ^ 2 - 1) * heunQ c χ γ κ x
    let W't : ℝ := 2 * t * heunQ c χ γ κ t + (t ^ 2 - 1) * (2 * c ^ 2 * t + γ - 2 * κ / t ^ 3)
    HasDerivAt (fun x => (ψ x) ^ 2 + ((x ^ 2 - 1) * ψ' x) ^ 2 / W x)
      (-(W't / (W t) ^ 2) * ((t ^ 2 - 1) * ψ' t) ^ 2) t ∧
      -(W't / (W t) ^ 2) * ((t ^ 2 - 1) * ψ' t) ^ 2 ≤ 0 := by
  intro W W't
  have ⟨_, _, _, hW_pos, hW_deriv, hW'_pos⟩ := heun_Q_and_W_pos_deriv hc hΔ hSig ht
  have hW_ne : W t ≠ 0 := ne_of_gt hW_pos
  have h1 : HasDerivAt (fun x => (ψ x) ^ 2) (2 * ψ t * ψ' t) t := by
    refine (hψ.fun_pow 2).congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun x => ((x ^ 2 - 1) * ψ' x) ^ 2)
      (2 * ((t ^ 2 - 1) * ψ' t) * (-(heunQ c χ γ κ t) * ψ t)) t := by
    refine (hode.fun_pow 2).congr_deriv ?_
    ring
  have hquot := hnum.fun_div hW_deriv hW_ne
  have hsum := h1.fun_add hquot
  have hderiv : HasDerivAt (fun x => (ψ x) ^ 2 + ((x ^ 2 - 1) * ψ' x) ^ 2 / W x)
      (-(W't / (W t) ^ 2) * ((t ^ 2 - 1) * ψ' t) ^ 2) t := by
    refine hsum.congr_deriv ?_
    set Wv : ℝ := (t ^ 2 - 1) * heunQ c χ γ κ t
    have hWv_ne : Wv ≠ 0 := hW_ne
    have hWv_def : (t ^ 2 - 1) * heunQ c χ γ κ t = Wv := rfl
    have hW_eq : W t = Wv := rfl
    rw [hW_eq]
    have h1_eq :
        2 * ψ t * ψ' t +
            (2 * ((t ^ 2 - 1) * ψ' t) * (-(heunQ c χ γ κ t) * ψ t) * Wv -
                ((t ^ 2 - 1) * ψ' t) ^ 2 * W't) / Wv ^ 2 =
          (2 * ψ t * ψ' t * Wv ^ 2 +
              2 * ((t ^ 2 - 1) * ψ' t) * (-(heunQ c χ γ κ t) * ψ t) * Wv -
              ((t ^ 2 - 1) * ψ' t) ^ 2 * W't) / Wv ^ 2 := by
      field_simp [hWv_ne]
      ring
    change 2 * ψ t * ψ' t +
        (2 * ((t ^ 2 - 1) * ψ' t) * (-(heunQ c χ γ κ t) * ψ t) * Wv -
            ((t ^ 2 - 1) * ψ' t) ^ 2 * W't) / Wv ^ 2 =
      -(W't / Wv ^ 2) * ((t ^ 2 - 1) * ψ' t) ^ 2
    rw [h1_eq]
    have hcancel :
        2 * ψ t * ψ' t * Wv ^ 2 +
            2 * ((t ^ 2 - 1) * ψ' t) * (-(heunQ c χ γ κ t) * ψ t) * Wv = 0 := by
      rw [← hWv_def]
      ring
    rw [hcancel]
    ring
  have hnonpos : -(W't / (W t) ^ 2) * ((t ^ 2 - 1) * ψ' t) ^ 2 ≤ 0 := by
    have hpos : 0 ≤ W't / (W t) ^ 2 * ((t ^ 2 - 1) * ψ' t) ^ 2 := by positivity
    linarith
  exact ⟨hderiv, hnonpos⟩

/-- **Theorem 2d (4-Parameter Split Potential Monotonicity & Uniform Denominator Lower Bound):**
Under `c > 0`, `Δ ≥ 0`, `σ = 1 - γ₋ / (2 c^2) - κ₊ / c^2 ≥ 0`, and `t > 1`:
1. `c^2 < P₋(t)`, `P₋'(t) < 0`, `P₊'(t) ≥ 0`.
2. `c^2 * (σ + (1 - σ) * (t^2 - 1) / (t + 1)^2) ≤ P₊(t) + c^2`, and `0 < P₊(t) + c^2`. -/
theorem heun_split_P_props {c χ γ κ t : ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hσ : 0 ≤ heunSigma c γ κ) (ht : 1 < t) :
    let Pm' : ℝ :=
      -(max γ 0 / (t + 1) ^ 2 + 2 * t * heunDelta c χ γ κ / (t ^ 2 - 1) ^ 2 +
        4 * t / (t ^ 2 - 1) ^ 3 + 2 * max (-κ) 0 / t ^ 3)
    let Pp' : ℝ := max (-γ) 0 / (t + 1) ^ 2 + 2 * max κ 0 / t ^ 3
    c ^ 2 < heunPminus c χ γ κ t ∧
      HasDerivAt (heunPminus c χ γ κ) Pm' t ∧
      Pm' < 0 ∧
      HasDerivAt (heunPplus γ κ) Pp' t ∧
      0 ≤ Pp' ∧
      c ^ 2 * (heunSigma c γ κ + (1 - heunSigma c γ κ) * (t ^ 2 - 1) / (t + 1) ^ 2) ≤
        heunPplus γ κ t + c ^ 2 ∧
      0 < heunPplus γ κ t + c ^ 2 := by
  intro Pm' Pp'
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have htp1_pos : 0 < t + 1 := by linarith
  have htp1_ne : t + 1 ≠ 0 := ne_of_gt htp1_pos
  have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hu_ne : t ^ 2 - 1 ≠ 0 := ne_of_gt hu_pos
  have hγp_nn : 0 ≤ max γ 0 := le_max_right _ _
  have hγm_nn : 0 ≤ max (-γ) 0 := le_max_right _ _
  have hκp_nn : 0 ≤ max κ 0 := le_max_right _ _
  have hκm_nn : 0 ≤ max (-κ) 0 := le_max_right _ _
  have hPm_gt : c ^ 2 < heunPminus c χ γ κ t := by
    unfold heunPminus
    have h1 : 0 ≤ max γ 0 / (t + 1) := by positivity
    have h2 : 0 ≤ heunDelta c χ γ κ / (t ^ 2 - 1) := by positivity
    have h3 : 0 < 1 / (t ^ 2 - 1) ^ 2 := by positivity
    have h4 : 0 ≤ max (-κ) 0 / t ^ 2 := by positivity
    linarith
  have htp1_deriv : HasDerivAt (fun x => x + 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const (1 : ℝ)
  have hu_deriv : HasDerivAt (fun x => x ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
  have hu2_deriv : HasDerivAt (fun x => (x ^ 2 - 1) ^ 2) (2 * (t ^ 2 - 1) * (2 * t)) t := by
    refine (hu_deriv.fun_pow 2).congr_deriv ?_
    ring
  have ht2_deriv : HasDerivAt (fun x => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hPm_deriv : HasDerivAt (heunPminus c χ γ κ) Pm' t := by
    have hd1 := (hasDerivAt_const t (max γ 0)).fun_div htp1_deriv htp1_ne
    have hd2 := (hasDerivAt_const t (heunDelta c χ γ κ)).fun_div hu_deriv hu_ne
    have hd3 := (hasDerivAt_const t (1 : ℝ)).fun_div hu2_deriv (pow_ne_zero 2 hu_ne)
    have hd4 := (hasDerivAt_const t (max (-κ) 0)).fun_div ht2_deriv (pow_ne_zero 2 ht_ne)
    have hsum := ((((hasDerivAt_const t (c ^ 2)).fun_add hd1).fun_add hd2).fun_add hd3).fun_add hd4
    refine hsum.congr_deriv ?_
    simp only [Pm']
    field_simp [ht_ne, htp1_ne, hu_ne]
    ring
  have hPm'_neg : Pm' < 0 := by
    simp only [Pm']
    have h1 : 0 ≤ max γ 0 / (t + 1) ^ 2 := by positivity
    have h2 : 0 ≤ 2 * t * heunDelta c χ γ κ / (t ^ 2 - 1) ^ 2 := by positivity
    have h3 : 0 < 4 * t / (t ^ 2 - 1) ^ 3 := by positivity
    have h4 : 0 ≤ 2 * max (-κ) 0 / t ^ 3 := by positivity
    linarith
  have hPp_deriv : HasDerivAt (heunPplus γ κ) Pp' t := by
    have hd1 := ((hasDerivAt_const t (max (-γ) 0)).fun_div htp1_deriv htp1_ne).neg
    have hd2 := (hasDerivAt_const t (max κ 0)).fun_div ht2_deriv (pow_ne_zero 2 ht_ne)
    refine (hd1.fun_sub hd2).congr_deriv ?_
    simp only [Pp']
    field_simp [ht_ne, htp1_ne]
    ring
  have hPp'_nn : 0 ≤ Pp' := by
    simp only [Pp']
    positivity
  have hD_lb :
      c ^ 2 * (heunSigma c γ κ + (1 - heunSigma c γ κ) * (t ^ 2 - 1) / (t + 1) ^ 2) ≤
        heunPplus γ κ t + c ^ 2 := by
    have hc_ne : c ≠ 0 := ne_of_gt hc
    unfold heunPplus heunSigma
    have hident :
        -(max (-γ) 0 / (t + 1)) - max κ 0 / t ^ 2 + c ^ 2 -
            c ^ 2 * (1 - max (-γ) 0 / (2 * c ^ 2) - max κ 0 / c ^ 2 +
              (1 - (1 - max (-γ) 0 / (2 * c ^ 2) - max κ 0 / c ^ 2)) * (t ^ 2 - 1) / (t + 1) ^ 2) =
          max κ 0 * ((t ^ 2 - 1) * (2 * t + 1) / (t ^ 2 * (t + 1) ^ 2)) := by
      field_simp [hc_ne, ht_ne, htp1_ne]
      ring
    have hrhs_nn : 0 ≤ max κ 0 * ((t ^ 2 - 1) * (2 * t + 1) / (t ^ 2 * (t + 1) ^ 2)) := by
      positivity
    linarith
  have hD_pos : 0 < heunPplus γ κ t + c ^ 2 := by
    have h1_sigma : 0 ≤ 1 - heunSigma c γ κ := by
      unfold heunSigma
      have : 0 ≤ max (-γ) 0 / (2 * c ^ 2) + max κ 0 / c ^ 2 := by positivity
      linarith
    have hfrac_pos : 0 < (t ^ 2 - 1) / (t + 1) ^ 2 := by positivity
    have hfrac_le1 : (t ^ 2 - 1) / (t + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hinner : 0 < heunSigma c γ κ + (1 - heunSigma c γ κ) * (t ^ 2 - 1) / (t + 1) ^ 2 := by
      have hid :
          heunSigma c γ κ + (1 - heunSigma c γ κ) * (t ^ 2 - 1) / (t + 1) ^ 2 -
              (t ^ 2 - 1) / (t + 1) ^ 2 =
            heunSigma c γ κ * (1 - (t ^ 2 - 1) / (t + 1) ^ 2) := by ring
      have hge0 : 0 ≤ heunSigma c γ κ * (1 - (t ^ 2 - 1) / (t + 1) ^ 2) :=
        mul_nonneg hσ (by linarith)
      linarith
    have hlb_pos : 0 < c ^ 2 * (heunSigma c γ κ + (1 - heunSigma c γ κ) * (t ^ 2 - 1) / (t + 1) ^ 2) :=
      mul_pos (by positivity) hinner
    linarith
  exact ⟨hPm_gt, hPm_deriv, hPm'_neg, hPp_deriv, hPp'_nn, hD_lb, hD_pos⟩

/-- **Theorem 2e (4-Parameter Substitution ODE & Split-Potential Energy Monotonicity):**
For any `C^2` solution of `(t^2 - 1) ψ'' + 2 t ψ' + heunQ(t) ψ = 0` at `t > 1` with `t₀ > 1`,
`c > 0`, `Δ ≥ 0`, `σ ≥ 0`, setting `w(x) = √(x^2 - 1) ψ(x)` satisfies `w''(t) = -heunP(t) w(t)`
and `ℳ_{t₀}'(t) ≤ 0` with `Λ = c^2`. -/
theorem heun_w_ode_and_split_energy {c χ γ κ t₀ t : ℝ} {ψ ψ' ψ'' : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hσ : 0 ≤ heunSigma c γ κ)
    (ht₀ : 1 < t₀) (ht : 1 < t)
    (hψ : HasDerivAt ψ (ψ' t) t)
    (hψ' : HasDerivAt ψ' (ψ'' t) t)
    (hode : (t ^ 2 - 1) * ψ'' t + 2 * t * ψ' t + heunQ c χ γ κ t * ψ t = 0) :
    let w : ℝ → ℝ := fun x => Real.sqrt (x ^ 2 - 1) * ψ x
    let w' : ℝ → ℝ := fun x => x / Real.sqrt (x ^ 2 - 1) * ψ x + Real.sqrt (x ^ 2 - 1) * ψ' x
    ∃ dM : ℝ,
      HasDerivAt w (w' t) t ∧
        HasDerivAt w' (-(heunP c χ γ κ t) * w t) t ∧
        HasDerivAt (splitEnergy (fun x => heunPminus c χ γ κ x + heunPplus γ κ x)
          (heunPplus γ κ) (c ^ 2) t₀ w w') dM t ∧
        dM ≤ 0 := by
  intro w w'
  have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hu_ne : t ^ 2 - 1 ≠ 0 := ne_of_gt hu_pos
  have hsq_pos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr hu_pos
  have hsq_ne : Real.sqrt (t ^ 2 - 1) ≠ 0 := ne_of_gt hsq_pos
  have hsq_sq : Real.sqrt (t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (le_of_lt hu_pos)
  have hu_deriv : HasDerivAt (fun x => x ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
  have hsq_deriv : HasDerivAt (fun x => Real.sqrt (x ^ 2 - 1)) (t / Real.sqrt (t ^ 2 - 1)) t := by
    refine (hu_deriv.sqrt hu_ne).congr_deriv ?_
    field_simp [hsq_ne]
  have hw_deriv : HasDerivAt w (w' t) t := hsq_deriv.fun_mul hψ
  have hcoef1_deriv : HasDerivAt (fun x => x / Real.sqrt (x ^ 2 - 1))
      ((1 * Real.sqrt (t ^ 2 - 1) - t * (t / Real.sqrt (t ^ 2 - 1))) / Real.sqrt (t ^ 2 - 1) ^ 2) t :=
    (hasDerivAt_id t).fun_div hsq_deriv hsq_ne
  have hw'_deriv_raw := (hcoef1_deriv.fun_mul hψ).fun_add (hsq_deriv.fun_mul hψ')
  have hψ''_eq : ψ'' t = -(2 * t * ψ' t + heunQ c χ γ κ t * ψ t) / (t ^ 2 - 1) := by
    rw [eq_div_iff hu_ne]
    linarith
  have hw'_deriv : HasDerivAt w' (-(heunP c χ γ κ t) * w t) t := by
    refine hw'_deriv_raw.congr_deriv ?_
    simp only [heunP, w]
    rw [hψ''_eq]
    have hsq4 : Real.sqrt (t ^ 2 - 1) ^ 4 = (t ^ 2 - 1) ^ 2 := by
      calc Real.sqrt (t ^ 2 - 1) ^ 4 = (Real.sqrt (t ^ 2 - 1) ^ 2) ^ 2 := by ring
        _ = (t ^ 2 - 1) ^ 2 := by rw [hsq_sq]
    field_simp [hsq_ne, hu_ne]
    rw [hsq4, hsq_sq]
    ring
  have hw'_split : HasDerivAt w' (-(heunPminus c χ γ κ t + heunPplus γ κ t) * w t) t := by
    rwa [heun_P_eq_split ht] at hw'_deriv
  have ⟨hPm_gt, hPm_d, hPm'_neg, hPp_d, hPp'_nn, _, hD_pos⟩ := heun_split_P_props hc hΔ hσ ht
  have hD0_pos : 0 < heunPplus γ κ t₀ + c ^ 2 := (heun_split_P_props hc hΔ hσ ht₀).2.2.2.2.2.2
  have hM := split_dual_sonin_polya_deriv hPm_d hPp_d hw_deriv hw'_split
    (le_of_lt hPm'_neg) hPp'_nn (le_of_lt hPm_gt) hD_pos hD0_pos
  exact ⟨_, hw_deriv, hw'_deriv, hM.1, hM.2⟩

/-! ## Part 3: General-`t₀` Matching, Uniform Decay, Simple & Double TP Bounds, and Gamow Breakdown -/

/-- Exact `2 × 2` symmetric quadratic-form eigenvalue upper bound (self-contained helper). -/
private theorem sym_quad_2x2_le_lmax {A B D X Y : ℝ} (hB : B ≠ 0) :
    A * X ^ 2 + 2 * B * X * Y + D * Y ^ 2 ≤
      ((A + D + Real.sqrt ((A - D) ^ 2 + 4 * B ^ 2)) / 2) * (X ^ 2 + Y ^ 2) := by
  set disc : ℝ := (A - D) ^ 2 + 4 * B ^ 2
  have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hB
  have hdisc_pos : 0 < disc := by positivity
  have hsq_gt : |A - D| < Real.sqrt disc := by
    have h1 : |A - D| ^ 2 < disc := by rw [sq_abs]; linarith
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

/-- **Theorem 3a (Exact General-`t₀` `2 × 2` Quadratic-Form Matching):**
For ANY `t₀ > 1`, ANY `q₀ > 0`, and ANY `ψ₀, ψ'₀ : ℝ`,
`ℱ(t₀) = (q₀ / u₀ + 1 / u₀^2) w₀^2 + w'₀^2 ≤ heunLmax u₀ q₀ * (ψ₀^2 + (u₀ / q₀) ψ'₀^2)`
where `u₀ = t₀^2 - 1`. -/
theorem general_t0_quadratic_bound {t₀ q₀ ψ₀ ψ'₀ : ℝ} (ht₀ : 1 < t₀) (hq₀ : 0 < q₀) :
    let u₀ : ℝ := t₀ ^ 2 - 1
    let w₀ : ℝ := Real.sqrt u₀ * ψ₀
    let w'₀ : ℝ := t₀ / Real.sqrt u₀ * ψ₀ + Real.sqrt u₀ * ψ'₀
    (q₀ / u₀ + 1 / u₀ ^ 2) * w₀ ^ 2 + w'₀ ^ 2 ≤
      heunLmax u₀ q₀ * (ψ₀ ^ 2 + u₀ / q₀ * ψ'₀ ^ 2) := by
  intro u₀ w₀ w'₀
  have ht₀_pos : 0 < t₀ := by linarith
  have hu₀_pos : 0 < u₀ := by simp only [u₀]; nlinarith
  have hu₀_ne : u₀ ≠ 0 := ne_of_gt hu₀_pos
  have hsq_u : Real.sqrt u₀ ^ 2 = u₀ := Real.sq_sqrt (le_of_lt hu₀_pos)
  have hsq_u_ne : Real.sqrt u₀ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu₀_pos)
  have hsq_q : Real.sqrt q₀ ^ 2 = q₀ := Real.sq_sqrt (le_of_lt hq₀)
  have hsq_q_ne : Real.sqrt q₀ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq₀)
  set X : ℝ := ψ₀
  set Y : ℝ := Real.sqrt u₀ / Real.sqrt q₀ * ψ'₀
  have hXY : X ^ 2 + Y ^ 2 = ψ₀ ^ 2 + u₀ / q₀ * ψ'₀ ^ 2 := by
    dsimp only [X, Y]
    rw [mul_pow, div_pow, hsq_u, hsq_q]
  set A : ℝ := q₀ + 1 + 2 / u₀
  set B : ℝ := t₀ * Real.sqrt q₀ / Real.sqrt u₀
  have hB_ne : B ≠ 0 := div_ne_zero (mul_ne_zero (ne_of_gt ht₀_pos) hsq_q_ne) hsq_u_ne
  have hF_eq : (q₀ / u₀ + 1 / u₀ ^ 2) * w₀ ^ 2 + w'₀ ^ 2 =
      A * X ^ 2 + 2 * B * X * Y + q₀ * Y ^ 2 := by
    have hPw : (q₀ / u₀ + 1 / u₀ ^ 2) * w₀ ^ 2 = (q₀ + 1 / u₀) * ψ₀ ^ 2 := by
      dsimp only [w₀]
      rw [mul_pow, hsq_u]
      field_simp [hu₀_ne]
    have hw'2 : w'₀ ^ 2 = (1 + 1 / u₀) * ψ₀ ^ 2 + 2 * t₀ * ψ₀ * ψ'₀ + u₀ * ψ'₀ ^ 2 := by
      dsimp only [w'₀]
      have hexp :
          (t₀ / Real.sqrt u₀ * ψ₀ + Real.sqrt u₀ * ψ'₀) ^ 2 =
            t₀ ^ 2 / Real.sqrt u₀ ^ 2 * ψ₀ ^ 2 +
              2 * t₀ * (Real.sqrt u₀ / Real.sqrt u₀) * ψ₀ * ψ'₀ +
              Real.sqrt u₀ ^ 2 * ψ'₀ ^ 2 := by
        ring
      rw [hexp, div_self hsq_u_ne, hsq_u]
      have ht2_eq : t₀ ^ 2 = u₀ + 1 := by simp only [u₀]; ring
      rw [ht2_eq]
      field_simp [hu₀_ne]
    have hrhs : A * X ^ 2 + 2 * B * X * Y + q₀ * Y ^ 2 =
        (q₀ + 1 + 2 / u₀) * ψ₀ ^ 2 + 2 * t₀ * ψ₀ * ψ'₀ + u₀ * ψ'₀ ^ 2 := by
      dsimp only [A, B, X, Y]
      have hmid : 2 * (t₀ * Real.sqrt q₀ / Real.sqrt u₀) * ψ₀ *
          (Real.sqrt u₀ / Real.sqrt q₀ * ψ'₀) = 2 * t₀ * ψ₀ * ψ'₀ := by
        field_simp [hsq_u_ne, hsq_q_ne]
      have hlast : q₀ * (Real.sqrt u₀ / Real.sqrt q₀ * ψ'₀) ^ 2 = u₀ * ψ'₀ ^ 2 := by
        rw [mul_pow, div_pow, hsq_u, hsq_q]
        field_simp [ne_of_gt hq₀]
      rw [hmid, hlast]
    rw [hPw, hw'2, hrhs]
    ring
  have hlam_eq : (A + q₀ + Real.sqrt ((A - q₀) ^ 2 + 4 * B ^ 2)) / 2 = heunLmax u₀ q₀ := by
    unfold heunLmax
    have hAq : A - q₀ = 1 + 2 / u₀ := by dsimp only [A]; ring
    have hB2 : B ^ 2 = (1 + 1 / u₀) * q₀ := by
      dsimp only [B]
      rw [div_pow, mul_pow, hsq_u, hsq_q]
      have ht2_eq : t₀ ^ 2 = u₀ + 1 := by simp only [u₀]; ring
      rw [ht2_eq]
      field_simp [hu₀_ne]
    rw [hAq, hB2]
    have hA_def : A = q₀ + 1 + 2 / u₀ := rfl
    have hrad : (1 + 2 / u₀) ^ 2 + 4 * ((1 + 1 / u₀) * q₀) =
        (1 + 2 / u₀) ^ 2 + 4 * (1 + 1 / u₀) * q₀ := by ring
    rw [hA_def, hrad]
    ring
  have hquad := sym_quad_2x2_le_lmax (A := A) (B := B) (D := q₀) (X := X) (Y := Y) hB_ne
  rw [hF_eq, ← hlam_eq, ← hXY]
  exact hquad

/-- **Theorem 3b (End-to-End 4-Parameter Split-Potential DSP Uniform Exterior Decay):**
For ANY `c > 0`, `Δ ≥ 0`, `σ ≥ 0`, ANY matching point `t₀ > 1`, and ANY `t > 1`, combining
Stage 1 (`E₀(x) ≤ ψ₁²` on `x > 1`) and Stage 2 (`ℳ_{t₀}(x) ≤ ℳ_{t₀}(t₀)` on `x ≥ t₀`) yields
`|ψ(t)| ≤ C_SDSP(c, χ, γ, κ; t₀) / √(t^2 - 1) * |ψ₁|`. -/
theorem heun_sdsp_exterior_decay {c χ γ κ t₀ t ψ1 : ℝ} {ψ ψ' : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hσ : 0 ≤ heunSigma c γ κ)
    (ht₀ : 1 < t₀) (ht : 1 < t)
    (hE0_all : ∀ x : ℝ, 1 < x →
      (ψ x) ^ 2 + (x ^ 2 - 1) / heunQ c χ γ κ x * (ψ' x) ^ 2 ≤ ψ1 ^ 2)
    (hM_mono : ∀ x : ℝ, t₀ ≤ x →
      let w : ℝ → ℝ := fun s => Real.sqrt (s ^ 2 - 1) * ψ s
      let w' : ℝ → ℝ := fun s => s / Real.sqrt (s ^ 2 - 1) * ψ s + Real.sqrt (s ^ 2 - 1) * ψ' s
      splitEnergy (fun s => heunPminus c χ γ κ s + heunPplus γ κ s)
          (heunPplus γ κ) (c ^ 2) t₀ w w' x ≤
        splitEnergy (fun s => heunPminus c χ γ κ s + heunPplus γ κ s)
          (heunPplus γ κ) (c ^ 2) t₀ w w' t₀) :
    |ψ t| ≤ heunSDSPConst c χ γ κ t₀ / Real.sqrt (t ^ 2 - 1) * |ψ1| := by
  have hu_pos : 0 < t ^ 2 - 1 := by nlinarith
  have hu₀_pos : 0 < t₀ ^ 2 - 1 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr hu_pos
  have hD0_pos : 0 < heunPplus γ κ t₀ + c ^ 2 := (heun_split_P_props hc hΔ hσ ht₀).2.2.2.2.2.2
  have hQ0_ge : (t₀ ^ 2 - 1) * (heunPplus γ κ t₀ + c ^ 2) ≤ heunQ c χ γ κ t₀ := by
    have hsplit0 := heun_P_eq_split (c := c) (χ := χ) (γ := γ) (κ := κ) ht₀
    unfold heunP at hsplit0
    have hPm_sub : c ^ 2 ≤ heunPminus c χ γ κ t₀ - 1 / (t₀ ^ 2 - 1) ^ 2 := by
      unfold heunPminus
      have h1 : 0 ≤ max γ 0 / (t₀ + 1) := by positivity
      have h2 : 0 ≤ heunDelta c χ γ κ / (t₀ ^ 2 - 1) := by positivity
      have h3 : 0 ≤ max (-κ) 0 / t₀ ^ 2 := by positivity
      linarith
    have hQ_eq : heunQ c χ γ κ t₀ =
        (t₀ ^ 2 - 1) * (heunPminus c χ γ κ t₀ - 1 / (t₀ ^ 2 - 1) ^ 2 + heunPplus γ κ t₀) := by
      have hu₀_ne : t₀ ^ 2 - 1 ≠ 0 := ne_of_gt hu₀_pos
      have : heunQ c χ γ κ t₀ / (t₀ ^ 2 - 1) =
          heunPminus c χ γ κ t₀ - 1 / (t₀ ^ 2 - 1) ^ 2 + heunPplus γ κ t₀ := by linarith
      rw [← this]
      field_simp [hu₀_ne]
    rw [hQ_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hu₀_pos)
  have hQ0_pos : 0 < heunQ c χ γ κ t₀ := lt_of_lt_of_le (mul_pos hu₀_pos hD0_pos) hQ0_ge
  have hLmax_ge : heunQ c χ γ κ t₀ ≤ heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) := by
    unfold heunLmax
    have : 0 ≤ (1 + 2 / (t₀ ^ 2 - 1) +
        Real.sqrt ((1 + 2 / (t₀ ^ 2 - 1)) ^ 2 + 4 * (1 + 1 / (t₀ ^ 2 - 1)) * heunQ c χ γ κ t₀)) / 2 := by
      positivity
    linarith
  have hC_sq_ge : t₀ ^ 2 - 1 ≤ heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) / (heunPplus γ κ t₀ + c ^ 2) := by
    rw [le_div_iff₀ hD0_pos]
    exact le_trans hQ0_ge hLmax_ge
  by_cases hle : t ≤ t₀
  · have hE := hE0_all t ht
    have hD_t_pos : 0 < heunPplus γ κ t + c ^ 2 := (heun_split_P_props hc hΔ hσ ht).2.2.2.2.2.2
    have hQ_t_pos : 0 < heunQ c χ γ κ t := by
      have hsplit_t := heun_P_eq_split (c := c) (χ := χ) (γ := γ) (κ := κ) ht
      unfold heunP at hsplit_t
      have hPm_sub : c ^ 2 ≤ heunPminus c χ γ κ t - 1 / (t ^ 2 - 1) ^ 2 := by
        unfold heunPminus
        have h1 : 0 ≤ max γ 0 / (t + 1) := by positivity
        have h2 : 0 ≤ heunDelta c χ γ κ / (t ^ 2 - 1) := by positivity
        have h3 : 0 ≤ max (-κ) 0 / t ^ 2 := by positivity
        linarith
      have hQ_eq : heunQ c χ γ κ t =
          (t ^ 2 - 1) * (heunPminus c χ γ κ t - 1 / (t ^ 2 - 1) ^ 2 + heunPplus γ κ t) := by
        have hu_ne : t ^ 2 - 1 ≠ 0 := ne_of_gt hu_pos
        have : heunQ c χ γ κ t / (t ^ 2 - 1) =
            heunPminus c χ γ κ t - 1 / (t ^ 2 - 1) ^ 2 + heunPplus γ κ t := by linarith
        rw [← this]
        field_simp [hu_ne]
      rw [hQ_eq]
      exact mul_pos hu_pos (by linarith)
    have hψ_sq : (ψ t) ^ 2 ≤ ψ1 ^ 2 := by
      have : 0 ≤ (t ^ 2 - 1) / heunQ c χ γ κ t * (ψ' t) ^ 2 := by positivity
      linarith
    have hψ_abs : |ψ t| ≤ |ψ1| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hψ_sq
    have hC_ge : Real.sqrt (t ^ 2 - 1) ≤ heunSDSPConst c χ γ κ t₀ := by
      unfold heunSDSPConst
      apply Real.sqrt_le_sqrt
      have ht_sq : t ^ 2 ≤ t₀ ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
      linarith
    have hfac : 1 ≤ heunSDSPConst c χ γ κ t₀ / Real.sqrt (t ^ 2 - 1) := by
      rw [one_le_div hsq_pos]
      exact hC_ge
    calc |ψ t| ≤ |ψ1| := hψ_abs
      _ = 1 * |ψ1| := (one_mul _).symm
      _ ≤ heunSDSPConst c χ γ κ t₀ / Real.sqrt (t ^ 2 - 1) * |ψ1| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  · have hge : t₀ ≤ t := le_of_not_ge hle
    have ⟨hPm_gt, _, _, _, _, _, hD_pos⟩ := heun_split_P_props hc hΔ hσ ht
    set w : ℝ → ℝ := fun s => Real.sqrt (s ^ 2 - 1) * ψ s
    set w' : ℝ → ℝ := fun s => s / Real.sqrt (s ^ 2 - 1) * ψ s + Real.sqrt (s ^ 2 - 1) * ψ' s
    have hamp := split_dual_sonin_polya_amplitude_bound (le_of_lt hPm_gt) hD_pos hD0_pos (hM_mono t hge)
    have hP0_eq : heunPminus c χ γ κ t₀ + heunPplus γ κ t₀ =
        heunQ c χ γ κ t₀ / (t₀ ^ 2 - 1) + 1 / (t₀ ^ 2 - 1) ^ 2 := by
      rw [← heun_P_eq_split ht₀]
      rfl
    rw [hP0_eq] at hamp
    have hquad := general_t0_quadratic_bound ht₀ hQ0_pos (ψ₀ := ψ t₀) (ψ'₀ := ψ' t₀)
    have hE0 := hE0_all t₀ ht₀
    have hLmax_nn : 0 ≤ heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) := le_trans (le_of_lt hQ0_pos) hLmax_ge
    have hF_le : (heunQ c χ γ κ t₀ / (t₀ ^ 2 - 1) + 1 / (t₀ ^ 2 - 1) ^ 2) * (w t₀) ^ 2 + (w' t₀) ^ 2 ≤
        heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) * ψ1 ^ 2 :=
      le_trans hquad (mul_le_mul_of_nonneg_left hE0 hLmax_nn)
    have hw_sq : (w t) ^ 2 = (t ^ 2 - 1) * (ψ t) ^ 2 := by
      dsimp only [w]
      rw [mul_pow, Real.sq_sqrt (le_of_lt hu_pos)]
    have hchain : (t ^ 2 - 1) * (ψ t) ^ 2 ≤
        heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) / (heunPplus γ κ t₀ + c ^ 2) * ψ1 ^ 2 := by
      rw [← hw_sq]
      calc (w t) ^ 2
          ≤ ((heunQ c χ γ κ t₀ / (t₀ ^ 2 - 1) + 1 / (t₀ ^ 2 - 1) ^ 2) * (w t₀) ^ 2 + (w' t₀) ^ 2) /
              (heunPplus γ κ t₀ + c ^ 2) := hamp
        _ ≤ (heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) * ψ1 ^ 2) / (heunPplus γ κ t₀ + c ^ 2) :=
            div_le_div_of_nonneg_right hF_le (le_of_lt hD0_pos)
        _ = heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) / (heunPplus γ κ t₀ + c ^ 2) * ψ1 ^ 2 := by ring
    have hC_nn_inner : 0 ≤ heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) / (heunPplus γ κ t₀ + c ^ 2) :=
      div_nonneg hLmax_nn (le_of_lt hD0_pos)
    have hψ_sq : (ψ t) ^ 2 ≤ (heunSDSPConst c χ γ κ t₀ / Real.sqrt (t ^ 2 - 1) * |ψ1|) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hu_pos), sq_abs]
      unfold heunSDSPConst
      rw [Real.sq_sqrt hC_nn_inner, div_mul_eq_mul_div, le_div_iff₀ hu_pos]
      linarith
    have hC_nn : 0 ≤ heunSDSPConst c χ γ κ t₀ := Real.sqrt_nonneg _
    have hrhs_nn : 0 ≤ heunSDSPConst c χ γ κ t₀ / Real.sqrt (t ^ 2 - 1) * |ψ1| := by positivity
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hψ_sq

/-- **Theorem 3c (Simple Turning-Point `O(c^{-1/2})` Non-Asymptotic Ceiling):**
At a simple turning point (`c ≥ 2`, `Δ = 0`, `γ ≤ 0`, `κ ≥ 0`, `σ > 0`), matching at
`t₀ = √(1 + c⁻¹)` yields `C_SDSP(c, χ, γ, κ; √(1 + c⁻¹)) ≤ 2 / √(σ c)` (recovering the
`2 / √c` at `σ = 1`). -/
theorem heun_simple_tp_bound {c χ γ κ : ℝ}
    (hc : 2 ≤ c) (hΔ : heunDelta c χ γ κ = 0) (hγ : γ ≤ 0) (hκ : 0 ≤ κ)
    (hσ : 0 < heunSigma c γ κ) :
    heunSDSPConst c χ γ κ (Real.sqrt (1 + 1 / c)) ≤ 2 / Real.sqrt (heunSigma c γ κ * c) := by
  have hc_pos : 0 < c := by linarith
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  set t₀ : ℝ := Real.sqrt (1 + 1 / c)
  have h1c_pos : 0 < 1 + 1 / c := by positivity
  have ht₀_sq : t₀ ^ 2 = 1 + 1 / c := Real.sq_sqrt (le_of_lt h1c_pos)
  have hu₀_eq : t₀ ^ 2 - 1 = 1 / c := by linarith
  have ht₀_gt1 : 1 < t₀ := by
    have hinv_pos : 0 < 1 / c := by positivity
    have : 1 < t₀ ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (1 + 1 / c)]
  have hD_lb := (heun_split_P_props hc_pos (le_of_eq hΔ.symm) (le_of_lt hσ) ht₀_gt1).2.2.2.2.2.1
  have hD_ge : heunSigma c γ κ * c ^ 2 ≤ heunPplus γ κ t₀ + c ^ 2 := by
    have h1_sigma : 0 ≤ 1 - heunSigma c γ κ := by
      unfold heunSigma
      have : 0 ≤ max (-γ) 0 / (2 * c ^ 2) + max κ 0 / c ^ 2 := by positivity
      linarith
    have hterm : 0 ≤ (1 - heunSigma c γ κ) * (t₀ ^ 2 - 1) / (t₀ + 1) ^ 2 := by
      have : 0 < t₀ ^ 2 - 1 := by rw [hu₀_eq]; positivity
      positivity
    nlinarith
  have hD_pos : 0 < heunPplus γ κ t₀ + c ^ 2 := by
    have hsc2 : 0 < heunSigma c γ κ * c ^ 2 := by positivity
    linarith
  have hD_le : heunPplus γ κ t₀ + c ^ 2 ≤ c ^ 2 := by
    unfold heunPplus
    have h1 : 0 ≤ max (-γ) 0 / (t₀ + 1) := by positivity
    have h2 : 0 ≤ max κ 0 / t₀ ^ 2 := by positivity
    linarith
  have hQ0_eq : heunQ c χ γ κ t₀ = (1 / c) * (heunPplus γ κ t₀ + c ^ 2) := by
    have hsplit0 := heun_P_eq_split (c := c) (χ := χ) (γ := γ) (κ := κ) ht₀_gt1
    unfold heunP heunPminus at hsplit0
    rw [max_eq_right hγ, max_eq_right (by linarith : -κ ≤ 0), hΔ] at hsplit0
    have hsimp : heunQ c χ γ κ t₀ / (t₀ ^ 2 - 1) = c ^ 2 + heunPplus γ κ t₀ := by
      simp only [zero_div, add_zero] at hsplit0
      linarith
    rw [hu₀_eq] at hsimp
    have h1c_ne : (1 / c : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff h1c_ne] at hsimp
    linarith
  have hQ0_le : heunQ c χ γ κ t₀ ≤ c := by
    rw [hQ0_eq]
    calc (1 / c) * (heunPplus γ κ t₀ + c ^ 2) ≤ (1 / c) * c ^ 2 :=
          mul_le_mul_of_nonneg_left hD_le (by positivity)
      _ = c := by field_simp [hc_ne]
  have hLmax_le : heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) ≤ 4 * c := by
    unfold heunLmax
    rw [hu₀_eq]
    have h2u : 1 + 2 / (1 / c) = 2 * c + 1 := by field_simp [hc_ne]; ring
    have h1u : 1 + 1 / (1 / c) = c + 1 := by field_simp [hc_ne]; ring
    rw [h2u, h1u]
    have hrad : Real.sqrt ((2 * c + 1) ^ 2 + 4 * (c + 1) * heunQ c χ γ κ t₀) ≤ 4 * c - 1 := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith
    linarith
  have hsq : (heunSDSPConst c χ γ κ t₀) ^ 2 ≤ (2 / Real.sqrt (heunSigma c γ κ * c)) ^ 2 := by
    unfold heunSDSPConst
    have hQ0_nn : 0 ≤ heunQ c χ γ κ t₀ := by rw [hQ0_eq]; positivity
    have hLmax_nn : 0 ≤ heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) := by
      unfold heunLmax
      have : 0 < t₀ ^ 2 - 1 := by rw [hu₀_eq]; positivity
      positivity
    rw [Real.sq_sqrt (div_nonneg hLmax_nn (le_of_lt hD_pos)), div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ heunSigma c γ κ * c)]
    calc heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) / (heunPplus γ κ t₀ + c ^ 2)
        ≤ (4 * c) / (heunSigma c γ κ * c ^ 2) :=
          div_le_div₀ (by positivity) hLmax_le (by positivity) hD_ge
      _ = 2 ^ 2 / (heunSigma c γ κ * c) := by
          field_simp [hc_ne, ne_of_gt hσ]
          ring
  have hnn1 : 0 ≤ heunSDSPConst c χ γ κ t₀ := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ 2 / Real.sqrt (heunSigma c γ κ * c) := by positivity
  nlinarith

/-- **Theorem 3d (Uniform Double Coalescing Turning-Point `O(c^{-1/3})` Non-Asymptotic Ceiling):**
Uniformly across ALL `c ≥ 2`, `Δ = 0`, `γ ≤ 0`, `κ ≥ 0`, and ALL `σ ∈ [0, 1]` — including the
double coalescing turning point `σ = 0` (`Q(1) = Q'(1) = 0`) — matching at
`t₀ = √(1 + 2 c^{-2/3})` yields `C_SDSP(c, χ, γ, κ; t₀) ≤ 3 * c^{-1/3}`. -/
theorem heun_double_tp_bound {c χ γ κ : ℝ}
    (hc : 2 ≤ c) (hΔ : heunDelta c χ γ κ = 0) (hγ : γ ≤ 0) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ heunSigma c γ κ) :
    heunSDSPConst c χ γ κ (Real.sqrt (1 + 2 * c ^ (-(2 : ℝ) / 3))) ≤
      3 * c ^ (-(1 : ℝ) / 3) := by
  have hc_pos : 0 < c := by linarith
  set r : ℝ := c ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hc_pos _
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr3 : r ^ 3 = c := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc_pos)]
    norm_num
  have hcm13 : c ^ (-(1 : ℝ) / 3) = 1 / r := by
    dsimp only [r]
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg (le_of_lt hc_pos), ← one_div]
  have hcm23 : c ^ (-(2 : ℝ) / 3) = 1 / r ^ 2 := by
    dsimp only [r]
    rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg (le_of_lt hc_pos), ← one_div]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc_pos)]
    norm_num
  rw [hcm13, hcm23]
  have hr2_gt : (3 / 2 : ℝ) < r ^ 2 := by
    by_contra hle
    push Not at hle
    have h6 : (r ^ 2) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (sq_nonneg r) hle 3
    have h6_eq : (r ^ 2) ^ 3 = c ^ 2 := by rw [← hr3]; ring
    nlinarith
  set u₀ : ℝ := 2 / r ^ 2
  have hu₀_pos : 0 < u₀ := by positivity
  have hu₀_ne : u₀ ≠ 0 := ne_of_gt hu₀_pos
  have hu₀_lt : u₀ < 4 / 3 := by
    dsimp only [u₀]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set t₀ : ℝ := Real.sqrt (1 + u₀)
  have h1u_pos : 0 < 1 + u₀ := by linarith
  have ht₀_sq : t₀ ^ 2 = 1 + u₀ := Real.sq_sqrt (le_of_lt h1u_pos)
  have ht₀_sub : t₀ ^ 2 - 1 = u₀ := by linarith
  have ht₀_gt1 : 1 < t₀ := by
    have : 1 < t₀ ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (1 + u₀)]
  have ht₀_lt : t₀ < 153 / 100 := by
    have hsq : t₀ ^ 2 < (153 / 100 : ℝ) ^ 2 := by linarith [ht₀_sq, hu₀_lt]
    nlinarith [Real.sqrt_nonneg (1 + u₀)]
  have htp1_sq_lt : (t₀ + 1) ^ 2 < 13 / 2 := by nlinarith
  have hD_lb := (heun_split_P_props hc_pos (le_of_eq hΔ.symm) hσ ht₀_gt1).2.2.2.2.2.1
  have hD_ge_frac : c ^ 2 * (u₀ / (t₀ + 1) ^ 2) ≤ heunPplus γ κ t₀ + c ^ 2 := by
    rw [ht₀_sub] at hD_lb
    have hfrac_le1 : u₀ / (t₀ + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hinner : u₀ / (t₀ + 1) ^ 2 ≤ heunSigma c γ κ + (1 - heunSigma c γ κ) * u₀ / (t₀ + 1) ^ 2 := by
      have hid :
          heunSigma c γ κ + (1 - heunSigma c γ κ) * u₀ / (t₀ + 1) ^ 2 - u₀ / (t₀ + 1) ^ 2 =
            heunSigma c γ κ * (1 - u₀ / (t₀ + 1) ^ 2) := by ring
      have hge0 : 0 ≤ heunSigma c γ κ * (1 - u₀ / (t₀ + 1) ^ 2) := mul_nonneg hσ (by linarith)
      linarith
    have hmul : c ^ 2 * (u₀ / (t₀ + 1) ^ 2) ≤
        c ^ 2 * (heunSigma c γ κ + (1 - heunSigma c γ κ) * u₀ / (t₀ + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hinner (sq_nonneg c)
    linarith
  set D₀ : ℝ := heunPplus γ κ t₀ + c ^ 2
  have hD0_ge : 4 / 13 * r ^ 4 ≤ D₀ := by
    have hc2_eq : c ^ 2 * u₀ = 2 * r ^ 4 := by
      dsimp only [u₀]
      rw [← hr3]
      field_simp [hr_ne]
    have hstep : 4 / 13 * r ^ 4 ≤ c ^ 2 * (u₀ / (t₀ + 1) ^ 2) := by
      have hrew : c ^ 2 * (u₀ / (t₀ + 1) ^ 2) = (2 * r ^ 4) / (t₀ + 1) ^ 2 := by
        rw [← mul_div_assoc, hc2_eq]
      rw [hrew, le_div_iff₀ (by positivity)]
      have hmul : 4 / 13 * r ^ 4 * (t₀ + 1) ^ 2 ≤ 4 / 13 * r ^ 4 * (13 / 2) :=
        mul_le_mul_of_nonneg_left (le_of_lt htp1_sq_lt) (by positivity)
      linarith
    exact le_trans hstep hD_ge_frac
  have hD0_pos : 0 < D₀ := lt_of_lt_of_le (by positivity) hD0_ge
  have hQ0_eq : heunQ c χ γ κ t₀ = u₀ * D₀ := by
    have hsplit0 := heun_P_eq_split (c := c) (χ := χ) (γ := γ) (κ := κ) ht₀_gt1
    unfold heunP heunPminus at hsplit0
    rw [max_eq_right hγ, max_eq_right (by linarith : -κ ≤ 0), hΔ] at hsplit0
    have hsimp : heunQ c χ γ κ t₀ / (t₀ ^ 2 - 1) = D₀ := by
      simp only [zero_div, add_zero] at hsplit0
      dsimp only [D₀]
      linarith
    rw [ht₀_sub, div_eq_iff hu₀_ne] at hsimp
    linarith
  have hsq : (heunSDSPConst c χ γ κ t₀) ^ 2 ≤ (3 * (1 / r)) ^ 2 := by
    unfold heunSDSPConst
    have hQ0_pos : 0 < heunQ c χ γ κ t₀ := by rw [hQ0_eq]; positivity
    have hLmax_nn : 0 ≤ heunLmax (t₀ ^ 2 - 1) (heunQ c χ γ κ t₀) := by
      unfold heunLmax
      rw [ht₀_sub]
      positivity
    rw [Real.sq_sqrt (div_nonneg hLmax_nn (le_of_lt hD0_pos))]
    unfold heunLmax
    rw [ht₀_sub, hQ0_eq]
    have ha_eq : 1 + 2 / u₀ = 1 + r ^ 2 := by
      dsimp only [u₀]
      field_simp [hr_ne]
    have ha_le : 1 + r ^ 2 ≤ 5 / 3 * r ^ 2 := by linarith
    have hterm_a : (1 + r ^ 2) / (2 * D₀) ≤ 65 / (24 * r ^ 2) := by
      have h1 : (1 + r ^ 2) / (2 * D₀) ≤ (5 / 3 * r ^ 2) / (2 * (4 / 13 * r ^ 4)) :=
        div_le_div₀ (by positivity) ha_le (by positivity) (by linarith)
      have h2 : (5 / 3 * r ^ 2) / (2 * (4 / 13 * r ^ 4)) = 65 / (24 * r ^ 2) := by
        field_simp [hr_ne]; ring
      linarith
    have hquad_rew :
        (u₀ * D₀ + (1 + 2 / u₀ + Real.sqrt ((1 + 2 / u₀) ^ 2 + 4 * (1 + 1 / u₀) * (u₀ * D₀))) / 2) / D₀ =
          u₀ + (1 + r ^ 2) / (2 * D₀) +
            Real.sqrt (((1 + r ^ 2) / (2 * D₀)) ^ 2 + (1 + u₀) / D₀) := by
      rw [ha_eq]
      have hsr :
          Real.sqrt ((1 + r ^ 2) ^ 2 + 4 * (1 + 1 / u₀) * (u₀ * D₀)) / (2 * D₀) =
            Real.sqrt (((1 + r ^ 2) / (2 * D₀)) ^ 2 + (1 + u₀) / D₀) := by
        have hpos_den : 0 < 2 * D₀ := by positivity
        have harg :
            ((1 + r ^ 2) / (2 * D₀)) ^ 2 + (1 + u₀) / D₀ =
              ((1 + r ^ 2) ^ 2 + 4 * (1 + 1 / u₀) * (u₀ * D₀)) / (2 * D₀) ^ 2 := by
          field_simp [ne_of_gt hD0_pos, hu₀_ne]
          ring
        rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hpos_den)]
      have hsplit_div :
          (u₀ * D₀ + (1 + r ^ 2 + Real.sqrt ((1 + r ^ 2) ^ 2 + 4 * (1 + 1 / u₀) * (u₀ * D₀))) / 2) / D₀ =
            u₀ + (1 + r ^ 2) / (2 * D₀) +
              Real.sqrt ((1 + r ^ 2) ^ 2 + 4 * (1 + 1 / u₀) * (u₀ * D₀)) / (2 * D₀) := by
        field_simp [ne_of_gt hD0_pos]
        ring
      rw [hsplit_div, hsr]
    rw [hquad_rew]
    have h1u_D : (1 + u₀) / D₀ ≤ 91 / (12 * r ^ 4) := by
      have h1 : (1 + u₀) / D₀ ≤ (7 / 3) / (4 / 13 * r ^ 4) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hD0_ge
      have h2 : (7 / 3 : ℝ) / (4 / 13 * r ^ 4) = 91 / (12 * r ^ 4) := by
        field_simp [hr_ne]; ring
      linarith
    have hsr_le :
        Real.sqrt (((1 + r ^ 2) / (2 * D₀)) ^ 2 + (1 + u₀) / D₀) ≤ 93 / (24 * r ^ 2) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hsq_a : ((1 + r ^ 2) / (2 * D₀)) ^ 2 ≤ (65 / (24 * r ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hterm_a 2
        have hnum : (65 / (24 * r ^ 2)) ^ 2 + 91 / (12 * r ^ 4) ≤ (93 / (24 * r ^ 2)) ^ 2 := by
          have hl : (65 / (24 * r ^ 2)) ^ 2 + 91 / (12 * r ^ 4) = 8593 / (576 * r ^ 4) := by
            field_simp [hr_ne]; ring
          have hr : (93 / (24 * r ^ 2)) ^ 2 = 8649 / (576 * r ^ 4) := by
            field_simp [hr_ne]; ring
          rw [hl, hr]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
    have htot : u₀ + 65 / (24 * r ^ 2) + 93 / (24 * r ^ 2) ≤ (3 * (1 / r)) ^ 2 := by
      dsimp only [u₀]
      have hl : 2 / r ^ 2 + 65 / (24 * r ^ 2) + 93 / (24 * r ^ 2) = 103 / (12 * r ^ 2) := by
        field_simp [hr_ne]; ring
      have hr : (3 * (1 / r)) ^ 2 = 108 / (12 * r ^ 2) := by
        field_simp [hr_ne]; ring
      rw [hl, hr]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hnn1 : 0 ≤ heunSDSPConst c χ γ κ t₀ := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ 3 * (1 / r) := by positivity
  have hconcl : heunSDSPConst c χ γ κ t₀ ≤ 3 * (1 / r) := by nlinarith only [hsq, hnn1, hnn2]
  have ht0_rew : Real.sqrt (1 + 2 * (1 / r ^ 2)) = t₀ := by
    dsimp only [t₀, u₀]
    ring_nf
  rwa [ht0_rew]

/-- **Theorem 3e (Sharpness of `Δ ≥ 0` — Gamow Instability Sign at `t = 1⁺`):**
Whenever `Δ = Q(1) < 0`, the regular singular-point boundary condition `2 ψ'₁ + Δ ψ₁ = 0` forces
`0 < ψ₁ * ψ'₁` for every nonzero `ψ₁`, so `(ψ^2)'(1) = 2 ψ₁ ψ'₁ > 0` and `|ψ(t)|` strictly
exceeds `|ψ(1)|` immediately to the right of `t = 1`. -/
theorem heun_gamow_instability_sign {c χ γ κ ψ1 ψ'1 : ℝ}
    (hΔ : heunDelta c χ γ κ < 0) (hψ1 : ψ1 ≠ 0)
    (hreg : 2 * ψ'1 + heunDelta c χ γ κ * ψ1 = 0) :
    0 < ψ1 * ψ'1 := by
  have hψ'1 : ψ'1 = -(heunDelta c χ γ κ) / 2 * ψ1 := by linarith
  rw [hψ'1]
  have hsq : 0 < ψ1 ^ 2 := sq_pos_of_ne_zero hψ1
  have hpos : 0 < -(heunDelta c χ γ κ) / 2 := by linarith
  have heq : ψ1 * (-(heunDelta c χ γ κ) / 2 * ψ1) = -(heunDelta c χ γ κ) / 2 * ψ1 ^ 2 := by ring
  rw [heq]
  exact mul_pos hpos hsq

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Witness 1 (3D Ball Slepian / Clifford simple turning point, `c = 4, γ = 0, κ = 8, χ = 24`):
`Δ = 0`, `σ = 1/2`, `P₊(t) = -8/t²` is non-monotone against `P₋(t)`, and
`C_SDSP(4, 24, 0, 8; √(5/4)) ≤ 2 / √2`. -/
example :
    heunDelta 4 24 0 8 = 0 ∧
      heunSigma 4 0 8 = 1 / 2 ∧
      heunSDSPConst 4 24 0 8 (Real.sqrt (1 + 1 / 4)) ≤ 2 / Real.sqrt ((1 / 2) * 4) := by
  have hΔ : heunDelta 4 24 0 8 = 0 := by unfold heunDelta; norm_num
  have hσ : heunSigma 4 0 8 = 1 / 2 := by unfold heunSigma; norm_num
  refine ⟨hΔ, hσ, ?_⟩
  simpa [hσ] using heun_simple_tp_bound (c := 4) (χ := 24) (γ := 0) (κ := 8)
    (by norm_num) hΔ (by norm_num) (by norm_num) (by rw [hσ]; norm_num)

/-- Witness 2 (Slepian/Clifford double coalescing turning point, `c = 8, γ = 0, κ = 64, χ = 128`):
`Δ = 0`, `σ = 0`, and `C_SDSP(8, 128, 0, 64; √(1 + 2 * 8^(-2/3))) ≤ 3 * 8^(-1/3)`. -/
example :
    heunDelta 8 128 0 64 = 0 ∧
      heunSigma 8 0 64 = 0 ∧
      heunSDSPConst 8 128 0 64 (Real.sqrt (1 + 2 * (8 : ℝ) ^ (-(2 : ℝ) / 3))) ≤
        3 * (8 : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hΔ : heunDelta 8 128 0 64 = 0 := by unfold heunDelta; norm_num
  have hσ : heunSigma 8 0 64 = 0 := by unfold heunSigma; norm_num
  refine ⟨hΔ, hσ, heun_double_tp_bound (c := 8) (χ := 128) (γ := 0) (κ := 64)
    (by norm_num) hΔ (by norm_num) (by norm_num) (by rw [hσ])⟩

/-- Witness 3 (Repulsive Two-Center Confluent Heun double turning point, `c = 8, γ = -128, κ = 0, χ = -64`):
`Δ = 0`, `σ = 0`, and `C_SDSP ≤ 3 * 8^(-1/3)`. -/
example :
    heunDelta 8 (-64) (-128) 0 = 0 ∧
      heunSigma 8 (-128) 0 = 0 ∧
      heunSDSPConst 8 (-64) (-128) 0 (Real.sqrt (1 + 2 * (8 : ℝ) ^ (-(2 : ℝ) / 3))) ≤
        3 * (8 : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hΔ : heunDelta 8 (-64) (-128) 0 = 0 := by unfold heunDelta; norm_num
  have hσ : heunSigma 8 (-128) 0 = 0 := by unfold heunSigma; norm_num
  refine ⟨hΔ, hσ, heun_double_tp_bound (c := 8) (χ := -64) (γ := -128) (κ := 0)
    (by norm_num) hΔ (by norm_num) (by norm_num) (by rw [hσ])⟩

/-- Witness 4 (Gamow `Δ < 0` breakdown at `c = 4, χ = 20, γ = 0, κ = 0`, `ψ₁ = 1, ψ'₁ = 2`):
`Δ = -4 < 0` forces `ψ₁ ψ'₁ = 2 > 0`. -/
example : (0 : ℝ) < 1 * 2 :=
  heun_gamow_instability_sign (c := 4) (χ := 20) (γ := 0) (κ := 0) (ψ1 := 1) (ψ'1 := 2)
    (by unfold heunDelta; norm_num) (by norm_num) (by unfold heunDelta; norm_num)

end SplitDualSoninPolya
