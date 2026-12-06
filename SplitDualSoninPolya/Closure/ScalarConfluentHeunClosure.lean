/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import SplitDualSoninPolya.Core.ProlateExteriorDecay
public import SplitDualSoninPolya.Core.SplitDualSoninPolya
public import SplitDualSoninPolya.Foundations.VolterraGronwall
public import SplitDualSoninPolya.Defs

@[expose] public section

/-!
# End-to-End C² ODE Closure for Scalar Confluent Heun & 1D PSWF

Proves every scalar Confluent Heun and 1D PSWF exterior-decay theorem end-to-end directly
from a standard-Mathlib `ContDiffOn ℝ 2 ψ (Set.Ici 1)` ODE solution:

1. **Three-Regime Frobenius Limit (`heun_frobenius_regularity_and_E0_limit`):**
   From `SolvesConfluentHeunODE c χ γ κ ψ` (`ContDiffOn ℝ 2 ψ (Set.Ici 1)` + raw ODE on `[1, ∞)`),
   proves `2 * ψ'(1) + Δ * ψ(1) = 0` and `lim_{t → 1⁺} E₀(t) = ψ(1)^2` across ALL THREE regimes
   (bulk `Δ > 0`, simple TP `Δ = 0 ∧ Q'(1) > 0`, and double coalescing TP `Δ = 0 ∧ Q'(1) = 0`)
   using ONLY `ContDiffOn ℝ 2`.
2. **End-to-End 4-Parameter Confluent Heun & 1D PSWF Exterior Decay (`heun_sdsp_exterior_decay_c2`,
   `heun_tp_ceilings_c2`, `dual_sonin_polya_exterior_decay_c2`):**
   Closes Stage-1 `AntitoneOn E₀ (Ioi 1)` + Stage-2 `sonin_polya_split_Icc_bound` directly
   from the `C²` ODE, yielding the uniform exterior decay bound, simple (`O(c^{-1/2})`) and
   double (`O(c^{-1/3})`) turning-point ceilings, and the explicit `2.116 / t` 1D PSWF ceiling.
3. **Calculus Gamow Sharpness (`heun_gamow_strict_increase_near_one`) & Four-Family Corollaries:**
   Proves strict increase `|ψ(1)| < |ψ(t)|` on `(1, 1 + δ)` when `Δ < 0, ψ(1) ≠ 0`, and provides
   explicit `C²` ODE corollaries for `d`-dim ball Slepian GPSWFs, Clifford PSWFs, and `H₂⁺`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace SplitDualSoninPolya

/-! ## Part 1: Standard-Mathlib `ContDiffOn ℝ 2` ODE Formulation & 3-Regime Frobenius Limit -/

/-- Derivative extraction helper for any `ContDiffOn ℝ 2` function on `Set.Ici a`. -/
lemma contDiffOn_Ici_two_props {a : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Set.Ici a)) :
    let ψ' : ℝ → ℝ := derivWithin ψ (Set.Ici a)
    let ψ'' : ℝ → ℝ := derivWithin ψ' (Set.Ici a)
    ContinuousOn ψ (Set.Ici a) ∧
    ContinuousOn ψ' (Set.Ici a) ∧
    HasDerivWithinAt ψ (ψ' a) (Set.Ici a) a ∧
    HasDerivWithinAt ψ' (ψ'' a) (Set.Ici a) a ∧
    (∀ t : ℝ, a < t → HasDerivAt ψ (ψ' t) t ∧ HasDerivAt ψ' (ψ'' t) t) := by
  intro ψ' ψ''
  have hdiff1 : DifferentiableOn ℝ ψ (Set.Ici a) := hψ.differentiableOn (by norm_num)
  have hc1 : ContDiffOn ℝ 1 ψ' (Set.Ici a) :=
    hψ.derivWithin (uniqueDiffOn_Ici a) (by norm_num)
  have hdiff2 : DifferentiableOn ℝ ψ' (Set.Ici a) := hc1.differentiableOn (by norm_num)
  refine ⟨hψ.continuousOn, hc1.continuousOn,
    (hdiff1 a (Set.mem_Ici.mpr le_rfl)).hasDerivWithinAt,
    (hdiff2 a (Set.mem_Ici.mpr le_rfl)).hasDerivWithinAt, ?_⟩
  intro t ht
  have hmem : Set.Ici a ∈ 𝓝 t := Ici_mem_nhds ht
  exact ⟨((hdiff1 t (le_of_lt ht)).hasDerivWithinAt).hasDerivAt hmem,
    ((hdiff2 t (le_of_lt ht)).hasDerivWithinAt).hasDerivAt hmem⟩

/-- From `heunSigma c γ κ ≥ 0`, automatically `2 c^2 + γ - 2 κ₊ ≥ 0`. -/
lemma heun_sig_nonneg_of_sigma {c γ κ : ℝ} (hc : 0 < c) (hσ : 0 ≤ heunSigma c γ κ) :
    0 ≤ 2 * c ^ 2 + γ - 2 * max κ 0 := by
  unfold heunSigma at hσ
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hmul : 0 ≤ 2 * c ^ 2 * (1 - max (-γ) 0 / (2 * c ^ 2) - max κ 0 / c ^ 2) :=
    mul_nonneg (by positivity) hσ
  have hrew : 2 * c ^ 2 * (1 - max (-γ) 0 / (2 * c ^ 2) - max κ 0 / c ^ 2) =
      2 * c ^ 2 - max (-γ) 0 - 2 * max κ 0 := by
    field_simp [ne_of_gt hc]
  have hγ : -max (-γ) 0 ≤ γ := by
    have : -γ ≤ max (-γ) 0 := le_max_left _ _
    linarith
  linarith

/-- **Theorem 1.1 (Three-Regime Frobenius Regularity & `E₀(1⁺) = ψ(1)²` Limit):**
For any `C²([1, ∞))` solution `ψ` of the 4-parameter Confluent Heun ODE with `c > 0`, `Δ ≥ 0`,
and `σ ≥ 0`, regularity at `t = 1` forces `2 ψ'(1) + Δ ψ(1) = 0`, and across all three regimes
(bulk `Δ > 0`, simple TP `Δ = 0 ∧ Q'(1) > 0`, and double coalescing TP `Δ = 0 ∧ Q'(1) = 0`),
`E₀(t) = ψ(t)^2 + ((t^2 - 1) / Q(t)) ψ'(t)^2 → ψ(1)^2` as `t → 1⁺`. -/
theorem heun_frobenius_regularity_and_E0_limit {c χ γ κ : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hσ : 0 ≤ heunSigma c γ κ)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    let ψ' : ℝ → ℝ := derivWithin ψ (Set.Ici 1)
    2 * ψ' 1 + heunDelta c χ γ κ * ψ 1 = 0 ∧
      Tendsto (fun t : ℝ => (ψ t) ^ 2 + (t ^ 2 - 1) / heunQ c χ γ κ t * (ψ' t) ^ 2)
        (𝓝[>] (1 : ℝ)) (𝓝 ((ψ 1) ^ 2)) := by
  intro ψ'
  have ⟨hψ_cont, hψ'_cont, _, hψ'_hd1, _⟩ := contDiffOn_Ici_two_props hsol.1
  have hQ1 : heunQ c χ γ κ 1 = heunDelta c χ γ κ := by
    unfold heunQ heunDelta; ring
  have hreg : 2 * ψ' 1 + heunDelta c χ γ κ * ψ 1 = 0 := by
    have h1 := hsol.2 1 (Set.mem_Ici.mpr le_rfl)
    rw [hQ1] at h1
    norm_num at h1
    linarith
  have hsub_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝[Set.Ici 1] 1 := nhdsWithin_mono 1 Ioi_subset_Ici_self
  have hψ_lim : Tendsto ψ (𝓝[>] (1 : ℝ)) (𝓝 (ψ 1)) :=
    (hψ_cont 1 (Set.mem_Ici.mpr le_rfl)).mono_left hsub_nhds
  have hψ'_lim : Tendsto ψ' (𝓝[>] (1 : ℝ)) (𝓝 (ψ' 1)) :=
    (hψ'_cont 1 (Set.mem_Ici.mpr le_rfl)).mono_left hsub_nhds
  have hid_lim : Tendsto (fun t : ℝ => t) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htp1 : Tendsto (fun t : ℝ => t + 1) (𝓝[>] (1 : ℝ)) (𝓝 2) := by
    convert hid_lim.add_const (1 : ℝ) using 1
    norm_num
  have hterm_lim : Tendsto (fun t : ℝ => (t ^ 2 - 1) / heunQ c χ γ κ t * (ψ' t) ^ 2)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    by_cases hΔ_pos : 0 < heunDelta c χ γ κ
    · -- Regime 1 (Bulk `Δ > 0`)
      have hQ_lim : Tendsto (heunQ c χ γ κ) (𝓝[>] (1 : ℝ)) (𝓝 (heunDelta c χ γ κ)) := by
        unfold heunQ
        have h := (((hid_lim.pow 2).const_mul (c ^ 2)).add (hid_lim.const_mul γ)).sub_const χ |>.add
          ((tendsto_const_nhds (x := κ)).div (hid_lim.pow 2) (by norm_num))
        have hval : c ^ 2 * (1 : ℝ) ^ 2 + γ * 1 - χ + κ / (1 : ℝ) ^ 2 = heunDelta c χ γ κ := by
          unfold heunDelta; ring
        rw [← hval]
        exact h
      have hu_lim : Tendsto (fun t : ℝ => t ^ 2 - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        simpa using (hid_lim.pow 2).sub_const 1
      have hprod := (hu_lim.div hQ_lim (ne_of_gt hΔ_pos)).mul (hψ'_lim.pow 2)
      simpa using hprod
    · have hΔ0 : heunDelta c χ γ κ = 0 := le_antisymm (le_of_not_gt hΔ_pos) hΔ
      have hψ'1_zero : ψ' 1 = 0 := by rw [hΔ0] at hreg; linarith
      have hψ'_lim0 : Tendsto ψ' (𝓝[>] (1 : ℝ)) (𝓝 0) := by rwa [hψ'1_zero] at hψ'_lim
      have hSig : 0 ≤ 2 * c ^ 2 + γ - 2 * max κ 0 := heun_sig_nonneg_of_sigma hc hσ
      have hQ'1_nn : 0 ≤ 2 * c ^ 2 + γ - 2 * κ := by
        have : κ ≤ max κ 0 := le_max_left _ _
        linarith
      by_cases hQ'1_pos : 0 < 2 * c ^ 2 + γ - 2 * κ
      · -- Regime 2 (Simple TP `Δ = 0 ∧ Q'(1) > 0`)
        let R1 : ℝ → ℝ := fun t => c ^ 2 * (t + 1) + γ - κ * (t + 1) / t ^ 2
        have hR1_lim : Tendsto R1 (𝓝[>] (1 : ℝ)) (𝓝 (2 * c ^ 2 + γ - 2 * κ)) := by
          have h := ((htp1.const_mul (c ^ 2)).add_const γ).sub
            ((htp1.const_mul κ).div (hid_lim.pow 2) (by norm_num))
          have hval : c ^ 2 * 2 + γ - κ * 2 / (1 : ℝ) ^ 2 = 2 * c ^ 2 + γ - 2 * κ := by ring
          rw [← hval]
          exact h
        have hbase : Tendsto (fun t : ℝ => (t + 1) / R1 t * (ψ' t) ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          have h := (htp1.div hR1_lim (ne_of_gt hQ'1_pos)).mul (hψ'_lim0.pow 2)
          simpa using h
        refine hbase.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
        have htm1_ne : t - 1 ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
        have hQ_fac : heunQ c χ γ κ t = (t - 1) * R1 t := by
          unfold heunQ R1
          unfold heunDelta at hΔ0
          have hχ : χ = c ^ 2 + γ + κ := by linarith
          rw [hχ]
          field_simp [ht_ne]
          ring
        rw [hQ_fac]
        have ht2 : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
        rw [ht2, mul_div_mul_left _ _ htm1_ne]
      · -- Regime 3 (Double Coalescing TP `Δ = 0 ∧ Q'(1) = 0`)
        have hQ'1_zero : 2 * c ^ 2 + γ - 2 * κ = 0 :=
          le_antisymm (le_of_not_gt hQ'1_pos) hQ'1_nn
        have hκ_nn : 0 ≤ κ := by
          by_contra hκ_neg
          push Not at hκ_neg
          have hγ_lt : γ < -2 * c ^ 2 := by linarith
          have hmax_γ : 2 * c ^ 2 < max (-γ) 0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hmax_κ : max κ 0 = 0 := max_eq_right (le_of_lt hκ_neg)
          unfold heunSigma at hσ
          rw [hmax_κ, zero_div, sub_zero] at hσ
          have hc2 : 0 < 2 * c ^ 2 := by positivity
          have : 1 < max (-γ) 0 / (2 * c ^ 2) := (one_lt_div hc2).mpr hmax_γ
          linarith
        have hc23κ_pos : 0 < c ^ 2 + 3 * κ := by nlinarith [sq_pos_of_pos hc]
        let R2 : ℝ → ℝ := fun t => c ^ 2 + κ * (2 * t + 1) / t ^ 2
        have hR2_lim : Tendsto R2 (𝓝[>] (1 : ℝ)) (𝓝 (c ^ 2 + 3 * κ)) := by
          have h2t1 : Tendsto (fun t : ℝ => 2 * t + 1) (𝓝[>] (1 : ℝ)) (𝓝 3) := by
            convert (hid_lim.const_mul (2 : ℝ)).add_const (1 : ℝ) using 1
            norm_num
          have h := (tendsto_const_nhds (x := c ^ 2)).add
            ((h2t1.const_mul κ).div (hid_lim.pow 2) (by norm_num))
          have hval : c ^ 2 + κ * 3 / (1 : ℝ) ^ 2 = c ^ 2 + 3 * κ := by ring
          rw [← hval]
          exact h
        have hslope : Tendsto (fun t : ℝ => ψ' t / (t - 1)) (𝓝[>] (1 : ℝ))
            (𝓝 (derivWithin ψ' (Set.Ici 1) 1)) := by
          have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hψ'_hd1).mono_left
            (nhdsWithin_mono (1 : ℝ) (fun x (hx : x ∈ Set.Ioi (1 : ℝ)) =>
              ⟨Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)),
               Set.mem_compl_singleton_iff.mpr (ne_of_gt (Set.mem_Ioi.mp hx))⟩))
          refine hs.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          dsimp only [ψ'] at hψ'1_zero ⊢
          simp [slope_def_field, hψ'1_zero]
        have hbase : Tendsto (fun t : ℝ => (t + 1) / R2 t * (ψ' t / (t - 1)) * ψ' t)
            (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          have h := ((htp1.div hR2_lim (ne_of_gt hc23κ_pos)).mul hslope).mul hψ'_lim0
          simpa using h
        refine hbase.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
        have htm1_ne : t - 1 ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
        have hQ_fac : heunQ c χ γ κ t = (t - 1) ^ 2 * R2 t := by
          unfold heunQ R2
          unfold heunDelta at hΔ0
          have hγ_eq : γ = 2 * κ - 2 * c ^ 2 := by linarith
          have hχ_eq : χ = 3 * κ - c ^ 2 := by linarith
          rw [hγ_eq, hχ_eq]
          field_simp [ht_ne]
          ring
        rw [hQ_fac]
        field_simp [htm1_ne]
        ring
  refine ⟨hreg, ?_⟩
  have hsum := (hψ_lim.pow 2).add hterm_lim
  simpa using hsum

/-- **Stage-1 Lyapunov Bound (`E₀(x) ≤ ψ(1)²` for ALL `x > 1`):**
Derived directly from `SolvesConfluentHeunODE` via `antitoneOn_of_deriv_nonpos` on `(1, ∞)`
and the three-regime Frobenius limit at `1⁺`. -/
theorem heun_stage1_E0_le {c χ γ κ : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hσ : 0 ≤ heunSigma c γ κ)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    let ψ' : ℝ → ℝ := derivWithin ψ (Set.Ici 1)
    ∀ x : ℝ, 1 < x → (ψ x) ^ 2 + (x ^ 2 - 1) / heunQ c χ γ κ x * (ψ' x) ^ 2 ≤ (ψ 1) ^ 2 := by
  intro ψ'
  have hSig := heun_sig_nonneg_of_sigma hc hσ
  have ⟨_, _, _, _, hderiv_gt⟩ := contDiffOn_Ici_two_props hsol.1
  let E0 : ℝ → ℝ := fun x => (ψ x) ^ 2 + (x ^ 2 - 1) / heunQ c χ γ κ x * (ψ' x) ^ 2
  have hE0_eq : ∀ x : ℝ, 1 < x →
      E0 x = (ψ x) ^ 2 + ((x ^ 2 - 1) * ψ' x) ^ 2 / ((x ^ 2 - 1) * heunQ c χ γ κ x) := by
    intro x hx
    have hu_ne : x ^ 2 - 1 ≠ 0 := by nlinarith
    have hQ_ne : heunQ c χ γ κ x ≠ 0 := ne_of_gt (heun_Q_and_W_pos_deriv hc hΔ hSig hx).1
    dsimp only [E0]
    field_simp [hu_ne, hQ_ne]
  have hE0_deriv : ∀ x ∈ Set.Ioi (1 : ℝ), ∃ d : ℝ, HasDerivAt E0 d x ∧ d ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    have ⟨hψx, hψ'x⟩ := hderiv_gt x hx1
    have hu_d : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
    have hode_x : HasDerivAt (fun s => (s ^ 2 - 1) * ψ' s) (-(heunQ c χ γ κ x) * ψ x) x := by
      refine (hu_d.fun_mul hψ'x).congr_deriv ?_
      have h1 := hsol.2 x (le_of_lt hx1)
      linarith
    have hstep := heun_E0_deriv hc hΔ hSig hx1 hψx hode_x
    have hev : E0 =ᶠ[𝓝 x]
        fun s => (ψ s) ^ 2 + ((s ^ 2 - 1) * ψ' s) ^ 2 / ((s ^ 2 - 1) * heunQ c χ γ κ s) := by
      filter_upwards [Ioi_mem_nhds hx1] with s hs
      exact hE0_eq s hs
    exact ⟨_, hstep.1.congr_of_eventuallyEq hev, hstep.2⟩
  have hanti : AntitoneOn E0 (Set.Ioi 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 1) ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, hd, _⟩ := hE0_deriv x hx
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_, hd, _⟩ := hE0_deriv x (by simpa [interior_Ioi] using hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd, hle⟩ := hE0_deriv x (by simpa [interior_Ioi] using hx)
      rw [hd.deriv]
      exact hle
  have hlim := (heun_frobenius_regularity_and_E0_limit hc hΔ hσ hsol).2
  intro x hx
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with s hs
  exact hanti hs.1 hx (le_of_lt hs.2)

/-! ## Part 2: End-to-End 4-Parameter Confluent Heun & 1D PSWF Exterior Decay -/

/-- **Theorem 1.2 (End-to-End `C²` 4-Parameter Confluent Heun Exterior Decay):**
For ANY `C²([1, ∞))` solution `ψ` of `((t^2 - 1) ψ')' + heunQ(t) ψ = 0` (`c > 0`, `Δ ≥ 0`, `σ ≥ 0`),
ANY matching point `t₀ > 1`, and ANY `t > 1`:
`|ψ(t)| ≤ heunSDSPConst c χ γ κ t₀ / √(t^2 - 1) * |ψ(1)|`. -/
theorem heun_sdsp_exterior_decay_c2 {c χ γ κ t₀ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ κ) (hσ : 0 ≤ heunSigma c γ κ)
    (ht₀ : 1 < t₀) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    |ψ t| ≤ heunSDSPConst c χ γ κ t₀ / Real.sqrt (t ^ 2 - 1) * |ψ 1| := by
  let ψ' : ℝ → ℝ := derivWithin ψ (Set.Ici 1)
  have hE0 := heun_stage1_E0_le hc hΔ hσ hsol
  have ⟨_, _, _, _, hderiv_gt⟩ := contDiffOn_Ici_two_props hsol.1
  have hM_mono : ∀ x : ℝ, t₀ ≤ x →
      let w : ℝ → ℝ := fun s => Real.sqrt (s ^ 2 - 1) * ψ s
      let w' : ℝ → ℝ := fun s => s / Real.sqrt (s ^ 2 - 1) * ψ s + Real.sqrt (s ^ 2 - 1) * ψ' s
      splitEnergy (fun s => heunPminus c χ γ κ s + heunPplus γ κ s)
          (heunPplus γ κ) (c ^ 2) t₀ w w' x ≤
        splitEnergy (fun s => heunPminus c χ γ κ s + heunPplus γ κ s)
          (heunPplus γ κ) (c ^ 2) t₀ w w' t₀ := by
    intro x hle w w'
    have hsplit_bd := sonin_polya_split_Icc_bound (a := t₀) (b := x) hle
      (Pminus := heunPminus c χ γ κ) (Pplus := heunPplus γ κ)
      (Pminus' := fun s => -(max γ 0 / (s + 1) ^ 2 + 2 * s * heunDelta c χ γ κ / (s ^ 2 - 1) ^ 2 +
        4 * s / (s ^ 2 - 1) ^ 3 + 2 * max (-κ) 0 / s ^ 3))
      (Pplus' := fun s => max (-γ) 0 / (s + 1) ^ 2 + 2 * max κ 0 / s ^ 3)
      (w := w) (w' := w') (Λ := c ^ 2)
      (fun s hs => (heun_split_P_props hc hΔ hσ (lt_of_lt_of_le ht₀ hs.1)).2.1)
      (fun s hs => (heun_split_P_props hc hΔ hσ (lt_of_lt_of_le ht₀ hs.1)).2.2.2.1)
      (fun s hs => by
        have hs1 : 1 < s := lt_of_lt_of_le ht₀ hs.1
        have ⟨hψs, hψ's⟩ := hderiv_gt s hs1
        exact (heun_w_ode_and_split_energy hc hΔ hσ ht₀ hs1 hψs hψ's (hsol.2 s (le_of_lt hs1))).choose_spec.1)
      (fun s hs => by
        have hs1 : 1 < s := lt_of_lt_of_le ht₀ hs.1
        have ⟨hψs, hψ's⟩ := hderiv_gt s hs1
        have hstep := (heun_w_ode_and_split_energy hc hΔ hσ ht₀ hs1 hψs hψ's (hsol.2 s (le_of_lt hs1))).choose_spec.2.1
        rwa [heun_P_eq_split hs1] at hstep)
      (fun s hs => le_of_lt (heun_split_P_props hc hΔ hσ (lt_of_lt_of_le ht₀ hs.1)).2.2.1)
      (fun s hs => (heun_split_P_props hc hΔ hσ (lt_of_lt_of_le ht₀ hs.1)).2.2.2.2.1)
      (fun s hs => le_of_lt (heun_split_P_props hc hΔ hσ (lt_of_lt_of_le ht₀ hs.1)).1)
      (fun s hs => (heun_split_P_props hc hΔ hσ (lt_of_lt_of_le ht₀ hs.1)).2.2.2.2.2.2)
      x ⟨hle, le_rfl⟩
    exact hsplit_bd.1
  exact heun_sdsp_exterior_decay hc hΔ hσ ht₀ ht hE0 hM_mono

/-- **Simple & Double Coalescing Turning-Point Ceilings Directly on `C²` Solutions:**
For `c ≥ 2`, `Δ = 0`, `γ ≤ 0`, `κ ≥ 0`, `σ ≥ 0`, and `t > 1`:
1. Uniformly for ALL `σ ∈ [0, 1]` (including double TP `σ = 0`): `|ψ(t)| ≤ 3 c^{-1/3} / √(t^2 - 1) * |ψ(1)|`;
2. Whenever `σ > 0` (simple TP): `|ψ(t)| ≤ (2 / √(σ c)) / √(t^2 - 1) * |ψ(1)|`. -/
theorem heun_tp_ceilings_c2 {c χ γ κ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 2 ≤ c) (hΔ : heunDelta c χ γ κ = 0) (hγ : γ ≤ 0) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ heunSigma c γ κ) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    |ψ t| ≤ 3 * c ^ (-(1 : ℝ) / 3) / Real.sqrt (t ^ 2 - 1) * |ψ 1| ∧
      (0 < heunSigma c γ κ →
        |ψ t| ≤ (2 / Real.sqrt (heunSigma c γ κ * c)) / Real.sqrt (t ^ 2 - 1) * |ψ 1|) := by
  have hc_pos : 0 < c := by linarith
  have hsq_pos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  constructor
  · have ht0_gt : 1 < Real.sqrt (1 + 2 * c ^ (-(2 : ℝ) / 3)) := by
      have hpos : 0 < 2 * c ^ (-(2 : ℝ) / 3) := mul_pos two_pos (Real.rpow_pos_of_pos hc_pos _)
      have hsq : 1 < (Real.sqrt (1 + 2 * c ^ (-(2 : ℝ) / 3))) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      nlinarith [Real.sqrt_nonneg (1 + 2 * c ^ (-(2 : ℝ) / 3))]
    have h1 := heun_sdsp_exterior_decay_c2 hc_pos (le_of_eq hΔ.symm) hσ ht0_gt ht hsol
    have h2 := heun_double_tp_bound hc hΔ hγ hκ hσ
    exact le_trans h1 (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (le_of_lt hsq_pos)) (abs_nonneg _))
  · intro hσ_pos
    have ht0_gt : 1 < Real.sqrt (1 + 1 / c) := by
      have hpos : 0 < 1 / c := by positivity
      have hsq : 1 < (Real.sqrt (1 + 1 / c)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      nlinarith [Real.sqrt_nonneg (1 + 1 / c)]
    have h1 := heun_sdsp_exterior_decay_c2 hc_pos (le_of_eq hΔ.symm) hσ ht0_gt ht hsol
    have h2 := heun_simple_tp_bound hc hΔ hγ hκ hσ_pos
    exact le_trans h1 (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (le_of_lt hsq_pos)) (abs_nonneg _))

/-- **End-to-End `C²` 1D Prolate Exterior Decay (Corollary 3(1)):**
For ANY `C²([1, ∞))` solution `ψ` of `((t^2 - 1) ψ')' + (c^2 t^2 - c^2 s) ψ = 0` (`c > 0`, `0 ≤ s ≤ 1`),
and ANY `t > 1`:
1. `|ψ(t)| ≤ C_DSP(c, s) / √(t^2 - 1) * |ψ(1)|`;
2. If `c ≥ 2` and `t ≥ 2`, `|ψ(t)| ≤ (2.116 / t) * |ψ(1)|`. -/
theorem dual_sonin_polya_exterior_decay_c2 {c s t : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c (c ^ 2 * s) 0 0 ψ) :
    |ψ t| ≤ dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) * |ψ 1| ∧
      (2 ≤ c → 2 ≤ t → |ψ t| ≤ (2116 : ℝ) / 1000 / t * |ψ 1|) := by
  have hΔ : 0 ≤ heunDelta c (c ^ 2 * s) 0 0 := by unfold heunDelta; nlinarith [sq_pos_of_pos hc]
  have hσ : 0 ≤ heunSigma c 0 0 := by unfold heunSigma; simp
  have ht0_gt : 1 < Real.sqrt (1 + 1 / c) := by
    have hpos : 0 < 1 / c := by positivity
    have hsq : 1 < (Real.sqrt (1 + 1 / c)) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (1 + 1 / c)]
  have hconst_eq : heunSDSPConst c (c ^ 2 * s) 0 0 (Real.sqrt (1 + 1 / c)) =
      dualSoninPolyaConst c s := by
    set t₀ : ℝ := Real.sqrt (1 + 1 / c)
    have ht0_sq : t₀ ^ 2 = 1 + 1 / c := Real.sq_sqrt (by positivity)
    have hu0 : t₀ ^ 2 - 1 = 1 / c := by linarith
    have hc_ne : c ≠ 0 := ne_of_gt hc
    unfold heunSDSPConst dualSoninPolyaConst heunLmax heunQ heunPplus
    simp only [neg_zero, max_self, zero_div, sub_zero, zero_mul, add_zero, zero_add]
    rw [hu0, ht0_sq]
    congr 1
    have h1 : 1 + 2 / (1 / c) = 2 * c + 1 := by field_simp [hc_ne]; ring
    have h2 : 1 + 1 / (1 / c) = c + 1 := by field_simp [hc_ne]; ring
    have h3 : c ^ 2 * (1 + 1 / c) - c ^ 2 * s = c * (c * (1 - s) + 1) := by field_simp [hc_ne]; ring
    rw [h1, h2, h3]
    have hrad : (2 * c + 1) ^ 2 + 4 * (c + 1) * (c * (c * (1 - s) + 1)) =
        (2 * c + 1) ^ 2 + 4 * c * (c + 1) * (c * (1 - s) + 1) := by ring
    rw [hrad]
    field_simp [hc_ne]
  have hmain : |ψ t| ≤ dualSoninPolyaConst c s / Real.sqrt (t ^ 2 - 1) * |ψ 1| := by
    rw [← hconst_eq]
    exact heun_sdsp_exterior_decay_c2 hc hΔ hσ ht0_gt ht hsol
  refine ⟨hmain, fun hc2 ht2 => ?_⟩
  have hbd := (dual_sonin_polya_constant_bounds hc2 hs0 hs1).2.2.2 t ht2
  exact le_trans hmain (mul_le_mul_of_nonneg_right hbd (abs_nonneg _))

/-! ## Part 3: Calculus Gamow Sharpness & Four-Family Corollaries -/

/-- **Calculus Gamow Strict-Increase Criterion at `t = 1⁺`:**
Whenever `ψ` is right-differentiable at `1` (`HasDerivWithinAt ψ ψ'1 (Set.Ici 1) 1`),
`2 ψ'1 + Δ ψ(1) = 0`, `Δ < 0`, and `ψ(1) ≠ 0`, then `|ψ(t)| > |ψ(1)|` on `(1, 1 + δ)`. -/
theorem heun_gamow_strict_increase_of_regularity {c χ γ κ ψ'1 : ℝ} {ψ : ℝ → ℝ}
    (hΔ : heunDelta c χ γ κ < 0) (hψ1 : ψ 1 ≠ 0)
    (hd1 : HasDerivWithinAt ψ ψ'1 (Set.Ici 1) 1)
    (hreg : 2 * ψ'1 + heunDelta c χ γ κ * ψ 1 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 1 (1 + δ), |ψ 1| < |ψ t| := by
  have hpos : 0 < 2 * (ψ 1 * ψ'1) := by
    have h := heun_gamow_instability_sign hΔ hψ1 hreg
    linarith
  have hsq_d : HasDerivWithinAt (fun t : ℝ => (ψ t) ^ 2) (2 * (ψ 1 * ψ'1)) (Set.Ici 1) 1 := by
    refine (hd1.fun_pow 2).congr_deriv ?_; ring
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hsq_d).mono_left
    (nhdsWithin_mono (1 : ℝ) (fun x (hx : x ∈ Set.Ioi (1 : ℝ)) =>
      ⟨Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)),
       Set.mem_compl_singleton_iff.mpr (ne_of_gt (Set.mem_Ioi.mp hx))⟩))
  have hev : ∀ᶠ t in 𝓝[>] (1 : ℝ), 0 < ((ψ t) ^ 2 - (ψ 1) ^ 2) / (t - 1) := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht ht1
    simpa [slope_def_field] using ht
  have hev' : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Set.Ioi (1 : ℝ) → 0 < ((ψ t) ^ 2 - (ψ 1) ^ 2) / (t - 1) :=
    eventually_nhdsWithin_iff.mp hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev'
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hdist : dist t (1 : ℝ) < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
    linarith [ht.2]
  have hratio := hball hdist ht.1
  have hsq_lt : (ψ 1) ^ 2 < (ψ t) ^ 2 := by
    have htm1 : 0 < t - 1 := by linarith [ht.1]
    have := (div_pos_iff_of_pos_right htm1).mp hratio
    linarith
  have habs := Real.sqrt_lt_sqrt (sq_nonneg (ψ 1)) hsq_lt
  simpa [Real.sqrt_sq_eq_abs] using habs

/-- **Theorem 1.5 (Calculus Gamow Sharpness on `C²` Solutions):**
For any `C²([1, ∞))` solution `ψ` of the 4-parameter Confluent Heun ODE with `Δ < 0` and
`ψ(1) ≠ 0`, `|ψ(t)|` strictly increases above `|ψ(1)|` immediately to the right of `t = 1`. -/
theorem heun_gamow_strict_increase_near_one {c χ γ κ : ℝ} {ψ : ℝ → ℝ}
    (hΔ : heunDelta c χ γ κ < 0) (hψ1 : ψ 1 ≠ 0)
    (hsol : SolvesConfluentHeunODE c χ γ κ ψ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 1 (1 + δ), |ψ 1| < |ψ t| := by
  have ⟨_, _, hψ_hd1, _, _⟩ := contDiffOn_Ici_two_props hsol.1
  have hQ1 : heunQ c χ γ κ 1 = heunDelta c χ γ κ := by unfold heunQ heunDelta; ring
  have hreg : 2 * derivWithin ψ (Set.Ici 1) 1 + heunDelta c χ γ κ * ψ 1 = 0 := by
    have h1 := hsol.2 1 (Set.mem_Ici.mpr le_rfl)
    rw [hQ1] at h1
    norm_num at h1
    linarith
  exact heun_gamow_strict_increase_of_regularity hΔ hψ1 hψ_hd1 hreg

/-- **Corollary 1.6a (`d`-Dimensional Ball Slepian GPSWF Exterior Decay):**
For radial ball eigenfunction `Φ(t) = t^{-(d-1)/2} φ(t)` where `φ` solves the radial Slepian
Confluent Heun ODE (`γ = 0, κ = ν^2 - 1/4`) with `Δ ≥ 0`, `σ ≥ 0`, every `t > 1` obeys
`|Φ(t)| ≤ C_SDSP(t₀) / (t^{(d-1)/2} √(t^2 - 1)) * |Φ(1)|`. -/
theorem slepian_ball_gpswf_exterior_decay_c2 {c χ ν t₀ t : ℝ} {d : ℕ} {φ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ 0 (ν ^ 2 - 1 / 4))
    (hσ : 0 ≤ heunSigma c 0 (ν ^ 2 - 1 / 4)) (ht₀ : 1 < t₀) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c χ 0 (ν ^ 2 - 1 / 4) φ) :
    let Φ : ℝ → ℝ := fun x => x ^ (-(((d : ℝ) - 1) / 2)) * φ x
    |Φ t| ≤ heunSDSPConst c χ 0 (ν ^ 2 - 1 / 4) t₀ /
      (t ^ (((d : ℝ) - 1) / 2) * Real.sqrt (t ^ 2 - 1)) * |Φ 1| := by
  intro Φ
  have ht_pos : 0 < t := by linarith
  have hφ := heun_sdsp_exterior_decay_c2 hc hΔ hσ ht₀ ht hsol
  have hpow_pos : 0 < t ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos ht_pos _
  have hneg_pow : t ^ (-(((d : ℝ) - 1) / 2)) = (t ^ (((d : ℝ) - 1) / 2))⁻¹ :=
    Real.rpow_neg (le_of_lt ht_pos) _
  have hΦ1 : |Φ 1| = |φ 1| := by simp [Φ]
  have hΦt : |Φ t| = (t ^ (((d : ℝ) - 1) / 2))⁻¹ * |φ t| := by
    dsimp only [Φ]
    rw [abs_mul, hneg_pow, abs_of_pos (inv_pos.mpr hpow_pos)]
  rw [hΦt, hΦ1]
  have hmul := mul_le_mul_of_nonneg_left hφ (le_of_lt (inv_pos.mpr hpow_pos))
  have hrhs : (t ^ (((d : ℝ) - 1) / 2))⁻¹ *
      (heunSDSPConst c χ 0 (ν ^ 2 - 1 / 4) t₀ / Real.sqrt (t ^ 2 - 1) * |φ 1|) =
      heunSDSPConst c χ 0 (ν ^ 2 - 1 / 4) t₀ /
        (t ^ (((d : ℝ) - 1) / 2) * Real.sqrt (t ^ 2 - 1)) * |φ 1| := by
    field_simp [ne_of_gt hpow_pos, ne_of_gt (Real.sqrt_pos.mpr (by nlinarith : 0 < t ^ 2 - 1))]
  linarith

/-- **Corollary 1.6b (Clifford PSWF Exterior Decay in `ℝ^m`):**
With bandwidth `c = 2 π c_Cl` and radial order `ν = k + m/2 - 1` (even) or `k + m/2` (odd),
every `C²([1, ∞))` radial Clifford PSWF solution satisfies the unified Split-DSP exterior bound. -/
theorem clifford_pswf_exterior_decay_c2 {cCl χ ν t₀ t : ℝ} {φ : ℝ → ℝ}
    (hcCl : 0 < cCl)
    (hΔ : 0 ≤ heunDelta (2 * Real.pi * cCl) χ 0 (ν ^ 2 - 1 / 4))
    (hσ : 0 ≤ heunSigma (2 * Real.pi * cCl) 0 (ν ^ 2 - 1 / 4))
    (ht₀ : 1 < t₀) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE (2 * Real.pi * cCl) χ 0 (ν ^ 2 - 1 / 4) φ) :
    |φ t| ≤ heunSDSPConst (2 * Real.pi * cCl) χ 0 (ν ^ 2 - 1 / 4) t₀ /
      Real.sqrt (t ^ 2 - 1) * |φ 1| :=
  heun_sdsp_exterior_decay_c2 (by positivity) hΔ hσ ht₀ ht hsol

/-- **Corollary 1.6c (Two-Center Coulomb `H₂⁺` Continuum Exterior Decay):**
For `σ`-states (`κ = 0`) with nuclear charge sum `γ = R (Z₁ + Z₂)` (`γ > 0` attractive or `γ < 0`
repulsive with `γ ≥ -2 c^2`), every `C²([1, ∞))` radial `H₂⁺` state satisfies the uniform Split-DSP
bound across both attractive and repulsive regimes. -/
theorem two_center_coulomb_h2plus_exterior_decay_c2 {c χ γ t₀ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hΔ : 0 ≤ heunDelta c χ γ 0) (hσ : 0 ≤ heunSigma c γ 0)
    (ht₀ : 1 < t₀) (ht : 1 < t)
    (hsol : SolvesConfluentHeunODE c χ γ 0 ψ) :
    |ψ t| ≤ heunSDSPConst c χ γ 0 t₀ / Real.sqrt (t ^ 2 - 1) * |ψ 1| :=
  heun_sdsp_exterior_decay_c2 hc hΔ hσ ht₀ ht hsol

/-! ## Concrete Non-Vacuity Witnesses -/

/-- **Witness 1 (Concrete Non-Zero Gamow Strict Increase at `c = 4, χ = 20, γ = 0, κ = 0`, `Δ = -4 < 0`):**
For `ψ(t) = 1 + 2 (t - 1)` (`ψ(1) = 1`, `ψ'(1) = 2`, satisfying `2 ψ'(1) + Δ ψ(1) = 0`),
certifies `∃ δ > 0, ∀ t ∈ (1, 1 + δ), |ψ(1)| < |ψ(t)|`. -/
example : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (1 : ℝ) (1 + δ), |(1 + 2 * ((1 : ℝ) - 1))| < |1 + 2 * (t - 1)| :=
  heun_gamow_strict_increase_of_regularity (c := 4) (χ := 20) (γ := 0) (κ := 0) (ψ'1 := 2)
    (ψ := fun t => 1 + 2 * (t - 1))
    (by unfold heunDelta; norm_num) (by norm_num)
    (by
      have h : HasDerivAt (fun t : ℝ => 1 + 2 * (t - 1)) 2 1 := by
        have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 1 := (hasDerivAt_id' (1 : ℝ)).sub_const 1
        simpa using (h1.const_mul 2).const_add 1
      exact h.hasDerivWithinAt)
    (by unfold heunDelta; norm_num)

/-- **Witness 2 (End-to-End `C²` 1D PSWF Type-Level Satisfiability at `c = 2, s = 1, t = 2`):**
Certifies `dual_sonin_polya_exterior_decay_c2` on the trivial `C²([1, ∞))` solution `ψ ≡ 0`. -/
example : |(0 : ℝ)| ≤ (2116 : ℝ) / 1000 / 2 * |(0 : ℝ)| := by
  have hsol : SolvesConfluentHeunODE 2 (2 ^ 2 * 1) 0 0 (fun _ => 0) := by
    refine ⟨contDiffOn_const, fun t _ => ?_⟩
    simp
  exact (dual_sonin_polya_exterior_decay_c2 (c := 2) (s := 1) (t := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsol).2 (by norm_num) (by norm_num)

end SplitDualSoninPolya
