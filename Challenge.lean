module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.PosDef

public section

/-!
# Split-Potential Dual Sonin–Pólya Theory: Prolate Spheroidal, Confluent Heun & Commutativity-Free Matrix Systems (`Challenge.lean`)

Four self-contained flagship theorems stated **directly in raw Mathlib primitives**
(`ContDiffOn`, `derivWithin`, `HasDerivAt`, `Matrix.PosDef`, `Matrix.PosSemidef`,
`Matrix.IsHermitian`, `Matrix.det`, `Real.sqrt`, `Real.exp`, `Real.rpow`, `Complex.exp`,
`Filter.Tendsto`) with **zero custom definitions** in the statement surface.

## Modeling Conventions

- **One-sided derivatives on `[1, ∞)`:** In Declarations 1–2, `ContDiffOn ℝ 2 ψ (Set.Ici 1)` and
  `derivWithin _ (Set.Ici 1)` formalize `C²([1, ∞))` solutions. On the open interior `(1, ∞)`,
  `derivWithin` agrees identically with classical `deriv`; at the regular singular endpoint `1`,
  it captures the right-hand derivative without requiring an artificial extension past `1`.
- **Hermitian quadratic forms, determinants, and Euclidean `ℓ²` norms:** For Hermitian
  `M : Matrix m m ℂ` and `v : m → ℂ`, `star v ⬝ᵥ M *ᵥ v` is real, and for positive-definite
  Hermitian `G`, `G.det` is positive real; taking `.re` in Declarations 3–4 is exact. In
  Declaration 4, `(star u ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ u).re` equals the squared Euclidean norm
  `∑ i, ‖u i‖^2` on `ℂⁿ` (avoiding Mathlib's default `ℓ^∞` sup norm on `n → ℂ`).
- **Exact rational constant `2116 / 1000`:** Declaration 1 states the uniform `1/t` 1D PSWF
  decay constant as the exact rational `(2116 : ℝ) / 1000` (the worst-case Split-DSP value at
  `(c, χ, t) = (2, 0, 2)` is `2.11537458... < 2.116`).

## Sources

- Y. Sun, *Split-Potential Dual Sonin–Pólya Theory, Matrix Canonical Systems, General Heun
  Uniformization, and Two-Sided Shifted Langer–`I₀` Gamow Tunneling Bounds*,
  Zenodo Preprint (`v1.0.0`, 6 December 2026), `doi:10.5281/zenodo.24867612`
  (Concept DOI `10.5281/zenodo.24867611`).
-/

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Set Filter Topology

namespace SplitDualSoninPolya.Headline

/-- **Theorem 1 (Uniform 1D Prolate Spheroidal Wave Function Exterior Decay — Split-DSP `2.116 / t` & Elementary Liouville–Green):**
For any `c ≥ 2`, `0 ≤ χ ≤ c^2`, `t ≥ 2`, and any `C²([1, ∞))` solution `ψ` of the prolate
spheroidal ODE `(x^2 - 1) ψ'' + 2 x ψ' + (c^2 x^2 - χ) ψ = 0` on `[1, ∞)`, both:
(i) `|ψ(t)| ≤ (2116 / 1000 / t) * |ψ(1)|` (uniform Split-Potential Dual Sonin–Pólya bound), and
(ii) `|ψ(t)| ≤ 2 * (1 + 2 / (3 * c)) * exp(25 / (243 * c)) / t * |ψ(1)|`
(independent Airy-free elementary Liouville–Green bound). -/
theorem elementary_pswf_exterior_decay {c χ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 2 ≤ c) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ c ^ 2) (ht : 2 ≤ t)
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ)))
    (hode : ∀ x ∈ Set.Ici (1 : ℝ),
      (x ^ 2 - 1) * derivWithin (derivWithin ψ (Set.Ici 1)) (Set.Ici 1) x +
        2 * x * derivWithin ψ (Set.Ici 1) x + (c ^ 2 * x ^ 2 - χ) * ψ x = 0) :
    |ψ t| ≤ (2116 : ℝ) / 1000 / t * |ψ 1| ∧
      |ψ t| ≤ 2 * (1 + 2 / (3 * c)) * Real.exp (25 / (243 * c)) / t * |ψ 1| := by
  sorry

/-- **Theorem 2 (Four-Parameter Confluent Heun-Type Universal Turning-Point Ceilings — Double `O(c^{-1/3})` & Simple `O(c^{-1/2})`):**
For any `c ≥ 2`, `γ ≤ 0`, `κ ≥ 0` with dimensionless margin
`σ = 1 - (-γ) / (2 c^2) - κ / c^2 ≥ 0`, critical turning-point eigenvalue `χ = c^2 + γ + κ`
(`Δ = Q(1) = 0`), and any `C²([1, ∞))` solution `ψ` of the four-parameter confluent Heun-type ODE
`((x^2 - 1) ψ')' + (c^2 x^2 + γ x - (c^2 + γ + κ) + κ / x^2) ψ = 0` on `[1, ∞)`
(which is the standard confluent Heun equation when `κ = 0`, reduces to a standard confluent
Heun equation in `u = x^2` when `γ = 0`, and forms a three-finite-regular-singular-point
confluent Heun-type extension with regular singular points at `x = -1, 0, 1` plus `∞` when
both `γ < 0` and `κ > 0`):
for every `t > 1`,
(i) `|ψ(t)| ≤ 3 c^{-1/3} / √(t^2 - 1) * |ψ(1)|` (coalescing double turning-point ceiling), and
(ii) whenever `σ > 0`, `|ψ(t)| ≤ (2 / √(σ c)) / √(t^2 - 1) * |ψ(1)|`
(simple turning-point ceiling). -/
theorem elementary_confluent_heun_tp_ceilings {c γ κ t : ℝ} {ψ : ℝ → ℝ}
    (hc : 2 ≤ c) (hγ : γ ≤ 0) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ 1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2) (ht : 1 < t)
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ)))
    (hode : ∀ x ∈ Set.Ici (1 : ℝ),
      (x ^ 2 - 1) * derivWithin (derivWithin ψ (Set.Ici 1)) (Set.Ici 1) x +
        2 * x * derivWithin ψ (Set.Ici 1) x +
        (c ^ 2 * x ^ 2 + γ * x - (c ^ 2 + γ + κ) + κ / x ^ 2) * ψ x = 0) :
    |ψ t| ≤ 3 * c ^ (-(1 : ℝ) / 3) / Real.sqrt (t ^ 2 - 1) * |ψ 1| ∧
      (0 < 1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2 →
        |ψ t| ≤ (2 / Real.sqrt ((1 - (-γ) / (2 * c ^ 2) - κ / c ^ 2) * c)) /
          Real.sqrt (t ^ 2 - 1) * |ψ 1|) := by
  sorry

/-- **Theorem 3 (Commutativity-Free Matrix Canonical Determinant Split-DSP):**
For any finite-dimensional `m × m` canonical Hamiltonian system `J y' = -(H₋ + H₊) y`
with skew-Hermitian `J` (`Jᴴ = -J`) on `[t₀, t]` (`t₀ ≤ t`), entrywise differentiable Hermitian
curves `H₋, H₊` satisfying `H₋' ⪯ 0 ⪯ H₊'`, constant floor `Λ₋` with `H₋ ⪰ Λ₋` and
`H₊ + Λ₋ ≻ 0` on `[t₀, t]` — with **zero commutativity assumptions** among `J, H₋, H₊, H₋', H₊', Λ₋` —
the determinant-weighted energy obeys
`(det(H₊(t₀) + Λ₋).re / det(H₊(t) + Λ₋).re) * Re(y(t)ᴴ (H₋(t) + H₊(t)) y(t)) ≤ Re(y(t₀)ᴴ (H₋(t₀) + H₊(t₀)) y(t₀))`. -/
theorem elementary_matrix_canonical_det_sdsp
    {m : Type*} [Fintype m] [DecidableEq m]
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
    (((Hp t₀ + Λm).det).re / ((Hp t + Λm).det).re) * (star (y t) ⬝ᵥ (Hm t + Hp t) *ᵥ y t).re ≤
      (star (y t₀) ⬝ᵥ (Hm t₀ + Hp t₀) *ᵥ y t₀).re := by
  sorry

/-- **Theorem 4 (Commutativity-Free Matrix Schrödinger Jost Scattering Determinant Bound):**
For any `n`-channel matrix Schrödinger equation `-w'' + (V_att + V_rep) w = k² w` (`k > 0`) on
`[x₀, ∞)` with entrywise differentiable potentials satisfying `V_att ⪯ 0`, `V_att' ⪰ 0`,
`V_rep' ⪯ 0`, `k² I - V_rep ≻ 0` (with **zero commutativity assumptions** between `V_att` and
`V_rep`), decaying potentials `V_att(s) → 0` and `V_rep(s) → 0`, and textbook Jost vector
asymptotics `w(s) - exp(i k s) v → 0` and `w'(s) - i k exp(i k s) v → 0` as `s → +∞`, every
`x ≥ x₀` satisfies the Euclidean norm bound
`‖w(x)‖₂² ≤ (2 k^{2n} / det(k² I - V_rep(x)).re) * ‖v‖₂²`. -/
theorem elementary_matrix_schrodinger_jost_det_bound
    {n : Type*} [Fintype n] [DecidableEq n]
    {Vatt Vatt' Vrep Vrep' : ℝ → Matrix n n ℂ} {w w' : ℝ → n → ℂ} {v : n → ℂ} {k x₀ x : ℝ}
    (hk : 0 < k) (hx : x₀ ≤ x)
    (hVatt_neg : ∀ s ∈ Set.Ici x₀, (-(Vatt s)).PosSemidef)
    (hVatt'_ge : ∀ s ∈ Set.Ici x₀, (Vatt' s).PosSemidef)
    (hVrep'_le : ∀ s ∈ Set.Ici x₀, (-(Vrep' s)).PosSemidef)
    (hGrep_pd : ∀ s ∈ Set.Ici x₀, ((k ^ 2) • (1 : Matrix n n ℂ) - Vrep s).PosDef)
    (hVatt_d : ∀ s ∈ Set.Ici x₀, ∀ i j, HasDerivAt (fun u => Vatt u i j) (Vatt' s i j) s)
    (hVrep_d : ∀ s ∈ Set.Ici x₀, ∀ i j, HasDerivAt (fun u => Vrep u i j) (Vrep' s i j) s)
    (hVatt_lim : ∀ i j : n, Tendsto (fun s : ℝ => Vatt s i j) atTop (𝓝 0))
    (hVrep_lim : ∀ i j : n, Tendsto (fun s : ℝ => Vrep s i j) atTop (𝓝 0))
    (hw_d : ∀ s ∈ Set.Ici x₀, ∀ i, HasDerivAt (fun u => w u i) (w' s i) s)
    (hw'_d : ∀ s ∈ Set.Ici x₀, ∀ i,
      HasDerivAt (fun u => w' u i)
        ((-(((k ^ 2) • (1 : Matrix n n ℂ) - Vatt s - Vrep s) *ᵥ w s)) i) s)
    (hw_jost : ∀ i : n, Tendsto (fun s : ℝ =>
      w s i - Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) * v i) atTop (𝓝 0))
    (hw'_jost : ∀ i : n, Tendsto (fun s : ℝ =>
      w' s i - Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) * v i)
      atTop (𝓝 0)) :
    (star (w x) ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ w x).re ≤
      2 * k ^ (2 * Fintype.card n) / ((((k ^ 2) • (1 : Matrix n n ℂ) - Vrep x).det).re) *
        (star v ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ v).re := by
  sorry

end SplitDualSoninPolya.Headline
