module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import SplitDualSoninPolya.Core.SplitDualSoninPolya
public import SplitDualSoninPolya.Defs

@[expose] public section

/-!
# Matrix & Canonical-System Split-Potential Dual Sonin–Pólya

Establishes the algebraic, matrix-analytic, and calculus core of noncommutative matrix Split-DSP:

1. **Part 1 (Theorem 1.1 — Exact 4-Line Commutator Obstruction for Local Operator-Weighted Lyapunov Forms):**
   - `lyapunovD`: exact block dissipation matrix `𝒟(t)` for `y^* M(t) y` along `w'' + P(t) w = 0`.
   - `lyapunov_quad_deriv`: exact derivative identity `(yᴴ M y)' = yᴴ 𝒟(t) y`.
   - `local_lyapunov_commutator_obstruction`: for `P.PosDef`, Hermitian `Q, R`, and `M' = 0`,
     `(-𝒟).PosSemidef ↔ S + Sᴴ = 0 ∧ Q = P * R ∧ P * R = R * P ∧ P * S = S * P`.
   - `naive_symmetrized_offdiag_obstruction`: for the symmetrized local weight `Q = (P R + R P)/2`,
     `S = 0`, non-commutativity `P R ≠ R P` forces `¬ (-𝒟).PosSemidef`.

2. **Part 2 (Universal PSD Trace Dominance & Congruence):**
   - `posSemidef_le_trace_smul_one`: for all `B.PosSemidef`, `((B.trace).re • 1 - B).PosSemidef`
     (i.e. `B ⪯ Tr(B) I`, zero commutativity).
   - `posSemidef_congruence_trace_bound`: for `G.PosDef` and `H.PosSemidef`,
     `0 ≤ ((G⁻¹ * H).trace).re` and `(((G⁻¹ * H).trace).re • G - H).PosSemidef`
     (i.e. `H ⪯ Tr(G⁻¹ H) G`).

3. **Part 3 (Theorems 1.2 & 1.3a — Canonical-System Primal–Dual Split-DSP & Weighted Matrix SL):**
   - `canonical_primal_split_dsp_deriv`: for `J y' = -H y` (`Jᴴ = -J`, `H = H₋ + H₊` Hermitian),
     any positive scalar weight `ω` with `ω' = -τ ω` (`τ ≥ 0`), `H₋' ⪯ 0`, `H₊' ⪯ τ G₊`, `H₋ ⪰ Λ₋`
     yields `(ω · Re(yᴴ H y))' ≤ 0` (covering both `ω = det G₊(t₀) / det G₊(t)` and dimension-free
     envelopes `ω = α(t₀) / α(t)`).
   - `canonical_dual_split_dsp_deriv`: for `H.PosDef`, `H₊' ⪰ 0`, `-H₋' ⪯ τ G₋`, `H₊ ⪰ Λ₊`,
     yields `(ω · Re(yᴴ Jᴴ H⁻¹ J y))' ≤ 0`, eliminating the `∏_{j=2}^n μ_j(t)` confining penalty.
   - `weighted_sl_canonical_embedding`: embeds `(A w')' + P w = 0` via `J = [[0, I], [-I, 0]]`,
     `H = diag(P, A⁻¹)` and verifies primal/dual energy identities.
   - `matrix_sdsp_amplitude_bound_primal`, `matrix_sdsp_amplitude_bound_dual`, and
     `matrix_sdsp_recovers_scalar_f033` (exact `n = 1` recovery of `SplitDualSoninPolya.splitEnergy`).

4. **Part 4 (Theorem 1.3b/c — Dimension-Free Matrix Confluent Heun & Matrix Schrödinger Envelopes):**
   - `matrix_heun_envelope_loewner_ineq`: exact zero-commutativity factorization proving
     `α'(t) G₊(t) - α(t) P₊'(t) ⪰ 0` for `α(t) = 1 - 2 β_Γ / (t + 1) - β_K / t^2`.
   - `matrix_heun_double_tp_envelope_ineq`: exact anisotropic non-commuting double-TP envelope
     `α₀(t) = (t - 1) / (t + 1)` under `Γ₋ / 2 + K₊ ⪯ C²`.
   - `complex_general_t0_quadratic_bound` & `matrix_Q0_eigenbasis_matching`: reduces matrix `Q(t₀)`
     matching directly to `SplitDualSoninPolya.general_t0_quadratic_bound`, plus
     `matrix_heun_simple_tp_ceiling` (`≤ 2 / √(σ c)`) and `matrix_heun_isotropic_double_tp_ceiling`
     (`≤ 3 c^{-1/3}` via `SplitDualSoninPolya.heun_double_tp_bound`).
   - `matrix_schrodinger_envelope_ineq`: exact cancellation `α'(x) G₊(x) - α(x) P₊'(x) = (-φ'(x)) (I - B) ⪰ 0`.
-/

open scoped Matrix BigOperators ComplexOrder

namespace SplitDualSoninPolya

/-! ## Helper Quadratic-Form & Matrix Calculus Lemmas -/

section Helpers

variable {n : Type*}

lemma star_sum_elim (a b : n → ℂ) :
    star (Sum.elim a b) = Sum.elim (star a) (star b) := by
  ext x
  cases x <;> rfl

lemma posSemidef_smul_real {c : ℝ} (hc : 0 ≤ c) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (c • A).PosSemidef := by
  have hceq : c • A = (c : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  rw [hceq]
  exact hA.smul (Complex.zero_le_real.mpr hc)

variable [Fintype n]

lemma quadFormRe_eq_sum (M : Matrix n n ℂ) (v : n → ℂ) :
    sdspQuadFormRe M v = ∑ i : n, ∑ j : n, (star (v i) * M i j * v j).re := by
  unfold sdspQuadFormRe
  simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, mul_assoc]
  rfl

lemma quadFormRe_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef) (v : n → ℂ) :
    0 ≤ sdspQuadFormRe M v := by
  simpa [sdspQuadFormRe] using hM.re_dotProduct_nonneg v

lemma quadFormRe_neg (M : Matrix n n ℂ) (v : n → ℂ) :
    sdspQuadFormRe (-M) v = -sdspQuadFormRe M v := by
  unfold sdspQuadFormRe
  simp [Matrix.neg_mulVec, dotProduct_neg]

lemma quadFormRe_add (A B : Matrix n n ℂ) (v : n → ℂ) :
    sdspQuadFormRe (A + B) v = sdspQuadFormRe A v + sdspQuadFormRe B v := by
  unfold sdspQuadFormRe
  simp [Matrix.add_mulVec, dotProduct_add]

lemma quadFormRe_sub (A B : Matrix n n ℂ) (v : n → ℂ) :
    sdspQuadFormRe (A - B) v = sdspQuadFormRe A v - sdspQuadFormRe B v := by
  unfold sdspQuadFormRe
  simp [Matrix.sub_mulVec, dotProduct_sub]

lemma quadFormRe_smul_real (c : ℝ) (M : Matrix n n ℂ) (v : n → ℂ) :
    sdspQuadFormRe (c • M) v = c * sdspQuadFormRe M v := by
  unfold sdspQuadFormRe
  have h1 : (c • M) *ᵥ v = (c : ℂ) • (M *ᵥ v) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Complex.real_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [h1, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma quadFormRe_one [DecidableEq n] (v : n → ℂ) :
    sdspQuadFormRe (1 : Matrix n n ℂ) v = ∑ i : n, ‖v i‖ ^ 2 := by
  unfold sdspQuadFormRe
  simp only [Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, star_mul_self_eq_norm_sq, Complex.ofReal_re]

lemma quadFormRe_one_nonneg [DecidableEq n] (v : n → ℂ) :
    0 ≤ sdspQuadFormRe (1 : Matrix n n ℂ) v := by
  rw [quadFormRe_one]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma star_dotProduct_conjTranspose_mulVec {m : Type*} [Fintype m]
    (A : Matrix m n ℂ) (u : m → ℂ) (v : n → ℂ) :
    star u ⬝ᵥ (A *ᵥ v) = star (Aᴴ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

lemma vecMul_dotProduct_mulVec {m : Type*} [Fintype m]
    (u : m → ℂ) (A B : Matrix m m ℂ) (v : m → ℂ) :
    (u ᵥ* A) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ ((A * B) *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]

lemma sum_elim_dotProduct_elim (a c : n → ℂ) (b d : n → ℂ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma conj_dotProduct_mulVec_eq (M : Matrix n n ℂ) (u v : n → ℂ) :
    star (star u ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ Mᴴ *ᵥ u := by
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Pi.star_apply, star_star,
    Finset.mul_sum, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma hasDerivAt_star_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => star (f s)) (star f') t := by
  have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hf
  exact h

lemma dotProduct_mulVec_deriv {M M' : ℝ → Matrix n n ℂ} {y y' : ℝ → n → ℂ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' t i j) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (y' t i) t) :
    HasDerivAt (fun s => sdspQuadFormRe (M s) (y s))
      ((star (y' t) ⬝ᵥ M t *ᵥ y t).re + (star (y t) ⬝ᵥ M' t *ᵥ y t).re +
        (star (y t) ⬝ᵥ M t *ᵥ y' t).re) t := by
  have hfun : (fun s => sdspQuadFormRe (M s) (y s)) =
      fun s => ∑ i : n, ∑ j : n, (star (y s i) * M s i j * y s j).re := by
    funext s
    exact quadFormRe_eq_sum (M s) (y s)
  rw [hfun]
  have hterm : ∀ i j : n,
      HasDerivAt (fun s => (star (y s i) * M s i j * y s j).re)
        ((star (y' t i) * M t i j * y t j).re +
          (star (y t i) * M' t i j * y t j).re +
          (star (y t i) * M t i j * y' t j).re) t := by
    intro i j
    have hstar : HasDerivAt (fun s => star (y s i)) (star (y' t i)) t :=
      hasDerivAt_star_complex (hy i)
    have hmul1 := hstar.mul (hM i j)
    have hmul2 := hmul1.mul (hy j)
    have hre : HasDerivAt (fun s => Complex.reCLM (star (y s i) * M s i j * y s j))
        (Complex.reCLM ((star (y' t i) * M t i j + star (y t i) * M' t i j) * y t j +
          star (y t i) * M t i j * y' t j)) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul2
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, add_mul, Complex.add_re]
  have hsum : HasDerivAt (fun s => ∑ i : n, ∑ j : n, (star (y s i) * M s i j * y s j).re)
      (∑ i : n, ∑ j : n, ((star (y' t i) * M t i j * y t j).re +
        (star (y t i) * M' t i j * y t j).re +
        (star (y t i) * M t i j * y' t j).re)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_add_distrib, dotProduct, Matrix.mulVec, Complex.re_sum,
    Finset.mul_sum, mul_assoc]
  rfl

end Helpers

/-! ## Part 1: Theorem 1.1 — Exact 4-Line Commutator Obstruction -/

section CommutatorObstruction

variable {n : Type*} [Fintype n]

lemma lyapunovD_isHermitian {P Q S R Q' S' R' : Matrix n n ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (hQ' : Q'.IsHermitian) (hR' : R'.IsHermitian) :
    (lyapunovD P Q S R Q' S' R').IsHermitian := by
  unfold lyapunovD Matrix.IsHermitian
  rw [Matrix.fromBlocks_conjTranspose]
  congr 1
  · simp [hQ'.eq, hP.eq, sub_eq_add_neg, add_comm, add_left_comm]
  · simp [hQ.eq, hP.eq, hR.eq, sub_eq_add_neg, add_assoc]
  · simp [hQ.eq, hP.eq, hR.eq, sub_eq_add_neg, add_assoc]
  · simp [hR'.eq, add_assoc, add_comm]

variable [DecidableEq n]

/-- Spectral positive-definite square root `G^{1/2}` of a `PosDef` matrix `G`. -/
noncomputable def posDefSqrt {G : Matrix n n ℂ} (hG : G.PosDef) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hG.1.eigenvectorUnitary
    (Matrix.diagonal (fun i => (Real.sqrt (hG.1.eigenvalues i) : ℂ)))

/-- Spectral inverse square root `G^{-1/2}` of a `PosDef` matrix `G`. -/
noncomputable def posDefInvSqrt {G : Matrix n n ℂ} (hG : G.PosDef) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hG.1.eigenvectorUnitary
    (Matrix.diagonal (fun i => ((Real.sqrt (hG.1.eigenvalues i) : ℂ))⁻¹))

lemma posDefSqrt_isHermitian {G : Matrix n n ℂ} (hG : G.PosDef) :
    (posDefSqrt hG).IsHermitian := by
  unfold posDefSqrt Matrix.IsHermitian
  rw [Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (fun i => (Real.sqrt (hG.1.eigenvalues i) : ℂ)))ᴴ =
      Matrix.diagonal (fun i => (Real.sqrt (hG.1.eigenvalues i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hdiag,
    show (star (hG.1.eigenvectorUnitary : Matrix n n ℂ))ᴴ =
      (hG.1.eigenvectorUnitary : Matrix n n ℂ) from star_star _,
    mul_assoc]
  simp only [Matrix.star_eq_conjTranspose]

lemma posDefInvSqrt_isHermitian {G : Matrix n n ℂ} (hG : G.PosDef) :
    (posDefInvSqrt hG).IsHermitian := by
  unfold posDefInvSqrt Matrix.IsHermitian
  rw [Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (fun i => ((Real.sqrt (hG.1.eigenvalues i) : ℂ))⁻¹))ᴴ =
      Matrix.diagonal (fun i => ((Real.sqrt (hG.1.eigenvalues i) : ℂ))⁻¹) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hdiag,
    show (star (hG.1.eigenvectorUnitary : Matrix n n ℂ))ᴴ =
      (hG.1.eigenvectorUnitary : Matrix n n ℂ) from star_star _,
    mul_assoc]
  simp only [Matrix.star_eq_conjTranspose]

lemma posDefSqrt_mul_self {G : Matrix n n ℂ} (hG : G.PosDef) :
    posDefSqrt hG * posDefSqrt hG = G := by
  unfold posDefSqrt
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have hsq : (fun i => (Real.sqrt (hG.1.eigenvalues i) : ℂ) * (Real.sqrt (hG.1.eigenvalues i) : ℂ)) =
      (RCLike.ofReal ∘ hG.1.eigenvalues) := by
    ext i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt (hG.eigenvalues_pos i))]
  rw [hsq, ← hG.1.spectral_theorem]

lemma posDefSqrt_mul_invSqrt {G : Matrix n n ℂ} (hG : G.PosDef) :
    posDefSqrt hG * posDefInvSqrt hG = 1 := by
  unfold posDefSqrt posDefInvSqrt
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have hone : (fun i => (Real.sqrt (hG.1.eigenvalues i) : ℂ) * ((Real.sqrt (hG.1.eigenvalues i) : ℂ))⁻¹) =
      fun _ => (1 : ℂ) := by
    ext i
    have hne : (Real.sqrt (hG.1.eigenvalues i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hG.eigenvalues_pos i)))
    exact mul_inv_cancel₀ hne
  rw [hone, Matrix.diagonal_one, map_one]

lemma posDefInvSqrt_mul_sqrt {G : Matrix n n ℂ} (hG : G.PosDef) :
    posDefInvSqrt hG * posDefSqrt hG = 1 := by
  unfold posDefSqrt posDefInvSqrt
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have hone : (fun i => ((Real.sqrt (hG.1.eigenvalues i) : ℂ))⁻¹ * (Real.sqrt (hG.1.eigenvalues i) : ℂ)) =
      fun _ => (1 : ℂ) := by
    ext i
    have hne : (Real.sqrt (hG.1.eigenvalues i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hG.eigenvalues_pos i)))
    exact inv_mul_cancel₀ hne
  rw [hone, Matrix.diagonal_one, map_one]

lemma posDefInvSqrt_mul_self {G : Matrix n n ℂ} (hG : G.PosDef) :
    posDefInvSqrt hG * posDefInvSqrt hG = G⁻¹ := by
  have hmul : (posDefInvSqrt hG * posDefInvSqrt hG) * G = 1 := by
    calc (posDefInvSqrt hG * posDefInvSqrt hG) * G
        = posDefInvSqrt hG * posDefInvSqrt hG * (posDefSqrt hG * posDefSqrt hG) := by
            rw [posDefSqrt_mul_self hG]
      _ = posDefInvSqrt hG * ((posDefInvSqrt hG * posDefSqrt hG) * posDefSqrt hG) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [posDefInvSqrt_mul_sqrt hG, Matrix.one_mul, posDefInvSqrt_mul_sqrt hG]
  exact (Matrix.inv_eq_left_inv hmul).symm

omit [DecidableEq n] in
/-- **Exact Lyapunov Dissipation Derivative Identity:**
For `w''(t) = -P(t) w(t)` (`P` Hermitian) and Hermitian `M(t) = [[Q, S], [Sᴴ, R]]`,
`(yᴴ M y)' = yᴴ 𝒟(t) y` where `y = Sum.elim w w'`. -/
theorem lyapunov_quad_deriv
    {P Q S R Q' S' R' : ℝ → Matrix n n ℂ} {w w' : ℝ → n → ℂ} {t : ℝ}
    (hP : (P t).IsHermitian)
    (hQ_d : ∀ i j, HasDerivAt (fun s => Q s i j) (Q' t i j) t)
    (hS_d : ∀ i j, HasDerivAt (fun s => S s i j) (S' t i j) t)
    (hR_d : ∀ i j, HasDerivAt (fun s => R s i j) (R' t i j) t)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (w' t i) t)
    (hw' : ∀ i, HasDerivAt (fun s => w' s i) (-(P t *ᵥ w t) i) t) :
    HasDerivAt (fun s => sdspQuadFormRe (lyapunovM (Q s) (S s) (R s)) (Sum.elim (w s) (w' s)))
      (sdspQuadFormRe (lyapunovD (P t) (Q t) (S t) (R t) (Q' t) (S' t) (R' t))
        (Sum.elim (w t) (w' t))) t := by
  let M : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => lyapunovM (Q s) (S s) (R s)
  let M' : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun s => lyapunovM (Q' s) (S' s) (R' s)
  let y : ℝ → (n ⊕ n) → ℂ := fun s => Sum.elim (w s) (w' s)
  let y' : ℝ → (n ⊕ n) → ℂ := fun s => Sum.elim (w' s) (-(P s *ᵥ w s))
  have hM_d : ∀ a b : n ⊕ n, HasDerivAt (fun s => M s a b) (M' t a b) t := by
    intro a b
    cases a with
    | inl i =>
      cases b with
      | inl j => simpa [M, M', lyapunovM] using hQ_d i j
      | inr j => simpa [M, M', lyapunovM] using hS_d i j
    | inr i =>
      cases b with
      | inl j =>
        simpa [M, M', lyapunovM, Matrix.conjTranspose_apply] using hasDerivAt_star_complex (hS_d j i)
      | inr j => simpa [M, M', lyapunovM] using hR_d i j
  have hy_d : ∀ a : n ⊕ n, HasDerivAt (fun s => y s a) (y' t a) t := by
    intro a
    cases a with
    | inl i => simpa [y, y'] using hw i
    | inr i => simpa [y, y'] using hw' i
  have hbase := dotProduct_mulVec_deriv (M := M) (M' := M') (y := y) (y' := y') hM_d hy_d
  refine hbase.congr_deriv ?_
  set u := w t
  set v := w' t
  have hPeq : (P t)ᴴ = P t := hP.eq
  have h_star_y' : star (y' t) = Sum.elim (star v) (-(star u ᵥ* P t)) := by
    ext a
    cases a with
    | inl i => rfl
    | inr i =>
      simp only [y', Sum.elim_inr, Pi.star_apply, Pi.neg_apply, star_neg]
      have hsm := congrFun (Matrix.star_mulVec (P t) u) i
      rw [hPeq] at hsm
      simpa [u] using congrArg Neg.neg hsm
  have h1 : star (y' t) ⬝ᵥ M t *ᵥ y t =
      star v ⬝ᵥ Q t *ᵥ u + star v ⬝ᵥ S t *ᵥ v -
        (star u ⬝ᵥ (P t * (S t)ᴴ) *ᵥ u + star u ⬝ᵥ (P t * R t) *ᵥ v) := by
    rw [h_star_y']
    simp only [M, y, lyapunovM, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sum_elim_dotProduct_elim, dotProduct_add, neg_dotProduct, vecMul_dotProduct_mulVec]
    ring
  have h2 : star (y t) ⬝ᵥ M' t *ᵥ y t =
      star u ⬝ᵥ Q' t *ᵥ u + star u ⬝ᵥ S' t *ᵥ v +
        star v ⬝ᵥ (S' t)ᴴ *ᵥ u + star v ⬝ᵥ R' t *ᵥ v := by
    simp only [M', y, lyapunovM, star_sum_elim, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, sum_elim_dotProduct_elim, dotProduct_add]
    ring
  have h3 : star (y t) ⬝ᵥ M t *ᵥ y' t =
      star u ⬝ᵥ Q t *ᵥ v - star u ⬝ᵥ (S t * P t) *ᵥ u +
        star v ⬝ᵥ (S t)ᴴ *ᵥ v - star v ⬝ᵥ (R t * P t) *ᵥ u := by
    simp only [M, y, y', lyapunovM, star_sum_elim, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, sum_elim_dotProduct_elim, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_neg, Matrix.mulVec_mulVec]
    ring
  have hRHS : star (y t) ⬝ᵥ lyapunovD (P t) (Q t) (S t) (R t) (Q' t) (S' t) (R' t) *ᵥ y t =
      star u ⬝ᵥ Q' t *ᵥ u - star u ⬝ᵥ (P t * (S t)ᴴ) *ᵥ u - star u ⬝ᵥ (S t * P t) *ᵥ u +
      star u ⬝ᵥ S' t *ᵥ v + star u ⬝ᵥ Q t *ᵥ v - star u ⬝ᵥ (P t * R t) *ᵥ v +
      star v ⬝ᵥ (S' t)ᴴ *ᵥ u + star v ⬝ᵥ Q t *ᵥ u - star v ⬝ᵥ (R t * P t) *ᵥ u +
      star v ⬝ᵥ R' t *ᵥ v + star v ⬝ᵥ S t *ᵥ v + star v ⬝ᵥ (S t)ᴴ *ᵥ v := by
    simp only [y, lyapunovD, star_sum_elim, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, sum_elim_dotProduct_elim, Matrix.add_mulVec, Matrix.sub_mulVec,
      dotProduct_add, dotProduct_sub]
    ring
  have htot :
      star (y' t) ⬝ᵥ M t *ᵥ y t + star (y t) ⬝ᵥ M' t *ᵥ y t + star (y t) ⬝ᵥ M t *ᵥ y' t =
        star (y t) ⬝ᵥ lyapunovD (P t) (Q t) (S t) (R t) (Q' t) (S' t) (R' t) *ᵥ y t := by
    rw [h1, h2, h3, hRHS]
    ring
  unfold sdspQuadFormRe
  have hre := congrArg Complex.re htot
  simpa [Complex.add_re] using hre

/-- **Theorem 1.1 (Exact 4-Line Commutator Obstruction for Local Operator-Weighted Lyapunov Forms):**
Whenever `M' = 0` and `P ≻ 0` (`P.PosDef`), `𝒟 = lyapunovD P Q S R 0 0 0 ⪯ 0` holds if and only if
`S + Sᴴ = 0`, `Q = P * R`, `[P, R] = 0`, and `[P, S] = 0`. -/
theorem local_lyapunov_commutator_obstruction
    {P Q S R : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.IsHermitian) (hR : R.IsHermitian) :
    (-(lyapunovD P Q S R 0 0 0)).PosSemidef ↔
      S + Sᴴ = 0 ∧ Q = P * R ∧ P * R = R * P ∧ P * S = S * P := by
  have hP_herm : P.IsHermitian := hP.isHermitian
  constructor
  · intro hnegD
    -- Line 1: extract (2,2) block -(S + Sᴴ) ⪰ 0 and (1,1) block P Sᴴ + S P ⪰ 0
    have h22 : (-(S + Sᴴ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · unfold Matrix.IsHermitian
        simp [add_comm]
      · have hv := hnegD.dotProduct_mulVec_nonneg (Sum.elim 0 v)
        have heq : star (Sum.elim (0 : n → ℂ) v) ⬝ᵥ
            (-(lyapunovD P Q S R 0 0 0)) *ᵥ Sum.elim 0 v =
            star v ⬝ᵥ (-(S + Sᴴ)) *ᵥ v := by
          simp only [lyapunovD, star_sum_elim, Matrix.neg_mulVec, dotProduct_neg,
            Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
            sum_elim_dotProduct_elim, Matrix.mulVec_zero, zero_add, star_zero, zero_dotProduct]
        rwa [heq] at hv
    have h11 : (P * Sᴴ + S * P).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun u => ?_⟩
      · unfold Matrix.IsHermitian
        simp [hP_herm.eq, add_comm]
      · have hu := hnegD.dotProduct_mulVec_nonneg (Sum.elim u 0)
        have heq : star (Sum.elim u (0 : n → ℂ)) ⬝ᵥ
            (-(lyapunovD P Q S R 0 0 0)) *ᵥ Sum.elim u 0 =
            star u ⬝ᵥ (P * Sᴴ + S * P) *ᵥ u := by
          simp only [lyapunovD, star_sum_elim, Matrix.neg_mulVec, dotProduct_neg,
            Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
            sum_elim_dotProduct_elim, Matrix.mulVec_zero, add_zero, star_zero, zero_dotProduct,
            zero_sub, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
          ring
        rwa [heq] at hu
    -- Line 2: trace congruence by P^{-1/2} forces Tr(S + Sᴴ) = 0, hence S + Sᴴ = 0
    have htr_nonneg : 0 ≤ (S + Sᴴ).trace := by
      set K := posDefInvSqrt hP
      have hKh : Kᴴ = K := (posDefInvSqrt_isHermitian hP).eq
      have hK_psd : (Kᴴ * (P * Sᴴ + S * P) * K).PosSemidef := h11.conjTranspose_mul_mul_same K
      have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr (ne_of_gt hP.det_pos)
      have htr_eq : (Kᴴ * (P * Sᴴ + S * P) * K).trace = (S + Sᴴ).trace := by
        rw [hKh, Matrix.trace_mul_cycle, posDefInvSqrt_mul_self hP, Matrix.mul_add,
          ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mul,
          Matrix.trace_add, Matrix.trace_mul_comm P⁻¹ (S * P), Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hP_unit, Matrix.mul_one, add_comm, Matrix.trace_add]
      rw [← htr_eq]
      exact hK_psd.trace_nonneg
    have htr_neg_nonneg : 0 ≤ (-(S + Sᴴ)).trace := h22.trace_nonneg
    have htr_zero : (-(S + Sᴴ)).trace = 0 := by
      rw [Matrix.trace_neg] at htr_neg_nonneg ⊢
      exact le_antisymm (neg_nonpos.mpr htr_nonneg) htr_neg_nonneg
    have hS_skew : S + Sᴴ = 0 := neg_eq_zero.mp (h22.trace_eq_zero_iff.mp htr_zero)
    have hSh : Sᴴ = -S := eq_neg_of_add_eq_zero_right hS_skew
    -- Line 3: zero (2,2) block in PSD block matrix forces off-diagonal Q - P R = 0
    have hQPR : Q = P * R := by
      have hD12_zero : Q - P * R = 0 := by
        have hre0 : ∀ u v : n → ℂ, (star u ⬝ᵥ (Q - P * R) *ᵥ v).re = 0 := by
          intro u v
          have hlin : ∀ t : ℝ, 0 ≤ sdspQuadFormRe (P * Sᴴ + S * P) u -
              2 * t * (star u ⬝ᵥ (Q - P * R) *ᵥ v).re := by
            intro t
            have hq := hnegD.re_dotProduct_nonneg (Sum.elim u ((t : ℂ) • v))
            have hD12_star : (Q - P * R)ᴴ = Q - R * P := by
              rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hQ.eq, hR.eq, hP_herm.eq]
            have hterm_sym :
                (star ((t : ℂ) • v) ⬝ᵥ (Q - R * P) *ᵥ u).re =
                  (star u ⬝ᵥ (Q - P * R) *ᵥ ((t : ℂ) • v)).re := by
              have hconj := conj_dotProduct_mulVec_eq (Q - P * R) u ((t : ℂ) • v)
              rw [hD12_star] at hconj
              rw [← hconj]
              exact Complex.conj_re _
            have hS0 : (0 + S + Sᴴ : Matrix n n ℂ) = 0 := by rw [zero_add, hS_skew]
            have h11rew : (0 - P * Sᴴ - S * P : Matrix n n ℂ) = -(P * Sᴴ + S * P) := by
              ext i j; simp; ring
            have h12rew : (0 + Q - P * R : Matrix n n ℂ) = Q - P * R := by ext i j; simp
            have h21rew : ((0 : Matrix n n ℂ)ᴴ + Q - R * P) = Q - R * P := by
              rw [Matrix.conjTranspose_zero, zero_add]
            have hsmul : (star u ⬝ᵥ (Q - P * R) *ᵥ ((t : ℂ) • v)).re =
                t * (star u ⬝ᵥ (Q - P * R) *ᵥ v).re := by
              rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im]
              ring
            have hexp :
                RCLike.re (star (Sum.elim u ((t : ℂ) • v)) ⬝ᵥ (-(lyapunovD P Q S R 0 0 0)) *ᵥ
                  Sum.elim u ((t : ℂ) • v)) =
                sdspQuadFormRe (P * Sᴴ + S * P) u - 2 * t * (star u ⬝ᵥ (Q - P * R) *ᵥ v).re := by
              change (star (Sum.elim u ((t : ℂ) • v)) ⬝ᵥ (-(lyapunovD P Q S R 0 0 0)) *ᵥ
                  Sum.elim u ((t : ℂ) • v)).re = _
              rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
              unfold lyapunovD
              rw [hS0, h11rew, h12rew, h21rew, star_sum_elim, Matrix.fromBlocks_mulVec,
                Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_dotProduct_elim]
              simp only [Matrix.zero_mulVec, add_zero, dotProduct_add, Matrix.neg_mulVec,
                dotProduct_neg, Complex.add_re, Complex.neg_re]
              rw [hterm_sym, hsmul]
              unfold sdspQuadFormRe
              ring
            linarith
          by_contra hne
          set a := sdspQuadFormRe (P * Sᴴ + S * P) u
          set b := (star u ⬝ᵥ (Q - P * R) *ᵥ v).re
          have hpos := hlin ((a + 1) / (2 * b))
          have hcalc : a - 2 * ((a + 1) / (2 * b)) * b = -1 := by
            field_simp [hne]
            ring
          linarith
        ext i j
        apply Complex.ext
        · have h := hre0 (Pi.single i 1) (Pi.single j 1)
          have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Q - P * R) *ᵥ Pi.single j 1 = (Q - P * R) i j := by
            simp [Matrix.mulVec_single]
          rw [hval] at h
          simpa using h
        · have h := hre0 (Pi.single i 1) (Pi.single j Complex.I)
          have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Q - P * R) *ᵥ Pi.single j Complex.I =
              (Q - P * R) i j * Complex.I := by
            simp [Matrix.mulVec_single, mul_comm]
          rw [hval, Complex.mul_re, Complex.I_re, Complex.I_im] at h
          simpa using (show ((Q - P * R) i j).im = 0 by linarith)
      exact sub_eq_zero.mp hD12_zero
    -- Line 4: Hermitian symmetry gives [P, R] = 0; traceless PSD -(P S - S P) gives [P, S] = 0
    have hPR : P * R = R * P := by
      calc P * R = Q := hQPR.symm
        _ = Qᴴ := hQ.eq.symm
        _ = (P * R)ᴴ := by rw [hQPR]
        _ = Rᴴ * Pᴴ := Matrix.conjTranspose_mul P R
        _ = R * P := by rw [hR.eq, hP_herm.eq]
    have hPS : P * S = S * P := by
      have hcomm_eq : P * Sᴴ + S * P = -(P * S - S * P) := by
        rw [hSh, Matrix.mul_neg]
        ext i j; simp; ring
      rw [hcomm_eq] at h11
      have htr : (-(P * S - S * P)).trace = 0 := by
        rw [Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, neg_zero]
      have hzero := h11.trace_eq_zero_iff.mp htr
      exact sub_eq_zero.mp (neg_eq_zero.mp hzero)
    exact ⟨hS_skew, hQPR, hPR, hPS⟩
  · rintro ⟨hS_skew, hQPR, hPR, hPS⟩
    have hSh : Sᴴ = -S := eq_neg_of_add_eq_zero_right hS_skew
    have hD_zero : lyapunovD P Q S R 0 0 0 = 0 := by
      unfold lyapunovD
      have h11 : (0 - P * Sᴴ - S * P : Matrix n n ℂ) = 0 := by
        rw [hSh, Matrix.mul_neg, zero_sub, neg_neg, hPS, sub_self]
      have h12 : (0 + Q - P * R : Matrix n n ℂ) = 0 := by rw [zero_add, hQPR, sub_self]
      have h21 : ((0 : Matrix n n ℂ)ᴴ + Q - R * P) = 0 := by
        rw [Matrix.conjTranspose_zero, zero_add, hQPR, hPR, sub_self]
      have h22 : (0 + S + Sᴴ : Matrix n n ℂ) = 0 := by rw [zero_add, hS_skew]
      rw [h11, h12, h21, h22]
      exact Matrix.fromBlocks_zero
    rw [hD_zero, neg_zero]
    exact Matrix.PosSemidef.zero

/-- **Corollary (Failure of Symmetrized Local Weight):**
If `Q = (1/2) (P R + R P)` and `S = 0` with `P.PosDef`, `R.IsHermitian`, and `P R ≠ R P`,
then `-(lyapunovD P Q 0 R 0 0 0)` is NEVER positive semidefinite. -/
theorem naive_symmetrized_offdiag_obstruction
    {P R : Matrix n n ℂ} (hP : P.PosDef) (hR : R.IsHermitian) (hnc : P * R ≠ R * P) :
    let Q : Matrix n n ℂ := ((1 / 2 : ℝ) • (P * R + R * P))
    ¬ (-(lyapunovD P Q 0 R 0 0 0)).PosSemidef := by
  intro Q hpsd
  have hQ : Q.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [Q, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hP.isHermitian.eq, hR.eq, star_trivial, add_comm]
  have ⟨_, _, hPR, _⟩ := (local_lyapunov_commutator_obstruction hP hQ hR).mp hpsd
  exact hnc hPR

end CommutatorObstruction

/-! ## Part 2: Universal PSD Trace Dominance & Congruence -/

section PSDTraceDominance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Universal PSD Trace Dominance (`B ⪯ Tr(B) I`):**
For every positive semidefinite Hermitian matrix `B : Matrix n n ℂ`, `(Tr(B).re • 1 - B).PosSemidef`. -/
theorem posSemidef_le_trace_smul_one {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    ((B.trace).re • (1 : Matrix n n ℂ) - B).PosSemidef := by
  have htr : (B.trace).re = ∑ i : n, hB.1.eigenvalues i := by
    have := hB.1.trace_eq_sum_eigenvalues
    simpa [Complex.re_sum] using congrArg Complex.re this
  have hdiag_psd :
      (Matrix.diagonal (fun i : n => (((B.trace).re - hB.1.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real, htr]
    have hle : hB.1.eigenvalues i ≤ ∑ j : n, hB.1.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hB.eigenvalues_nonneg j) (Finset.mem_univ i)
    linarith
  have hconj :
      (Unitary.conjStarAlgAut ℂ _ hB.1.eigenvectorUnitary
        (Matrix.diagonal (fun i : n => (((B.trace).re - hB.1.eigenvalues i : ℝ) : ℂ)))).PosSemidef := by
    rw [Unitary.conjStarAlgAut_apply]
    exact hdiag_psd.mul_mul_conjTranspose_same _
  have heq :
      Unitary.conjStarAlgAut ℂ _ hB.1.eigenvectorUnitary
        (Matrix.diagonal (fun i : n => (((B.trace).re - hB.1.eigenvalues i : ℝ) : ℂ))) =
      (B.trace).re • (1 : Matrix n n ℂ) - B := by
    have hsplit :
        Matrix.diagonal (fun i : n => (((B.trace).re - hB.1.eigenvalues i : ℝ) : ℂ)) =
          ((B.trace).re : ℂ) • (1 : Matrix n n ℂ) -
            Matrix.diagonal (RCLike.ofReal ∘ hB.1.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Complex.ofReal_sub]
      · simp [hij]
    rw [hsplit, map_sub, map_smul, map_one, ← hB.1.spectral_theorem]
    congr 1
  rwa [heq] at hconj

/-- **Universal PSD Congruence Trace Bound (`H ⪯ Tr(G⁻¹ H) G`):**
For every `G.PosDef` and `H.PosSemidef`, `τ := (Tr(G⁻¹ H)).re ≥ 0` and `(τ • G - H).PosSemidef`
with ZERO commutativity assumed between `G` and `H`. -/
theorem posSemidef_congruence_trace_bound {G H : Matrix n n ℂ}
    (hG : G.PosDef) (hH : H.PosSemidef) :
    let τ : ℝ := ((G⁻¹ * H).trace).re
    0 ≤ τ ∧ (τ • G - H).PosSemidef := by
  intro τ
  set S := posDefSqrt hG
  set K := posDefInvSqrt hG
  have hSh : Sᴴ = S := (posDefSqrt_isHermitian hG).eq
  have hKh : Kᴴ = K := (posDefInvSqrt_isHermitian hG).eq
  set B : Matrix n n ℂ := K * H * K
  have hB_psd : B.PosSemidef := by
    have : B = Kᴴ * H * K := by rw [hKh]
    rw [this]
    exact hH.conjTranspose_mul_mul_same K
  have hB_tr : B.trace = (G⁻¹ * H).trace := by
    calc (K * H * K).trace = (K * K * H).trace := by rw [Matrix.trace_mul_cycle]
      _ = (G⁻¹ * H).trace := by rw [posDefInvSqrt_mul_self hG]
  have hτ_nn : 0 ≤ τ := by
    have hnn := hB_psd.trace_nonneg
    rw [hB_tr] at hnn
    exact (Complex.le_def.mp hnn).1
  have hdom : (τ • (1 : Matrix n n ℂ) - B).PosSemidef := by
    simpa [τ, hB_tr] using posSemidef_le_trace_smul_one hB_psd
  have hcong : (Sᴴ * (τ • (1 : Matrix n n ℂ) - B) * S).PosSemidef :=
    hdom.conjTranspose_mul_mul_same S
  have heq : Sᴴ * (τ • (1 : Matrix n n ℂ) - B) * S = τ • G - H := by
    rw [hSh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      posDefSqrt_mul_self hG]
    refine congrArg (τ • G - ·) ?_
    calc S * (K * H * K) * S = (S * K) * H * (K * S) := by simp [Matrix.mul_assoc]
      _ = 1 * H * 1 := by rw [posDefSqrt_mul_invSqrt hG, posDefInvSqrt_mul_sqrt hG]
      _ = H := by simp
  rw [heq] at hcong
  exact ⟨hτ_nn, hcong⟩

end PSDTraceDominance

/-! ## Part 3: Canonical-System Primal–Dual Split-DSP & Weighted Matrix SL -/

section CanonicalAndWeightedSL

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- **Canonical Primal Energy Derivative (`J y' = -H y`, `Jᴴ = -J`, `Hᴴ = H`):**
`(Re(yᴴ H y))' = Re(yᴴ H' y)`. -/
theorem canonical_primal_energy_deriv
    {J : Matrix m m ℂ} {H H' : ℝ → Matrix m m ℂ} {y y' : ℝ → m → ℂ} {t : ℝ}
    (hJ : Jᴴ = -J) (hH_herm : (H t).IsHermitian)
    (hH_d : ∀ i j, HasDerivAt (fun s => H s i j) (H' t i j) t)
    (hy_d : ∀ i, HasDerivAt (fun s => y s i) (y' t i) t)
    (hode : J *ᵥ y' t = -(H t *ᵥ y t)) :
    HasDerivAt (fun s => sdspQuadFormRe (H s) (y s)) (sdspQuadFormRe (H' t) (y t)) t := by
  have hbase := dotProduct_mulVec_deriv (M := H) (M' := H') (y := y) (y' := y') hH_d hy_d
  refine hbase.congr_deriv ?_
  have hHy : H t *ᵥ y t = -(J *ᵥ y' t) := by rw [hode, neg_neg]
  have h1 : star (y' t) ⬝ᵥ H t *ᵥ y t = -(star (y' t) ⬝ᵥ J *ᵥ y' t) := by
    rw [hHy, dotProduct_neg]
  have h2 : star (y t) ⬝ᵥ H t *ᵥ y' t = star (y' t) ⬝ᵥ J *ᵥ y' t := by
    have hstar : star (H t *ᵥ y t) = -(star (y' t) ᵥ* Jᴴ) := by
      rw [hHy, star_neg, Matrix.star_mulVec]
    have hstep1 : star (y t) ⬝ᵥ H t *ᵥ y' t = star (H t *ᵥ y t) ⬝ᵥ y' t := by
      rw [Matrix.star_mulVec, hH_herm.eq, Matrix.dotProduct_mulVec]
    rw [hstep1, hstar, hJ, Matrix.vecMul_neg, neg_neg, Matrix.dotProduct_mulVec]
  rw [h1, h2, Complex.neg_re]
  unfold sdspQuadFormRe
  ring

omit [DecidableEq m] in
/-- **Theorem 1.3a (Primal Canonical-System Split-DSP — Covers Both Determinant & Envelope Weights):**
For `J y' = -H y` (`Jᴴ = -J`), `H = H₋ + H₊`, `H₋' ⪯ 0`, `H₋ ⪰ Λ₋`, `G₊ = H₊ + Λ₋`, and ANY scalar
weight `ω > 0` with `ω' = -τ ω`, `τ ≥ 0`, and `H₊' ⪯ τ G₊`, the weighted primal energy
`ℳ(s) = ω(s) Re(y(s)ᴴ H(s) y(s))` satisfies `ℳ'(t) ≤ 0`. -/
theorem canonical_primal_split_dsp_deriv
    {J Λm : Matrix m m ℂ} {Hm Hp Hm' Hp' : ℝ → Matrix m m ℂ}
    {y y' : ℝ → m → ℂ} {ω : ℝ → ℝ} {τ t : ℝ}
    (hJ : Jᴴ = -J)
    (hHm_h : (Hm t).IsHermitian) (hHp_h : (Hp t).IsHermitian)
    (hHm_d : ∀ i j, HasDerivAt (fun s => Hm s i j) (Hm' t i j) t)
    (hHp_d : ∀ i j, HasDerivAt (fun s => Hp s i j) (Hp' t i j) t)
    (hy_d : ∀ i, HasDerivAt (fun s => y s i) (y' t i) t)
    (hode : J *ᵥ y' t = -((Hm t + Hp t) *ᵥ y t))
    (hω_pos : 0 < ω t)
    (hω_d : HasDerivAt ω (-(τ * ω t)) t)
    (hτ_nn : 0 ≤ τ)
    (hHm'_le : (-(Hm' t)).PosSemidef)
    (hHp'_le : (τ • (Hp t + Λm) - Hp' t).PosSemidef)
    (hHm_ge : (Hm t - Λm).PosSemidef) :
    let dM : ℝ := ω t * sdspQuadFormRe (Hm' t + Hp' t - τ • (Hm t + Hp t)) (y t)
    HasDerivAt (fun s => ω s * sdspQuadFormRe (Hm s + Hp s) (y s)) dM t ∧ dM ≤ 0 := by
  intro dM
  have hH_h : (Hm t + Hp t).IsHermitian := hHm_h.add hHp_h
  have hH_d : ∀ i j, HasDerivAt (fun s => (Hm s + Hp s) i j) ((Hm' t + Hp' t) i j) t :=
    fun i j => (hHm_d i j).add (hHp_d i j)
  have hE_d := canonical_primal_energy_deriv (H := fun s => Hm s + Hp s)
    (H' := fun s => Hm' s + Hp' s) hJ hH_h hH_d hy_d hode
  have hmul : HasDerivAt (fun s => ω s * sdspQuadFormRe (Hm s + Hp s) (y s)) dM t := by
    refine (hω_d.fun_mul hE_d).congr_deriv ?_
    dsimp only [dM]
    rw [quadFormRe_sub, quadFormRe_smul_real]
    ring
  have hnonpos : dM ≤ 0 := by
    dsimp only [dM]
    have hneg_mat : -(Hm' t + Hp' t - τ • (Hm t + Hp t)) =
        (-(Hm' t)) + (τ • (Hp t + Λm) - Hp' t) + τ • (Hm t - Λm) := by
      ext i j
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Complex.real_smul]
      ring
    have hpsd : (-(Hm' t + Hp' t - τ • (Hm t + Hp t))).PosSemidef := by
      rw [hneg_mat]
      exact (hHm'_le.add hHp'_le).add (posSemidef_smul_real hτ_nn hHm_ge)
    have hq_nn : 0 ≤ sdspQuadFormRe (-(Hm' t + Hp' t - τ • (Hm t + Hp t))) (y t) :=
      quadFormRe_nonneg hpsd (y t)
    rw [quadFormRe_neg] at hq_nn
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hω_pos) (by linarith)
  exact ⟨hmul, hnonpos⟩

/-- **Canonical Dual Energy Derivative (`J y' = -H y`, `Jᴴ = -J`, `H ≻ 0`):**
Given `Hinv` tracking `H(s)⁻¹` with derivative `-H⁻¹ H' H⁻¹` at `t`,
`(Re(yᴴ Jᴴ H⁻¹ J y))' = -Re((H⁻¹ J y)ᴴ H' (H⁻¹ J y))`. -/
theorem canonical_dual_energy_deriv
    {J : Matrix m m ℂ} {H H' Hinv : ℝ → Matrix m m ℂ} {y y' : ℝ → m → ℂ} {t : ℝ}
    (hJ : Jᴴ = -J) (hH : (H t).PosDef)
    (hHinv_eq : Hinv t = (H t)⁻¹)
    (hHinv_d : ∀ i j, HasDerivAt (fun s => Hinv s i j) ((-(Hinv t * H' t * Hinv t)) i j) t)
    (hy_d : ∀ i, HasDerivAt (fun s => y s i) (y' t i) t)
    (hode : J *ᵥ y' t = -(H t *ᵥ y t)) :
    HasDerivAt (fun s => sdspQuadFormRe (Jᴴ * Hinv s * J) (y s))
      (-(sdspQuadFormRe (H' t) ((H t)⁻¹ *ᵥ (J *ᵥ y t)))) t := by
  let M : ℝ → Matrix m m ℂ := fun s => Jᴴ * Hinv s * J
  let M' : ℝ → Matrix m m ℂ := fun s => Jᴴ * (-(Hinv s * H' s * Hinv s)) * J
  have hM_d : ∀ i j, HasDerivAt (fun s => M s i j) (M' t i j) t := by
    intro i j
    have hexp : ∀ s, M s i j = ∑ k : m, ∑ l : m, Jᴴ i k * (Hinv s k l * J l j) := by
      intro s
      simp only [M, Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
    have hfun : (fun s => M s i j) = fun s => ∑ k : m, ∑ l : m, Jᴴ i k * (Hinv s k l * J l j) :=
      funext hexp
    rw [hfun]
    have hsum : HasDerivAt (fun s => ∑ k : m, ∑ l : m, Jᴴ i k * (Hinv s k l * J l j))
        (∑ k : m, ∑ l : m, Jᴴ i k * ((-(Hinv t * H' t * Hinv t)) k l * J l j)) t :=
      HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
        ((hHinv_d k l).mul_const (J l j)).const_mul (Jᴴ i k)
    refine hsum.congr_deriv ?_
    simp only [M', Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
  have hbase := dotProduct_mulVec_deriv (M := M) (M' := M') (y := y) (y' := y') hM_d hy_d
  refine hbase.congr_deriv ?_
  have hH_unit : IsUnit (H t).det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  have hHinv_h : ((H t)⁻¹)ᴴ = (H t)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hH.isHermitian.eq]
  have h1 : star (y' t) ⬝ᵥ M t *ᵥ y t = -(star (y t) ⬝ᵥ J *ᵥ y t) := by
    have hstarJy' : star (J *ᵥ y' t) = -(star (y t) ᵥ* H t) := by
      rw [hode, star_neg, Matrix.star_mulVec, hH.isHermitian.eq]
    have hstep1 : star (y' t) ⬝ᵥ (Jᴴ * Hinv t * J) *ᵥ y t =
        star (J *ᵥ y' t) ⬝ᵥ ((H t)⁻¹ * J) *ᵥ y t := by
      rw [hHinv_eq, Matrix.mul_assoc Jᴴ (H t)⁻¹ J, ← Matrix.mulVec_mulVec,
        star_dotProduct_conjTranspose_mulVec, Matrix.conjTranspose_conjTranspose]
    have hstep2 : (-(star (y t) ᵥ* H t)) ⬝ᵥ ((H t)⁻¹ * J) *ᵥ y t =
        -(star (y t) ⬝ᵥ (H t * ((H t)⁻¹ * J)) *ᵥ y t) := by
      rw [neg_dotProduct, vecMul_dotProduct_mulVec]
    have hstep3 : H t * ((H t)⁻¹ * J) = J := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hH_unit, Matrix.one_mul]
    rw [show M t = Jᴴ * Hinv t * J from rfl, hstep1, hstarJy', hstep2, hstep3]
  have h2 : star (y t) ⬝ᵥ M t *ᵥ y' t = star (y t) ⬝ᵥ J *ᵥ y t := by
    have hmat : Jᴴ * (H t)⁻¹ * H t = Jᴴ := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH_unit, Matrix.mul_one]
    calc star (y t) ⬝ᵥ (Jᴴ * Hinv t * J) *ᵥ y' t
        = star (y t) ⬝ᵥ (Jᴴ * (H t)⁻¹) *ᵥ (J *ᵥ y' t) := by
            rw [hHinv_eq, Matrix.mulVec_mulVec]
      _ = star (y t) ⬝ᵥ (Jᴴ * (H t)⁻¹) *ᵥ (-(H t *ᵥ y t)) := by rw [hode]
      _ = -(star (y t) ⬝ᵥ (Jᴴ * (H t)⁻¹ * H t) *ᵥ y t) := by
            rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_mulVec]
      _ = -(star (y t) ⬝ᵥ Jᴴ *ᵥ y t) := by rw [hmat]
      _ = star (y t) ⬝ᵥ J *ᵥ y t := by rw [hJ, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  have h3 : star (y t) ⬝ᵥ M' t *ᵥ y t =
      -(star ((H t)⁻¹ *ᵥ (J *ᵥ y t)) ⬝ᵥ H' t *ᵥ ((H t)⁻¹ *ᵥ (J *ᵥ y t))) := by
    have hstarz : star ((H t)⁻¹ *ᵥ (J *ᵥ y t)) = star (y t) ᵥ* (Jᴴ * (H t)⁻¹) := by
      rw [Matrix.star_mulVec, Matrix.star_mulVec, hHinv_h, Matrix.vecMul_vecMul]
    have hinner : star ((H t)⁻¹ *ᵥ (J *ᵥ y t)) ⬝ᵥ H' t *ᵥ ((H t)⁻¹ *ᵥ (J *ᵥ y t)) =
        star (y t) ⬝ᵥ (Jᴴ * (H t)⁻¹ * H' t * (H t)⁻¹ * J) *ᵥ y t := by
      rw [hstarz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, vecMul_dotProduct_mulVec]
      simp only [Matrix.mul_assoc]
    have hmid : M' t = -(Jᴴ * (H t)⁻¹ * H' t * (H t)⁻¹ * J) := by
      simp only [M', hHinv_eq, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [hmid, Matrix.neg_mulVec, dotProduct_neg, hinner]
  rw [h1, h2, h3, Complex.neg_re, Complex.neg_re]
  unfold sdspQuadFormRe
  ring

/-- **Theorem 1.3a (Dual Canonical-System Split-DSP):**
For `J y' = -H y` (`Jᴴ = -J`, `H = H₋ + H₊ ≻ 0`), `H₊' ⪰ 0`, `H₊ ⪰ Λ₊`, `G₋ = H₋ + Λ₊`, and ANY
scalar weight `ω > 0` with `ω' = -τ ω`, `τ ≥ 0`, and `-H₋' ⪯ τ G₋`, the weighted dual energy
`𝒩(s) = ω(s) Re(y(s)ᴴ Jᴴ H(s)⁻¹ J y(s))` satisfies `𝒩'(t) ≤ 0`. -/
theorem canonical_dual_split_dsp_deriv
    {J Λp : Matrix m m ℂ} {Hm Hp Hm' Hp' Hinv : ℝ → Matrix m m ℂ}
    {y y' : ℝ → m → ℂ} {ω : ℝ → ℝ} {τ t : ℝ}
    (hJ : Jᴴ = -J) (hH : (Hm t + Hp t).PosDef)
    (hHinv_eq : Hinv t = (Hm t + Hp t)⁻¹)
    (hHinv_d : ∀ i j, HasDerivAt (fun s => Hinv s i j)
      ((-(Hinv t * (Hm' t + Hp' t) * Hinv t)) i j) t)
    (hy_d : ∀ i, HasDerivAt (fun s => y s i) (y' t i) t)
    (hode : J *ᵥ y' t = -((Hm t + Hp t) *ᵥ y t))
    (hω_pos : 0 < ω t)
    (hω_d : HasDerivAt ω (-(τ * ω t)) t)
    (hτ_nn : 0 ≤ τ)
    (hHp'_ge : (Hp' t).PosSemidef)
    (hHm'_le : (τ • (Hm t + Λp) + Hm' t).PosSemidef)
    (hHp_ge : (Hp t - Λp).PosSemidef) :
    let z : m → ℂ := (Hm t + Hp t)⁻¹ *ᵥ (J *ᵥ y t)
    let dN : ℝ := -(ω t * sdspQuadFormRe (Hp' t + (τ • (Hm t + Λp) + Hm' t) + τ • (Hp t - Λp)) z)
    HasDerivAt (fun s => ω s * sdspQuadFormRe (Jᴴ * Hinv s * J) (y s)) dN t ∧ dN ≤ 0 := by
  intro z dN
  have hK_d := canonical_dual_energy_deriv (H := fun s => Hm s + Hp s)
    (H' := fun s => Hm' s + Hp' s) hJ hH hHinv_eq hHinv_d hy_d hode
  have hH_unit : IsUnit (Hm t + Hp t).det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  have hHinv_h : ((Hm t + Hp t)⁻¹)ᴴ = (Hm t + Hp t)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hH.isHermitian.eq]
  have hKz : sdspQuadFormRe (Jᴴ * Hinv t * J) (y t) = sdspQuadFormRe (Hm t + Hp t) z := by
    unfold sdspQuadFormRe
    congr 1
    have hstarz : star z = star (y t) ᵥ* (Jᴴ * (Hm t + Hp t)⁻¹) := by
      dsimp only [z]
      rw [Matrix.star_mulVec, Matrix.star_mulVec, hHinv_h, Matrix.vecMul_vecMul]
    have hmat : (Jᴴ * (Hm t + Hp t)⁻¹) * ((Hm t + Hp t) * (Hm t + Hp t)⁻¹ * J) =
        Jᴴ * (Hm t + Hp t)⁻¹ * J := by
      rw [Matrix.mul_nonsing_inv _ hH_unit, Matrix.one_mul, Matrix.mul_assoc]
    rw [hstarz, hHinv_eq]
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, vecMul_dotProduct_mulVec, hmat]
  have hmul : HasDerivAt (fun s => ω s * sdspQuadFormRe (Jᴴ * Hinv s * J) (y s)) dN t := by
    refine (hω_d.fun_mul hK_d).congr_deriv ?_
    rw [hKz]
    dsimp only [dN]
    have hmat_id :
        Hp' t + (τ • (Hm t + Λp) + Hm' t) + τ • (Hp t - Λp) =
          (Hm' t + Hp' t) + τ • (Hm t + Hp t) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      ring
    rw [hmat_id, quadFormRe_add (Hm' t + Hp' t) (τ • (Hm t + Hp t)), quadFormRe_smul_real]
    ring
  have hnonpos : dN ≤ 0 := by
    dsimp only [dN]
    have hpsd : (Hp' t + (τ • (Hm t + Λp) + Hm' t) + τ • (Hp t - Λp)).PosSemidef :=
      (hHp'_ge.add hHm'_le).add (posSemidef_smul_real hτ_nn hHp_ge)
    have hq_nn := quadFormRe_nonneg hpsd z
    have hmul_nn : 0 ≤ ω t * sdspQuadFormRe (Hp' t + (τ • (Hm t + Λp) + Hm' t) + τ • (Hp t - Λp)) z :=
      mul_nonneg (le_of_lt hω_pos) hq_nn
    linarith
  exact ⟨hmul, hnonpos⟩

/-- **Weighted Matrix Sturm–Liouville Canonical Embedding (`(A w')' + P w = 0`):**
With `J = [[0, I], [-I, 0]]` (`Jᴴ = -J`), `H = diag(P, A⁻¹)`, and `y = (w, A w')ᵀ`:
1. `Jᴴ = -J`;
2. `J y' = -H y ↔ (A w')' = -P w`;
3. Primal energy `yᴴ H y = wᴴ P w + (w')ᴴ A w'`;
4. Dual energy `yᴴ Jᴴ H⁻¹ J y = wᴴ A w + (A w')ᴴ P⁻¹ (A w')`. -/
theorem weighted_sl_canonical_embedding {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℂ} (hA : A.PosDef) (w w' v' : n → ℂ) :
    let J : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 1 (-1) 0
    let H : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks P 0 0 A⁻¹
    let Hinv : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks P⁻¹ 0 0 A
    let y : (n ⊕ n) → ℂ := Sum.elim w (A *ᵥ w')
    Jᴴ = -J ∧
      (J *ᵥ Sum.elim w' v' = -(H *ᵥ y) ↔ v' = -(P *ᵥ w)) ∧
      sdspQuadFormRe H y = sdspQuadFormRe P w + sdspQuadFormRe A w' ∧
      sdspQuadFormRe (Jᴴ * Hinv * J) y = sdspQuadFormRe A w + sdspQuadFormRe P⁻¹ (A *ᵥ w') := by
  intro J H Hinv y
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hJ_skew : Jᴴ = -J := by
    dsimp only [J]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
    simp
  have hode_iff : J *ᵥ Sum.elim w' v' = -(H *ᵥ y) ↔ v' = -(P *ᵥ w) := by
    have hLHS : J *ᵥ Sum.elim w' v' = Sum.elim v' (-w') := by
      dsimp only [J]
      rw [Matrix.fromBlocks_mulVec]
      simp [Matrix.neg_mulVec, Matrix.one_mulVec]
    have hRHS : -(H *ᵥ y) = Sum.elim (-(P *ᵥ w)) (-w') := by
      dsimp only [H, y]
      rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
      ext a
      cases a with
      | inl i => simp
      | inr i =>
        simp only [Pi.neg_apply, Sum.elim_inr, Matrix.zero_mulVec, zero_add,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec]
    rw [hLHS, hRHS]
    constructor
    · intro h
      ext i
      simpa using congrFun h (Sum.inl i)
    · intro hv
      rw [hv]
  have hprimal : sdspQuadFormRe H y = sdspQuadFormRe P w + sdspQuadFormRe A w' := by
    unfold sdspQuadFormRe
    dsimp only [H, y]
    rw [star_sum_elim, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sum_elim_dotProduct_elim]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Complex.add_re]
    congr 2
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mulVec,
      Matrix.star_mulVec, hAh, Matrix.dotProduct_mulVec]
  have hdual : sdspQuadFormRe (Jᴴ * Hinv * J) y = sdspQuadFormRe A w + sdspQuadFormRe P⁻¹ (A *ᵥ w') := by
    unfold sdspQuadFormRe
    have hM : Jᴴ * Hinv * J = Matrix.fromBlocks A 0 0 P⁻¹ := by
      rw [hJ_skew]
      dsimp only [J, Hinv]
      rw [Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp
    rw [hM]
    dsimp only [y]
    rw [star_sum_elim, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sum_elim_dotProduct_elim]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Complex.add_re]
  exact ⟨hJ_skew, hode_iff, hprimal, hdual⟩

/-- **Primal Amplitude Extraction (Dimension-Free Envelope Form):**
If `P ⪰ G₊ ⪰ (α * cmin²) • 1` (`α > 0`, `cmin > 0`) and `(α₀ / α) * (wᴴ P w + ‖w'‖²) ≤ F₀`,
then `‖w‖² ≤ F₀ / (α₀ * cmin²)`. -/
theorem matrix_sdsp_amplitude_bound_primal
    {P : Matrix m m ℂ} {w w' : m → ℂ} {α α₀ cmin F₀ : ℝ}
    (hα : 0 < α) (hα₀ : 0 < α₀) (hc : 0 < cmin)
    (hP_lb : (P - (α * cmin ^ 2) • (1 : Matrix m m ℂ)).PosSemidef)
    (hmono : (α₀ / α) * (sdspQuadFormRe P w + sdspQuadFormRe 1 w') ≤ F₀) :
    sdspQuadFormRe 1 w ≤ F₀ / (α₀ * cmin ^ 2) := by
  have h1 : α * cmin ^ 2 * sdspQuadFormRe 1 w ≤ sdspQuadFormRe P w := by
    have hq := quadFormRe_nonneg hP_lb w
    rw [quadFormRe_sub, quadFormRe_smul_real] at hq
    linarith
  have hw'_nn : 0 ≤ sdspQuadFormRe 1 w' := quadFormRe_one_nonneg w'
  have h2 : α₀ * cmin ^ 2 * sdspQuadFormRe 1 w ≤ (α₀ / α) * (sdspQuadFormRe P w + sdspQuadFormRe 1 w') := by
    have hstep : α * cmin ^ 2 * sdspQuadFormRe 1 w ≤ sdspQuadFormRe P w + sdspQuadFormRe 1 w' := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt (div_pos hα₀ hα))
    have hrew : α₀ / α * (α * cmin ^ 2 * sdspQuadFormRe 1 w) = α₀ * cmin ^ 2 * sdspQuadFormRe 1 w := by
      field_simp [ne_of_gt hα]
    linarith
  have h3 : α₀ * cmin ^ 2 * sdspQuadFormRe 1 w ≤ F₀ := le_trans h2 hmono
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Dual Amplitude Extraction (Confining `P₊ → ∞`):**
If `P.PosDef` and `(d_t / d_0) * (‖w‖² + (w')ᴴ P⁻¹ w') ≤ E₀` with `d_t > 0, d_0 > 0`,
then `‖w‖² ≤ (d_0 / d_t) * E₀`. -/
theorem matrix_sdsp_amplitude_bound_dual
    {P : Matrix m m ℂ} {w w' : m → ℂ} {d_t d_0 E₀ : ℝ}
    (hP : P.PosDef) (hdt : 0 < d_t) (hd0 : 0 < d_0)
    (hmono : (d_t / d_0) * (sdspQuadFormRe 1 w + sdspQuadFormRe P⁻¹ w') ≤ E₀) :
    sdspQuadFormRe 1 w ≤ (d_0 / d_t) * E₀ := by
  have hPinv : P⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hP
  have hw'_nn : 0 ≤ sdspQuadFormRe P⁻¹ w' := quadFormRe_nonneg hPinv.posSemidef w'
  have hstep : (d_t / d_0) * sdspQuadFormRe 1 w ≤ E₀ := by
    have hle : sdspQuadFormRe 1 w ≤ sdspQuadFormRe 1 w + sdspQuadFormRe P⁻¹ w' := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left hle (le_of_lt (div_pos hdt hd0))) hmono
  have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt (div_pos hd0 hdt))
  have hrew : d_0 / d_t * (d_t / d_0 * sdspQuadFormRe 1 w) = sdspQuadFormRe 1 w := by
    field_simp [ne_of_gt hdt, ne_of_gt hd0]
  linarith

/-- **Exact `n = 1` Scalar Recovery (`SplitDualSoninPolya.splitEnergy`):**
At dimension `n = 1` (`Fin 1`), the real matrix determinant primal functional recovers
`SplitDualSoninPolya.splitEnergy` identically. -/
theorem matrix_sdsp_recovers_scalar_f033
    (P Pplus : ℝ → ℝ) (Λ t₀ t : ℝ) (w w' : ℝ → ℝ) :
    let Gp : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun s => Matrix.of ![![((Pplus s + Λ : ℝ) : ℂ)]]
    let Pm : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun s => Matrix.of ![![((P s : ℝ) : ℂ)]]
    let wv : ℝ → Fin 1 → ℂ := fun s _ => (w s : ℂ)
    let wv' : ℝ → Fin 1 → ℂ := fun s _ => (w' s : ℂ)
    ((Gp t₀).det.re / (Gp t).det.re) * (sdspQuadFormRe (Pm t) (wv t) + sdspQuadFormRe 1 (wv' t)) =
      splitEnergy P Pplus Λ t₀ w w' t := by
  intro Gp Pm wv wv'
  unfold splitEnergy sdspQuadFormRe
  have h1 : (star (wv t) ⬝ᵥ Pm t *ᵥ wv t).re = P t * (w t) ^ 2 := by
    simp only [Pm, wv, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.of_apply, Matrix.cons_val_zero,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have h2 : (star (wv' t) ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ wv' t).re = (w' t) ^ 2 := by
    simp only [wv', Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hd0 : (Gp t₀).det.re = Pplus t₀ + Λ := by simp [Gp]
  have hd : (Gp t).det.re = Pplus t + Λ := by simp [Gp]
  rw [h1, h2, hd0, hd]

end CanonicalAndWeightedSL

/-! ## Part 4: Dimension-Free Matrix Confluent Heun & Matrix Schrödinger Envelopes -/

section MatrixHeunAndSchrodinger

lemma matHeunAlpha_hasDerivAt {βΓ βK t : ℝ} (ht : 1 < t) :
    HasDerivAt (matHeunAlpha βΓ βK) (matHeunAlphaDeriv βΓ βK t) t := by
  have ht_ne : t ≠ 0 := by linarith
  have htp1_ne : t + 1 ≠ 0 := by linarith
  have htp1 : HasDerivAt (fun x => x + 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const (1 : ℝ)
  have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h1 := (hasDerivAt_const t (2 * βΓ)).fun_div htp1 htp1_ne
  have h2 := (hasDerivAt_const t βK).fun_div ht2 (pow_ne_zero 2 ht_ne)
  have hsub := ((hasDerivAt_const t (1 : ℝ)).fun_sub h1).fun_sub h2
  refine hsub.congr_deriv ?_
  unfold matHeunAlphaDeriv
  field_simp [ht_ne, htp1_ne]
  ring

lemma matHeunAlpha_pos {βΓ βK t : ℝ} (hβΓ : 0 ≤ βΓ) (hβK : 0 ≤ βK)
    (hσ : 0 ≤ 1 - βΓ - βK) (ht : 1 < t) :
    0 < matHeunAlpha βΓ βK t := by
  unfold matHeunAlpha
  have htp1 : 2 < t + 1 := by linarith
  have ht2 : 1 < t ^ 2 := by nlinarith
  have h1 : 2 * βΓ / (t + 1) ≤ βΓ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : βK / t ^ 2 ≤ βK := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  by_cases hzero : βΓ = 0 ∧ βK = 0
  · rw [hzero.1, hzero.2]; norm_num
  · have hstrict : 2 * βΓ / (t + 1) + βK / t ^ 2 < βΓ + βK := by
      rcases not_and_or.mp hzero with hne | hne
      · have hpos : 0 < βΓ := lt_of_le_of_ne hβΓ (Ne.symm hne)
        have hlt : 2 * βΓ / (t + 1) < βΓ := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      · have hpos : 0 < βK := lt_of_le_of_ne hβK (Ne.symm hne)
        have hlt : βK / t ^ 2 < βK := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
    linarith

/-- **Theorem 1.3b (Exact Zero-Commutativity Matrix Confluent Heun Scalar-Envelope Inequality):**
For ANY `C, Γm, Kp : Matrix n n ℂ` with `Γm ⪯ (2 β_Γ) C²` and `Kp ⪯ β_K C²`
(NO commutativity assumed among `C, Γm, Kp`!), `β_Γ ≥ 0`, `β_K ≥ 0`, `1 - β_Γ - β_K ≥ 0`, and `t > 1`:
1. `G₊(t) = C² - Γm / (t + 1) - Kp / t² ⪰ α(t) C²`;
2. `α'(t) G₊(t) - α(t) P₊'(t) ⪰ 0` identically via the exact 2-term PSD factorization! -/
theorem matrix_heun_envelope_loewner_ineq {n : Type*} [Fintype n]
    {C Γm Kp : Matrix n n ℂ} {βΓ βK t : ℝ}
    (hβΓ : 0 ≤ βΓ) (hβK : 0 ≤ βK) (hσ : 0 ≤ 1 - βΓ - βK) (ht : 1 < t)
    (hΓ_ub : ((2 * βΓ) • (C * C) - Γm).PosSemidef)
    (hK_ub : (βK • (C * C) - Kp).PosSemidef) :
    let Gp : Matrix n n ℂ := C * C - (1 / (t + 1)) • Γm - (1 / t ^ 2) • Kp
    let Pp' : Matrix n n ℂ := (1 / (t + 1) ^ 2) • Γm + (2 / t ^ 3) • Kp
    (Gp - matHeunAlpha βΓ βK t • (C * C)).PosSemidef ∧
      (matHeunAlphaDeriv βΓ βK t • Gp - matHeunAlpha βΓ βK t • Pp').PosSemidef := by
  intro Gp Pp'
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have htp1_pos : 0 < t + 1 := by linarith
  have htp1_ne : t + 1 ≠ 0 := ne_of_gt htp1_pos
  have hα_pos : 0 < matHeunAlpha βΓ βK t := matHeunAlpha_pos hβΓ hβK hσ ht
  have hlb : (Gp - matHeunAlpha βΓ βK t • (C * C)).PosSemidef := by
    have hid : Gp - matHeunAlpha βΓ βK t • (C * C) =
        (1 / (t + 1)) • ((2 * βΓ) • (C * C) - Γm) +
          (1 / t ^ 2) • (βK • (C * C) - Kp) := by
      dsimp only [Gp]
      unfold matHeunAlpha
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast
      ring
    rw [hid]
    exact (posSemidef_smul_real (by positivity) hΓ_ub).add
      (posSemidef_smul_real (by positivity) hK_ub)
  set c1 : ℝ := 1 / (t + 1) ^ 2 + βK * (t + 2) / (t ^ 3 * (t + 1) ^ 2)
  set c2 : ℝ := 2 / t ^ 3 * (1 - 2 * βΓ / (t + 1)) + 2 * βΓ / (t ^ 2 * (t + 1) ^ 2)
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
  have h1_m : 0 < 1 - 2 * βΓ / (t + 1) := by
    unfold matHeunAlpha at hα_pos
    have : 0 ≤ βK / t ^ 2 := by positivity
    linarith
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
  have henv : (matHeunAlphaDeriv βΓ βK t • Gp - matHeunAlpha βΓ βK t • Pp').PosSemidef := by
    have hid : matHeunAlphaDeriv βΓ βK t • Gp - matHeunAlpha βΓ βK t • Pp' =
        c1 • ((2 * βΓ) • (C * C) - Γm) + c2 • (βK • (C * C) - Kp) := by
      dsimp only [Gp, Pp', c1, c2]
      unfold matHeunAlpha matHeunAlphaDeriv
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
      have htp1_c : ((t + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp1_ne
      push_cast
      field_simp [ht_c, htp1_c]
      ring
    rw [hid]
    exact (posSemidef_smul_real hc1_nn hΓ_ub).add (posSemidef_smul_real hc2_nn hK_ub)
  exact ⟨hlb, henv⟩

/-- **Anisotropic Non-Commuting Double-TP Envelope (`α₀(t) = (t - 1) / (t + 1)`):**
Whenever `Γm / 2 + Kp ⪯ C²` and `Kp ⪰ 0` (even when `Γm` and `Kp` do not commute!),
`α₀(t) = (t - 1) / (t + 1)` satisfies `α₀'(t) G₊(t) - α₀(t) P₊'(t) ⪰ 0` for all `t > 1`. -/
theorem matrix_heun_double_tp_envelope_ineq {n : Type*} [Fintype n]
    {C Γm Kp : Matrix n n ℂ} {t : ℝ} (ht : 1 < t)
    (hKp_psd : Kp.PosSemidef)
    (hM_ub : (C * C - (1 / 2 : ℝ) • Γm - Kp).PosSemidef) :
    let Gp : Matrix n n ℂ := C * C - (1 / (t + 1)) • Γm - (1 / t ^ 2) • Kp
    let Pp' : Matrix n n ℂ := (1 / (t + 1) ^ 2) • Γm + (2 / t ^ 3) • Kp
    ((2 / (t + 1) ^ 2) • Gp - ((t - 1) / (t + 1)) • Pp').PosSemidef := by
  intro Gp Pp'
  have ht_ne : t ≠ 0 := by linarith
  have htp1_ne : t + 1 ≠ 0 := by linarith
  have hid :
      (2 / (t + 1) ^ 2) • Gp - ((t - 1) / (t + 1)) • Pp' =
        (2 / (t + 1) ^ 2) • (C * C - (1 / 2 : ℝ) • Γm - Kp) +
          (2 * (t - 1) ^ 2 / (t ^ 3 * (t + 1))) • Kp := by
    dsimp only [Gp, Pp']
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
    have htp1_c : ((t + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp1_ne
    push_cast
    field_simp [ht_c, htp1_c]
    ring
  rw [hid]
  have hc1 : 0 ≤ 2 / (t + 1) ^ 2 := by positivity
  have hc2 : 0 ≤ 2 * (t - 1) ^ 2 / (t ^ 3 * (t + 1)) := by positivity
  exact (posSemidef_smul_real hc1 hM_ub).add (posSemidef_smul_real hc2 hKp_psd)

/-- **Complex Lift of `SplitDualSoninPolya.general_t0_quadratic_bound`:**
Splits complex `(ψ₀, ψ'₀) ∈ ℂ²` into real and imaginary parts and applies the exact
`2 × 2` matching bound `general_t0_quadratic_bound`. -/
theorem complex_general_t0_quadratic_bound {t₀ q₀ : ℝ} (ht₀ : 1 < t₀) (hq₀ : 0 < q₀)
    (ψ₀ ψ'₀ : ℂ) :
    let u₀ : ℝ := t₀ ^ 2 - 1
    let w₀ : ℂ := (Real.sqrt u₀ : ℂ) * ψ₀
    let w'₀ : ℂ := ((t₀ / Real.sqrt u₀ : ℝ) : ℂ) * ψ₀ + (Real.sqrt u₀ : ℂ) * ψ'₀
    (q₀ / u₀ + 1 / u₀ ^ 2) * ‖w₀‖ ^ 2 + ‖w'₀‖ ^ 2 ≤
      heunLmax u₀ q₀ * (‖ψ₀‖ ^ 2 + u₀ / q₀ * ‖ψ'₀‖ ^ 2) := by
  intro u₀ w₀ w'₀
  have hre := general_t0_quadratic_bound ht₀ hq₀ (ψ₀ := ψ₀.re) (ψ'₀ := ψ'₀.re)
  have him := general_t0_quadratic_bound ht₀ hq₀ (ψ₀ := ψ₀.im) (ψ'₀ := ψ'₀.im)
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hw0_re : w₀.re = Real.sqrt u₀ * ψ₀.re := by simp [w₀]
  have hw0_im : w₀.im = Real.sqrt u₀ * ψ₀.im := by simp [w₀]
  have hw'0_re : w'₀.re = t₀ / Real.sqrt u₀ * ψ₀.re + Real.sqrt u₀ * ψ'₀.re := by simp [w'₀]
  have hw'0_im : w'₀.im = t₀ / Real.sqrt u₀ * ψ₀.im + Real.sqrt u₀ * ψ'₀.im := by simp [w'₀]
  rw [hnorm_sq w₀, hnorm_sq w'₀, hnorm_sq ψ₀, hnorm_sq ψ'₀, hw0_re, hw0_im, hw'0_re, hw'0_im]
  linarith

lemma heunLmax_mono_q {u₀ q₁ q₂ : ℝ} (hu₀ : 0 < u₀) (hq : q₁ ≤ q₂) :
    heunLmax u₀ q₁ ≤ heunLmax u₀ q₂ := by
  unfold heunLmax
  have hrad : (1 + 2 / u₀) ^ 2 + 4 * (1 + 1 / u₀) * q₁ ≤
      (1 + 2 / u₀) ^ 2 + 4 * (1 + 1 / u₀) * q₂ := by
    have : 0 ≤ 4 * (1 + 1 / u₀) := by positivity
    nlinarith
  have hsq : Real.sqrt ((1 + 2 / u₀) ^ 2 + 4 * (1 + 1 / u₀) * q₁) ≤
      Real.sqrt ((1 + 2 / u₀) ^ 2 + 4 * (1 + 1 / u₀) * q₂) := Real.sqrt_le_sqrt hrad
  linarith

/-- Helper: quadratic form of `U * diagonal d * Uᴴ` in the `U`-eigenbasis. -/
private lemma quadFormRe_unitary_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (x : n → ℂ) :
    sdspQuadFormRe (Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun i => (d i : ℂ)))) x =
      ∑ i : n, d i * ‖(star (U : Matrix n n ℂ) *ᵥ x) i‖ ^ 2 := by
  unfold sdspQuadFormRe
  rw [Unitary.conjStarAlgAut_apply]
  have hstep :
      star x ⬝ᵥ ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
        star (U : Matrix n n ℂ)) *ᵥ x =
      star (star (U : Matrix n n ℂ) *ᵥ x) ⬝ᵥ
        Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ (star (U : Matrix n n ℂ) *ᵥ x) := by
    have hUstar : (star (U : Matrix n n ℂ))ᴴ = (U : Matrix n n ℂ) := star_star _
    rw [Matrix.star_mulVec, hUstar, Matrix.mulVec_mulVec, vecMul_dotProduct_mulVec,
      Matrix.mul_assoc]
  rw [hstep]
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set z := (star (U : Matrix n n ℂ) *ᵥ x) i
  have h1 : star z * ((d i : ℂ) * z) = (d i : ℂ) * (star z * z) := by ring
  rw [Pi.star_apply, h1, star_mul_self_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **`Q(t₀)`-Eigenbasis Matching Reduction to `SplitDualSoninPolya.lean`:**
For any `Q₀.PosDef` with spectral upper bound `∀ i, hQ₀.1.eigenvalues i ≤ qmax`, at `t₀ > 1`
(`u₀ = t₀² - 1`), `w₀ = √u₀ ψ₀`, `w'₀ = (t₀ / √u₀) ψ₀ + √u₀ ψ'₀`,
`ℱ(t₀) = w₀ᴴ (Q₀ / u₀ + I / u₀²) w₀ + ‖w'₀‖² ≤ heunLmax u₀ qmax * (‖ψ₀‖² + u₀ (ψ'₀)ᴴ Q₀⁻¹ ψ'₀)`. -/
theorem matrix_Q0_eigenbasis_matching {n : Type*} [Fintype n] [DecidableEq n]
    {Q₀ : Matrix n n ℂ} {t₀ qmax : ℝ}
    (hQ₀ : Q₀.PosDef) (ht₀ : 1 < t₀) (hqmax : ∀ i : n, hQ₀.1.eigenvalues i ≤ qmax)
    (ψ₀ ψ'₀ : n → ℂ) :
    let u₀ : ℝ := t₀ ^ 2 - 1
    let w₀ : n → ℂ := (Real.sqrt u₀ : ℂ) • ψ₀
    let w'₀ : n → ℂ := ((t₀ / Real.sqrt u₀ : ℝ) : ℂ) • ψ₀ + (Real.sqrt u₀ : ℂ) • ψ'₀
    sdspQuadFormRe ((1 / u₀) • Q₀ + (1 / u₀ ^ 2) • (1 : Matrix n n ℂ)) w₀ + sdspQuadFormRe 1 w'₀ ≤
      heunLmax u₀ qmax * (sdspQuadFormRe 1 ψ₀ + u₀ * sdspQuadFormRe Q₀⁻¹ ψ'₀) := by
  intro u₀ w₀ w'₀
  have hu₀ : 0 < u₀ := by dsimp only [u₀]; nlinarith
  set U := hQ₀.1.eigenvectorUnitary
  set a : n → ℂ := (star (U : Matrix n n ℂ)) *ᵥ ψ₀
  set b : n → ℂ := (star (U : Matrix n n ℂ)) *ᵥ ψ'₀
  have hnorm_U : ∀ x : n → ℂ, sdspQuadFormRe 1 x = ∑ i : n, ‖(star (U : Matrix n n ℂ) *ᵥ x) i‖ ^ 2 := by
    intro x
    have h1 := quadFormRe_unitary_diagonal U (fun _ => (1 : ℝ)) x
    have hone : Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ))) = 1 := by
      simp [Matrix.diagonal_one]
    rw [hone] at h1
    simpa using h1
  have hQ0_quad : ∀ x : n → ℂ,
      sdspQuadFormRe Q₀ x = ∑ i : n, hQ₀.1.eigenvalues i * ‖(star (U : Matrix n n ℂ) *ᵥ x) i‖ ^ 2 := by
    intro x
    have h1 := quadFormRe_unitary_diagonal U hQ₀.1.eigenvalues x
    have hspec : Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun i => (hQ₀.1.eigenvalues i : ℂ))) = Q₀ :=
      hQ₀.1.spectral_theorem.symm
    rwa [hspec] at h1
  have hQ0inv_eq :
      Q₀⁻¹ = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun i => (((hQ₀.1.eigenvalues i)⁻¹ : ℝ) : ℂ))) := by
    set Dinv : Matrix n n ℂ :=
      Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun i => (((hQ₀.1.eigenvalues i)⁻¹ : ℝ) : ℂ)))
    have hmul : Dinv * Q₀ = 1 := by
      calc Dinv * Q₀
          = Dinv * Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (RCLike.ofReal ∘ hQ₀.1.eigenvalues)) :=
              congrArg (Dinv * ·) hQ₀.1.spectral_theorem
        _ = Unitary.conjStarAlgAut ℂ _ U
              (Matrix.diagonal (fun i => (((hQ₀.1.eigenvalues i)⁻¹ : ℝ) : ℂ) *
                (RCLike.ofReal ∘ hQ₀.1.eigenvalues) i)) := by
              dsimp only [Dinv]
              rw [← map_mul, Matrix.diagonal_mul_diagonal]
        _ = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun _ => (1 : ℂ))) := by
              congr 2
              ext i
              have hne : hQ₀.1.eigenvalues i ≠ 0 := ne_of_gt (hQ₀.eigenvalues_pos i)
              simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
                inv_mul_cancel₀ hne, Complex.ofReal_one]
        _ = 1 := by rw [Matrix.diagonal_one, map_one]
    exact Matrix.inv_eq_left_inv hmul
  have hQ0inv_quad : ∀ x : n → ℂ,
      sdspQuadFormRe Q₀⁻¹ x = ∑ i : n, (hQ₀.1.eigenvalues i)⁻¹ * ‖(star (U : Matrix n n ℂ) *ᵥ x) i‖ ^ 2 := by
    intro x
    rw [hQ0inv_eq]
    exact quadFormRe_unitary_diagonal U (fun i => (hQ₀.1.eigenvalues i)⁻¹) x
  have hw0_mode : ∀ i : n, (star (U : Matrix n n ℂ) *ᵥ w₀) i = (Real.sqrt u₀ : ℂ) * a i := by
    intro i
    simp [w₀, a, Matrix.mulVec_smul]
  have hw'0_mode : ∀ i : n,
      (star (U : Matrix n n ℂ) *ᵥ w'₀) i =
        ((t₀ / Real.sqrt u₀ : ℝ) : ℂ) * a i + (Real.sqrt u₀ : ℂ) * b i := by
    intro i
    simp [w'₀, a, b, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hLHS :
      sdspQuadFormRe ((1 / u₀) • Q₀ + (1 / u₀ ^ 2) • (1 : Matrix n n ℂ)) w₀ + sdspQuadFormRe 1 w'₀ =
        ∑ i : n, ((hQ₀.1.eigenvalues i / u₀ + 1 / u₀ ^ 2) * ‖(Real.sqrt u₀ : ℂ) * a i‖ ^ 2 +
          ‖((t₀ / Real.sqrt u₀ : ℝ) : ℂ) * a i + (Real.sqrt u₀ : ℂ) * b i‖ ^ 2) := by
    rw [quadFormRe_add, quadFormRe_smul_real, quadFormRe_smul_real, hQ0_quad w₀, hnorm_U w₀,
      hnorm_U w'₀, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw0_mode i, hw'0_mode i]
    ring
  have hRHS :
      heunLmax u₀ qmax * (sdspQuadFormRe 1 ψ₀ + u₀ * sdspQuadFormRe Q₀⁻¹ ψ'₀) =
        ∑ i : n, heunLmax u₀ qmax * (‖a i‖ ^ 2 + u₀ / hQ₀.1.eigenvalues i * ‖b i‖ ^ 2) := by
    rw [hnorm_U ψ₀, hQ0inv_quad ψ'₀, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a, b, div_eq_mul_inv]
    ring
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun i _ => ?_
  have hqi_pos : 0 < hQ₀.1.eigenvalues i := hQ₀.eigenvalues_pos i
  have hmode := complex_general_t0_quadratic_bound ht₀ hqi_pos (a i) (b i)
  have hmono_q : heunLmax u₀ (hQ₀.1.eigenvalues i) ≤ heunLmax u₀ qmax :=
    heunLmax_mono_q hu₀ (hqmax i)
  have he_nn : 0 ≤ ‖a i‖ ^ 2 + u₀ / hQ₀.1.eigenvalues i * ‖b i‖ ^ 2 := by positivity
  exact le_trans hmode (mul_le_mul_of_nonneg_right hmono_q he_nn)

/-- **Matrix Confluent Heun Simple Turning-Point Ceiling (`C_mat ≤ 2 / √(σ_mat c)`):**
Direct dimension-free bound matching `SplitDualSoninPolya.heun_simple_tp_bound` identically. -/
theorem matrix_heun_simple_tp_ceiling {c βΓ βK qmax : ℝ}
    (hc : 2 ≤ c) (hβΓ : 0 ≤ βΓ) (hβK : 0 ≤ βK)
    (hσ : 0 < 1 - βΓ - βK) (hq : qmax ≤ c) :
    let t₀ : ℝ := Real.sqrt (1 + 1 / c)
    Real.sqrt (heunLmax (t₀ ^ 2 - 1) qmax / (matHeunAlpha βΓ βK t₀ * c ^ 2)) ≤
      2 / Real.sqrt ((1 - βΓ - βK) * c) := by
  intro t₀
  have hc_pos : 0 < c := by linarith
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have ht₀_sq : t₀ ^ 2 = 1 + 1 / c := Real.sq_sqrt (by positivity)
  have hu₀ : t₀ ^ 2 - 1 = 1 / c := by linarith
  have ht₀_sq_gt1 : 1 < t₀ ^ 2 := by rw [ht₀_sq]; linarith [div_pos one_pos hc_pos]
  have ht₀_gt1 : 1 < t₀ := by nlinarith [Real.sqrt_nonneg (1 + 1 / c)]
  have hα_ge : 1 - βΓ - βK ≤ matHeunAlpha βΓ βK t₀ := by
    unfold matHeunAlpha
    have h1 : 2 * βΓ / (t₀ + 1) ≤ βΓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : βK / t₀ ^ 2 ≤ βK := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hα_pos : 0 < matHeunAlpha βΓ βK t₀ := lt_of_lt_of_le hσ hα_ge
  have hLmax_le : heunLmax (t₀ ^ 2 - 1) qmax ≤ 4 * c := by
    have hle := heunLmax_mono_q (u₀ := t₀ ^ 2 - 1) (by rw [hu₀]; positivity) hq
    refine le_trans hle ?_
    unfold heunLmax
    rw [hu₀]
    have h2u : 1 + 2 / (1 / c) = 2 * c + 1 := by field_simp [hc_ne]; ring
    have h1u : 1 + 1 / (1 / c) = c + 1 := by field_simp [hc_ne]; ring
    rw [h2u, h1u]
    have hrad : Real.sqrt ((2 * c + 1) ^ 2 + 4 * (c + 1) * c) ≤ 4 * c - 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    linarith
  have hD_ge : (1 - βΓ - βK) * c ^ 2 ≤ matHeunAlpha βΓ βK t₀ * c ^ 2 :=
    mul_le_mul_of_nonneg_right hα_ge (sq_nonneg c)
  have hstep1 : heunLmax (t₀ ^ 2 - 1) qmax / (matHeunAlpha βΓ βK t₀ * c ^ 2) ≤
      (4 * c) / ((1 - βΓ - βK) * c ^ 2) :=
    div_le_div₀ (by positivity) hLmax_le (by positivity) hD_ge
  have hstep2 : (4 * c) / ((1 - βΓ - βK) * c ^ 2) = (2 / Real.sqrt ((1 - βΓ - βK) * c)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hc_ne, ne_of_gt hσ]
    ring
  have hratio : heunLmax (t₀ ^ 2 - 1) qmax / (matHeunAlpha βΓ βK t₀ * c ^ 2) ≤
      (2 / Real.sqrt ((1 - βΓ - βK) * c)) ^ 2 := le_trans hstep1 (le_of_eq hstep2)
  have hsq_le : Real.sqrt (heunLmax (t₀ ^ 2 - 1) qmax / (matHeunAlpha βΓ βK t₀ * c ^ 2)) ≤
      Real.sqrt ((2 / Real.sqrt ((1 - βΓ - βK) * c)) ^ 2) := Real.sqrt_le_sqrt hratio
  rwa [Real.sqrt_sq (by positivity)] at hsq_le

/-- **Matrix Confluent Heun Isotropic-Edge Double Turning-Point Ceiling (`≤ 3 c^{-1/3}`):**
Direct reduction to `SplitDualSoninPolya.heun_double_tp_bound`. -/
theorem matrix_heun_isotropic_double_tp_ceiling {c βΓ βK : ℝ}
    (hc : 2 ≤ c) (hβΓ : 0 ≤ βΓ) (hβK : 0 ≤ βK) (hσ : 0 ≤ 1 - βΓ - βK) :
    let γ_eff : ℝ := -(2 * βΓ * c ^ 2)
    let κ_eff : ℝ := βK * c ^ 2
    let χ_eff : ℝ := c ^ 2 + γ_eff + κ_eff
    heunSDSPConst c χ_eff γ_eff κ_eff (Real.sqrt (1 + 2 * c ^ (-(2 : ℝ) / 3))) ≤
      3 * c ^ (-(1 : ℝ) / 3) := by
  intro γ_eff κ_eff χ_eff
  have hc_ne : c ≠ 0 := by linarith
  have hΔ : heunDelta c χ_eff γ_eff κ_eff = 0 := by
    unfold heunDelta
    dsimp only [χ_eff]
    ring
  have hγ : γ_eff ≤ 0 := by dsimp only [γ_eff]; nlinarith [sq_nonneg c]
  have hκ : 0 ≤ κ_eff := by dsimp only [κ_eff]; positivity
  have hσ_eff : 0 ≤ heunSigma c γ_eff κ_eff := by
    unfold heunSigma
    dsimp only [γ_eff, κ_eff]
    have hmax1 : max (-(-(2 * βΓ * c ^ 2))) (0 : ℝ) = 2 * βΓ * c ^ 2 := by
      rw [neg_neg]
      exact max_eq_left (by positivity)
    have hmax2 : max (βK * c ^ 2) (0 : ℝ) = βK * c ^ 2 := max_eq_left (by positivity)
    rw [hmax1, hmax2]
    have heq : 1 - 2 * βΓ * c ^ 2 / (2 * c ^ 2) - βK * c ^ 2 / c ^ 2 = 1 - βΓ - βK := by
      field_simp [hc_ne]
    linarith
  exact heun_double_tp_bound hc hΔ hγ hκ hσ_eff

/-- **Theorem 1.3c (Matrix Schrödinger Repulsive-Barrier Dimension-Free Envelope):**
For `-w'' + (V_att(x) + V_rep(x)) w = k² w` with `V_rep(x) = φ(x) B`, `0 ⪯ B ⪯ I`, `φ(x) < k²`,
`φ'(x) ≤ 0`, the scalar envelope `α(x) = 1 - φ(x) / k²` satisfies the exact cancellation
`α'(x) G₊(x) - α(x) P₊'(x) = (-φ'(x)) (I - B) ⪰ 0` with ZERO commutativity against `V_att`. -/
theorem matrix_schrodinger_envelope_ineq {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {k φ φ' : ℝ}
    (hk : 0 < k) (hφ' : φ' ≤ 0) (hB_ub : ((1 : Matrix n n ℂ) - B).PosSemidef) :
    let Gp : Matrix n n ℂ := (k ^ 2) • (1 : Matrix n n ℂ) - φ • B
    let Pp' : Matrix n n ℂ := (-φ') • B
    let α : ℝ := 1 - φ / k ^ 2
    let α' : ℝ := -φ' / k ^ 2
    (α' • Gp - α • Pp').PosSemidef := by
  intro Gp Pp' α α'
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hid : α' • Gp - α • Pp' = (-φ') • ((1 : Matrix n n ℂ) - B) := by
    dsimp only [Gp, Pp', α, α']
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
    push_cast
    field_simp [hk_c]
    ring
  rw [hid]
  exact posSemidef_smul_real (by linarith) hB_ub

end MatrixHeunAndSchrodinger

/-! ## Part 4b: Auxiliary Matrix Determinant-Derivative Bridge -/

/-! ## Part 5: Concrete Non-Vacuity `example` Witnesses -/

/-- **Witness 1 (Concrete `2 × 2` Non-Commuting Counterexample to Symmetrized Local Lyapunov Weight):**
With `P = [[3, 1], [1, 2]] ≻ 0` and `R = diag(1, 1/2) ≻ 0`, `[P, R] ≠ 0`, so the symmetrized
naive ansatz `Q = (P R + R P)/2, S = 0` is strictly NOT negative semidefinite:
`y = (1, 0, 0, 1)ᵀ` gives `Re(yᴴ 𝒟_naive y) = 1/2 > 0`. -/
example :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![3, 1; 1, 2]
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (1 / 2 : ℂ)]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (P * R + R * P)
    let y : (Fin 2 ⊕ Fin 2) → ℂ := Sum.elim ![1, 0] ![0, 1]
    P * R ≠ R * P ∧ 0 < sdspQuadFormRe (lyapunovD P Q 0 R 0 0 0) y := by
  intro P R Q y
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [P, R, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · unfold sdspQuadFormRe lyapunovD
    rw [star_sum_elim, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sum_elim_dotProduct_elim]
    simp only [P, R, Q, Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.conjTranspose_zero, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, Complex.star_def]
    norm_num

/-- **Witness 2 (PSD Trace Dominance Saturation at Rank 1):**
For `B₁ = [[1, 0], [0, 0]]` (rank 1), `Tr(B₁) = 1` saturates `B₁ ⪯ Tr(B₁) I`. -/
example :
    let B₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    B₁.PosSemidef ∧ ((B₁.trace).re • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B₁).PosSemidef := by
  intro B₁
  have hB₁ : B₁.PosSemidef := by
    have heq : B₁ = Matrix.diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B₁]
    rw [heq, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  exact ⟨hB₁, posSemidef_le_trace_smul_one hB₁⟩

/-- **Witness 3 (Dimension-Free Matrix Confluent Heun Simple-TP Ceiling at `c = 4, β_Γ = 1/4, β_K = 1/4`):**
Here `σ_mat = 1/2`, and for ANY dimension `n ≥ 1` and ANY non-commuting `Γ₋ ⪯ (1/2) C²`,
`K₊ ⪯ (1/4) C²` with `‖Q(t₀)‖₂ ≤ 4`, `C_mat(√(5/4)) ≤ 2 / √2`. -/
example :
    Real.sqrt (heunLmax ((Real.sqrt (1 + 1 / (4 : ℝ))) ^ 2 - 1) 4 /
      (matHeunAlpha (1 / 4) (1 / 4) (Real.sqrt (1 + 1 / 4)) * (4 : ℝ) ^ 2)) ≤
      2 / Real.sqrt ((1 - 1 / 4 - 1 / 4) * 4) :=
  matrix_heun_simple_tp_ceiling (c := 4) (βΓ := 1 / 4) (βK := 1 / 4) (qmax := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Witness 4 (Matrix Schrödinger Repulsive-Barrier Envelope at `k = 2, φ = 1, φ' = -1`):**
For `B = [[1/2, 0], [0, 1]] ⪯ I₂`, `α' G₊ - α P₊' ⪰ 0`. -/
example :
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, 1]
    (((1 : ℝ) / 2 ^ 2) • ((2 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 : ℝ) • B) -
      (1 - (1 : ℝ) / 2 ^ 2) • ((1 : ℝ) • B)).PosSemidef := by
  intro B
  have hB : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - B).PosSemidef := by
    have heq : (1 : Matrix (Fin 2) (Fin 2) ℂ) - B =
        Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [B]
    rw [heq, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · change (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ); rw [Complex.zero_le_real]; norm_num
    · change (0 : ℂ) ≤ ((0 : ℝ) : ℂ); rw [Complex.zero_le_real]
  simpa using matrix_schrodinger_envelope_ineq (B := B) (k := 2) (φ := 1) (φ' := -1)
    (by norm_num) (by norm_num) hB

end SplitDualSoninPolya
