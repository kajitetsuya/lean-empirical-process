/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullVarianceMoments
import Mathlib.Algebra.Order.Chebyshev

/-!
# Covariance estimation, sparse quadratic forms and restricted eigenvalues

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Section 4.1.1 (p. 1405) passes from Gram matrices to covariance matrices: for independent random
vectors `X₁, …, Xₙ ∈ ℝ^p`, with `X̄ = n⁻¹ ∑ Xᵢ` and `μ̄ = n⁻¹ ∑ E Xᵢ`,
`Σ̂* = n⁻¹ ∑ (Xᵢ - X̄)(Xᵢ - X̄)ᵀ` and `Σ* = n⁻¹ ∑ E (Xᵢ - μ̄)(Xᵢ - μ̄)ᵀ` (display (4.4)),
Theorem 4.2 bounds `Δ*ₙ = max_{j,k} |Σ̂*(j, k) - Σ*(j, k)|`. Sections 4.2 and 4.3 (pp. 1406–1412)
bound sparse quadratic forms of `Σ̂ₙ - Σₙ` (`RIPₙ(k)`, display (4.5)) and transfer the restricted
eigenvalue condition (4.15) from `Σₙ` to `Σ̂ₙ` through the elementwise maximum `Δₙ`.

## Main results

* `sampleCov_sub_averageCov_eq`: the identity `Σ̂* - Σ* = (Σ̃* - Σ*) - (X̄ - μ̄)(X̄ - μ̄)ᵀ` of the
  proof of Theorem 4.2 (p. 1445), `Σ̃* = n⁻¹ ∑ (Xᵢ - μ̄)(Xᵢ - μ̄)ᵀ`.
* `meas_exists_abs_sampleCov_sub_ge_le`: **Theorem 4.2** in the form its proof gives: with
  probability at least `1 - 2e · e^{-t}`, `Δ*ₙ < U₁ + U₂²`, where `U₁` is the bound of
  Theorem 4.1 for the vectors `Xᵢ - μ̄` and `U₂` the bound of Theorem 3.4 for `Xᵢ - E Xᵢ`.
* `abs_quadForm_le_card_support_mul`: `|θᵀ M θ| ≤ ‖θ‖₀ ‖θ‖₂² max_{j,k} |M(j, k)|`, the
  deterministic inequality `RIPₙ(k) ≤ k Δₙ` of Section 4.2 (p. 1407).
* `meas_exists_sparse_quadForm_ge_le`: the resulting tail bound for `RIPₙ(k)` (the "easier but
  sub-optimal bound" of p. 1407, as a tail bound in place of the expectation bound (4.6)).
* `abs_quadForm_le_of_cone`, `quadForm_ge_of_cone`: the restricted eigenvalue transfer
  (Section 4.3, p. 1412; van de Geer and Bühlmann 2009, Lemma 10.1, as cited there): on the cone
  `‖θ_{Sᶜ}‖₁ ≤ ξ ‖θ_S‖₁`, `θᵀ Σ̂ θ ≥ θᵀ Σ θ - (1 + ξ)² |S| Δ ‖θ‖₂²`.

## Implementation notes

* **Theorem 4.2.** The proof (p. 1445) bounds `Δ*ₙ` by the Gram-matrix deviation of
  `Xᵢ - μ̄` plus `‖X̄ - μ̄‖²_∞`, applies Theorem 4.1 to the first and Theorem 3.4 to the second,
  and absorbs the square of the Theorem 3.4 bound into the Theorem 4.1 bound. Its display (E.2)
  writes the last term as `C K² (log 2n) ^ (2 / α) (t + log p) ^ (2 / α) / n²`; Theorem 3.4 gives
  the exponent `2 / α*` with `α* = min {α, 1}`, so for `1 < α ≤ 2` the term is
  `C K² (log 2n) ^ (2 / α) (t + log p)² / n²`, which is not bounded by a multiple of
  `K² (log 2n) ^ (2 / α) (t + 2 log p) ^ (2 / α) / n` uniformly in `t` and `n`. The paper's final
  display is therefore established by its proof only for `α ≤ 1`. The theorem here keeps the
  square `U₂²` explicit, which is valid for every `0 < α ≤ 2`.
* The gap is closed in `EmpiricalProcess.Literature.SubWeibullCovarianceCentered`: for
  `1 < α ≤ 2`, Theorem 3.1 bounds `|X̄(j) - μ̄(j)|` by a term of order
  `K (√s' + s' ^ (1 / α)) / √n`, whose square is of order `K² (s' + s' ^ (2 / α)) / n`, and the
  paper's final display follows (`meas_exists_abs_sampleCov_sub_ge_le_of_one_lt'`).
* The ψ_α bounds enter as `‖Xᵢ(j) - μ̄(j)‖_{ψ_α} ≤ K₁` and `‖Xᵢ(j) - E Xᵢ(j)‖_{ψ_α} ≤ K₂`
  (the paper derives them from `‖Xᵢ(j)‖_{ψ_α} ≤ K` with constants absorbed in `C_α`). The
  probability bound is `2e · e^{-t} < 6 e^{-t}`. The constants are this library's
  (`subWeibullVarSigmaConst`, `subWeibullVarConst`), from the unconditional Theorems 3.4 and 4.1
  in `EmpiricalProcess.Literature.SubWeibullVarianceMoments`.
* Theorems 4.3 and 4.4 are in `EmpiricalProcess.Literature.SubWeibullRIP` and Theorem 4.5 in
  `EmpiricalProcess.Literature.SubWeibullLasso`, with the net, peeling and Lasso steps that the
  paper takes from the literature proved in `EmpiricalProcess.Literature.SubWeibullSparse`.
  Theorem 4.5 for every `γ > 0` is in `EmpiricalProcess.Literature.SubWeibullLassoGeneral` and
  Theorem 4.6 in `EmpiricalProcess.Literature.SubWeibullLassoPolynomial`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

/-- The sample covariance matrix `Σ̂*(j, k) = n⁻¹ ∑ᵢ (Xᵢ(j) - X̄(j)) (Xᵢ(k) - X̄(k))` of display
(4.4). -/
noncomputable def sampleCovarianceMatrix (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) (j k : Fin p) :
    ℝ :=
  (∑ i, (X i ω j - (∑ l, X l ω j) / n) * (X i ω k - (∑ l, X l ω k) / n)) / n

/-- The average mean vector `μ̄(j) = n⁻¹ ∑ᵢ E Xᵢ(j)` of display (4.4). -/
noncomputable def averageMeanVector (μ : Measure Ω) (X : Fin n → Ω → Fin p → ℝ) (j : Fin p) :
    ℝ :=
  (∑ i, ∫ ω, X i ω j ∂μ) / n

/-- The population covariance matrix `Σ*(j, k) = n⁻¹ ∑ᵢ E (Xᵢ(j) - μ̄(j)) (Xᵢ(k) - μ̄(k))` of
display (4.4). -/
noncomputable def averageCovarianceMatrix (μ : Measure Ω) (X : Fin n → Ω → Fin p → ℝ)
    (j k : Fin p) : ℝ :=
  (∑ i, ∫ ω, (X i ω j - averageMeanVector μ X j) * (X i ω k - averageMeanVector μ X k) ∂μ) / n

end Definitions

section Identity

/-- The centering identity: for reals `xᵢ, yᵢ` and centers `a, b`,
`n⁻¹ ∑ (xᵢ - x̄)(yᵢ - ȳ) = n⁻¹ ∑ (xᵢ - a)(yᵢ - b) - (x̄ - a)(ȳ - b)`. -/
theorem avg_mul_centered_eq {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) (a b : ℝ) :
    (∑ i, (x i - (∑ l, x l) / n) * (y i - (∑ l, y l) / n)) / n =
      (∑ i, (x i - a) * (y i - b)) / n - ((∑ l, x l) / n - a) * ((∑ l, y l) / n - b) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p : ℕ}

/-- The identity `Σ̂* - Σ* = (Σ̃* - Σ*) - (X̄ - μ̄)(X̄ - μ̄)ᵀ` of the proof of **Theorem 4.2**
(p. 1445), coordinatewise, with `Σ̃* = n⁻¹ ∑ (Xᵢ - μ̄)(Xᵢ - μ̄)ᵀ` and
`X̄(j) - μ̄(j) = n⁻¹ ∑ᵢ (Xᵢ(j) - E Xᵢ(j))`. -/
theorem sampleCov_sub_averageCov_eq (hn : 0 < n) (X : Fin n → Ω → Fin p → ℝ) (ω : Ω)
    (j k : Fin p) :
    sampleCovarianceMatrix X ω j k - averageCovarianceMatrix μ X j k =
      (∑ i, ((X i ω j - averageMeanVector μ X j) * (X i ω k - averageMeanVector μ X k) -
        ∫ ω', (X i ω' j - averageMeanVector μ X j) * (X i ω' k - averageMeanVector μ X k) ∂μ))
          / n -
      ((∑ i, (X i ω j - ∫ ω', X i ω' j ∂μ)) / n) *
        ((∑ i, (X i ω k - ∫ ω', X i ω' k ∂μ)) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sampleCovarianceMatrix, avg_mul_centered_eq hn _ _ (averageMeanVector μ X j)
    (averageMeanVector μ X k), averageCovarianceMatrix, Finset.sum_sub_distrib, sub_div,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_div, sub_div]
  simp only [averageMeanVector]
  ring

end Identity

section Theorem42

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4.2** (p. 1405), in the form its proof gives, with this library's constants. Let
`X₁, …, Xₙ` be independent random vectors in `ℝ^p` (`n, p ≥ 1`), `0 < α ≤ 2`, and let
`‖Xᵢ(j) - μ̄(j)‖_{ψ_α} ≤ K₁` and `‖Xᵢ(j) - E Xᵢ(j)‖_{ψ_α} ≤ K₂` for all `i, j`,
`A² ≥ n⁻¹ ∑ᵢ Var((Xᵢ(j) - μ̄(j))(Xᵢ(k) - μ̄(k)))` for all `j, k` (the paper's `A*²_{n,p}`), and
`Γ ≥ n⁻¹ ∑ᵢ Var(Xᵢ(j))` for all `j`. For every real `t`, with `s = t + log (p²)` and
`s' = t + log p`, with probability at least `1 - 2e · e^{-t}`,
`max_{j,k} |Σ̂*(j, k) - Σ*(j, k)| < U₁ + U₂²`, where
`U₁ = e c₁ √(A² s / n) + e C(α/2) c_{α/2} K₁² (log (n + 1)) ^ (2 / α) s ^ (2 / α) / n` is the
bound of Theorem 4.1 for the vectors `Xᵢ - μ̄`, and
`U₂ = e c₁ √(Γ s' / n) + e C(α) K₂ (log (n + 1)) ^ (1 / α) s' ^ (1 / α*) / n` that of
Theorem 3.4 for `Xᵢ - E Xᵢ` (`c₁ = subWeibullVarSigmaConst`, `C = subWeibullVarConst`,
`c_β = psiExpCenterConst β`, `α* = min {α, 1}`). The paper's display absorbs `U₂²` into the second
term of `U₁`; this is justified by its proof only for `α ≤ 1` (see the module notes).

Deviation from the paper: the `ψ_α` bounds are the hypotheses `K₁` (for `Xᵢ(j) - μ̄(j)`) and `K₂`
(for `Xᵢ(j) - E Xᵢ(j)`) in place of the paper's `‖Xᵢ(j)‖_{ψ_α} ≤ K`. The paper's form would follow
with `K₁, K₂ ≤ c_α K`, by the quasi-triangle inequality for `ψ_α` and `|E X| ≤ c ‖X‖_{ψ_α}`; that
corollary is not proved here. -/
theorem meas_exists_abs_sampleCov_sub_ge_le {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hK₁X : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j - averageMeanVector μ X j) μ ≤
      ENNReal.ofReal K₁)
    (hK₂X : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j - ∫ ω', X i ω' j ∂μ) μ ≤
      ENNReal.ofReal K₂)
    {A2 : ℝ} (hA : ∀ j k, (∑ i, ∫ ω, ((X i ω j - averageMeanVector μ X j) *
      (X i ω k - averageMeanVector μ X k) - ∫ ω', (X i ω' j - averageMeanVector μ X j) *
        (X i ω' k - averageMeanVector μ X k) ∂μ) ^ 2 ∂μ) / n ≤ A2)
    {Γ : ℝ} (hΓ : ∀ j, (∑ i, ∫ ω, (X i ω j - ∫ ω', X i ω' j ∂μ) ^ 2 ∂μ) / n ≤ Γ) (t : ℝ) :
    μ {ω | ∃ j k,
        Real.exp 1 * subWeibullVarSigmaConst * √(A2 * (t + Real.log (p * p)) / n) +
          Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) * K₁ ^ 2 *
            Real.log (n + 1) ^ (2 / α) * (t + Real.log (p * p)) ^ (2 / α) / n +
        (Real.exp 1 * subWeibullVarSigmaConst * √(Γ * (t + Real.log p) / n) +
          Real.exp 1 * subWeibullVarConst α * K₂ * Real.log (n + 1) ^ (1 / α) *
            (t + Real.log p) ^ (1 / min α 1) / n) ^ 2 ≤
        |sampleCovarianceMatrix X ω j k - averageCovarianceMatrix μ X j k|} ≤
      ENNReal.ofReal (2 * Real.exp 1 * Real.exp (-t)) := by
  set m := averageMeanVector μ X with hm
  -- the vectors `Xᵢ - μ̄`
  set Y : Fin n → Ω → Fin p → ℝ := fun i ω j => X i ω j - m j with hY
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp (hXm i)).sub_const _
  have hindY : iIndepFun Y μ :=
    hind.comp (fun _ (x : Fin p → ℝ) (j : Fin p) => x j - m j)
      fun _ => measurable_pi_iff.2 fun j => (measurable_pi_apply j).sub_const _
  have h41 := meas_exists_abs_avg_mul_sub_ge_le_subWeibullVarConst hα hα2 hn hp hYm hindY hK₁
    hK₁X hA t
  -- the vectors `Xᵢ - E Xᵢ`
  set Z : Fin n → Ω → Fin p → ℝ := fun i ω j => X i ω j - ∫ ω', X i ω' j ∂μ with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp (hXm i)).sub_const _
  have hindZ : iIndepFun Z μ :=
    hind.comp (fun i (x : Fin p → ℝ) (j : Fin p) => x j - ∫ ω', X i ω' j ∂μ)
      fun _ => measurable_pi_iff.2 fun j => (measurable_pi_apply j).sub_const _
  have hXint : ∀ i j, Integrable (fun ω => X i ω j) μ := by
    intro i j
    have hZi : Integrable (fun ω => X i ω j - ∫ ω', X i ω' j ∂μ) μ :=
      integrable_of_orliczNorm_psiExp_lt hα
        (((measurable_pi_apply j).comp (hXm i)).sub_const _).aemeasurable
        ((hK₂X i j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
          (lt_add_one K₂)))
    exact (hZi.add (integrable_const (∫ ω', X i ω' j ∂μ))).congr
      (ae_of_all _ fun ω => by simp)
  have hZmean : ∀ i j, ∫ ω, Z i ω j ∂μ = 0 := by
    intro i j
    simp only [hZ]
    rw [integral_sub (hXint i j) (integrable_const _), integral_const]
    simp
  have h34 := meas_exists_abs_avg_ge_le_subWeibullVarConst hα hn hp hZm hindZ hZmean hK₂ hK₂X
    hΓ t
  -- the union bound
  set U₁ := Real.exp 1 * subWeibullVarSigmaConst * √(A2 * (t + Real.log (p * p)) / n) +
    Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) * K₁ ^ 2 *
      Real.log (n + 1) ^ (2 / α) * (t + Real.log (p * p)) ^ (2 / α) / n with hU₁
  set U₂ := Real.exp 1 * subWeibullVarSigmaConst * √(Γ * (t + Real.log p) / n) +
    Real.exp 1 * subWeibullVarConst α * K₂ * Real.log (n + 1) ^ (1 / α) *
      (t + Real.log p) ^ (1 / min α 1) / n with hU₂
  have hsub : {ω | ∃ j k, U₁ + U₂ ^ 2 ≤
      |sampleCovarianceMatrix X ω j k - averageCovarianceMatrix μ X j k|} ⊆
      {ω | ∃ j k, U₁ ≤ |(∑ i, (Y i ω j * Y i ω k - ∫ ω', Y i ω' j * Y i ω' k ∂μ)) / n|} ∪
        {ω | ∃ j, U₂ ≤ |(∑ i, Z i ω j) / n|} := by
    intro ω hω
    obtain ⟨j, k, hjk⟩ := hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hid := sampleCov_sub_averageCov_eq (μ := μ) hn X ω j k
    have hD : |(∑ i, Z i ω j) / n| * |(∑ i, Z i ω k) / n| < U₂ * U₂ :=
      mul_lt_mul'' (h2 j) (h2 k) (abs_nonneg _) (abs_nonneg _)
    have hG := h1 j k
    rw [hid] at hjk
    have : U₁ + U₂ ^ 2 < U₁ + U₂ ^ 2 := by
      calc U₁ + U₂ ^ 2 ≤ _ := hjk
        _ ≤ _ := abs_sub _ _
        _ = |(∑ i, (Y i ω j * Y i ω k - ∫ ω', Y i ω' j * Y i ω' k ∂μ)) / n| +
            |(∑ i, Z i ω j) / n| * |(∑ i, Z i ω k) / n| := by rw [abs_mul]
        _ < U₁ + U₂ * U₂ := add_lt_add hG hD
        _ = U₁ + U₂ ^ 2 := by ring
    exact lt_irrefl _ this
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h41 h34).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end Theorem42

section SparseQuadraticForms

/-- `|θᵀ M θ| ≤ ‖θ‖₀ ‖θ‖₂² D` whenever `|M(j, k)| ≤ D` for all `j, k`: the deterministic
inequality `RIPₙ(k) ≤ k ‖Σ̂ₙ - Σₙ‖_∞` of Section 4.2 (p. 1407), from
`|θᵀ M θ| ≤ ‖θ‖₁² D` and `‖θ‖₁² ≤ ‖θ‖₀ ‖θ‖₂²`. -/
theorem abs_quadForm_le_card_support_mul {p : ℕ} (M : Fin p → Fin p → ℝ) (θ : Fin p → ℝ)
    {D : ℝ} (hD : ∀ j k, |M j k| ≤ D) :
    |∑ j, ∑ k, θ j * M j k * θ k| ≤
      D * (Finset.univ.filter fun j => θ j ≠ 0).card * ∑ j, θ j ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ⟨0, hp⟩ ⟨0, hp⟩)
  set s := Finset.univ.filter fun j => θ j ≠ 0 with hs
  have hl1 : |∑ j, ∑ k, θ j * M j k * θ k| ≤ D * (∑ j, |θ j|) ^ 2 := by
    calc |∑ j, ∑ k, θ j * M j k * θ k| ≤ ∑ j, ∑ k, |θ j * M j k * θ k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j, ∑ k, |θ j| * D * |θ k| := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_mul]
          gcongr
          exact hD j k
      _ = D * (∑ j, |θ j|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hsupp : ∑ j, |θ j| = ∑ j ∈ s, |θ j| := by
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      simp [h]
  have hsq : ∑ j ∈ s, θ j ^ 2 ≤ ∑ j, θ j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => sq_nonneg _
  have hcs : (∑ j ∈ s, |θ j|) ^ 2 ≤ s.card * ∑ j ∈ s, θ j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j => |θ j|)
    simpa only [sq_abs] using this
  calc |∑ j, ∑ k, θ j * M j k * θ k| ≤ D * (∑ j, |θ j|) ^ 2 := hl1
    _ = D * (∑ j ∈ s, |θ j|) ^ 2 := by rw [hsupp]
    _ ≤ D * (s.card * ∑ j ∈ s, θ j ^ 2) := mul_le_mul_of_nonneg_left hcs hD0
    _ ≤ D * (s.card * ∑ j, θ j ^ 2) := by gcongr
    _ = _ := by ring

end SparseQuadraticForms

section SparseTail

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Tail bound for `RIPₙ(k)` through the elementwise maximum** (Section 4.2, p. 1407: the
"easier but generally sub-optimal" bound, here as a tail bound in place of the expectation bound
(4.6)). Under the hypotheses of Theorem 4.1 (`meas_exists_abs_avg_mul_sub_ge_le_subWeibullVarConst`)
and for every `k ≥ 1`, with probability at least `1 - e · e^{-t}`, every `θ ∈ ℝ^p` with
`‖θ‖₀ ≤ k` and `‖θ‖₂ ≤ 1` satisfies `|θᵀ (Σ̂ₙ - Σₙ) θ| < k U₁`, where `U₁` is the bound of
Theorem 4.1 and `Σ̂ₙ - Σₙ = n⁻¹ ∑ᵢ (Xᵢ Xᵢᵀ - E Xᵢ Xᵢᵀ)` (display (4.2)). -/
theorem meas_exists_sparse_quadForm_ge_le {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) {A2 : ℝ}
    (hA : ∀ j k, (∑ i, ∫ ω, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂μ) ^ 2 ∂μ) / n ≤
      A2) {k : ℕ} (hk : 0 < k) (t : ℝ) :
    μ {ω | ∃ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k ∧
        ∑ j, θ j ^ 2 ≤ 1 ∧
        k * (Real.exp 1 * subWeibullVarSigmaConst * √(A2 * (t + Real.log (p * p)) / n) +
          Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) * K ^ 2 *
            Real.log (n + 1) ^ (2 / α) * (t + Real.log (p * p)) ^ (2 / α) / n) ≤
        |∑ j, ∑ l, θ j * ((∑ i, (X i ω j * X i ω l - ∫ ω', X i ω' j * X i ω' l ∂μ)) / n) *
          θ l|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  have h41 := meas_exists_abs_avg_mul_sub_ge_le_subWeibullVarConst hα hα2 hn hp hXm hind hK
    hKX hA t
  refine (measure_mono fun ω hω => ?_).trans h41
  obtain ⟨θ, hcard, hθ, hge⟩ := hω
  set U₁ := Real.exp 1 * subWeibullVarSigmaConst * √(A2 * (t + Real.log (p * p)) / n) +
    Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) * K ^ 2 *
      Real.log (n + 1) ^ (2 / α) * (t + Real.log (p * p)) ^ (2 / α) / n
  set G : Fin p → Fin p → ℝ := fun j l =>
    (∑ i, (X i ω j * X i ω l - ∫ ω', X i ω' j * X i ω' l ∂μ)) / n with hG
  by_contra hcon
  simp only [mem_ofPred_eq, not_exists, not_le] at hcon
  have hne : (Finset.univ : Finset (Fin p × Fin p)).Nonempty := ⟨(⟨0, hp⟩, ⟨0, hp⟩), by simp⟩
  set D := Finset.univ.sup' hne fun jl => |G jl.1 jl.2| with hDdef
  have hDlt : D < U₁ := (Finset.sup'_lt_iff hne).2 fun jl _ => hcon jl.1 jl.2
  have hDle : ∀ j l, |G j l| ≤ D := fun j l =>
    Finset.le_sup' (fun jl : Fin p × Fin p => |G jl.1 jl.2|) (Finset.mem_univ (j, l))
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hDle ⟨0, hp⟩ ⟨0, hp⟩)
  have hq := abs_quadForm_le_card_support_mul G θ hDle
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : ((Finset.univ.filter fun j => θ j ≠ 0).card : ℝ) ≤ k := by exact_mod_cast hcard
  have hS0 : 0 ≤ ∑ j, θ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : D * (Finset.univ.filter fun j => θ j ≠ 0).card * ∑ j, θ j ^ 2 ≤ D * k := by
    calc D * (Finset.univ.filter fun j => θ j ≠ 0).card * ∑ j, θ j ^ 2
        ≤ D * k * 1 := by gcongr
      _ = D * k := mul_one _
  have h2 : D * k < k * U₁ := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left hDlt (by linarith)
  have : |∑ j, ∑ l, θ j * G j l * θ l| < k * U₁ := hq.trans_lt (h1.trans_lt h2)
  exact absurd hge (not_le.2 this)

end SparseTail

section RestrictedEigenvalue

/-- On the cone `‖θ_{Sᶜ}‖₁ ≤ ξ ‖θ_S‖₁` (`ξ ≥ 0`), `|θᵀ M θ| ≤ (1 + ξ)² |S| ‖θ‖₂² D` whenever
`|M(j, k)| ≤ D`: from `‖θ‖₁ ≤ (1 + ξ) ‖θ_S‖₁ ≤ (1 + ξ) √|S| ‖θ‖₂`. This is the deterministic step
behind the restricted eigenvalue bound of Section 4.3 (p. 1412), an elementary form of the
transfer the paper attributes to van de Geer and Bühlmann (2009, Lemma 10.1). -/
theorem abs_quadForm_le_of_cone {p : ℕ} (M : Fin p → Fin p → ℝ) (θ : Fin p → ℝ) {D : ℝ}
    (hD : ∀ j k, |M j k| ≤ D) (S : Finset (Fin p)) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hcone : ∑ j ∈ Sᶜ, |θ j| ≤ ξ * ∑ j ∈ S, |θ j|) :
    |∑ j, ∑ k, θ j * M j k * θ k| ≤ D * (1 + ξ) ^ 2 * S.card * ∑ j, θ j ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ⟨0, hp⟩ ⟨0, hp⟩)
  have hl1 : |∑ j, ∑ k, θ j * M j k * θ k| ≤ D * (∑ j, |θ j|) ^ 2 := by
    calc |∑ j, ∑ k, θ j * M j k * θ k| ≤ ∑ j, ∑ k, |θ j * M j k * θ k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j, ∑ k, |θ j| * D * |θ k| := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_mul]
          gcongr
          exact hD j k
      _ = D * (∑ j, |θ j|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hsplit : ∑ j, |θ j| ≤ (1 + ξ) * ∑ j ∈ S, |θ j| := by
    rw [← Finset.sum_add_sum_compl S]
    linarith
  have hS0 : 0 ≤ ∑ j ∈ S, |θ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hcs : (∑ j ∈ S, |θ j|) ^ 2 ≤ S.card * ∑ j ∈ S, θ j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => |θ j|)
    simpa only [sq_abs] using this
  have hsq : ∑ j ∈ S, θ j ^ 2 ≤ ∑ j, θ j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg _
  have hL1 : (∑ j, |θ j|) ^ 2 ≤ (1 + ξ) ^ 2 * (S.card * ∑ j, θ j ^ 2) := by
    calc (∑ j, |θ j|) ^ 2 ≤ ((1 + ξ) * ∑ j ∈ S, |θ j|) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) hsplit 2
      _ = (1 + ξ) ^ 2 * (∑ j ∈ S, |θ j|) ^ 2 := by ring
      _ ≤ (1 + ξ) ^ 2 * (S.card * ∑ j ∈ S, θ j ^ 2) := by gcongr
      _ ≤ (1 + ξ) ^ 2 * (S.card * ∑ j, θ j ^ 2) := by gcongr
  calc |∑ j, ∑ k, θ j * M j k * θ k| ≤ D * (∑ j, |θ j|) ^ 2 := hl1
    _ ≤ D * ((1 + ξ) ^ 2 * (S.card * ∑ j, θ j ^ 2)) := mul_le_mul_of_nonneg_left hL1 hD0
    _ = _ := by ring

/-- **Restricted eigenvalue transfer** (Section 4.3, p. 1412), an elementary form of the
transfer the paper attributes to van de Geer and Bühlmann (2009, Lemma 10.1); it is not a
formalization of that lemma. If `|Σ̂(j, k) - Σ(j, k)| ≤ Δ` for all `j, k`, `θ` lies in the cone
`‖θ_{Sᶜ}‖₁ ≤ ξ ‖θ_S‖₁` (`ξ ≥ 0`) and `θᵀ Σ θ ≥ φ ‖θ‖₂²`, then
`θᵀ Σ̂ θ ≥ (φ - (1 + ξ)² |S| Δ) ‖θ‖₂²`. With the tail bounds for `Δₙ` of Theorem 4.1 this gives
the restricted eigenvalue condition (4.15) for `Σ̂ₙ` under (4.16). -/
theorem quadForm_ge_of_cone {p : ℕ} (Sh Sg : Fin p → Fin p → ℝ) (θ : Fin p → ℝ) {Δ φ : ℝ}
    (hΔ : ∀ j k, |Sh j k - Sg j k| ≤ Δ) (S : Finset (Fin p)) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hcone : ∑ j ∈ Sᶜ, |θ j| ≤ ξ * ∑ j ∈ S, |θ j|)
    (hφ : φ * ∑ j, θ j ^ 2 ≤ ∑ j, ∑ k, θ j * Sg j k * θ k) :
    (φ - (1 + ξ) ^ 2 * S.card * Δ) * ∑ j, θ j ^ 2 ≤ ∑ j, ∑ k, θ j * Sh j k * θ k := by
  have h := abs_quadForm_le_of_cone (fun j k => Sh j k - Sg j k) θ hΔ S hξ hcone
  have e : ∑ j, ∑ k, θ j * (Sh j k - Sg j k) * θ k =
      ∑ j, ∑ k, θ j * Sh j k * θ k - ∑ j, ∑ k, θ j * Sg j k * θ k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e] at h
  have := neg_abs_le (∑ j, ∑ k, θ j * Sh j k * θ k - ∑ j, ∑ k, θ j * Sg j k * θ k)
  nlinarith

end RestrictedEigenvalue

/-! ### Non-vacuity -/

section Example

/-- The fair coin on `Bool`. -/
private noncomputable abbrev coinCov : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- A Rademacher variable on `Bool`. -/
private noncomputable def signCov (b : Bool) : ℝ := if b then 1 else -1

private theorem sq_signCov (b : Bool) : signCov b ^ 2 = 1 := by
  cases b <;> simp [signCov]

private theorem integral_signCov : ∫ ω, signCov ω ∂coinCov = 0 := by
  rw [coinCov, integral_bernoulliMeasure]
  norm_num [signCov]

private theorem orliczNorm_psiExp_signCov_lt_top {α : ℝ} (hα : 0 < α) :
    orliczNorm (psiExp α) signCov coinCov < ⊤ := by
  refine (isSubWeibull_iff_moment hα (measurable_of_finite _).aemeasurable).2
    ⟨1, one_pos, fun p hp => ?_⟩
  have h1 : ∀ b : Bool, |signCov b| = 1 := fun b => by cases b <;> simp [signCov]
  simp only [h1, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, ENNReal.one_rpow, one_mul]
  exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) (by positivity))

/-- The hypotheses of Theorem 4.2 (`meas_exists_abs_sampleCov_sub_ge_le`) hold for one
Rademacher vector (`n = p = 1`), with `K₁ = K₂ = ‖ε‖_{ψ_α} + 1`, `A² = 0` and `Γ = 1`; here
`Σ* = 1` and `Σ̂* = 0`, so `Δ*ₙ = 1`. The example only checks the hypotheses; it does not apply
the theorem. -/
example {α : ℝ} (hα : 0 < α) :
    let X : Fin 1 → Bool → Fin 1 → ℝ := fun _ b _ => signCov b
    let K := (orliczNorm (psiExp α) signCov coinCov).toReal + 1
    (∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j - averageMeanVector coinCov X j) coinCov ≤
      ENNReal.ofReal K) ∧
    (∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j - ∫ ω', X i ω' j ∂coinCov) coinCov ≤
      ENNReal.ofReal K) ∧
    (∀ j k, (∑ i, ∫ ω, ((X i ω j - averageMeanVector coinCov X j) *
      (X i ω k - averageMeanVector coinCov X k) - ∫ ω', (X i ω' j - averageMeanVector coinCov X j) *
        (X i ω' k - averageMeanVector coinCov X k) ∂coinCov) ^ 2 ∂coinCov) / (1 : ℕ) ≤ 0) ∧
    (∀ j, (∑ i, ∫ ω, (X i ω j - ∫ ω', X i ω' j ∂coinCov) ^ 2 ∂coinCov) / (1 : ℕ) ≤ 1) ∧
    sampleCovarianceMatrix X true 0 0 = 0 ∧ averageCovarianceMatrix coinCov X 0 0 = 1 := by
  intro X K
  have hm : ∀ j, averageMeanVector coinCov X j = 0 := fun j => by
    simp [averageMeanVector, X, integral_signCov]
  have hK : orliczNorm (psiExp α) signCov coinCov ≤ ENNReal.ofReal K :=
    (lt_ofReal_toReal_add (orliczNorm_psiExp_signCov_lt_top hα) one_pos).le
  refine ⟨fun i j => ?_, fun i j => ?_, fun j k => ?_, fun j => ?_, ?_, ?_⟩
  · simpa [X, hm] using hK
  · simpa [X, integral_signCov] using hK
  · simp [X, hm, ← sq, sq_signCov]
  · simp [X, integral_signCov, sq_signCov]
  · simp [sampleCovarianceMatrix, X]
  · simp [averageCovarianceMatrix, X, hm, ← sq, sq_signCov]

/-- Non-vacuity of `abs_quadForm_le_of_cone` (`p = 1`, `θ = 1`, `M = 1`, `S = {0}`, `ξ = 0`): the
bound `1 ≤ 1` is attained. -/
example : |∑ _j : Fin 1, ∑ _k : Fin 1, (1 : ℝ) * 1 * 1| ≤
    1 * (1 + 0) ^ 2 * (Finset.univ : Finset (Fin 1)).card * ∑ _j : Fin 1, (1 : ℝ) ^ 2 :=
  abs_quadForm_le_of_cone (fun _ _ => 1) (fun _ => 1) (fun _ _ => by simp) Finset.univ le_rfl
    (by simp)

/-- Non-vacuity of `quadForm_ge_of_cone` (`p = 1`, `Σ̂ = Σ = 1`, `Δ = 0`, `φ = 1`): the bound
`1 ≤ 1` is attained. -/
example : (1 - (1 + 0) ^ 2 * (Finset.univ : Finset (Fin 1)).card * 0) *
    ∑ _j : Fin 1, (1 : ℝ) ^ 2 ≤ ∑ _j : Fin 1, ∑ _k : Fin 1, (1 : ℝ) * 1 * 1 :=
  quadForm_ge_of_cone (fun _ _ => 1) (fun _ _ => 1) (fun _ => 1) (fun _ _ => by simp)
    Finset.univ le_rfl (by simp) (by simp)

/-! `meas_exists_sparse_quadForm_ge_le` has no separate example: its hypotheses are those of
Theorem 4.1 together with `k ≥ 1`, and the non-vacuity example for Theorem 4.1 in
`EmpiricalProcess.Literature.SubWeibullApplications` satisfies them. -/

end Example

end EmpiricalProcess
