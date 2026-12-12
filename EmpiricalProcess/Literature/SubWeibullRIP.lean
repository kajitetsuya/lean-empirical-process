/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullCovariance
import EmpiricalProcess.Literature.SubWeibullSparse
import EmpiricalProcess.Literature.SubWeibullCovarianceCentered

/-!
# Sparse operator norms of Gram matrices and restricted strong convexity

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Sections 4.2 and 4.3 (pp. 1406–1417). For independent random vectors `X₁, …, Xₙ ∈ ℝ^p`, with
`Σ̂ₙ = n⁻¹ ∑ᵢ Xᵢ Xᵢᵀ` and `Σₙ = n⁻¹ ∑ᵢ E Xᵢ Xᵢᵀ` (display (4.2)), the paper bounds
`RIPₙ(k) = sup {|θᵀ (Σ̂ₙ - Σₙ) θ| : ‖θ‖₀ ≤ k, ‖θ‖₂ ≤ 1}` (display (4.5)) in terms of
`Υ_{n,k} = sup {n⁻¹ ∑ᵢ Var((Xᵢᵀ θ)²) : ‖θ‖₀ ≤ k, ‖θ‖₂ = 1}` (Theorem 4.3), and deduces restricted
strong convexity of `Σ̂ₙ` (Theorem 4.4). The marginal sub-Weibull assumption is
`max_j ‖Xᵢ(j)‖_{ψ_α} ≤ K`, the joint one `sup_{‖θ‖₂ ≤ 1} ‖Xᵢᵀ θ‖_{ψ_α} ≤ K` (Definition 2.5).

## Main results

* `orliczNorm_psiExp_sum_mul_le`: `‖∑ᵢ aᵢ Yᵢ‖_{ψ_α} ≤ C_α (∑ᵢ |aᵢ|) K` for every `α > 0` and
  any number of summands with `‖Yᵢ‖_{ψ_α} ≤ K` (used without proof in the proof of
  Theorem 4.3(a)).
* `meas_exists_sparse_gramDeviation_gt_le`: **Theorem 4.3**, general form: with probability at
  least `1 - e · e^{-t}`, `|θᵀ (Σ̂ₙ - Σₙ) θ| ≤ 2U ‖θ‖₂²` for all `‖θ‖₀ ≤ k`, under
  `‖Xᵢᵀ θ‖_{ψ_α} ≤ L` on `Θ_k`.
* `meas_exists_rip_gt_le_marginal`, `meas_exists_rip_gt_le_joint`: **Theorem 4.3(a), (b)**.
* `meas_exists_sampleGram_lt_rsc_le` (general), `meas_exists_sampleGram_lt_rsc_le_marginal`,
  `meas_exists_sampleGram_lt_rsc_le_joint`: **Theorem 4.4**.

## Implementation notes

* Constants are this library's. `U = sparseGramBound α n Υ L (t + k log (36 p / k))` is the
  bound of Theorem 3.4 (`meas_exists_abs_avg_ge_le_subWeibullVarConst`) for the variables
  `(Xᵢᵀ x)² - E (Xᵢᵀ x)²`, `x` in the net. In place of the paper's `14`, `3 e^{-t}` and
  `log (2n)` this gives `2 e c₁` (`c₁ = subWeibullVarSigmaConst = 2 (2 + 2e √8)`), `e · e^{-t}`
  and `log (n + 1)`; the paper's `C_α` is explicit. The paper's `14 = 2 · 7` rests on its
  Gaussian constant `√6` (proved in `EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix`;
  the paper-constant form of Theorems 4.3–4.4 is not formalized).
* `Υ` and `L` are hypotheses bounding `Υ_{n,k}` and the `ψ_α` norms on `Θ_k`; the marginal and
  joint assumptions give `L = C_α √k K` and `L = K`.
* **Theorem 4.4.** The paper's proof (Appendix E.3, p. 1447) combines `RIPₙ(s) ≤ Ξ_{n,s}` with
  Lemma 12 of Loh and Wainwright (2012). That lemma needs a bound on `RIPₙ(2s')` to give
  `27 δ (‖θ‖₂² + ‖θ‖₁² / s')`; the paper's `54 / s` corresponds to `s' = s / 2`, which is exact
  for even `s`. For `s = 1` the bound on `RIPₙ(1)` controls only the diagonal of `Σ̂ₙ - Σₙ`, and
  the paper's (4.17)–(4.19) are false (deterministic counterexample and informal probabilistic
  counterexample at the end of the file). Here `RIPₙ(min (2s) p)` is bounded and the
  peeling bound `abs_dotProduct_mulVec_le_of_sparse` gives the constants `4U` and `4U / s` in
  place of `27 Ξ` and `54 Ξ / s`. The probability `1 - 3s (np)⁻¹` of the paper corresponds to
  `t = log (np / s)`; here `t ≥ 0` is free, and `λ_min(Σₙ)` is replaced by any `κ` with
  `θᵀ Σₙ θ ≥ κ ‖θ‖₂²`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory Matrix
open scoped ENNReal NNReal

section LinearCombination

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The constant `2 (1 + e) ^ (1 / α) e (1 / (α e)) ^ (1 / α)` of
`orliczNorm_psiExp_sum_mul_le`. -/
noncomputable def psiExpSumConst (α : ℝ) : ℝ :=
  2 * (1 + Real.exp 1) ^ (1 / α) * Real.exp 1 * (1 / α / Real.exp 1) ^ (1 / α)

theorem psiExpSumConst_pos {α : ℝ} (hα : 0 < α) : 0 < psiExpSumConst α := by
  unfold psiExpSumConst
  positivity

private theorem lpNorm_eq_eLpNorm {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {q : ℝ}
    (hq : 0 < q) :
    (∫⁻ ω, ENNReal.ofReal (|f ω| ^ q) ∂μ) ^ (1 / q) = eLpNorm f (ENNReal.ofReal q) μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    hf, ENNReal.toReal_ofReal hq.le]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]

/-- **Linear combinations of sub-Weibull variables**, for every `α > 0` and any number of
(possibly dependent) summands: `‖∑ᵢ aᵢ Yᵢ‖_{ψ_α} ≤ C_α (∑ᵢ |aᵢ|) K` whenever
`‖Yᵢ‖_{ψ_α} ≤ K`, with `C_α = psiExpSumConst α`. This is the step
`‖∑_{j ∈ S} Xᵢ²(j)‖_{ψ_{α/2}} ≤ C_α ∑_{j ∈ S} ‖Xᵢ(j)‖²_{ψ_α}` of the proof of Theorem 4.3(a)
(p. 1446) in the form used there; the paper gives no proof. The proof here goes through the
moment characterization (p. 1395) and Minkowski's inequality in `L^q`, `q ≥ 1`. -/
theorem orliczNorm_psiExp_sum_mul_le [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {ι : Type*}
    (s : Finset ι) {Y : ι → Ω → ℝ} (hY : ∀ i ∈ s, AEMeasurable (Y i) μ) {K : ℝ} (hK : 0 < K)
    (hKY : ∀ i ∈ s, orliczNorm (psiExp α) (Y i) μ ≤ ENNReal.ofReal K) (a : ι → ℝ) :
    orliczNorm (psiExp α) (fun ω => ∑ i ∈ s, a i * Y i ω) μ ≤
      ENNReal.ofReal (psiExpSumConst α * (∑ i ∈ s, |a i|) * K) := by
  set A := ∑ i ∈ s, |a i| with hA
  rcases (Finset.sum_nonneg fun i _ => abs_nonneg (a i) : 0 ≤ A).eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, a i = 0 := fun i hi => abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg (a j)).1 h0.symm i hi)
    have : (fun ω => ∑ i ∈ s, a i * Y i ω) = fun _ => 0 :=
      funext fun ω => Finset.sum_eq_zero fun i hi => by simp [hz i hi]
    rw [this, orliczNorm_psiExp_zero hα]
    exact zero_le
  set c := 2 * (1 / α / Real.exp 1) ^ (1 / α) with hc
  have hc0 : 0 < c := by positivity
  have hmeas : AEMeasurable (fun ω => ∑ i ∈ s, a i * Y i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i hi => (hY i hi).const_mul (a i)
  have hmom : ∀ q : ℝ, 1 ≤ q →
      (∫⁻ ω, ENNReal.ofReal (|∑ i ∈ s, a i * Y i ω| ^ q) ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (c * A * K * q ^ (1 / α)) := by
    intro q hq
    have hq0 : 0 < q := by linarith
    rw [lpNorm_eq_eLpNorm hmeas.aestronglyMeasurable hq0]
    have hsum : (fun ω => ∑ i ∈ s, a i * Y i ω) = ∑ i ∈ s, (a i • Y i) := by
      funext ω
      simp [Finset.sum_apply]
    rw [hsum]
    refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hq)).trans ?_
    have hterm : ∀ i ∈ s, eLpNorm (a i • Y i) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (|a i| * (c * K * q ^ (1 / α))) := by
      intro i hi
      rw [eLpNorm_const_smul, ← lpNorm_eq_eLpNorm (hY i hi).aestronglyMeasurable hq0]
      have h1 := lpNorm_le hα ((hKY i hi).trans_lt ENNReal.ofReal_lt_top) hq
      have h2 : ENNReal.ofReal (2 * (q / α / Real.exp 1) ^ (1 / α)) *
          orliczNorm (psiExp α) (Y i) μ ≤ ENNReal.ofReal (c * K * q ^ (1 / α)) := by
        calc ENNReal.ofReal (2 * (q / α / Real.exp 1) ^ (1 / α)) *
              orliczNorm (psiExp α) (Y i) μ
            ≤ ENNReal.ofReal (2 * (q / α / Real.exp 1) ^ (1 / α)) * ENNReal.ofReal K := by
              gcongr
              exact hKY i hi
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [hc, show q / α / Real.exp 1 = q * (1 / α / Real.exp 1) by ring,
                Real.mul_rpow hq0.le (by positivity)]
              ring
      calc ‖a i‖ₑ * (∫⁻ ω, ENNReal.ofReal (|Y i ω| ^ q) ∂μ) ^ (1 / q)
          ≤ ‖a i‖ₑ * ENNReal.ofReal (c * K * q ^ (1 / α)) := by
            gcongr
            exact h1.trans h2
        _ = _ := by rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    calc ∑ i ∈ s, eLpNorm (a i • Y i) (ENNReal.ofReal q) μ
        ≤ ∑ i ∈ s, ENNReal.ofReal (|a i| * (c * K * q ^ (1 / α))) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ i ∈ s, |a i| * (c * K * q ^ (1 / α))) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm
      _ = _ := by
          rw [← Finset.sum_mul]
          congr 1
          ring
  have h := orliczNorm_psiExp_le_of_moment hα (by positivity : 0 < c * A * K) hmeas hmom
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [psiExpSumConst, hc]
  ring

/-- `‖Z² - E Z²‖_{ψ_{α/2}} ≤ c_{α/2} L²` when `‖Z‖_{ψ_α} ≤ L` and `0 < α ≤ 2`
(`c_β = psiExpCenterConst β`): the identity `‖Z²‖_{ψ_{α/2}} = ‖Z‖²_{ψ_α}` and centering. -/
theorem orliczNorm_psiExp_sq_sub_integral_le [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2) {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) {L : ℝ} (hL : 0 ≤ L)
    (hLZ : orliczNorm (psiExp α) Z μ ≤ ENNReal.ofReal L) :
    orliczNorm (psiExp (α / 2)) (fun ω => Z ω ^ 2 - ∫ ω', Z ω' ^ 2 ∂μ) μ ≤
      ENNReal.ofReal (psiExpCenterConst (α / 2) * L ^ 2) := by
  have hβ : 0 < α / 2 := by positivity
  have hsq : orliczNorm (psiExp (α / 2)) (fun ω => Z ω ^ 2) μ =
      orliczNorm (psiExp α) Z μ ^ (2 : ℝ) := by
    have h := orliczNorm_psiExp_abs_rpow (μ := μ) hβ two_pos Z
    rw [show (2 : ℝ) * (α / 2) = α by ring] at h
    rw [← h]
    congr 1
    funext ω
    rw [Real.rpow_two, sq_abs]
  have hle : orliczNorm (psiExp (α / 2)) (fun ω => Z ω ^ 2) μ ≤ ENNReal.ofReal (L ^ 2) := by
    rw [hsq, ← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg hL two_pos.le]
    exact ENNReal.rpow_le_rpow hLZ two_pos.le
  refine (orliczNorm_psiExp_sub_integral_le hβ (by linarith) (hZ.pow_const 2)
    (hle.trans_lt ENNReal.ofReal_lt_top)).trans ?_
  rw [ENNReal.ofReal_mul (psiExpCenterConst_pos hβ).le]
  gcongr

end LinearCombination

section Gram

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

/-- The sample Gram matrix `Σ̂ₙ = n⁻¹ ∑ᵢ Xᵢ Xᵢᵀ` of display (4.2). -/
noncomputable def sampleGramMatrix (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun j l => (∑ i, X i ω j * X i ω l) / n

/-- The average Gram matrix `Σₙ = n⁻¹ ∑ᵢ E Xᵢ Xᵢᵀ` of display (4.2). -/
noncomputable def averageGramMatrix (μ : Measure Ω) (X : Fin n → Ω → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun j l => (∑ i, ∫ ω, X i ω j * X i ω l ∂μ) / n

theorem isSymm_sampleGramMatrix_sub (μ : Measure Ω) (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) :
    (sampleGramMatrix X ω - averageGramMatrix μ X).IsSymm := by
  refine Matrix.IsSymm.ext fun j l => ?_
  simp only [Matrix.sub_apply, sampleGramMatrix, averageGramMatrix, mul_comm]

private theorem dotProduct_mulVec_avg (c : Fin n → Fin p → Fin p → ℝ) (θ : Fin p → ℝ) :
    θ ⬝ᵥ (fun j l => (∑ i, c i j l) / n : Matrix (Fin p) (Fin p) ℝ) *ᵥ θ =
      (∑ i, ∑ j, ∑ l, θ j * c i j l * θ l) / n := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem dotProduct_sq_eq (x θ : Fin p → ℝ) :
    (x ⬝ᵥ θ) ^ 2 = ∑ j, ∑ l, θ j * (x j * x l) * θ l := by
  simp only [dotProduct, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

omit [MeasurableSpace Ω] in
/-- `θᵀ Σ̂ₙ θ = n⁻¹ ∑ᵢ (Xᵢᵀ θ)²`. -/
theorem dotProduct_sampleGramMatrix_mulVec (X : Fin n → Ω → Fin p → ℝ) (ω : Ω)
    (θ : Fin p → ℝ) :
    θ ⬝ᵥ sampleGramMatrix X ω *ᵥ θ = (∑ i, (X i ω ⬝ᵥ θ) ^ 2) / n := by
  have e : sampleGramMatrix X ω = fun j l => (∑ i, X i ω j * X i ω l) / n := rfl
  rw [e, dotProduct_mulVec_avg (fun i j l => X i ω j * X i ω l)]
  simp only [dotProduct_sq_eq]

/-- `θᵀ Σₙ θ = n⁻¹ ∑ᵢ E (Xᵢᵀ θ)²` when the products `Xᵢ(j) Xᵢ(l)` are integrable. -/
theorem dotProduct_averageGramMatrix_mulVec {μ : Measure Ω} {X : Fin n → Ω → Fin p → ℝ}
    (hint : ∀ i j l, Integrable (fun ω => X i ω j * X i ω l) μ) (θ : Fin p → ℝ) :
    θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ = (∑ i, ∫ ω, (X i ω ⬝ᵥ θ) ^ 2 ∂μ) / n := by
  have e : averageGramMatrix μ X = fun j l => (∑ i, ∫ ω, X i ω j * X i ω l ∂μ) / n := rfl
  rw [e, dotProduct_mulVec_avg (fun i j l => ∫ ω, X i ω j * X i ω l ∂μ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct_sq_eq]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    ((hint i j l).const_mul (θ j)).mul_const (θ l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => ((hint i j l).const_mul (θ j)).mul_const (θ l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_const_mul]

end Gram

section Bound

/-- The bound `e c₁ √(Υ s / n) + e C(α/2) c_{α/2} L² (log (n + 1)) ^ (2 / α) s ^ (2 / α) / n`
of Theorems 4.3 and 4.4 in this library's constants (`c₁ = subWeibullVarSigmaConst`,
`C = subWeibullVarConst`, `c_β = psiExpCenterConst β`): the bound of Theorem 3.4 for the
variables `(Xᵢᵀθ)² - E (Xᵢᵀθ)²`, with variance proxy `Υ`, `ψ_{α/2}` scale `c_{α/2} L²` and
`s = t + log |N|`. -/
noncomputable def sparseGramBound (α : ℝ) (n : ℕ) (Υ L s : ℝ) : ℝ :=
  Real.exp 1 * subWeibullVarSigmaConst * √(Υ * s / n) +
    Real.exp 1 * subWeibullVarConst (α / 2) * psiExpCenterConst (α / 2) * L ^ 2 *
      Real.log (n + 1) ^ (2 / α) * s ^ (2 / α) / n

theorem sparseGramBound_nonneg {α : ℝ} (hα : 0 < α) (n : ℕ) (Υ L : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ sparseGramBound α n Υ L s := by
  have h1 := subWeibullVarSigmaConst_pos
  have h2 := subWeibullVarConst_pos (α := α / 2) (by positivity)
  have h3 := psiExpCenterConst_pos (β := α / 2) (by positivity)
  have h4 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  unfold sparseGramBound
  positivity

theorem sparseGramBound_mono {α : ℝ} (hα : 0 < α) (n : ℕ) {Υ : ℝ} (hΥ : 0 ≤ Υ) (L : ℝ)
    {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') :
    sparseGramBound α n Υ L s ≤ sparseGramBound α n Υ L s' := by
  have h1 := subWeibullVarSigmaConst_pos
  have h2 := subWeibullVarConst_pos (α := α / 2) (by positivity)
  have h3 := psiExpCenterConst_pos (β := α / 2) (by positivity)
  have h4 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  unfold sparseGramBound
  gcongr

end Bound

/-- `‖θ‖₁ ≤ √k ‖θ‖₂` for `‖θ‖₀ ≤ k`. -/
theorem sum_abs_le_sqrt_card_mul {p k : ℕ} {θ : Fin p → ℝ}
    (hθ : (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k) :
    ∑ j, |θ j| ≤ √k * √(θ ⬝ᵥ θ) := by
  set S := Finset.univ.filter fun j => θ j ≠ 0 with hS
  have hsupp : ∑ j, |θ j| = ∑ j ∈ S, |θ j| := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      simp [h]
  have hcs : (∑ j ∈ S, |θ j|) ^ 2 ≤ S.card * ∑ j ∈ S, θ j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => |θ j|)
    simpa only [sq_abs] using this
  have hsub : ∑ j ∈ S, θ j ^ 2 ≤ θ ⬝ᵥ θ := by
    rw [dotProduct]
    simp only [← sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => sq_nonneg _
  rw [hsupp, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le (hcs.trans ?_)
  have hk : (S.card : ℝ) ≤ k := by exact_mod_cast hθ
  have h0 : 0 ≤ ∑ j ∈ S, θ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  calc (S.card : ℝ) * ∑ j ∈ S, θ j ^ 2 ≤ k * ∑ j ∈ S, θ j ^ 2 := by gcongr
    _ ≤ k * (θ ⬝ᵥ θ) := by gcongr

/-- The marginal sub-Weibull bound gives `‖xᵀ θ‖_{ψ_α} ≤ C_α √k K` for `‖θ‖₀ ≤ k`,
`‖θ‖₂ ≤ 1`, `C_α = psiExpSumConst α` (the bound `‖(Xᵢᵀθ)²‖_{ψ_{α/2}} ≤ C_α K² k` of the proof of
Theorem 4.3(a), p. 1446). -/
theorem orliczNorm_dotProduct_le_marginal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {p k : ℕ} {X : Ω → Fin p → ℝ}
    (hXm : Measurable X) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ j, orliczNorm (psiExp α) (fun ω => X ω j) μ ≤ ENNReal.ofReal K) (θ : Fin p → ℝ)
    (hθk : (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k) (hθ1 : θ ⬝ᵥ θ ≤ 1) :
    orliczNorm (psiExp α) (fun ω => X ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal (psiExpSumConst α * √k * K) := by
  have hC := psiExpSumConst_pos hα
  have hfun : (fun ω => X ω ⬝ᵥ θ) = fun ω => ∑ j, θ j * X ω j := by
    funext ω
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hfun]
  refine (orliczNorm_psiExp_sum_mul_le hα Finset.univ
    (fun j _ => ((measurable_pi_apply j).comp hXm).aemeasurable) hK
    (fun j _ => hKX j) θ).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := sum_abs_le_sqrt_card_mul hθk
  have h2 : √(θ ⬝ᵥ θ) ≤ 1 := Real.sqrt_le_one.2 hθ1
  have h3 : ∑ j, |θ j| ≤ √k := h1.trans (by
    have := Real.sqrt_nonneg (k : ℝ)
    nlinarith)
  have := mul_le_mul_of_nonneg_left h3 hC.le
  nlinarith

section Theorem43

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4.3** (p. 1408), general form, as a homogeneous bound. Let `X₁, …, Xₙ` be
independent random vectors in `ℝ^p` (`n ≥ 1`, `1 ≤ k ≤ p`, `0 < α ≤ 2`) such that
`‖Xᵢᵀ θ‖_{ψ_α} ≤ L` for every `θ` with `‖θ‖₀ ≤ k` and `‖θ‖₂ ≤ 1`, and let
`Υ ≥ n⁻¹ ∑ᵢ Var((Xᵢᵀ θ)²)` for all such `θ` (the paper's `Υ_{n,k}`). Then for every `t ≥ 0`,
with probability at least `1 - e · e^{-t}`,
`|θᵀ (Σ̂ₙ - Σₙ) θ| ≤ 2 U ‖θ‖₂²` for every `θ` with `‖θ‖₀ ≤ k`, where
`U = sparseGramBound α n Υ L (t + k log (36 p / k))`. The proof is the paper's (Appendix E.2,
pp. 1445–1446): a sparse `1/4`-net with at most `(36 p / k) ^ k` points
(`exists_isSparseNet_quarter`), the net reduction with factor `2`
(`abs_dotProduct_mulVec_le_of_isSparseNet`) and Theorem 3.4 for the centered squares, whose
`ψ_{α/2}` norms are at most `c_{α/2} L²`.

The paper's marginal and joint hypotheses are the special cases `L = C_α √k K`
(`meas_exists_rip_gt_le_marginal`) and `L = K` (`meas_exists_rip_gt_le_joint`). -/
theorem meas_exists_sparse_gramDeviation_gt_le {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkp : k ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {L : ℝ} (hL : 0 < L)
    (hLX : ∀ i (θ : Fin p → ℝ), (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k →
      θ ⬝ᵥ θ ≤ 1 → orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal L)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k ∧
        2 * sparseGramBound α n Υ L (t + k * Real.log (36 * p / k)) * (θ ⬝ᵥ θ) <
          |θ ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ θ|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  classical
  have hβ : 0 < α / 2 := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the net, restricted to sparse points of the unit ball
  obtain ⟨N₀, hN₀card, hnet₀⟩ := exists_isSparseNet_quarter hk hkp
  set N := N₀.filter fun x => (Finset.univ.filter fun j => x j ≠ 0).card ≤ k ∧ x ⬝ᵥ x ≤ 1
    with hNdef
  have hnet : IsSparseNet N k (1 / 4) := by
    intro θ hθk hθ1
    obtain ⟨x, hx, S, hS, hθS, hxS, hxx, hz⟩ := hnet₀ θ hθk hθ1
    exact ⟨x, Finset.mem_filter.2 ⟨hx, (card_filter_ne_zero_le_of_vanish hxS).trans hS, hxx⟩,
      S, hS, hθS, hxS, hxx, hz⟩
  have hNprop : ∀ x ∈ N, (Finset.univ.filter fun j => x j ≠ 0).card ≤ k ∧ x ⬝ᵥ x ≤ 1 :=
    fun x hx => (Finset.mem_filter.1 hx).2
  have hNcard : (N.card : ℝ) ≤ (36 * p / k) ^ k :=
    (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hN₀card
  have hNne : N.Nonempty := by
    obtain ⟨x, hx, -⟩ := hnet 0 (by simp) (by simp)
    exact ⟨x, hx⟩
  set q := N.card with hq
  have hq0 : 0 < q := Finset.card_pos.2 hNne
  set xs : Fin q → Fin p → ℝ := fun m => (N.equivFin.symm m : Fin p → ℝ) with hxs
  have hxsN : ∀ m, xs m ∈ N := fun m => (N.equivFin.symm m).2
  -- integrability
  have hdm : ∀ i (θ : Fin p → ℝ), Measurable fun ω => X i ω ⬝ᵥ θ := fun i θ =>
    ((continuous_id.dotProduct continuous_const).measurable).comp (hXm i)
  have hcoord : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal L := by
    intro i j
    have hcard : (Finset.univ.filter fun l => (Pi.single j (1 : ℝ) : Fin p → ℝ) l ≠ 0).card ≤ k :=
      (card_filter_ne_zero_le_of_vanish (S := {j}) fun l hl => by
        rw [Finset.mem_singleton] at hl
        simp [hl]).trans (by rw [Finset.card_singleton]; exact hk)
    have h := hLX i (Pi.single j 1) hcard (by simp)
    simpa using h
  have hltL : ENNReal.ofReal L < ENNReal.ofReal (L + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (lt_add_one L)
  have hsqint : ∀ i j, Integrable (fun ω => X i ω j ^ 2) μ := fun i j =>
    integrable_sq_of_orliczNorm_psiExp_lt hα ((measurable_pi_apply j).comp (hXm i)).aemeasurable
      ((hcoord i j).trans_lt hltL)
  have hprodint : ∀ i j l, Integrable (fun ω => X i ω j * X i ω l) μ := by
    intro i j l
    refine Integrable.mono' ((hsqint i j).add (hsqint i l))
      (((measurable_pi_apply j).comp (hXm i)).mul
        ((measurable_pi_apply l).comp (hXm i))).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [sq_abs (X i ω j), sq_abs (X i ω l), sq_nonneg (|X i ω j| - |X i ω l|)]
  have hsqx : ∀ i m, Integrable (fun ω => (X i ω ⬝ᵥ xs m) ^ 2) μ := fun i m =>
    integrable_sq_of_orliczNorm_psiExp_lt hα (hdm i _).aemeasurable
      ((hLX i _ (hNprop _ (hxsN m)).1 (hNprop _ (hxsN m)).2).trans_lt hltL)
  -- the centered squares on the net
  set W : Fin n → Ω → Fin q → ℝ := fun i ω m =>
    (X i ω ⬝ᵥ xs m) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ xs m) ^ 2 ∂μ with hW
  have hWm : ∀ i, Measurable (W i) := fun i =>
    measurable_pi_iff.2 fun m => ((hdm i _).pow_const 2).sub_const _
  have hindW : iIndepFun W μ := by
    refine hind.comp (fun i (v : Fin p → ℝ) (m : Fin q) =>
      (v ⬝ᵥ xs m) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ xs m) ^ 2 ∂μ) fun i => ?_
    exact measurable_pi_iff.2 fun m =>
      (((continuous_id.dotProduct continuous_const).pow 2).measurable).sub_const _
  have hmeanW : ∀ i m, ∫ ω, W i ω m ∂μ = 0 := by
    intro i m
    simp only [hW]
    rw [integral_sub (hsqx i m) (integrable_const _)]
    simp
  have hK0 : 0 < psiExpCenterConst (α / 2) * L ^ 2 := by
    have := psiExpCenterConst_pos hβ
    positivity
  have hKW : ∀ i m, orliczNorm (psiExp (α / 2)) (fun ω => W i ω m) μ ≤
      ENNReal.ofReal (psiExpCenterConst (α / 2) * L ^ 2) := fun i m =>
    orliczNorm_psiExp_sq_sub_integral_le hα hα2 (hdm i _).aemeasurable hL.le
      (hLX i _ (hNprop _ (hxsN m)).1 (hNprop _ (hxsN m)).2)
  have hΓ : ∀ m, (∑ i, ∫ ω, W i ω m ^ 2 ∂μ) / n ≤ Υ := fun m =>
    hΥ _ (hNprop _ (hxsN m)).1 (hNprop _ (hxsN m)).2
  have h34 := meas_exists_abs_avg_ge_le_subWeibullVarConst hβ hn hq0 hWm hindW hmeanW hK0 hKW
    hΓ t
  -- comparison of the bounds
  have hΥ0 : 0 ≤ Υ := by
    have h := hΥ 0 (by simp) (by simp)
    simpa using h
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq0)
  have hlogq : Real.log q ≤ k * Real.log (36 * p / k) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hq0) hNcard
  set U := sparseGramBound α n Υ L (t + k * Real.log (36 * p / k)) with hU
  have hUq : Real.exp 1 * subWeibullVarSigmaConst * √(Υ * (t + Real.log q) / n) +
      Real.exp 1 * subWeibullVarConst (α / 2) * (psiExpCenterConst (α / 2) * L ^ 2) *
        Real.log (n + 1) ^ (1 / (α / 2)) * (t + Real.log q) ^ (1 / min (α / 2) 1) / n ≤ U := by
    have hmin : min (α / 2) 1 = α / 2 := min_eq_left (by linarith)
    have h2α : 1 / (α / 2) = 2 / α := by field_simp
    rw [hmin, h2α]
    refine le_trans (le_of_eq ?_) (sparseGramBound_mono hα n hΥ0 L (by linarith)
      (by linarith : t + Real.log q ≤ t + k * Real.log (36 * p / k)))
    unfold sparseGramBound
    ring
  have hU0 : 0 ≤ U := sparseGramBound_nonneg hα n Υ L (by linarith)
  -- the event inclusion
  refine (measure_mono fun ω hω => ?_).trans h34
  obtain ⟨θ, hθk, hlt⟩ := hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hcon
  have hΛ : ∀ x ∈ N, |x ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ x| ≤ U := by
    intro x hx
    set m := N.equivFin ⟨x, hx⟩ with hm
    have hxm : xs m = x := by simp [hxs, hm]
    have hid : x ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ x =
        (∑ i, W i ω m) / n := by
      rw [sub_mulVec, dotProduct_sub, dotProduct_sampleGramMatrix_mulVec,
        dotProduct_averageGramMatrix_mulVec hprodint, ← sub_div]
      simp only [hW, hxm, Finset.sum_sub_distrib]
    rw [hid]
    exact ((hcon m).trans_le hUq).le
  have hred := abs_dotProduct_mulVec_le_of_isSparseNet (isSymm_sampleGramMatrix_sub μ X ω)
    (by norm_num) (by norm_num) hnet hΛ hθk
  have e2 : U / (1 - 2 * (1 / 4 : ℝ)) = 2 * U := by ring
  rw [e2] at hred
  exact absurd hlt (not_lt.2 hred)

/-- **Theorem 4.3(a)** (p. 1408, (4.7)), marginal sub-Weibull case, with this library's
constants. Let `X₁, …, Xₙ` be independent random vectors in `ℝ^p` with `‖Xᵢ(j)‖_{ψ_α} ≤ K` for
all `i, j` (`0 < α ≤ 2`, `K > 0`, `n ≥ 1`, `1 ≤ k ≤ p`) and `Υ ≥ Υ_{n,k}`. For every `t ≥ 0`,
with probability at least `1 - e · e^{-t}`,
`RIPₙ(k) = sup_{‖θ‖₀ ≤ k, ‖θ‖₂ ≤ 1} |θᵀ (Σ̂ₙ - Σₙ) θ| ≤ 2 U` with
`U = sparseGramBound α n Υ (C_α √k K) (t + k log (36 p / k))`, `C_α = psiExpSumConst α`, that is
`2U = 2e c₁ √(Υ (t + k log (36p/k)) / n) +
2e C(α/2) c_{α/2} C_α² K² k (log (n + 1)) ^ (2/α) (t + k log (36p/k)) ^ (2/α) / n`.
The paper has `14` for `2e c₁`, `3 e^{-t}` for `e · e^{-t}` and `log (2n)` for `log (n + 1)`
(which is smaller). -/
theorem meas_exists_rip_gt_le_marginal {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {n p k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hkp : k ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k ∧ θ ⬝ᵥ θ ≤ 1 ∧
        2 * sparseGramBound α n Υ (psiExpSumConst α * √k * K) (t + k * Real.log (36 * p / k)) <
          |θ ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ θ|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  have hC := psiExpSumConst_pos hα
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hL : 0 < psiExpSumConst α * √k * K := by positivity
  have hLX := fun i θ hθk hθ1 =>
    orliczNorm_dotProduct_le_marginal (μ := μ) hα (k := k) (X := X i) (hXm i) hK (hKX i) θ hθk hθ1
  have h := meas_exists_sparse_gramDeviation_gt_le hα hα2 hn hk hkp hXm hind hL hLX hΥ ht
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨θ, hθk, hθ1, hlt⟩ := hω
  refine ⟨θ, hθk, lt_of_le_of_lt ?_ hlt⟩
  have hU0 := sparseGramBound_nonneg hα n Υ (psiExpSumConst α * √k * K)
    (s := t + k * Real.log (36 * p / k)) (by
      have : 0 ≤ Real.log (36 * p / k) := Real.log_nonneg (by
        rw [le_div_iff₀ hk0]
        have : (k : ℝ) ≤ p := by exact_mod_cast hkp
        linarith)
      positivity)
  nlinarith

/-- **Theorem 4.3(b)** (p. 1408, (4.8)), joint sub-Weibull case, with this library's constants:
if `‖Xᵢᵀ θ‖_{ψ_α} ≤ K` for all `‖θ‖₂ ≤ 1` (the paper's `‖Xᵢ‖_{J,ψ_α} ≤ K`; only `k`-sparse
`θ` are used), then with probability at least `1 - e · e^{-t}`, `RIPₙ(k) ≤ 2 U` with
`U = sparseGramBound α n Υ K (t + k log (36 p / k))`. -/
theorem meas_exists_rip_gt_le_joint {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {n p k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hkp : k ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i (θ : Fin p → ℝ), θ ⬝ᵥ θ ≤ 1 →
      orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k ∧ θ ⬝ᵥ θ ≤ 1 ∧
        2 * sparseGramBound α n Υ K (t + k * Real.log (36 * p / k)) <
          |θ ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ θ|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := meas_exists_sparse_gramDeviation_gt_le hα hα2 hn hk hkp hXm hind hK
    (fun i θ _ hθ1 => hKX i θ hθ1) hΥ ht
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨θ, hθk, hθ1, hlt⟩ := hω
  refine ⟨θ, hθk, lt_of_le_of_lt ?_ hlt⟩
  have hU0 := sparseGramBound_nonneg hα n Υ K (s := t + k * Real.log (36 * p / k)) (by
      have : 0 ≤ Real.log (36 * p / k) := Real.log_nonneg (by
        rw [le_div_iff₀ hk0]
        have : (k : ℝ) ≤ p := by exact_mod_cast hkp
        linarith)
      positivity)
  nlinarith

end Theorem43

section Theorem44

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4.4** (p. 1412, restricted strong convexity), general form, with this library's
constants. Let `X₁, …, Xₙ` be independent random vectors in `ℝ^p` (`n, p ≥ 1`, `s ≥ 1`,
`0 < α ≤ 2`), put `k = min (2s) p`, and suppose `‖Xᵢᵀ θ‖_{ψ_α} ≤ L` and
`n⁻¹ ∑ᵢ Var((Xᵢᵀ θ)²) ≤ Υ` for every `θ` with `‖θ‖₀ ≤ k` and `‖θ‖₂ ≤ 1`, and
`θᵀ Σₙ θ ≥ κ ‖θ‖₂²` for all `θ` (for instance `κ = λ_min(Σₙ)`). Then for every `t ≥ 0`, with
probability at least `1 - e · e^{-t}`, simultaneously for all `θ ∈ ℝ^p`,
`θᵀ Σ̂ₙ θ ≥ (κ - 4U) ‖θ‖₂² - 4U ‖θ‖₁² / s`, `U = sparseGramBound α n Υ L (t + k log (36p/k))`.

Deviations from the paper. The paper's proof (Appendix E.3, pp. 1446–1447) bounds `RIPₙ(s)` by
Theorem 4.3 and applies Lemma 12 of Loh and Wainwright (2012), which needs a bound on
`RIPₙ(2s')` to give `27 δ (‖θ‖₂² + ‖θ‖₁² / s')`; the paper's `54 / s` corresponds to
`s' = s / 2`. Here `RIPₙ(2s)` (through `k = min (2s) p`) is bounded and the peeling bound
`abs_dotProduct_mulVec_le_of_sparse` (constant `2`) replaces Lemma 12; the paper's step with
`s' = s / 2` is exact for even `s`. For `s = 1` the paper's statement is false: for
`Xᵢ = (εᵢ₁, εᵢ₂)` independent Rademacher, `α = 2`, `p = 2`, `Σₙ = I`, `Υ_{n,1} = 0` and
`Ξ_{n,1} = O((log n)² / n)`; with `θ = (1, -1)`, `θᵀ Σ̂ₙ θ = 2 - 2a`, `a = n⁻¹ ∑ᵢ εᵢ₁ εᵢ₂`, and
(4.17)/(4.19) would force `a ≤ 135 Ξ_{n,1}` with probability at least `1 - 3 / (2n)`, while
`P(a > n^{-1/2}) → P(Z > 1) ≈ 0.16` (informal, not formalized; the deterministic failure is the
example at the end of the file). The probability `1 - 3s(np)⁻¹` of the paper is
the choice `t = log (np / s)`; here `t` is free. -/
theorem meas_exists_sampleGram_lt_rsc_le {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {n p s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {L : ℝ} (hL : 0 < L)
    (hLX : ∀ i (θ : Fin p → ℝ), (Finset.univ.filter fun j => θ j ≠ 0).card ≤ min (2 * s) p →
      θ ⬝ᵥ θ ≤ 1 → orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal L)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ,
      (Finset.univ.filter fun j => θ j ≠ 0).card ≤ min (2 * s) p → θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ θ : Fin p → ℝ, θ ⬝ᵥ sampleGramMatrix X ω *ᵥ θ <
        (κ - 4 * sparseGramBound α n Υ L
          (t + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ)))) *
            (θ ⬝ᵥ θ) -
        4 * sparseGramBound α n Υ L
          (t + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) *
            (∑ j, |θ j|) ^ 2 / s} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  have hk : 0 < min (2 * s) p := lt_min (by omega) hp
  have hkp : min (2 * s) p ≤ p := min_le_right _ _
  have hk0 : (0 : ℝ) < ((min (2 * s) p : ℕ) : ℝ) := by exact_mod_cast hk
  have h := meas_exists_sparse_gramDeviation_gt_le hα hα2 hn hk hkp hXm hind hL hLX hΥ ht
  set U := sparseGramBound α n Υ L
    (t + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) with hU
  have hU0 : 0 ≤ U := sparseGramBound_nonneg hα n Υ L (by
    have : 0 ≤ Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ)) := Real.log_nonneg (by
      rw [le_div_iff₀ hk0]
      have : ((min (2 * s) p : ℕ) : ℝ) ≤ p := by exact_mod_cast hkp
      linarith)
    positivity)
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨θ, hθ⟩ := hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
  have hδ : ∀ w : Fin p → ℝ, (Finset.univ.filter fun j => w j ≠ 0).card ≤ 2 * s →
      |w ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ w| ≤ 2 * U * (w ⬝ᵥ w) := by
    intro w hw
    refine hcon w (le_min hw ((Finset.card_filter_le _ _).trans ?_))
    simp
  have h1 := dotProduct_mulVec_ge_of_sparse hs (isSymm_sampleGramMatrix_sub μ X ω)
    (by positivity) hδ θ
  have h2 := hκ θ
  have e1 : 2 * (2 * U) * (θ ⬝ᵥ θ) = 4 * U * (θ ⬝ᵥ θ) := by ring
  have e2 : 2 * (2 * U) * (∑ j, |θ j|) ^ 2 / s = 4 * U * (∑ j, |θ j|) ^ 2 / s := by ring
  have e3 : (κ - 4 * U) * (θ ⬝ᵥ θ) = κ * (θ ⬝ᵥ θ) - 4 * U * (θ ⬝ᵥ θ) := by ring
  rw [e1, e2] at h1
  rw [e3] at hθ
  linarith

/-- **Theorem 4.4(a)** (p. 1412, (4.17)), marginal sub-Weibull case, with this library's
constants: under `‖Xᵢ(j)‖_{ψ_α} ≤ K` the conclusion of `meas_exists_sampleGram_lt_rsc_le` holds
with `L = C_α √k K`, `k = min (2s) p`, `C_α = psiExpSumConst α`; the second term of `U` is then
of the paper's form `C K² k (log (n + 1)) ^ (2/α) (t + k log (36p/k)) ^ (2/α) / n`. -/
theorem meas_exists_sampleGram_lt_rsc_le_marginal {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p s : ℕ} (hn : 0 < n) (hs : 0 < s) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ,
      (Finset.univ.filter fun j => θ j ≠ 0).card ≤ min (2 * s) p → θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ θ : Fin p → ℝ, θ ⬝ᵥ sampleGramMatrix X ω *ᵥ θ <
        (κ - 4 * sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
          (t + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ)))) *
            (θ ⬝ᵥ θ) -
        4 * sparseGramBound α n Υ (psiExpSumConst α * √((min (2 * s) p : ℕ) : ℝ) * K)
          (t + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) *
            (∑ j, |θ j|) ^ 2 / s} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  have hk : 0 < min (2 * s) p := lt_min (by omega) hp
  have hk0 : (0 : ℝ) < ((min (2 * s) p : ℕ) : ℝ) := by exact_mod_cast hk
  have hC := psiExpSumConst_pos hα
  exact meas_exists_sampleGram_lt_rsc_le hα hα2 hn hs hp hXm hind (by positivity)
    (fun i θ hθk hθ1 => orliczNorm_dotProduct_le_marginal hα (hXm i) hK (hKX i) θ hθk hθ1)
    hΥ hκ ht

/-- **Theorem 4.4(b)** (p. 1413, (4.18)), joint sub-Weibull case, with this library's
constants: under `‖Xᵢᵀ θ‖_{ψ_α} ≤ K` for all `‖θ‖₂ ≤ 1` the conclusion of
`meas_exists_sampleGram_lt_rsc_le` holds with `L = K`. -/
theorem meas_exists_sampleGram_lt_rsc_le_joint {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p s : ℕ} (hn : 0 < n) (hs : 0 < s) (hp : 0 < p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i (θ : Fin p → ℝ), θ ⬝ᵥ θ ≤ 1 →
      orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ,
      (Finset.univ.filter fun j => θ j ≠ 0).card ≤ min (2 * s) p → θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ θ : Fin p → ℝ, θ ⬝ᵥ sampleGramMatrix X ω *ᵥ θ <
        (κ - 4 * sparseGramBound α n Υ K
          (t + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ)))) *
            (θ ⬝ᵥ θ) -
        4 * sparseGramBound α n Υ K
          (t + ((min (2 * s) p : ℕ) : ℝ) * Real.log (36 * p / ((min (2 * s) p : ℕ) : ℝ))) *
            (∑ j, |θ j|) ^ 2 / s} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) :=
  meas_exists_sampleGram_lt_rsc_le hα hα2 hn hs hp hXm hind hK
    (fun i θ _ hθ1 => hKX i θ hθ1) hΥ hκ ht

end Theorem44

/-! ### Non-vacuity and the case `s = 1` of Theorem 4.4 -/

/-- `|∑ⱼ εⱼ θⱼ| ≤ √2` for signs `εⱼ` and `‖θ‖₂ ≤ 1` in `ℝ²`. -/
theorem abs_sum_boolSign_mul_le (w : Fin 2 → Bool) {θ : Fin 2 → ℝ} (hθ : θ ⬝ᵥ θ ≤ 1) :
    |∑ j, boolSign (w j) * θ j| ≤ √2 := by
  have h1 : ∑ j, |boolSign (w j) * θ j| = ∑ j, |θ j| :=
    Finset.sum_congr rfl fun j _ => by rw [abs_mul, boolSign_abs_eq_one, one_mul]
  have h2 := sum_abs_le_sqrt_card_mul (k := 2) (θ := θ)
    ((Finset.card_filter_le _ _).trans (by simp))
  have h3 : √(θ ⬝ᵥ θ) ≤ 1 := Real.sqrt_le_one.2 hθ
  have h4 : (0 : ℝ) ≤ √((2 : ℕ) : ℝ) := Real.sqrt_nonneg _
  calc |∑ j, boolSign (w j) * θ j| ≤ ∑ j, |boolSign (w j) * θ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ √((2 : ℕ) : ℝ) * √(θ ⬝ᵥ θ) := h1 ▸ h2
    _ ≤ √((2 : ℕ) : ℝ) * 1 := by gcongr
    _ = √2 := by norm_num

/-- `E (εₐ θ₀ + ε_b θ₁)² = θ₀² + θ₁²` for distinct Rademacher coordinates `a ≠ b`. -/
theorem integral_sq_boolSign_add_boolSign {m : ℕ} {a b : Fin m} (hab : a ≠ b)
    (θ : Fin 2 → ℝ) :
    ∫ v, (boolSign (v a) * θ 0 + boolSign (v b) * θ 1) ^ 2 ∂(rademacherMeasure m) =
      θ 0 ^ 2 + θ 1 ^ 2 := by
  have hsq : ∀ c : Bool, boolSign c ^ 2 = 1 := fun c => by
    rw [← sq_abs, boolSign_abs_eq_one, one_pow]
  have h : ∀ v : Fin m → Bool, (boolSign (v a) * θ 0 + boolSign (v b) * θ 1) ^ 2 =
      (θ 0 ^ 2 + θ 1 ^ 2) + 2 * θ 0 * θ 1 * (boolSign (v a) * boolSign (v b)) := fun v => by
    linear_combination θ 0 ^ 2 * hsq (v a) + θ 1 ^ 2 * hsq (v b)
  rw [integral_congr_ae (ae_of_all _ h), integral_add (integrable_const _) Integrable.of_finite,
    integral_const_mul, integral_boolSign_mul_boolSign, ite_eq_right_of_eq_false _ _ (eq_false hab)]
  simp

/-- `E (Xᵢᵀ θ)² = ‖θ‖₂²` and `|Xᵢᵀ θ| ≤ √2` for Rademacher vectors in `ℝ²`. -/
private theorem integral_sq_dotProduct_rademacher {n : ℕ} (i : Fin n) (θ : Fin 2 → ℝ) :
    ∫ ω, ((fun j => boolSign (ω i j)) ⬝ᵥ θ) ^ 2
      ∂(Measure.pi fun _ : Fin n => rademacherMeasure 2) = θ ⬝ᵥ θ := by
  rw [integral_pi_rademacherMeasure_comp i (fun v => ((fun j => boolSign (v j)) ⬝ᵥ θ) ^ 2)]
  simp only [dotProduct, Fin.sum_univ_two]
  rw [integral_sq_boolSign_add_boolSign (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- The variance proxy `Υ = 16` for Rademacher vectors in `ℝ²`. -/
private theorem varianceProxy_rademacher {n : ℕ} (hn : 0 < n) {θ : Fin 2 → ℝ}
    (hθ : θ ⬝ᵥ θ ≤ 1) :
    (∑ i, ∫ ω, (((fun j => boolSign (ω i j)) ⬝ᵥ θ) ^ 2 -
      ∫ ω', ((fun j => boolSign (ω' i j)) ⬝ᵥ θ) ^ 2
        ∂(Measure.pi fun _ : Fin n => rademacherMeasure 2)) ^ 2
          ∂(Measure.pi fun _ : Fin n => rademacherMeasure 2)) / n ≤ 16 := by
  refine avg_le_of_forall_le hn fun i => ?_
  have h := integral_sub_integral_sq_le_of_abs_le
    (μ := Measure.pi fun _ : Fin n => rademacherMeasure 2) (c := 2)
    (Z := fun ω => ((fun j => boolSign (ω i j)) ⬝ᵥ θ) ^ 2) fun ω => by
      have h1 := abs_sum_boolSign_mul_le (ω i) hθ
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [abs_pow]
      calc |(fun j => boolSign (ω i j)) ⬝ᵥ θ| ^ 2 ≤ √2 ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 2 := h2
  exact h.trans (by norm_num)

/-- **Theorem 4.3(b)** for `n` independent Rademacher vectors in `ℝ²` (`k = 2`,
`K = √2 (log 2) ^ (-1/α)`, `Υ = 16`). Here `Σₙ = I` and the off-diagonal entry of `Σ̂ₙ - Σₙ` is
the random average `n⁻¹ ∑ᵢ εᵢ₁ εᵢ₂`, so the bounded event is not degenerate. -/
example {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {t : ℝ} (ht : 0 ≤ t) :=
  meas_exists_rip_gt_le_joint (μ := Measure.pi fun _ : Fin n => rademacherMeasure 2) hα hα2
    (p := 2) (k := 2) hn two_pos le_rfl (X := fun i ω j => boolSign (ω i j))
    (fun _ => measurable_of_countable _)
    (iIndepFun_pi (X := fun _ (v : Fin 2 → Bool) j => boolSign (v j))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := √2 / Real.log 2 ^ (1 / α)) (by positivity)
    (fun i θ hθ => orliczNorm_psiExp_le_of_abs_le hα (by positivity) fun ω =>
      abs_sum_boolSign_mul_le (ω i) hθ)
    (Υ := 16) (fun θ _ hθ => varianceProxy_rademacher hn hθ) ht

/-- **Theorem 4.4(b)** for `n` independent Rademacher vectors in `ℝ²` (`s = 1`, `k = 2`,
`K = √2 (log 2) ^ (-1/α)`, `Υ = 16`, `κ = 1` since `Σₙ = I`); `Σ̂ₙ` is random. -/
example {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) {t : ℝ} (ht : 0 ≤ t) :=
  meas_exists_sampleGram_lt_rsc_le_joint
    (μ := Measure.pi fun _ : Fin n => rademacherMeasure 2) hα hα2 (p := 2) (s := 1) hn
    one_pos two_pos (X := fun i ω j => boolSign (ω i j)) (fun _ => measurable_of_countable _)
    (iIndepFun_pi (X := fun _ (v : Fin 2 → Bool) j => boolSign (v j))
      fun _ => (measurable_of_countable _).aemeasurable)
    (K := √2 / Real.log 2 ^ (1 / α)) (by positivity)
    (fun i θ hθ => orliczNorm_psiExp_le_of_abs_le hα (by positivity) fun ω =>
      abs_sum_boolSign_mul_le (ω i) hθ)
    (Υ := 16) (fun θ _ hθ => varianceProxy_rademacher hn hθ) (κ := 1)
    (fun θ => by
      rw [dotProduct_averageGramMatrix_mulVec (fun _ _ _ => Integrable.of_finite)]
      simp only [integral_sq_dotProduct_rademacher]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ hn0, one_mul]) ht

/-- **The deterministic step of Theorem 4.4 fails for `s = 1`.** The symmetric matrix
`M = [[0, 1], [1, 0]]` has `|wᵀ M w| = 0` for every `w` with `‖w‖₀ ≤ 1` (so `RIP(1) = 0`), but
`θ = (1, -1)` gives `θᵀ M θ = -2`; no bound `|θᵀ M θ| ≤ c δ (‖θ‖₂² + ‖θ‖₁²)` with `δ = RIP(1)`
can hold. The probabilistic statement (4.17)–(4.19) at `s = 1` is false as well (informal
argument, not formalized): for `Xᵢ = (εᵢ₁, εᵢ₂)` independent Rademacher, `α = 2`, `p = 2`, one
has `Σₙ = I`, `Υ_{n,1} = 0` and `Ξ_{n,1} = O((log n)² / n)`; with `θ = (1, -1)`,
`θᵀ Σ̂ₙ θ = 2 - 2a`, `a = n⁻¹ ∑ᵢ εᵢ₁ εᵢ₂`, and (4.17) would force `a ≤ 135 Ξ_{n,1}` with
probability at least `1 - 3 / (2n)`, while `P(a > n^{-1/2}) → P(Z > 1) ≈ 0.16`. -/
example : (∀ w : Fin 2 → ℝ, (Finset.univ.filter fun j => w j ≠ 0).card ≤ 1 →
      w ⬝ᵥ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = 0) ∧
    (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, -1] = -2 := by
  refine ⟨fun w hw => ?_, by simp [dotProduct, mulVec, Fin.sum_univ_two]; norm_num⟩
  have h : w 0 = 0 ∨ w 1 = 0 := by
    by_contra h
    push Not at h
    have : (Finset.univ.filter fun j => w j ≠ 0) = Finset.univ := by
      ext j
      fin_cases j <;> simp [h.1, h.2]
    rw [this] at hw
    simp at hw
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases h with h | h <;> simp [h]

end EmpiricalProcess
