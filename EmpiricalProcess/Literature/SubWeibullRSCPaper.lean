/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix

/-!
# Restricted strong convexity with the paper's constants, and display (E.3) for `γ > 1`

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Sections 4.2–4.4 (pp. 1406–1422) and Appendices E.2–E.4 (pp. 1445–1450). For independent random
vectors `X₁, …, Xₙ ∈ ℝ^p` with `Σ̂ₙ = n⁻¹ ∑ᵢ Xᵢ Xᵢᵀ` and `Σₙ = n⁻¹ ∑ᵢ E Xᵢ Xᵢᵀ` (display (4.2)),
Theorem 4.3 bounds `RIPₙ(k) = sup {|θᵀ (Σ̂ₙ - Σₙ) θ| : ‖θ‖₀ ≤ k, ‖θ‖₂ ≤ 1}` with the constant
`14`, Theorem 4.4 deduces `θᵀ Σ̂ₙ θ ≥ (λ_min(Σₙ) - 27 Ξ_{n,s}) ‖θ‖₂² - 54 Ξ_{n,s} ‖θ‖₁² / s` with
`Ξ^{(M)}_{n,s} = 14√2 √(Υ_{n,s} s log (36np/s) / n) + C_α K² s (log (2n)) ^ (2/α)
(s log (36np/s)) ^ (2/α) / n`, and Theorem 4.5 bounds the Lasso error under the condition (4.30)
`λ_min(Σₙ) ≥ 54 min_{1 ≤ s ≤ p} (Ξ_{n,s} + 32 k Ξ_{n,s} / s)`, through the tail bound (E.3) for
`‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞`. Here `Υ_{n,k} = sup_{‖θ‖₀ ≤ k, ‖θ‖₂ ≤ 1} n⁻¹ ∑ᵢ Var((Xᵢᵀθ)²)` and the
marginal assumption is `‖Xᵢ(j)‖_{ψ_α} ≤ K`.

## Main results

* `meas_exists_sparse_gramDeviation_gt_le_fourteen`, `meas_exists_rip_gt_le_marginal_fourteen`:
  **Theorem 4.3** (general form and (4.7)) with the paper's `14`, `1 - 3e^{-t}` and `log (2n)`.
* `meas_exists_sampleGram_lt_rsc_le_marginal_two_six`: **Theorem 4.4(a)** with the paper's level
  `Ξ^{(M)}_{n,s}` (constant `14√2`) and probability `1 - 3s(np)⁻¹`, for `2 ≤ s ≤ p`, with the
  constants `2` and `6` in place of `27` and `54`.
* `meas_exists_sampleGram_lt_rsc_le_marginal_paper`: **(4.17)** exactly as printed (`27`, `54`),
  for `2 ≤ s ≤ p`.
* `meas_exists_lasso_error_gt_le_paper_rsc`: **Theorem 4.5** for `γ ≤ 1` with the paper's
  condition (4.30) at some `s ≥ 2`, the gradient level (4.31), the constant `84√2` and the
  probability `1 - 3(np)⁻¹ - 3s(np)⁻¹ ≥ 1 - 3(np)⁻¹ - 3n⁻¹`.
* `LassoGradientDisplayOfRSC`, `not_lassoGradientDisplayOfRSC`: for every `1 < γ < 2` the printed
  (E.3), with arbitrary constants, is false under the full hypotheses of Theorem 4.5, including
  (4.30).

## Implementation notes

* The constant `C_α` of `Ξ^{(M)}_{n,s}` is explicit: `2 ^ (2/α) ripMarginalConst α`, with
  `ripMarginalConst α = 2e C(α/2) c_{α/2} C'_α²` (`C = subWeibullVarSqrtSixConst`,
  `c_β = psiExpCenterConst β`, `C'_α = psiExpSumConst α`). The constants `14` and `14√2` rest on
  the constant `7` of Theorem 3.4 (`meas_exists_abs_avg_ge_le_seven`), hence on the Gaussian
  constant `√6` of (D.3)/(D.6), proved in `EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix`.
* Theorem 4.4 (Appendix E.3). Theorem 4.3 at `t = log (np/s)` gives `RIPₙ(s) ≤ Ξ^{(M)}_{n,s}`
  because `t + s log (36p/s) ≤ 2 s log (36np/s)`; this is where the factor `√2` of `14√2` and the
  factor `2 ^ (2/α)` absorbed into `C_α` come from. The paper then applies Lemma 12 of Loh and
  Wainwright (2012), which needs a bound on `RIPₙ(2s')` for the constants `27 (‖θ‖₂² + ‖θ‖₁² / s')`;
  with `s' = s / 2` this is exact only for even `s`. Here the peeling bound
  `dotProduct_mulVec_ge_of_sparse` (constant `2`) is applied with `r = ⌊s/2⌋`, so `2r ≤ s` and
  `1/r ≤ 3/s` for `s ≥ 2`, which gives `2` and `6`, hence the printed `27` and `54`, for every
  `s ≥ 2`. For `s = 1` the proof step fails: a bound on `RIPₙ(1)` controls only the diagonal
  of `Σ̂ₙ - Σₙ` (deterministic example in `EmpiricalProcess.Literature.SubWeibullRIP`). That
  (4.17) and (4.19) themselves fail at `s = 1` follows from an informal central limit argument
  that is not formalized; it is treated here as a proof gap.
* `λ_min(Σₙ)` is replaced by any `κ` with `θᵀ Σₙ θ ≥ κ ‖θ‖₂²`, and `Υ_{n,s}` by any upper bound
  `Υ`; since `Ξ` is increasing in `Υ`, the paper's statements are the special cases.
* Theorem 4.5 assumes (4.30) at some `s ≥ 2`. The paper's (4.30) is a minimum over `1 ≤ s ≤ p`
  and its proof applies Theorem 4.4 at the minimizing `s`, whose proof fails at `s = 1`, so a
  minimum attained only at `s = 1` is not covered by the paper's argument; whether Theorem 4.5
  holds in that case is not settled here.
* The counterexample to (E.3) (namespace `LassoParityExample`): `α = 2`, `ϑ = 2γ / (2 - γ)`,
  `K = 2`; `p = 2 ^ m - 1` coordinates `Xᵢ(v) = (-1) ^ (v ⬝ bᵢ)` indexed by the nonzero
  `v ∈ (ℤ/2ℤ) ^ m`, with independent uniform bit vectors `bᵢ ∈ (ℤ/2ℤ) ^ m` (so `Σₙ = I`); errors
  `εᵢ = 1{uᵢ = 0}` with `uᵢ` uniform on `{0, …, 2 ^ D - 1}` for `i < r` and `εᵢ = 0` for `i ≥ r`;
  `m = D r + 2`. Condition (4.30), a minimum over `s`, holds through its term `s = 1`
  (`k = 1`, `Υ = 0`); that it also holds at `s = 2` is expected (`Υ_{n,2} ≤ 1`) but not
  formalized. With probability
  `2 ^ (-D r) > 3 / (np)` all `ε₁, …, εᵣ` equal `1`; then, since `r < m`, some `v ≠ 0` is
  orthogonal to `b₁, …, bᵣ` (pigeonhole over `(ℤ/2ℤ) ^ m`), and that coordinate has
  `n⁻¹ ∑ᵢ Xᵢ(v) εᵢ = r / n`. The parameters (`exists_parityParams`) take `D` large in terms of
  `c₁`, `r = ⌈(log (2n)) ^ (2a / (1 - a))⌉`, `a = 1/γ`, and `n` large. In this example the term
  `(log (np)) ^ (2/γ) / n` of the final error bound of Theorem 4.5 exceeds `r / n`; that bound
  is refuted for `1 < γ < 2`, with (4.30) at `s = 2`, by another design in
  `EmpiricalProcess.Literature.SubWeibullLassoFinalDisplay`.
* Non-vacuity: the parity design with `Υ = k²` (`variance_sq_dotProduct_le_of_abs_le_one`) for
  Theorems 4.3(a) and 4.4(a); the counterexample discharges every hypothesis of
  `LassoGradientDisplayOfRSC`. An instantiated example of
  `meas_exists_lasso_error_gt_le_paper_rsc`, with (4.30) at `s = 2` for all large `n`, is
  `LassoSpikeExample.exists_lasso_error_spike_paper` in
  `EmpiricalProcess.Literature.SubWeibullLassoFinalDisplay`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory Matrix
open scoped ENNReal NNReal

section Bounds

/-- The bound `7 √(Υ s / n) + e C(α/2) c_{α/2} L² (log (2n)) ^ (2/α) s ^ (2/α) / n` of
Theorem 3.4 in the paper's form (`meas_exists_abs_avg_ge_le_seven`) for the variables
`(Xᵢᵀθ)² - E (Xᵢᵀθ)²` with variance proxy `Υ`, `ψ_{α/2}` scale `c_{α/2} L²` and
`s = t + log |N|` (`C = subWeibullVarSqrtSixConst`, `c_β = psiExpCenterConst β`). -/
noncomputable def sparseGramBoundSeven (α : ℝ) (n : ℕ) (Υ L s : ℝ) : ℝ :=
  7 * √(Υ * s / n) +
    Real.exp 1 * subWeibullVarSqrtSixConst (α / 2) * psiExpCenterConst (α / 2) * L ^ 2 *
      Real.log (2 * n) ^ (2 / α) * s ^ (2 / α) / n

theorem sparseGramBoundSeven_nonneg {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) (Υ L : ℝ)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ sparseGramBoundSeven α n Υ L s := by
  have h2 := subWeibullVarSqrtSixConst_pos (α := α / 2) (by positivity)
  have h3 := psiExpCenterConst_pos (β := α / 2) (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  unfold sparseGramBoundSeven
  positivity

theorem sparseGramBoundSeven_mono {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) {Υ : ℝ}
    (hΥ : 0 ≤ Υ) (L : ℝ) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') :
    sparseGramBoundSeven α n Υ L s ≤ sparseGramBoundSeven α n Υ L s' := by
  have h2 := subWeibullVarSqrtSixConst_pos (α := α / 2) (by positivity)
  have h3 := psiExpCenterConst_pos (β := α / 2) (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  unfold sparseGramBoundSeven
  gcongr

/-- The constant `C_α = 2 e C(α/2) c_{α/2} C'_α²` of Theorem 4.3(a) in the form proved here
(`C = subWeibullVarSqrtSixConst`, `c_β = psiExpCenterConst β`, `C'_α = psiExpSumConst α`). -/
noncomputable def ripMarginalConst (α : ℝ) : ℝ :=
  2 * Real.exp 1 * subWeibullVarSqrtSixConst (α / 2) * psiExpCenterConst (α / 2) *
    psiExpSumConst α ^ 2

theorem ripMarginalConst_pos {α : ℝ} (hα : 0 < α) : 0 < ripMarginalConst α := by
  have h2 := subWeibullVarSqrtSixConst_pos (α := α / 2) (by positivity)
  have h3 := psiExpCenterConst_pos (β := α / 2) (by positivity)
  have h4 := psiExpSumConst_pos hα
  unfold ripMarginalConst
  positivity

/-- The level `Ξ^{(M)}_{n,s}` of Theorem 4.4(a) (p. 1412), with a variance proxy `Υ` in place of
`Υ_{n,s}` and an arbitrary constant `C` in place of the paper's `C_α`:
`14 √2 √(Υ s log (36np/s) / n) + C K² s (log (2n)) ^ (2/α) (s log (36np/s)) ^ (2/α) / n`. -/
noncomputable def rscLevelMarginalPaper (α C : ℝ) (n p : ℕ) (Υ K : ℝ) (s : ℕ) : ℝ :=
  14 * √2 * √(Υ * s * Real.log (36 * n * p / s) / n) +
    C * K ^ 2 * s * Real.log (2 * n) ^ (2 / α) * (s * Real.log (36 * n * p / s)) ^ (2 / α) / n

end Bounds

section Theorem43Paper

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4.3** (p. 1408), general form with the paper's constant `14 = 2 · 7`, the
probability `1 - 3e^{-t}` and the factor `log (2n)`. Under the hypotheses of
`meas_exists_sparse_gramDeviation_gt_le` (`‖Xᵢᵀθ‖_{ψ_α} ≤ L` and
`n⁻¹ ∑ᵢ Var((Xᵢᵀθ)²) ≤ Υ` for `‖θ‖₀ ≤ k`, `‖θ‖₂ ≤ 1`), for every `t ≥ 0`, with probability at
least `1 - 3e^{-t}`, `|θᵀ (Σ̂ₙ - Σₙ) θ| ≤ 2U ‖θ‖₂²` for every `θ` with `‖θ‖₀ ≤ k`, where
`U = sparseGramBoundSeven α n Υ L (t + k log (36 p / k))`, so that
`2U = 14 √(Υ (t + k log (36p/k)) / n) + 2e C(α/2) c_{α/2} L² (log (2n)) ^ (2/α)
(t + k log (36p/k)) ^ (2/α) / n`. The proof is the paper's (Appendix E.2): a sparse `1/4`-net
with at most `(36p/k) ^ k` points, the net reduction with factor `2`, and Theorem 3.4 with the
constant `7` (`meas_exists_abs_avg_ge_le_seven`, which rests on the Gaussian constant `√6`). -/
theorem meas_exists_sparse_gramDeviation_gt_le_fourteen {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkp : k ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {L : ℝ} (hL : 0 < L)
    (hLX : ∀ i (θ : Fin p → ℝ), (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k →
      θ ⬝ᵥ θ ≤ 1 → orliczNorm (psiExp α) (fun ω => X i ω ⬝ᵥ θ) μ ≤ ENNReal.ofReal L)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k ∧
        2 * sparseGramBoundSeven α n Υ L (t + k * Real.log (36 * p / k)) * (θ ⬝ᵥ θ) <
          |θ ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ θ|} ≤
      ENNReal.ofReal (3 * Real.exp (-t)) := by
  classical
  have hβ : 0 < α / 2 := by positivity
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
  have h34 := meas_exists_abs_avg_ge_le_seven hβ hn hq0 hWm hindW hmeanW hK0 hKW hΓ ht
  -- comparison of the bounds
  have hΥ0 : 0 ≤ Υ := by
    have h := hΥ 0 (by simp) (by simp)
    simpa using h
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq0)
  have hlogq : Real.log q ≤ k * Real.log (36 * p / k) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hq0) hNcard
  set U := sparseGramBoundSeven α n Υ L (t + k * Real.log (36 * p / k)) with hU
  have hUq : 7 * √(Υ * (t + Real.log q) / n) +
      Real.exp 1 * subWeibullVarSqrtSixConst (α / 2) * (psiExpCenterConst (α / 2) * L ^ 2) *
        Real.log (2 * n) ^ (1 / (α / 2)) * (t + Real.log q) ^ (1 / min (α / 2) 1) / n ≤ U := by
    have hmin : min (α / 2) 1 = α / 2 := min_eq_left (by linarith)
    have h2α : 1 / (α / 2) = 2 / α := by field_simp
    rw [hmin, h2α]
    refine le_trans (le_of_eq ?_) (sparseGramBoundSeven_mono hα hn hΥ0 L (by linarith)
      (by linarith : t + Real.log q ≤ t + k * Real.log (36 * p / k)))
    unfold sparseGramBoundSeven
    ring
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

/-- **Theorem 4.3(a)** (p. 1408, display (4.7)) with the paper's constants: for independent
`X₁, …, Xₙ ∈ ℝ^p` with `‖Xᵢ(j)‖_{ψ_α} ≤ K` (`0 < α ≤ 2`, `K > 0`, `n ≥ 1`, `1 ≤ k ≤ p`) and
`Υ ≥ Υ_{n,k}`, for every `t ≥ 0`, with probability at least `1 - 3e^{-t}`, for every `θ` with
`‖θ‖₀ ≤ k`,
`|θᵀ (Σ̂ₙ - Σₙ) θ| ≤ (14 √(Υ (t + k log (36p/k)) / n) +
C_α K² k (log (2n)) ^ (2/α) (t + k log (36p/k)) ^ (2/α) / n) ‖θ‖₂²` with
`C_α = ripMarginalConst α` explicit. In particular `RIPₙ(k)` is at most the bound in brackets,
which is (4.7) as printed. -/
theorem meas_exists_rip_gt_le_marginal_fourteen {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkp : k ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k ∧
        (14 * √(Υ * (t + k * Real.log (36 * p / k)) / n) +
          ripMarginalConst α * K ^ 2 * k * Real.log (2 * n) ^ (2 / α) *
            (t + k * Real.log (36 * p / k)) ^ (2 / α) / n) * (θ ⬝ᵥ θ) <
          |θ ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ θ|} ≤
      ENNReal.ofReal (3 * Real.exp (-t)) := by
  have hC := psiExpSumConst_pos hα
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hL : 0 < psiExpSumConst α * √k * K := by positivity
  have hLX := fun i θ hθk hθ1 =>
    orliczNorm_dotProduct_le_marginal (μ := μ) hα (k := k) (X := X i) (hXm i) hK (hKX i) θ hθk hθ1
  have h := meas_exists_sparse_gramDeviation_gt_le_fourteen hα hα2 hn hk hkp hXm hind hL hLX hΥ
    ht
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨θ, hθk, hlt⟩ := hω
  refine ⟨θ, hθk, lt_of_le_of_lt (le_of_eq ?_) hlt⟩
  have hsq : (psiExpSumConst α * √k * K) ^ 2 = psiExpSumConst α ^ 2 * k * K ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hk0.le]
  unfold sparseGramBoundSeven ripMarginalConst
  rw [hsq]
  ring

end Theorem43Paper

section Theorem44Paper

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `t + s log (36p/s) ≤ 2 s log (36np/s)` for `t = log (np/s)`, `1 ≤ s ≤ p`, `n ≥ 1`: the
step from Theorem 4.3 at `t = log (np/s)` to the level `Ξ_{n,s}` of Theorem 4.4. -/
private theorem log_add_mul_log_le_two_mul {n p s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hsp : s ≤ p) :
    Real.log (n * p / s) + s * Real.log (36 * p / s) ≤ 2 * (s * Real.log (36 * n * p / s)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : Real.log (n * p / s) ≤ Real.log (36 * n * p / s) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff_of_pos_right hs0]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < n) hp0]
  have h0 : 0 ≤ Real.log (36 * n * p / s) := Real.log_nonneg (by
    rw [le_div_iff₀ hs0]
    nlinarith)
  have h2 : Real.log (36 * p / s) ≤ Real.log (36 * n * p / s) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff_of_pos_right hs0]
    nlinarith
  have h3 : Real.log (36 * n * p / s) ≤ s * Real.log (36 * n * p / s) :=
    le_mul_of_one_le_left h0 hs1
  have h4 : s * Real.log (36 * p / s) ≤ s * Real.log (36 * n * p / s) :=
    mul_le_mul_of_nonneg_left h2 hs0.le
  linarith

/-- The Theorem 4.3 bound at `t = log (np/s)` is at most `Ξ^{(M)}_{n,s}` with the constant
`2 ^ (2/α) C_α`. -/
theorem rip_bound_le_rscLevelMarginalPaper {α : ℝ} (hα : 0 < α) {n p s : ℕ} (hn : 0 < n)
    (hs : 0 < s) (hsp : s ≤ p) {Υ : ℝ} (hΥ : 0 ≤ Υ) (K : ℝ) :
    14 * √(Υ * (Real.log (n * p / s) + s * Real.log (36 * p / s)) / n) +
        ripMarginalConst α * K ^ 2 * s * Real.log (2 * n) ^ (2 / α) *
          (Real.log (n * p / s) + s * Real.log (36 * p / s)) ^ (2 / α) / n ≤
      rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  have hT := log_add_mul_log_le_two_mul hn hs hsp
  set T := Real.log (n * p / s) + s * Real.log (36 * p / s) with hTdef
  set S := s * Real.log (36 * n * p / s) with hS
  have hT0 : 0 ≤ T := by
    have h1 : 0 ≤ Real.log (n * p / s) := Real.log_nonneg (by
      rw [le_div_iff₀ hs0]
      nlinarith)
    have h2 : 0 ≤ Real.log (36 * p / s) := Real.log_nonneg (by
      rw [le_div_iff₀ hs0]
      nlinarith)
    positivity
  have hS0 : 0 ≤ S := by linarith
  have hC := ripMarginalConst_pos hα
  have hL0 : 0 ≤ Real.log (2 * n) ^ (2 / α) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have a1 : 14 * √(Υ * T / n) ≤ 14 * √2 * √(Υ * s * Real.log (36 * n * p / s) / n) := by
    rw [mul_assoc, ← Real.sqrt_mul zero_le_two]
    gcongr
    calc Υ * T / n ≤ Υ * (2 * S) / n := by gcongr
      _ = 2 * (Υ * s * Real.log (36 * n * p / s) / n) := by rw [hS]; ring
  have a2 : T ^ (2 / α) ≤ 2 ^ (2 / α) * S ^ (2 / α) := by
    rw [← Real.mul_rpow zero_le_two hS0]
    exact Real.rpow_le_rpow hT0 hT (by positivity)
  have a3 : ripMarginalConst α * K ^ 2 * s * Real.log (2 * n) ^ (2 / α) * T ^ (2 / α) / n ≤
      2 ^ (2 / α) * ripMarginalConst α * K ^ 2 * s * Real.log (2 * n) ^ (2 / α) *
        S ^ (2 / α) / n := by
    rw [div_le_div_iff_of_pos_right hn0]
    have := mul_le_mul_of_nonneg_left a2
      (by positivity : 0 ≤ ripMarginalConst α * K ^ 2 * s * Real.log (2 * n) ^ (2 / α))
    calc _ = ripMarginalConst α * K ^ 2 * s * Real.log (2 * n) ^ (2 / α) * T ^ (2 / α) := rfl
      _ ≤ _ := this
      _ = _ := by ring
  unfold rscLevelMarginalPaper
  linarith

/-- **Theorem 4.4(a)** (p. 1412, display (4.17)) with the paper's level `Ξ^{(M)}_{n,s}`
(constant `14√2`) and probability `1 - 3s(np)⁻¹`, for `2 ≤ s ≤ p`, with the sharper constants
`2` and `6` in place of `27` and `54`: for independent `X₁, …, Xₙ ∈ ℝ^p` with
`‖Xᵢ(j)‖_{ψ_α} ≤ K` (`0 < α ≤ 2`), `Υ ≥ Υ_{n,s}` and `θᵀ Σₙ θ ≥ κ ‖θ‖₂²` for all `θ`, with
probability at least `1 - 3s(np)⁻¹`, simultaneously for all `θ ∈ ℝ^p`,
`θᵀ Σ̂ₙ θ ≥ (κ - 2Ξ) ‖θ‖₂² - 6Ξ ‖θ‖₁² / s`, `Ξ = rscLevelMarginalPaper α C_α n p Υ K s`,
`C_α = 2 ^ (2/α) ripMarginalConst α`.

The proof is the paper's (Appendix E.3) with two changes: Theorem 4.3 at `t = log (np/s)` gives
`RIPₙ(s) ≤ Ξ` through `t + s log (36p/s) ≤ 2 s log (36np/s)`, and the peeling bound
`dotProduct_mulVec_ge_of_sparse` (constant `2` where Lemma 12 of Loh and Wainwright (2012) has
`27`) is applied with `r = ⌊s/2⌋`, so that `2r ≤ s` and `1 / r ≤ 3 / s`. For `s = 1` this
step fails, since a bound on `RIPₙ(1)` controls only the diagonal (deterministic example at the
end of `EmpiricalProcess.Literature.SubWeibullRIP`); that the statement itself fails at `s = 1`
rests on an informal central limit argument that is not formalized. -/
theorem meas_exists_sampleGram_lt_rsc_le_marginal_two_six {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p s : ℕ} (hn : 0 < n) (hs : 2 ≤ s) (hsp : s ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ) :
    μ {ω | ∃ θ : Fin p → ℝ, θ ⬝ᵥ sampleGramMatrix X ω *ᵥ θ <
        (κ - 2 * rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s) *
            (θ ⬝ᵥ θ) -
        6 * rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s *
            (∑ j, |θ j|) ^ 2 / s} ≤
      ENNReal.ofReal (3 * s / (n * p)) := by
  have hs0 : 0 < s := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  have hp0 : (0 : ℝ) < p := by linarith
  have hΥ0 : 0 ≤ Υ := by
    have h := hΥ 0 (by simp) (by simp)
    simpa using h
  set t := Real.log (n * p / s) with ht
  have ht0 : 0 ≤ t := Real.log_nonneg (by rw [le_div_iff₀ hsr]; nlinarith)
  have h := meas_exists_rip_gt_le_marginal_fourteen hα hα2 hn hs0 hsp hXm hind hK hKX hΥ ht0
  have hprob : 3 * Real.exp (-t) = 3 * s / (n * p) := by
    rw [ht, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    ring
  rw [hprob] at h
  set Ξ := rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s with hΞ
  have hB := rip_bound_le_rscLevelMarginalPaper hα hn hs0 hsp hΥ0 K
  rw [← hΞ] at hB
  set B := 14 * √(Υ * (t + s * Real.log (36 * p / s)) / n) +
    ripMarginalConst α * K ^ 2 * s * Real.log (2 * n) ^ (2 / α) *
      (t + s * Real.log (36 * p / s)) ^ (2 / α) / n with hBdef
  have hB0 : 0 ≤ B := by
    have hC := ripMarginalConst_pos hα
    have h2 : 0 ≤ Real.log (36 * p / s) := Real.log_nonneg (by
      rw [le_div_iff₀ hsr]
      nlinarith)
    have hL0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    positivity
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨θ, hθ⟩ := hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
  set r := s / 2 with hr
  have hr0 : 0 < r := Nat.div_pos hs two_pos
  have h2r : 2 * r ≤ s := Nat.mul_div_le s 2
  have hr3 : (s : ℝ) ≤ 3 * r := by
    have : s ≤ 3 * r := by omega
    exact_mod_cast this
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
  have hδ : ∀ w : Fin p → ℝ, (Finset.univ.filter fun j => w j ≠ 0).card ≤ 2 * r →
      |w ⬝ᵥ (sampleGramMatrix X ω - averageGramMatrix μ X) *ᵥ w| ≤ Ξ * (w ⬝ᵥ w) := by
    intro w hw
    refine (hcon w (hw.trans h2r)).trans ?_
    exact mul_le_mul_of_nonneg_right hB (dotProduct_self_nonneg_real w)
  have hΞ0 : 0 ≤ Ξ := hB0.trans hB
  have h1 := dotProduct_mulVec_ge_of_sparse hr0 (isSymm_sampleGramMatrix_sub μ X ω) hΞ0 hδ θ
  have h2 := hκ θ
  have hl0 : 0 ≤ (∑ j, |θ j|) ^ 2 := sq_nonneg _
  have h3 : 2 * Ξ * (∑ j, |θ j|) ^ 2 / r ≤ 6 * Ξ * (∑ j, |θ j|) ^ 2 / s := by
    rw [div_le_div_iff₀ hrr hsr]
    have : 0 ≤ Ξ * (∑ j, |θ j|) ^ 2 := mul_nonneg hΞ0 hl0
    nlinarith
  have e3 : (κ - 2 * Ξ) * (θ ⬝ᵥ θ) = κ * (θ ⬝ᵥ θ) - 2 * Ξ * (θ ⬝ᵥ θ) := by ring
  rw [e3] at hθ
  linarith

/-- **Theorem 4.4(a)** (p. 1412, display (4.17)) exactly as printed, for `2 ≤ s ≤ p`: with
probability at least `1 - 3s(np)⁻¹`, simultaneously for all `θ ∈ ℝ^p`,
`θᵀ Σ̂ₙ θ ≥ (κ - 27Ξ) ‖θ‖₂² - 54Ξ ‖θ‖₁² / s` with `Ξ = Ξ^{(M)}_{n,s}`
(`rscLevelMarginalPaper α C_α n p Υ K s`, `C_α = 2 ^ (2/α) ripMarginalConst α`), `Υ ≥ Υ_{n,s}`
and `κ ≤ λ_min(Σₙ)`. A consequence of `meas_exists_sampleGram_lt_rsc_le_marginal_two_six`. -/
theorem meas_exists_sampleGram_lt_rsc_le_marginal_paper {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {n p s : ℕ} (hn : 0 < n) (hs : 2 ≤ s) (hsp : s ≤ p) {X : Fin n → Ω → Fin p → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ) :
    μ {ω | ∃ θ : Fin p → ℝ, θ ⬝ᵥ sampleGramMatrix X ω *ᵥ θ <
        (κ - 27 * rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s) *
            (θ ⬝ᵥ θ) -
        54 * rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s *
            (∑ j, |θ j|) ^ 2 / s} ≤
      ENNReal.ofReal (3 * s / (n * p)) := by
  have hs0 : 0 < s := by omega
  have hΥ0 : 0 ≤ Υ := by
    have h := hΥ 0 (by simp) (by simp)
    simpa using h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  set Ξ := rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s with hΞ
  have hΞ0 : 0 ≤ Ξ := by
    have hC := ripMarginalConst_pos hα
    have h1 : 0 ≤ Real.log (36 * n * p / s) := Real.log_nonneg (by
      rw [le_div_iff₀ hsr]
      nlinarith)
    have h2 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    rw [hΞ]
    unfold rscLevelMarginalPaper
    positivity
  refine (measure_mono fun ω hω => ?_).trans
    (meas_exists_sampleGram_lt_rsc_le_marginal_two_six hα hα2 hn hs hsp hXm hind hK hKX hΥ hκ)
  obtain ⟨θ, hθ⟩ := hω
  refine ⟨θ, lt_of_lt_of_le hθ ?_⟩
  have hθθ := dotProduct_self_nonneg_real θ
  have hl0 : 0 ≤ (∑ j, |θ j|) ^ 2 := sq_nonneg _
  have h1 : 6 * Ξ * (∑ j, |θ j|) ^ 2 / s ≤ 54 * Ξ * (∑ j, |θ j|) ^ 2 / s := by
    gcongr
    linarith
  nlinarith

end Theorem44Paper

section Theorem45Paper

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4.5** (p. 1419) for `γ ≤ 1` with the paper's condition (4.30), its gradient level
(4.31) and its constant `84√2`, when (4.30) holds at some `s ≥ 2`. Let `(X₁, ε₁), …, (Xₙ, εₙ)`
be independent pairs in `ℝ^p × ℝ` (`n ≥ 2`, `2 ≤ s ≤ p`) with `‖Xᵢ(j)‖_{ψ_α} ≤ K`,
`‖εᵢ‖_{ψ_ϑ} ≤ K`, `1/γ = 1/α + 1/ϑ`, `γ ≤ 1`, `0 < α ≤ 2`, `∑ᵢ E Xᵢ(j) εᵢ = 0` (4.28),
`σ² ≥ max_j n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ)`, `Υ ≥ Υ_{n,s}`, `θᵀ Σₙ θ ≥ κ ‖θ‖₂²` (`κ > 0`), `β₀` vanishing
outside `S` with `|S| ≤ k`, and `54 (Ξ_s + 32 k Ξ_s / s) ≤ κ` with
`Ξ_s = rscLevelMarginalPaper α C_α n p Υ K s` (the paper's (4.30) at this `s`). Then with
probability at least `1 - 3(np)⁻¹ - 3s(np)⁻¹ ≥ 1 - 3(np)⁻¹ - 3n⁻¹`, every `β̂` whose Lasso
objective (4.29) with `λ = 2V`, `V = lassoGradientBoundPaper γ σ² K n p` (the paper's (4.31)),
is at most that of `β₀` satisfies `‖β̂ - β₀‖₂ ≤ 12 √k V / κ`, which is the paper's bound
`(84√2 / κ) (σ √(k log (np) / n) + …)` up to the constant `C_γ` of the second term (the paper
uses `log (2n) ≤ 2 log (np)`, valid for `n ≥ 2`, to merge the logarithms).

Deviation: the paper's (4.30) takes the minimum over `1 ≤ s ≤ p`, and its proof applies
Theorem 4.4 at the minimizing `s`; the proof of Theorem 4.4 fails for `s = 1`, so a minimum
attained only at `s = 1` is not covered by the paper's argument, and `s ≥ 2` is assumed here. -/
theorem meas_exists_lasso_error_gt_le_paper_rsc {α ϑ γ : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    (hϑ : 0 < ϑ) (hγ : γ⁻¹ = α⁻¹ + ϑ⁻¹) (hγ1 : γ ≤ 1) {n p s k : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hsp : s ≤ p) {X : Fin n → Ω → Fin p → ℝ} {ε : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hεm : ∀ i, Measurable (ε i)) (hind : iIndepFun (fun i ω => (X i ω, ε i ω)) μ) {K : ℝ}
    (hK : 0 < K) (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    (hKε : ∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K)
    (hcorr : ∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) {σ2 : ℝ}
    (hσ : ∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2)
    {Υ : ℝ} (hΥ : ∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s →
      θ ⬝ᵥ θ ≤ 1 →
        (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ)
    {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ)
    {β₀ : Fin p → ℝ} (S : Finset (Fin p)) (hβ₀ : ∀ j ∉ S, β₀ j = 0) (hSk : S.card ≤ k)
    (h430 : 54 * (rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s +
      32 * k * rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s / s) ≤
        κ) :
    μ {ω | ∃ β : Fin p → ℝ,
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoGradientBoundPaper γ σ2 K n p) β ≤
          lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
            (2 * lassoGradientBoundPaper γ σ2 K n p) β₀ ∧
        12 * √k * lassoGradientBoundPaper γ σ2 K n p / κ <
          √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (3 * ((n : ℝ) * p)⁻¹) + ENNReal.ofReal (3 * s / (n * p)) := by
  have hγ0 : 0 < γ := by
    have : 0 < γ⁻¹ := by rw [hγ]; positivity
    exact inv_pos.1 this
  have hn0 : 0 < n := by omega
  have hp : 0 < p := by omega
  have hindX : iIndepFun X μ :=
    hind.comp (fun _ (z : (Fin p → ℝ) × ℝ) => z.1) fun _ => measurable_fst
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsr : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set V := lassoGradientBoundPaper γ σ2 K n p with hVdef
  have hV0 : 0 < V := by
    have hσ0 : 0 ≤ σ2 := le_trans (div_nonneg (Finset.sum_nonneg fun i _ =>
      integral_nonneg fun ω => sq_nonneg _) (by positivity)) (hσ ⟨0, hp⟩)
    have h1 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
    have h2 : 0 < Real.log (n * p) := Real.log_pos (by nlinarith)
    have := subWeibullVarSqrtSixConst_pos hγ0
    have := psiExpCenterConst_pos hγ0
    rw [hVdef]
    unfold lassoGradientBoundPaper
    have : 0 < Real.exp 1 * subWeibullVarSqrtSixConst γ * psiExpCenterConst γ * K ^ 2 *
        Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n := by positivity
    have : 0 ≤ 7 * √2 * √(σ2 * Real.log (n * p) / n) := by positivity
    linarith
  set Ξ := rscLevelMarginalPaper α (2 ^ (2 / α) * ripMarginalConst α) n p Υ K s with hΞ
  have hΞ0 : 0 ≤ Ξ := by
    have hΥ0 : 0 ≤ Υ := by
      have h := hΥ 0 (by simp) (by simp)
      simpa using h
    have hC := ripMarginalConst_pos hα
    have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
    have h1 : 0 ≤ Real.log (36 * n * p / s) := Real.log_nonneg (by
      rw [le_div_iff₀ hsr]
      nlinarith)
    have h2 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    rw [hΞ]
    unfold rscLevelMarginalPaper
    positivity
  have hgrad := meas_exists_abs_avg_mul_ge_le_paper hα hϑ hγ hγ1 hn0 hp hXm hεm hind hK hKX hKε
    hcorr hσ
  have hB := meas_exists_sampleGram_lt_rsc_le_marginal_paper hα hα2 hn0 hs hsp hXm hindX hK hKX
    hΥ hκ
  rw [← hΞ] at hB
  rw [← hVdef] at hgrad
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add hgrad hB))
  obtain ⟨β, hmin, hlt⟩ := hω
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hcA, hcB⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_le, not_lt] at hcA hcB
  have hgrad' : ∀ j, 2 * |(∑ i, X i ω j * ((X i ω ⬝ᵥ β₀ + ε i ω) - X i ω ⬝ᵥ β₀)) / n| ≤
      2 * V := by
    intro j
    simp only [add_sub_cancel_left]
    linarith [hcA j]
  have hRSC : ∀ θ : Fin p → ℝ, (κ - 27 * Ξ) * (θ ⬝ᵥ θ) - 54 * Ξ / s * (∑ j, |θ j|) ^ 2 ≤
      (∑ i, (X i ω ⬝ᵥ θ) ^ 2) / n := by
    intro θ
    rw [← dotProduct_sampleGramMatrix_mulVec]
    have := hcB θ
    have e : 54 * Ξ / s * (∑ j, |θ j|) ^ 2 = 54 * Ξ * (∑ j, |θ j|) ^ 2 / s := by ring
    rw [e]
    exact this
  have hτ : 0 ≤ 54 * Ξ / s := by positivity
  have hSk' : (S.card : ℝ) ≤ k := by exact_mod_cast hSk
  have hγ' : κ / 2 ≤ κ - 27 * Ξ - 16 * S.card * (54 * Ξ / s) := by
    have e : 16 * (S.card : ℝ) * (54 * Ξ / s) = 864 * (S.card * Ξ / s) := by ring
    have e2 : 54 * (Ξ + 32 * k * Ξ / s) = 54 * Ξ + 1728 * (k * Ξ / s) := by ring
    have hkS : (S.card : ℝ) * Ξ / s ≤ k * Ξ / s := by gcongr
    rw [e]
    rw [e2] at h430
    linarith
  have hγpos : 0 < κ - 27 * Ξ - 16 * S.card * (54 * Ξ / s) := by linarith
  have hlasso := lasso_error_le_of_rsc hn0 (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω) S hβ₀
    (by positivity : 0 < 2 * V) hτ hγpos hgrad' hRSC hmin
  have hsq : √(S.card : ℝ) ≤ √(k : ℝ) := Real.sqrt_le_sqrt hSk'
  have hfin : 3 * √S.card * (2 * V) / (κ - 27 * Ξ - 16 * S.card * (54 * Ξ / s)) ≤
      12 * √k * V / κ := by
    calc 3 * √S.card * (2 * V) / (κ - 27 * Ξ - 16 * S.card * (54 * Ξ / s))
        ≤ 3 * √S.card * (2 * V) / (κ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hγ'
      _ = 12 * √S.card * V / κ := by field_simp; ring
      _ ≤ 12 * √k * V / κ := by gcongr
  exact absurd (hlasso.trans hfin) (not_le.2 hlt)

end Theorem45Paper

/-! ### The counterexample to (E.3) for `γ > 1` -/

namespace LassoParityExample

/-- The sign `(-1) ^ x` of `x ∈ ℤ / 2ℤ`. -/
def zmodSign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

private theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private theorem zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private theorem zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem zmodSign_zero : zmodSign 0 = 1 := by simp [zmodSign]

theorem zmodSign_one : zmodSign 1 = -1 := by simp [zmodSign]

theorem zmodSign_add (x y : ZMod 2) : zmodSign (x + y) = zmodSign x * zmodSign y := by
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;>
    simp [zmodSign_zero, zmodSign_one, zmod_two_one_add_one]

theorem zmodSign_mul_self (x : ZMod 2) : zmodSign x * zmodSign x = 1 := by
  rcases zmod_two_cases x with rfl | rfl <;> simp [zmodSign_zero, zmodSign_one]

theorem abs_zmodSign_le (x : ZMod 2) : |zmodSign x| ≤ 1 := by
  rcases zmod_two_cases x with rfl | rfl <;> simp [zmodSign_zero, zmodSign_one]

private theorem eq_of_add_eq_zero_zmod {m : ℕ} {v w : Fin m → ZMod 2} (h : v + w = 0) :
    v = w := by
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.zero_apply] at hl
  rcases zmod_two_cases (v l) with h1 | h1 <;> rcases zmod_two_cases (w l) with h2 | h2 <;>
    rw [h1, h2] at hl ⊢ <;> simp at hl

/-- The character sum `∑_b (-1) ^ (v ⬝ b) = 0` for `v ≠ 0` in `(ℤ / 2ℤ) ^ m`. -/
theorem sum_zmodSign_dotProduct {m : ℕ} {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    ∑ b : Fin m → ZMod 2, zmodSign (v ⬝ᵥ b) = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
    by_contra h
    exact hv (funext fun l => by_contra fun hl => h ⟨l, hl⟩)
  have hl1 : v l = 1 := (zmod_two_cases (v l)).resolve_left hl
  set e : Fin m → ZMod 2 := Pi.single l 1 with he
  have hshift : ∀ b, zmodSign (v ⬝ᵥ (b + e)) = -zmodSign (v ⬝ᵥ b) := by
    intro b
    rw [dotProduct_add, zmodSign_add, he, dotProduct_single, hl1, mul_one, zmodSign_one]
    ring
  have h := Fintype.sum_equiv (Equiv.addRight e) (fun b => zmodSign (v ⬝ᵥ (b + e)))
    (fun b => zmodSign (v ⬝ᵥ b)) (fun b => rfl)
  simp only [hshift, Finset.sum_neg_distrib] at h
  linarith

private theorem integral_uniformOn_univ_eq {T : Type*} [Fintype T] [Nonempty T]
    [MeasurableSpace T] [MeasurableSingletonClass T] (f : T → ℝ) :
    ∫ t, f t ∂(uniformOn univ : Measure T) = (∑ t, f t) / Fintype.card T := by
  have hreal : ∀ t : T, (uniformOn univ : Measure T).real {t} = 1 / Fintype.card T := by
    intro t
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div]
    simp
  rw [integral_fintype Integrable.of_finite]
  simp only [hreal, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

section ParityDesign

variable (n m d r : ℕ) [NeZero d]

/-- The law of one observation: uniform bits `b ∈ (ℤ / 2ℤ) ^ m` and an independent uniform label
`u ∈ {0, …, d - 1}`. -/
noncomputable abbrev cellMeasure : Measure ((Fin m → ZMod 2) × Fin d) :=
  (uniformOn univ : Measure (Fin m → ZMod 2)).prod (uniformOn univ : Measure (Fin d))

/-- The law of `n` independent observations. -/
noncomputable abbrev designMeasure : Measure (Fin n → (Fin m → ZMod 2) × Fin d) :=
  Measure.pi fun _ : Fin n => cellMeasure m d

/-- The nonzero vectors of `(ℤ / 2ℤ) ^ m`, enumerated by `Fin (2 ^ m - 1)`. -/
noncomputable def parityEquiv : {v : Fin m → ZMod 2 // v ≠ 0} ≃ Fin (2 ^ m - 1) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card,
      Fintype.card_fin])

/-- The covariates `Xᵢ(v) = (-1) ^ (v ⬝ bᵢ)`, one coordinate for each `v ≠ 0`. -/
noncomputable def parityX (i : Fin n) (ω : Fin n → (Fin m → ZMod 2) × Fin d)
    (j : Fin (2 ^ m - 1)) : ℝ :=
  zmodSign (((parityEquiv m).symm j : Fin m → ZMod 2) ⬝ᵥ (ω i).1)

/-- The errors `εᵢ = 1{uᵢ = 0}` for `i < r` and `εᵢ = 0` for `i ≥ r`. -/
noncomputable def parityErr (i : Fin n) (ω : Fin n → (Fin m → ZMod 2) × Fin d) : ℝ :=
  if (i : ℕ) < r ∧ (ω i).2 = 0 then 1 else 0

theorem integral_designMeasure_comp (i : Fin n) (f : (Fin m → ZMod 2) × Fin d → ℝ) :
    ∫ ω, f (ω i) ∂designMeasure n m d = ∫ t, f t ∂cellMeasure m d :=
  integral_comp_eval (μ := fun _ : Fin n => cellMeasure m d) (i := i)
    (measurable_of_finite f).aestronglyMeasurable

theorem integral_parityX_mul (i : Fin n) (j l : Fin (2 ^ m - 1)) :
    ∫ ω, parityX n m d i ω j * parityX n m d i ω l ∂designMeasure n m d =
      if j = l then 1 else 0 := by
  unfold parityX
  rw [integral_designMeasure_comp n m d i
    (fun t => zmodSign (((parityEquiv m).symm j : Fin m → ZMod 2) ⬝ᵥ t.1) *
      zmodSign (((parityEquiv m).symm l : Fin m → ZMod 2) ⬝ᵥ t.1))]
  rw [integral_fun_fst (f := fun b => zmodSign (((parityEquiv m).symm j : Fin m → ZMod 2) ⬝ᵥ b) *
      zmodSign (((parityEquiv m).symm l : Fin m → ZMod 2) ⬝ᵥ b))]
  simp only [probReal_univ, one_smul]
  split_ifs with hjl
  · subst hjl
    simp [zmodSign_mul_self]
  · rw [integral_uniformOn_univ_eq]
    simp only [← zmodSign_add, ← add_dotProduct]
    have hne : ((parityEquiv m).symm j : Fin m → ZMod 2) +
        ((parityEquiv m).symm l : Fin m → ZMod 2) ≠ 0 := by
      intro h
      apply hjl
      have := eq_of_add_eq_zero_zmod h
      exact (parityEquiv m).symm.injective (Subtype.ext this)
    rw [sum_zmodSign_dotProduct hne, zero_div]

theorem integral_parityX_mul_parityErr (i : Fin n) (j : Fin (2 ^ m - 1)) :
    ∫ ω, parityX n m d i ω j * parityErr n m d r i ω ∂designMeasure n m d = 0 := by
  unfold parityX parityErr
  rw [integral_designMeasure_comp n m d i
    (fun t => zmodSign (((parityEquiv m).symm j : Fin m → ZMod 2) ⬝ᵥ t.1) *
      (if (i : ℕ) < r ∧ t.2 = 0 then (1 : ℝ) else 0))]
  rw [integral_prod_mul (f := fun b => zmodSign (((parityEquiv m).symm j : Fin m → ZMod 2) ⬝ᵥ b))
    (g := fun u : Fin d => if (i : ℕ) < r ∧ u = 0 then (1 : ℝ) else 0)]
  rw [integral_uniformOn_univ_eq, sum_zmodSign_dotProduct ((parityEquiv m).symm j).2, zero_div,
    zero_mul]

theorem integral_parityX_mul_parityErr_sub_sq (i : Fin n) (j : Fin (2 ^ m - 1)) :
    ∫ ω, (parityX n m d i ω j * parityErr n m d r i ω -
        ∫ ω', parityX n m d i ω' j * parityErr n m d r i ω' ∂designMeasure n m d) ^ 2
          ∂designMeasure n m d = if (i : ℕ) < r then (1 : ℝ) / d else 0 := by
  simp only [integral_parityX_mul_parityErr, sub_zero]
  have hpt : ∀ ω, (parityX n m d i ω j * parityErr n m d r i ω) ^ 2 =
      if (i : ℕ) < r ∧ (ω i).2 = 0 then (1 : ℝ) else 0 := by
    intro ω
    unfold parityX parityErr
    split_ifs
    · rw [mul_one, sq, zmodSign_mul_self]
    · simp
  simp only [hpt]
  rw [integral_designMeasure_comp n m d i
    (fun t => if (i : ℕ) < r ∧ t.2 = 0 then (1 : ℝ) else 0)]
  rw [integral_fun_snd (f := fun u : Fin d => if (i : ℕ) < r ∧ u = 0 then (1 : ℝ) else 0)]
  simp only [probReal_univ, one_smul]
  rw [integral_uniformOn_univ_eq, Fintype.card_fin]
  by_cases hi : (i : ℕ) < r
  · simp [hi]
  · simp [hi]

theorem averageGramMatrix_parityX [NeZero n] :
    averageGramMatrix (designMeasure n m d) (parityX n m d) = 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  ext j l
  simp only [averageGramMatrix, integral_parityX_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply]
  split_ifs <;> field_simp

/-- `(xᵀθ)² = θᵀθ` when `θ` has at most one nonzero coordinate and `x(j)² = 1` for all `j`. -/
private theorem sq_dotProduct_eq_of_card_le_one {p : ℕ} {x θ : Fin p → ℝ}
    (hx : ∀ j, x j * x j = 1) (hθ : (Finset.univ.filter fun j => θ j ≠ 0).card ≤ 1) :
    (x ⬝ᵥ θ) ^ 2 = θ ⬝ᵥ θ := by
  by_cases h : ∃ j₀, θ j₀ ≠ 0
  · obtain ⟨j₀, hj₀⟩ := h
    have hz : ∀ j, j ≠ j₀ → θ j = 0 := fun j hj => by_contra fun hθj =>
      hj (Finset.card_le_one.1 hθ j (by simp [hθj]) j₀ (by simp [hj₀]))
    have h1 : x ⬝ᵥ θ = x j₀ * θ j₀ :=
      Finset.sum_eq_single j₀ (fun j _ hj => by simp [hz j hj]) (by simp)
    have h2 : θ ⬝ᵥ θ = θ j₀ * θ j₀ :=
      Finset.sum_eq_single j₀ (fun j _ hj => by simp [hz j hj]) (by simp)
    rw [h1, h2]
    calc (x j₀ * θ j₀) ^ 2 = (x j₀ * x j₀) * (θ j₀ * θ j₀) := by ring
      _ = θ j₀ * θ j₀ := by rw [hx, one_mul]
  · have h0 : ∀ j, θ j = 0 := fun j => by_contra fun hj => h ⟨j, hj⟩
    simp [dotProduct, h0]

theorem integral_sq_dotProduct_parityX_sub_sq {θ : Fin (2 ^ m - 1) → ℝ}
    (hθ : (Finset.univ.filter fun j => θ j ≠ 0).card ≤ 1) (i : Fin n) :
    ∫ ω, ((parityX n m d i ω ⬝ᵥ θ) ^ 2 -
      ∫ ω', (parityX n m d i ω' ⬝ᵥ θ) ^ 2 ∂designMeasure n m d) ^ 2 ∂designMeasure n m d = 0 := by
  have hx : ∀ ω, (parityX n m d i ω ⬝ᵥ θ) ^ 2 = θ ⬝ᵥ θ := fun ω =>
    sq_dotProduct_eq_of_card_le_one (fun j => zmodSign_mul_self _) hθ
  simp [hx]

omit [NeZero d] in
theorem exists_parity_aligned {r : ℕ} (hrm : r < m) (hrn : r ≤ n)
    (ω : Fin n → (Fin m → ZMod 2) × Fin d) :
    ∃ j : Fin (2 ^ m - 1), ∀ i : Fin n, (i : ℕ) < r →
      ((parityEquiv m).symm j : Fin m → ZMod 2) ⬝ᵥ (ω i).1 = 0 := by
  set B : Matrix (Fin r) (Fin m) (ZMod 2) := fun k l => (ω (Fin.castLE hrn k)).1 l with hB
  have hcard : Fintype.card (Fin r → ZMod 2) < Fintype.card (Fin m → ZMod 2) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) hrm
  obtain ⟨v, w, hvw, hBvw⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => B *ᵥ v) hcard
  have hv0 : v - w ≠ 0 := sub_ne_zero.2 hvw
  have hker : B *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.2 hBvw
  refine ⟨parityEquiv m ⟨v - w, hv0⟩, fun i hi => ?_⟩
  rw [Equiv.symm_apply_apply, dotProduct_comm]
  exact congrFun hker ⟨i, hi⟩

theorem exists_avg_parity_eq {r : ℕ} (hrm : r < m) (hrn : r ≤ n)
    (ω : Fin n → (Fin m → ZMod 2) × Fin d) (hω : ∀ i : Fin n, (i : ℕ) < r → (ω i).2 = 0) :
    ∃ j : Fin (2 ^ m - 1),
      (∑ i, parityX n m d i ω j * parityErr n m d r i ω) / n = r / n := by
  obtain ⟨j, hj⟩ := exists_parity_aligned n m d hrm hrn ω
  refine ⟨j, ?_⟩
  have hterm : ∀ i : Fin n, parityX n m d i ω j * parityErr n m d r i ω =
      if (i : ℕ) < r then 1 else 0 := by
    intro i
    unfold parityX parityErr
    by_cases hi : (i : ℕ) < r
    · simp [hi, hω i hi, hj i hi, zmodSign_zero]
    · simp [hi]
  simp only [hterm, Finset.sum_boole]
  rw [Fin.card_filter_val_lt, min_eq_right hrn]

theorem designMeasure_spikes {r : ℕ} (hrn : r ≤ n) :
    designMeasure n m d {ω | ∀ i : Fin n, (i : ℕ) < r → (ω i).2 = 0} = (d : ℝ≥0∞)⁻¹ ^ r := by
  have hset : {ω : Fin n → (Fin m → ZMod 2) × Fin d | ∀ i : Fin n, (i : ℕ) < r → (ω i).2 = 0} =
      Set.univ.pi fun i : Fin n =>
        if (i : ℕ) < r then (Set.univ : Set (Fin m → ZMod 2)) ×ˢ ({0} : Set (Fin d)) else univ := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    by_cases hi : (i : ℕ) < r <;> simp [hi]
  rw [hset, Measure.pi_pi]
  have hcell : ∀ i : Fin n, cellMeasure m d
      (if (i : ℕ) < r then (Set.univ : Set (Fin m → ZMod 2)) ×ˢ ({0} : Set (Fin d)) else univ) =
        if (i : ℕ) < r then (d : ℝ≥0∞)⁻¹ else 1 := by
    intro i
    split_ifs
    · rw [Measure.prod_prod, measure_univ, one_mul, uniformOn_univ, Measure.count_singleton,
        Fintype.card_fin, one_div]
    · exact measure_univ
  simp only [hcell]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fin.card_filter_val_lt,
    min_eq_right hrn]

theorem iIndepFun_parity :
    iIndepFun (fun i ω => (parityX n m d i ω, parityErr n m d r i ω)) (designMeasure n m d) :=
  iIndepFun_pi (μ := fun _ : Fin n => cellMeasure m d)
    (X := fun i (t : (Fin m → ZMod 2) × Fin d) =>
      ((fun j => zmodSign (((parityEquiv m).symm j : Fin m → ZMod 2) ⬝ᵥ t.1) :
        Fin (2 ^ m - 1) → ℝ), if (i : ℕ) < r ∧ t.2 = 0 then (1 : ℝ) else 0))
    fun _ => (measurable_of_finite _).aemeasurable

end ParityDesign

section Parameters

private theorem exists_two_pow_ge (M : ℝ) : ∃ D : ℕ, 1 ≤ D ∧ M * ((D : ℝ) + 3) ≤ 2 ^ D := by
  set M' := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  set J := ⌈3 * M'⌉₊ with hJ
  have hJ3 : 3 * M' ≤ J := Nat.le_ceil _
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hpow : ((J : ℝ) + 1) ≤ 2 ^ J := by
    have := (Nat.lt_two_pow_self (n := J))
    exact_mod_cast this
  refine ⟨2 * J, by exact_mod_cast (by linarith : (1 : ℝ) ≤ 2 * J), ?_⟩
  have h2 : (2 : ℝ) ^ (2 * J) = (2 ^ J) ^ 2 := by rw [pow_mul']
  push_cast
  rw [h2]
  have hM : M * (2 * (J : ℝ) + 3) ≤ M' * (2 * J + 3) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  calc M * (2 * (J : ℝ) + 3) ≤ M' * (2 * J + 3) := hM
    _ ≤ 3 * M' * ((J : ℝ) + 1) := by nlinarith
    _ ≤ (J : ℝ) * (J + 1) := by nlinarith
    _ ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith
    _ ≤ (2 ^ J) ^ 2 := by gcongr

private theorem one_le_log_two_mul_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Real.log (2 * n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

theorem parity_term1_le {c₁ E r n ℓ : ℝ} {D : ℕ} (hD : 16 * c₁ ^ 2 * E ≤ 2 ^ D)
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ E * r) (hr0 : 0 < r) (hn0 : 0 < n) :
    c₁ * √(r / (2 : ℝ) ^ D / n) * √(ℓ / n) ≤ r / (4 * n) := by
  set S := √(r / (2 : ℝ) ^ D / n) * √(ℓ / n) with hS
  have hS0 : 0 ≤ S := by positivity
  have hc : c₁ * S ≤ |c₁| * S := mul_le_mul_of_nonneg_right (le_abs_self c₁) hS0
  have hsq : (|c₁| * S) ^ 2 ≤ (r / (4 * n)) ^ 2 := by
    have e1 : (|c₁| * S) ^ 2 = c₁ ^ 2 * (r / (2 : ℝ) ^ D / n) * (ℓ / n) := by
      rw [hS, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      ring
    have e2 : c₁ ^ 2 * (r / (2 : ℝ) ^ D / n) * (E * r / n) =
        (16 * c₁ ^ 2 * E) * (r ^ 2 / (16 * 2 ^ D * n ^ 2)) := by
      field_simp
    have e3 : (r / (4 * n)) ^ 2 = (2 : ℝ) ^ D * (r ^ 2 / (16 * 2 ^ D * n ^ 2)) := by
      field_simp
      ring
    rw [e1, e3]
    calc c₁ ^ 2 * (r / (2 : ℝ) ^ D / n) * (ℓ / n)
        ≤ c₁ ^ 2 * (r / (2 : ℝ) ^ D / n) * (E * r / n) := by gcongr
      _ = (16 * c₁ ^ 2 * E) * (r ^ 2 / (16 * 2 ^ D * n ^ 2)) := e2
      _ ≤ (2 : ℝ) ^ D * (r ^ 2 / (16 * 2 ^ D * n ^ 2)) := by gcongr
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  linarith

theorem parity_term2_le {C a B β E L r n ℓ : ℝ} (ha0 : 0 < a) (hB0 : 0 < B)
    (hBβ : B * β = a) (haB : a / B + a = 1 - β) (hβ0 : 0 ≤ β) (hL0 : 0 < L)
    (hr1 : L ^ B ≤ r) (hr0 : 0 < r) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ E * r) (hE0 : 0 ≤ E)
    (hA : 8 * |C| * (2 * E) ^ a ≤ L ^ a) (hn0 : 0 < n) :
    C * 2 ^ 2 * L ^ a * (2 * ℓ) ^ a / n ≤ r / (2 * n) := by
  have hlog2 : (2 * ℓ) ^ a ≤ (2 * E) ^ a * r ^ a := by
    rw [← Real.mul_rpow (by positivity) hr0.le, mul_assoc]
    exact Real.rpow_le_rpow (by positivity) (by linarith) ha0.le
  have hLa : L ^ a ≤ r ^ (a / B) := by
    have : L ^ a = (L ^ B) ^ (a / B) := by
      rw [← Real.rpow_mul hL0.le]
      congr 1
      field_simp
    rw [this]
    exact Real.rpow_le_rpow (by positivity) hr1 (by positivity)
  have hrβ : L ^ a ≤ r ^ β := by
    have : L ^ a = (L ^ B) ^ β := by rw [← Real.rpow_mul hL0.le, hBβ]
    rw [this]
    exact Real.rpow_le_rpow (by positivity) hr1 hβ0
  have hrsplit : r ^ (a / B) * r ^ a * r ^ β = r := by
    rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, haB]
    simp
  have hmain : |C| * 4 * L ^ a * (2 * ℓ) ^ a ≤ r / 2 := by
    calc |C| * 4 * L ^ a * (2 * ℓ) ^ a
        ≤ |C| * 4 * r ^ (a / B) * ((2 * E) ^ a * r ^ a) := by gcongr
      _ = 8 * |C| * (2 * E) ^ a * (r ^ (a / B) * r ^ a) / 2 := by ring
      _ ≤ r ^ β * (r ^ (a / B) * r ^ a) / 2 := by gcongr; linarith
      _ = (r ^ (a / B) * r ^ a * r ^ β) / 2 := by ring
      _ = r / 2 := by rw [hrsplit]
  have hCabs : C * 2 ^ 2 * L ^ a * (2 * ℓ) ^ a ≤ |C| * 4 * L ^ a * (2 * ℓ) ^ a := by
    have : C * 2 ^ 2 = C * 4 := by norm_num
    rw [this]
    gcongr
    exact le_abs_self C
  rw [div_le_div_iff₀ hn0 (by positivity)]
  have h2 : C * 2 ^ 2 * L ^ a * (2 * ℓ) ^ a ≤ r / 2 := hCabs.trans hmain
  calc C * 2 ^ 2 * L ^ a * (2 * ℓ) ^ a * (2 * n) = 2 * n * (C * 2 ^ 2 * L ^ a * (2 * ℓ) ^ a) :=
        by ring
    _ ≤ 2 * n * (r / 2) := by gcongr
    _ = r * n := by ring

theorem parity_prob {n P : ℝ} {D r : ℕ} (hn : 2 ≤ n) (hP : 3 * (2 : ℝ) ^ (D * r) ≤ P) :
    3 / (n * P) < ((2 : ℝ) ^ D)⁻¹ ^ r := by
  have h0 : (0 : ℝ) < 2 ^ (D * r) := by positivity
  have h6 : 6 * (2 : ℝ) ^ (D * r) ≤ n * P := by
    calc 6 * (2 : ℝ) ^ (D * r) = 2 * (3 * 2 ^ (D * r)) := by ring
      _ ≤ n * P := mul_le_mul hn hP (by positivity) (by linarith)
  rw [inv_pow, ← pow_mul, div_lt_iff₀ (by linarith)]
  calc (3 : ℝ) = (2 ^ (D * r))⁻¹ * (3 * 2 ^ (D * r)) := by field_simp
    _ < (2 ^ (D * r))⁻¹ * (6 * 2 ^ (D * r)) := by gcongr; norm_num
    _ ≤ (2 ^ (D * r))⁻¹ * (n * P) := by gcongr

/-- The parameters of the counterexample: for `1 < γ < 2` and arbitrary constants there are
`D, n, r` with `p = 2 ^ (D r + 2) - 1` such that the printed bound of (E.3) is below `r / n`, the
condition (4.30) holds at `s = 1` with `Υ = 0`, `K = 2`, `k = 1` and `λ_min = 1`, and
`3 / (np) < 2 ^ (-D r)`. -/
theorem exists_parityParams {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (c₁ C C' : ℝ) :
    ∃ D n r : ℕ, 1 ≤ D ∧ 2 ≤ n ∧ 1 ≤ r ∧ r ≤ n ∧
      c₁ * √((r : ℝ) / (2 : ℝ) ^ D / n) *
          √(Real.log (n * ((2 ^ (D * r + 2) - 1 : ℕ) : ℝ)) / n) +
        C * 2 ^ 2 * Real.log (2 * n) ^ (1 / γ) *
          (2 * Real.log (n * ((2 ^ (D * r + 2) - 1 : ℕ) : ℝ))) ^ (1 / γ) / n < r / n ∧
      54 * (rscLevelMarginalPaper 2 C' n (2 ^ (D * r + 2) - 1) 0 2 1 +
        32 * rscLevelMarginalPaper 2 C' n (2 ^ (D * r + 2) - 1) 0 2 1) ≤ 1 ∧
      3 / (n * ((2 ^ (D * r + 2) - 1 : ℕ) : ℝ)) < ((2 : ℝ) ^ D)⁻¹ ^ r := by
  set a := 1 / γ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [ha, div_lt_one (by linarith)]; exact hγ1
  have ha2 : 1 / 2 < a := by rw [ha, lt_div_iff₀ (by linarith)]; linarith
  have h1a : 0 < 1 - a := by linarith
  set B := 2 * a / (1 - a) with hB
  have hB1 : 1 ≤ B := by rw [hB, le_div_iff₀ h1a]; linarith
  have hB0 : 0 < B := by linarith
  set β := (1 - a) / 2 with hβ
  have hBβ : B * β = a := by rw [hB, hβ]; field_simp
  have haB : a / B + a = 1 - β := by rw [hB, hβ]; field_simp; ring
  obtain ⟨D, hD1, hD⟩ := exists_two_pow_ge (16 * c₁ ^ 2)
  set E : ℝ := (D : ℝ) + 3 with hE
  have hE0 : 0 < E := by positivity
  set A : ℝ := 8 * |C| * (2 * E) ^ a with hA
  set K0 : ℝ := 14256 * (|C'| + 1) * (E + 35) with hK0
  have hK0pos : 0 < K0 := by positivity
  have hK02 : 2 ≤ K0 := by
    have : (1 : ℝ) ≤ |C'| + 1 := by linarith [abs_nonneg C']
    have : (1 : ℝ) ≤ E + 35 := by linarith
    rw [hK0]
    nlinarith
  have hK0' : 14256 * |C'| * (E + 35) ≤ K0 := by
    rw [hK0]
    gcongr
    linarith
  have hev1 : ∀ᶠ x : ℝ in atTop, Real.log x ^ (B + 1) / x ^ (1 : ℝ) < 1 / (2 * K0) :=
    Filter.Tendsto.eventually_lt_const (by positivity)
      (isLittleO_log_rpow_rpow_atTop (B + 1) one_pos).tendsto_div_nhds_zero
  have hev2 : ∀ᶠ x : ℝ in atTop, A ≤ Real.log x ^ a :=
    ((tendsto_rpow_atTop ha0).comp Real.tendsto_log_atTop).eventually_ge_atTop A
  have h2n : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((h2n.eventually (hev1.and hev2)).and
    (eventually_ge_atTop 2)).exists
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log (2 * n) with hL
  have hL1 : 1 ≤ L := one_le_log_two_mul_of_two_le hn3
  have hL0 : 0 < L := by linarith
  have hLB1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB0.le
  have hLLB : L ≤ L ^ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 hB1
  set r := ⌈L ^ B⌉₊ with hr
  have hr1 : L ^ B ≤ r := Nat.le_ceil _
  have hr2 : (r : ℝ) < L ^ B + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr2' : (r : ℝ) ≤ 2 * L ^ B := by linarith
  have hr_one : (1 : ℝ) ≤ r := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hLr : L ≤ r := le_trans hLLB hr1
  have hLB1' : L ^ (B + 1) = L ^ B * L := Real.rpow_add_one hL0.ne' B
  have hn_big : K0 * L ^ (B + 1) < n := by
    rw [Real.rpow_one, div_lt_div_iff₀ (by positivity) (by positivity)] at hn1
    linarith
  have hrn_real : (r : ℝ) ≤ n := by
    have : 2 * L ^ B ≤ K0 * L ^ (B + 1) := by
      rw [hLB1']
      calc 2 * L ^ B ≤ K0 * L ^ B := mul_le_mul_of_nonneg_right hK02 (by positivity)
        _ ≤ K0 * (L ^ B * L) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hL1) hK0pos.le
    linarith
  -- the dimension `p = 2 ^ m - 1`
  set m := D * r + 2 with hm
  set P : ℝ := ((2 ^ m - 1 : ℕ) : ℝ) with hP
  have hPcast : P = 2 ^ m - 1 := by
    rw [hP, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
    norm_num
  have hmr : (m : ℝ) = D * r + 2 := by rw [hm]; push_cast; ring
  have h2m : (4 : ℝ) * 2 ^ (D * r) = 2 ^ m := by rw [hm, pow_add]; norm_num; ring
  have h2Dr : (1 : ℝ) ≤ 2 ^ (D * r) := one_le_pow₀ (by norm_num)
  have hP3 : 3 * (2 : ℝ) ^ (D * r) ≤ P := by rw [hPcast, ← h2m]; linarith
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hlogP : Real.log P ≤ m := by
    have h1 : Real.log P ≤ Real.log ((2 : ℝ) ^ m) :=
      Real.log_le_log hP0 (by rw [hPcast]; linarith)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    exact h1.trans (mul_le_of_le_one_right (by positivity) h2)
  have hlogn : Real.log n ≤ L := Real.log_le_log hn0 (by linarith)
  have hlognP : Real.log (n * P) = Real.log n + Real.log P := Real.log_mul hn0.ne' hP0.ne'
  have hlognP_le : Real.log (n * P) ≤ E * r := by
    rw [hlognP, hE]
    linarith
  have hnP : 1 ≤ n * P := by nlinarith
  have hlognP0 : 0 ≤ Real.log (n * P) := Real.log_nonneg hnP
  clear_value a B β E A K0 L r
  refine ⟨D, n, r, hD1, hn3, by exact_mod_cast hr_one, by exact_mod_cast hrn_real, ?_, ?_,
    parity_prob hnr hP3⟩
  · -- the printed bound of (E.3) is below `r / n`
    rw [← hL]
    show c₁ * √((r : ℝ) / (2 : ℝ) ^ D / n) * √(Real.log (n * P) / n) +
      C * 2 ^ 2 * L ^ a * (2 * Real.log (n * P)) ^ a / n < r / n
    have hT1 := parity_term1_le hD hlognP0 hlognP_le hr0 hn0
    have hT2 := parity_term2_le (C := C) ha0 hB0 hBβ haB (by rw [hβ]; linarith) hL0 hr1 hr0
      hlognP0 hlognP_le hE0.le (hA ▸ hn2) hn0
    have hsum : r / (4 * n) + r / (2 * n) < (r : ℝ) / n := by
      have e : (r : ℝ) / (4 * n) + r / (2 * n) = 3 / 4 * (r / n) := by field_simp; ring
      rw [e]
      have : (0 : ℝ) < r / n := by positivity
      linarith
    linarith
  · -- condition (4.30)
    have hΞ : rscLevelMarginalPaper 2 C' n (2 ^ m - 1) 0 2 1 =
        4 * C' * L * Real.log (36 * n * P) / n := by
      unfold rscLevelMarginalPaper
      simp only [zero_mul, zero_div, Real.sqrt_zero, mul_zero, zero_add, Nat.cast_one, div_one,
        one_mul, mul_one]
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, hL, hP]
      ring_nf
    rw [hΞ]
    have h36 : Real.log (36 * n * P) ≤ (E + 35) * r := by
      rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 36 by norm_num)
      have : 35 ≤ 35 * (r : ℝ) := by linarith
      linarith
    have h360 : 0 ≤ Real.log (36 * n * P) := Real.log_nonneg (by rw [mul_assoc]; linarith)
    have hC'abs : C' * L * Real.log (36 * n * P) ≤ |C'| * L * Real.log (36 * n * P) := by
      gcongr
      exact le_abs_self C'
    have hbig : 7128 * (|C'| * L * Real.log (36 * n * P)) ≤ n := by
      calc 7128 * (|C'| * L * Real.log (36 * n * P))
          ≤ 7128 * (|C'| * L * ((E + 35) * (2 * L ^ B))) := by
            gcongr
            exact h36.trans (mul_le_mul_of_nonneg_left hr2' (by linarith))
        _ = 14256 * |C'| * (E + 35) * (L ^ B * L) := by ring
        _ ≤ K0 * (L ^ B * L) := by gcongr
        _ = K0 * L ^ (B + 1) := by rw [hLB1']
        _ ≤ n := hn_big.le
    rw [show 54 * (4 * C' * L * Real.log (36 * n * P) / n + 32 * (4 * C' * L *
        Real.log (36 * n * P) / n)) = 7128 * (C' * L * Real.log (36 * n * P)) / n by ring,
      div_le_one hn0]
    linarith

end Parameters

end LassoParityExample

/-- **Display (E.3) under the full hypotheses of Theorem 4.5**, with arbitrary constants `c₁`
(the paper's `7√2`), `C` (the paper's `C_γ`) and `C'` (the paper's `C_α` in `Ξ^{(M)}_{n,s}`):
for all `0 < α ≤ 2`, `ϑ > 0` with `1 / γ = 1 / α + 1 / ϑ`, `n ≥ 2`, `p ≥ 1` and independent
pairs `(Xᵢ, εᵢ)` in `ℝ^p × ℝ` with `max {‖Xᵢ(j)‖_{ψ_α}, ‖εᵢ‖_{ψ_ϑ}} ≤ K`,
`∑ᵢ E Xᵢ(j) εᵢ = 0` (the second condition of (4.28)), `σ² = n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ) > 0` for every
`j` (so `σ² = σ²_{n,p}`), `k ≥ 1`, and the restricted eigenvalue condition (4.30) in the form
`54 (Ξ_s + 32 k Ξ_s / s) ≤ κ` for some `1 ≤ s ≤ p`, where `Ξ_s = rscLevelMarginalPaper α C' n p Υ
K s`, `Υ` bounds `n⁻¹ ∑ᵢ Var((Xᵢᵀθ)²)` over `‖θ‖₀ ≤ s`, `‖θ‖₂ ≤ 1` (so `Υ ≥ Υ_{n,s}`) and
`θᵀ Σₙ θ ≥ κ ‖θ‖₂²` (so `κ ≤ λ_min(Σₙ)`), with probability at least `1 - 3 (np)⁻¹`,
`‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ ≤ c₁ σ √(log (np) / n) + C K² (log (2n)) ^ (1/γ) (2 log (np)) ^ (1/γ) / n`.

Since `Ξ_s` is increasing in `Υ` and (4.30) asks only for the minimum over `s`, the printed
claim (E.3) under the hypotheses of Theorem 4.5 implies this statement with `c₁ = 7√2`,
`C = C_γ` and `C' = C_α`. -/
def LassoGradientDisplayOfRSC (γ c₁ C C' : ℝ) : Prop :=
  ∀ α ϑ : ℝ, 0 < α → α ≤ 2 → 0 < ϑ → γ⁻¹ = α⁻¹ + ϑ⁻¹ →
  ∀ n p : ℕ, 2 ≤ n → 0 < p →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Fin p → ℝ) (ε : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (ε i)) →
    iIndepFun (fun i ω => (X i ω, ε i ω)) μ →
    ∀ K : ℝ, 0 < K →
    (∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) →
    (∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K) →
    (∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) →
    ∀ σ2 : ℝ, 0 < σ2 →
    (∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n = σ2) →
    ∀ k s : ℕ, 1 ≤ k → 1 ≤ s → s ≤ p → ∀ Υ κ : ℝ,
    (∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s → θ ⬝ᵥ θ ≤ 1 →
      (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ) →
    (∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ) →
    54 * (rscLevelMarginalPaper α C' n p Υ K s +
      32 * k * rscLevelMarginalPaper α C' n p Υ K s / s) ≤ κ →
    μ {ω | ∃ j, c₁ * √σ2 * √(Real.log (n * p) / n) +
        C * K ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n <
      |(∑ i, X i ω j * ε i ω) / n|} ≤ ENNReal.ofReal (3 / (n * p))

open LassoParityExample in
/-- **The printed display (E.3) is false under the full hypotheses of Theorem 4.5**, including
the restricted eigenvalue condition (4.30), for every `1 < γ < 2` and whatever the constants:
no `c₁`, `C`, `C'` make `LassoGradientDisplayOfRSC γ c₁ C C'` true. The counterexample
(namespace `LassoParityExample`) has `α = 2`, `ϑ = 2γ / (2 - γ)`, `K = 2`, `p = 2 ^ m - 1`
coordinates `Xᵢ(v) = (-1) ^ (v ⬝ bᵢ)` indexed by the nonzero `v ∈ (ℤ / 2ℤ) ^ m`, with independent
uniform bit vectors `bᵢ`, so that `Σₙ = I` and `λ_min(Σₙ) = 1`; errors `εᵢ = 1{uᵢ = 0}` with
`uᵢ` uniform on `{0, …, 2 ^ D - 1}` for `i < r` and `εᵢ = 0` for `i ≥ r`; and `m = D r + 2`.
Condition (4.30) holds at `s = 1`, where `(Xᵢᵀθ)² = θᵀθ` is constant so that `Υ = 0`, and
`k = 1`, once `n` is large compared with `r log (np)`. With probability `2 ^ (-D r) > 3 / (np)`
all of `ε₁, …, εᵣ` equal `1`; since `r < m`, some `v ≠ 0` is orthogonal to `b₁, …, bᵣ`, and that
coordinate has `n⁻¹ ∑ᵢ Xᵢ(v) εᵢ = r / n`. With `r ≈ (log (2n)) ^ (2a / (1 - a))`, `a = 1 / γ`,
this exceeds the printed bound, whose terms are of order `r √(D / 2 ^ D) / n` and
`(log n) ^ a (r D) ^ a / n = o(r / n)`.

So the proof of Theorem 4.5 does not justify the choice (4.31) of `λₙ` for `γ > 1`; the
exponent of `log (np)` that Theorem 3.4 gives is `1 / min {γ, 1} = 1`
(`meas_exists_abs_avg_mul_ge_le_of_pos`). In this example the term `(log (np)) ^ (2/γ) / n` of the
final error bound of Theorem 4.5 exceeds `r / n`; that bound is refuted by another design
(`LassoSpikeExample.not_lassoFinalDisplay`). -/
theorem not_lassoGradientDisplayOfRSC {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (c₁ C C' : ℝ) :
    ¬ LassoGradientDisplayOfRSC γ c₁ C C' := by
  intro h
  obtain ⟨D, n, r, hD1, hn2, hr1, hrn, hV, hR, hPr⟩ := exists_parityParams hγ1 hγ2 c₁ C C'
  have : NeZero (2 ^ D) := ⟨by positivity⟩
  have : NeZero n := ⟨by omega⟩
  have hnr0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set ϑ := 2 * γ / (2 - γ) with hϑ
  have hϑ0 : 0 < ϑ := div_pos (by linarith) (by linarith)
  have hϑ1 : 1 ≤ ϑ := by rw [hϑ, le_div_iff₀ (by linarith)]; linarith
  have hγ : γ⁻¹ = (2 : ℝ)⁻¹ + ϑ⁻¹ := by
    rw [hϑ]
    have : 2 - γ ≠ 0 := by linarith
    field_simp
    ring
  have hrm : r < D * r + 2 := by
    have : r ≤ D * r := Nat.le_mul_of_pos_left r (by omega)
    omega
  have hpow : 4 ≤ 2 ^ (D * r + 2) := by
    rw [pow_add]
    have : 1 ≤ 2 ^ (D * r) := Nat.one_le_two_pow
    omega
  have hp : 0 < 2 ^ (D * r + 2) - 1 := by omega
  have hσ : ∀ j, (∑ i, ∫ ω, (parityX n (D * r + 2) (2 ^ D) i ω j *
      parityErr n (D * r + 2) (2 ^ D) r i ω - ∫ ω', parityX n (D * r + 2) (2 ^ D) i ω' j *
        parityErr n (D * r + 2) (2 ^ D) r i ω' ∂designMeasure n (D * r + 2) (2 ^ D)) ^ 2
          ∂designMeasure n (D * r + 2) (2 ^ D)) / n = (r : ℝ) / (2 : ℝ) ^ D / n := by
    intro j
    simp only [integral_parityX_mul_parityErr_sub_sq]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      Fin.card_filter_val_lt, min_eq_right hrn, nsmul_eq_mul]
    push_cast
    ring
  have hP := h 2 ϑ two_pos le_rfl hϑ0 hγ n (2 ^ (D * r + 2) - 1) hn2 hp _
    (designMeasure n (D * r + 2) (2 ^ D)) (parityX n (D * r + 2) (2 ^ D))
    (parityErr n (D * r + 2) (2 ^ D) r) (fun _ => measurable_of_finite _)
    (fun _ => measurable_of_finite _) (iIndepFun_parity n (D * r + 2) (2 ^ D) r) 2 two_pos
    (fun i j => LassoCounterexample.orliczNorm_psiExp_le_two_of_abs_le_one one_le_two
      fun ω => abs_zmodSign_le _)
    (fun i => LassoCounterexample.orliczNorm_psiExp_le_two_of_abs_le_one hϑ1 fun ω => by
      unfold parityErr
      split_ifs <;> simp)
    (fun j => Finset.sum_eq_zero fun i _ => integral_parityX_mul_parityErr _ _ _ _ _ _)
    ((r : ℝ) / (2 : ℝ) ^ D / n) (by positivity) hσ 1 1 le_rfl le_rfl (by omega) 0 1
    (fun θ hθ _ => by
      simp only [integral_sq_dotProduct_parityX_sub_sq n (D * r + 2) (2 ^ D) hθ,
        Finset.sum_const_zero, zero_div, le_refl])
    (fun θ => by rw [averageGramMatrix_parityX, Matrix.one_mulVec, one_mul])
    (by simpa using hR)
  have hsub : {ω : Fin n → (Fin (D * r + 2) → ZMod 2) × Fin (2 ^ D) |
      ∀ i : Fin n, (i : ℕ) < r → (ω i).2 = 0} ⊆ {ω | ∃ j, c₁ * √((r : ℝ) / (2 : ℝ) ^ D / n) *
        √(Real.log (n * ((2 ^ (D * r + 2) - 1 : ℕ) : ℝ)) / n) +
      C * 2 ^ 2 * Real.log (2 * n) ^ (1 / γ) *
        (2 * Real.log (n * ((2 ^ (D * r + 2) - 1 : ℕ) : ℝ))) ^ (1 / γ) / n <
      |(∑ i, parityX n (D * r + 2) (2 ^ D) i ω j * parityErr n (D * r + 2) (2 ^ D) r i ω) /
        n|} := by
    intro ω hω
    obtain ⟨j, hj⟩ := exists_avg_parity_eq n (D * r + 2) (2 ^ D) hrm hrn ω hω
    refine ⟨j, ?_⟩
    rw [hj, abs_of_nonneg (by positivity)]
    exact hV
  have hle := (measure_mono hsub).trans hP
  rw [designMeasure_spikes n (D * r + 2) (2 ^ D) hrn] at hle
  have hconv : ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ ^ r = ENNReal.ofReal (((2 : ℝ) ^ D)⁻¹ ^ r) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num)]
    simp
  rw [hconv, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  exact absurd hle (not_le.2 hPr)

/-! ### Non-vacuity

The parity design of `LassoParityExample` with `d = 1` (so `εᵢ = 0` is not used) satisfies the
hypotheses of Theorems 4.3(a) and 4.4(a) above with `α = 2`, `K = 2`, `κ = 1` (`Σₙ = I`) and
`Υ = k²` (`variance_sq_dotProduct_le_of_abs_le_one`), and the probability bounds are below `1`. -/

section Examples

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `n⁻¹ ∑ᵢ Var((Xᵢᵀθ)²) ≤ k²` when `|Xᵢ(j)| ≤ 1`, `‖θ‖₀ ≤ k` and `‖θ‖₂ ≤ 1`, since then
`0 ≤ (Xᵢᵀθ)² ≤ ‖θ‖₁² ≤ k`. -/
theorem variance_sq_dotProduct_le_of_abs_le_one {n p k : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hXm : ∀ i, Measurable (X i)) (hX : ∀ i ω j, |X i ω j| ≤ 1)
    {θ : Fin p → ℝ} (hθk : (Finset.univ.filter fun j => θ j ≠ 0).card ≤ k) (hθ1 : θ ⬝ᵥ θ ≤ 1) :
    (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ (k : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl1 : ∑ j, |θ j| ≤ √k := by
    refine (sum_abs_le_sqrt_card_mul hθk).trans ?_
    have : √(θ ⬝ᵥ θ) ≤ 1 := Real.sqrt_le_one.2 hθ1
    calc √(k : ℝ) * √(θ ⬝ᵥ θ) ≤ √k * 1 := by gcongr
      _ = √k := mul_one _
  have hZ : ∀ i ω, (X i ω ⬝ᵥ θ) ^ 2 ≤ k := by
    intro i ω
    have h1 : |X i ω ⬝ᵥ θ| ≤ ∑ j, |θ j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hX i ω j)
    have h2 : |X i ω ⬝ᵥ θ| ≤ √k := h1.trans hl1
    calc (X i ω ⬝ᵥ θ) ^ 2 = |X i ω ⬝ᵥ θ| ^ 2 := (sq_abs _).symm
      _ ≤ √(k : ℝ) ^ 2 := by gcongr
      _ = k := Real.sq_sqrt (Nat.cast_nonneg _)
  have hdm : ∀ i, Measurable fun ω => (X i ω ⬝ᵥ θ) ^ 2 := fun i =>
    (((continuous_id.dotProduct continuous_const).measurable).comp (hXm i)).pow_const 2
  have hint : ∀ i, Integrable (fun ω => (X i ω ⬝ᵥ θ) ^ 2) μ := fun i =>
    Integrable.of_bound (hdm i).aestronglyMeasurable (k : ℝ) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hZ i ω)
  have hE : ∀ i, 0 ≤ ∫ ω, (X i ω ⬝ᵥ θ) ^ 2 ∂μ ∧ ∫ ω, (X i ω ⬝ᵥ θ) ^ 2 ∂μ ≤ k := fun i =>
    ⟨integral_nonneg fun ω => sq_nonneg _, by
      calc ∫ ω, (X i ω ⬝ᵥ θ) ^ 2 ∂μ ≤ ∫ _ω, (k : ℝ) ∂μ :=
            integral_mono (hint i) (integrable_const _) (hZ i)
        _ = k := by simp⟩
  have hterm : ∀ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ ≤ (k : ℝ) ^ 2 := by
    intro i
    have hb : ∀ ω, ‖((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2‖ ≤ (k : ℝ) ^ 2 := by
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h0 := sq_nonneg (X i ω ⬝ᵥ θ)
      have := hZ i ω
      have := hE i
      have hab : |(X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ| ≤ k := by
        rw [abs_le]
        constructor <;> linarith
      calc ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2
          = |(X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ| ^ 2 := (sq_abs _).symm
        _ ≤ (k : ℝ) ^ 2 := by gcongr
    have := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)
    rw [probReal_univ, mul_one] at this
    exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
  rw [div_le_iff₀ hn0]
  calc ∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ
      ≤ ∑ _i : Fin n, (k : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = (k : ℝ) ^ 2 * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end Examples

open LassoParityExample in
/-- **Theorem 4.3(a)** with the paper's constants for the parity design (`n ≥ 1`, `m ≥ 2`,
`p = 2 ^ m - 1`, `k = 2`, `α = 2`, `K = 2`, `Υ = 4`, `t = 3`); the probability bound
`3e^{-3} < 1`. -/
example {n m : ℕ} [NeZero n] (hm : 2 ≤ m) :
    designMeasure n m 1 {ω | ∃ θ : Fin (2 ^ m - 1) → ℝ,
        (Finset.univ.filter fun j => θ j ≠ 0).card ≤ 2 ∧
        (14 * √(((2 : ℕ) : ℝ) ^ 2 * (3 + (2 : ℕ) * Real.log (36 * ((2 ^ m - 1 : ℕ) : ℝ) /
            (2 : ℕ))) / n) +
          ripMarginalConst 2 * 2 ^ 2 * (2 : ℕ) * Real.log (2 * n) ^ ((2 : ℝ) / 2) *
            (3 + (2 : ℕ) * Real.log (36 * ((2 ^ m - 1 : ℕ) : ℝ) / (2 : ℕ))) ^ ((2 : ℝ) / 2) /
              n) * (θ ⬝ᵥ θ) <
          |θ ⬝ᵥ (sampleGramMatrix (parityX n m 1) ω -
            averageGramMatrix (designMeasure n m 1) (parityX n m 1)) *ᵥ θ|} ≤
      ENNReal.ofReal (3 * Real.exp (-3)) ∧ 3 * Real.exp (-3) < 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 2 ≤ 2 ^ m - 1 := by
    have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm
    omega
  refine ⟨meas_exists_rip_gt_le_marginal_fourteen (X := parityX n m 1) two_pos le_rfl hn two_pos hp
    (fun _ => measurable_of_finite _)
    ((iIndepFun_parity n m 1 0).comp (fun _ (z : (Fin (2 ^ m - 1) → ℝ) × ℝ) => z.1)
      fun _ => measurable_fst) two_pos
    (fun i j => LassoCounterexample.orliczNorm_psiExp_le_two_of_abs_le_one one_le_two
      fun ω => abs_zmodSign_le _)
    (fun θ hθk hθ1 => variance_sq_dotProduct_le_of_abs_le_one hn
      (fun _ => measurable_of_finite _) (fun i ω j => abs_zmodSign_le _) hθk hθ1)
    (by norm_num), ?_⟩
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 3)]
  linarith [Real.add_one_le_exp (3 : ℝ)]

open LassoParityExample in
/-- **Theorem 4.4(a)** in the paper's form (constants `27`, `54`, level `Ξ^{(M)}_{n,2}`) for the
parity design (`n ≥ 2`, `m ≥ 3`, `p = 2 ^ m - 1 ≥ 7`, `s = 2`, `α = 2`, `K = 2`, `Υ = 4`,
`κ = λ_min(Σₙ) = 1`); the probability bound `3 · 2 / (np) < 1`. -/
example {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm : 3 ≤ m) :
    designMeasure n m 1 {ω | ∃ θ : Fin (2 ^ m - 1) → ℝ,
        θ ⬝ᵥ sampleGramMatrix (parityX n m 1) ω *ᵥ θ <
        (1 - 27 * rscLevelMarginalPaper 2 (2 ^ ((2 : ℝ) / 2) * ripMarginalConst 2) n
            (2 ^ m - 1) ((2 : ℕ) ^ 2 : ℝ) 2 2) * (θ ⬝ᵥ θ) -
        54 * rscLevelMarginalPaper 2 (2 ^ ((2 : ℝ) / 2) * ripMarginalConst 2) n (2 ^ m - 1)
            ((2 : ℕ) ^ 2 : ℝ) 2 2 * (∑ j, |θ j|) ^ 2 / (2 : ℕ)} ≤
      ENNReal.ofReal (3 * (2 : ℕ) / (n * ((2 ^ m - 1 : ℕ) : ℝ))) ∧
      3 * ((2 : ℕ) : ℝ) / (n * ((2 ^ m - 1 : ℕ) : ℝ)) < 1 := by
  have hn0 : 0 < n := by omega
  have h8 : 8 ≤ 2 ^ m := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm
  have hp : 2 ≤ 2 ^ m - 1 := by omega
  refine ⟨meas_exists_sampleGram_lt_rsc_le_marginal_paper (X := parityX n m 1) two_pos le_rfl hn0
    le_rfl hp
    (fun _ => measurable_of_finite _)
    ((iIndepFun_parity n m 1 0).comp (fun _ (z : (Fin (2 ^ m - 1) → ℝ) × ℝ) => z.1)
      fun _ => measurable_fst) two_pos
    (fun i j => LassoCounterexample.orliczNorm_psiExp_le_two_of_abs_le_one one_le_two
      fun ω => abs_zmodSign_le _)
    (fun θ hθk hθ1 => variance_sq_dotProduct_le_of_abs_le_one hn0
      (fun _ => measurable_of_finite _) (fun i ω j => abs_zmodSign_le _) hθk hθ1)
    (fun θ => by rw [averageGramMatrix_parityX, Matrix.one_mulVec, one_mul]), ?_⟩
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpr : (7 : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ 2 ^ m - 1 by omega)
  rw [div_lt_one (by positivity)]
  push_cast
  nlinarith

end EmpiricalProcess
