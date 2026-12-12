/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullSums

/-!
# Sums of independent sub-Weibull variables: bounds scaling with the variance

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Theorems 3.2 and 3.3 (p. 1398) bound the generalized Bernstein–Orlicz (GBO) norm of a sum
`S = ∑ Xᵢ` of independent mean-zero variables with `‖Xᵢ‖_{ψ_α} < ∞` by a multiple of
`σ = (∑ E Xᵢ²) ^ (1 / 2)`, at the price of a parameter
`L_n(α) ≍ (log (n + 1)) ^ (1 / α) σ⁻¹ max_i ‖Xᵢ‖_{ψ_α}`; Theorem 3.4 (p. 1399) turns this into a
tail bound for the maximum of `q` coordinates of an average of random vectors. Their proofs
(Appendix D, pp. 1441–1443) have two parts: the moment inequalities (D.3) and (D.6),
`‖S‖_p ≤ √(6p) σ + C(α) (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} p ^ (1 / α*)` for `p ≥ 1` with
`α* = min {α, 1}`, obtained by truncation, Bernstein's inequality (Proposition D.1), the
Hoffmann-Jørgensen inequality and Talagrand's inequality for `ψ_α` norms of sums; and the
passage from moments to the GBO norm (Proposition C.1) or to tails ((C.7) and the union bound).
Here the first part enters as the explicit hypothesis `SubWeibullVarianceMomentBound`, and the
second part is proved. The hypothesis is proved for every `α > 0`, with this library's constants
and by a different argument, in `EmpiricalProcess.Literature.SubWeibullVarianceMoments`
(`subWeibullVarianceMomentBound_const`), which also states Theorems 3.2–3.4 without it.

## Main results

* `SubWeibullVarianceMomentBound α c₁ C`: the moment inequalities (D.3) (`α ≤ 1`) and (D.6)
  (`α ≥ 1`), with the Gaussian constant `c₁` (the paper's `√6`) and `C` free.
* `orliczNorm_psiGBO_sum_le_of_varianceMomentBound`: Theorems 3.2 and 3.3 together,
  `‖S‖_{Ψ_{α*, L}} ≤ 2e c₁ σ` with `L = 4 ^ (1 / α*) C (log (n + 1)) ^ (1 / α) K / (2 c₁ σ)`,
  `K = max_i ‖Xᵢ‖_{ψ_α}`; `orliczNorm_psiGBO_sum_le_of_varianceMomentBound_of_le_one` and
  `orliczNorm_psiGBO_sum_le_of_varianceMomentBound_of_one_le` are the two cases.
* `meas_exists_abs_avg_ge_le_of_varianceMomentBound`: Theorem 3.4 with general constants, and
  `meas_exists_abs_avg_ge_le_of_varianceMomentBound_sqrt_six`, the paper's display.

## Implementation notes

* In (D.6) (p. 1443) the factor `max_i ‖Xᵢ‖_{ψ_α}` is missing from the second term (it is
  present in (D.5) and in Theorem 3.3); as printed, (D.6) is not invariant under scaling and is
  false. The same factor is missing from the bound on `ρ` in the line before (D.6). The
  hypothesis here includes the factor.
* For `α ≥ 1`, Proposition C.1 applied with exponent `1` gives the parameter
  `4 C (log (n + 1)) ^ (1 / α) K / (2 c₁ σ)`; the paper writes `4 ^ (1 / α)` in place of `4`,
  which only renames the unspecified constant `C_α`.
* Theorem 3.4 is stated for any `Γ ≥ max_j n⁻¹ ∑ᵢ E Xᵢ(j)²` and any bound `K` on the `ψ_α`
  norms of the coordinates; the probability bound is `e · e^{-t}`, which is below the paper's
  `3 e^{-t}`. The event "`‖·‖_∞ ≥ c`" is written `∃ j, c ≤ |·|`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory
open scoped ENNReal NNReal

/-- The moment inequalities (D.3) and (D.6) of the proofs of **Theorems 3.2 and 3.3**
(pp. 1441–1443), with `α* = min {α, 1}`: for independent mean-zero `X₁, …, Xₙ` with
`‖Xᵢ‖_{ψ_α} < ∞` and every `p ≥ 1`,
`‖∑ Xᵢ‖_p ≤ c₁ √p (∑ E Xᵢ²) ^ (1 / 2) + C (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} p ^ (1 / α*)`.

For every `α > 0` this holds for some constants `c₁, C` depending only on `α`. The proof
(pp. 1441–1443, following Adamczak 2008, Electron. J. Probab. 13, proof of Theorem 4, as cited
in the paper; the locators below are as used in the paper and were not checked against the
sources)
truncates at `ρ = 8 E max_i |Xᵢ|`: the bounded part satisfies Bernstein's moment inequality
`‖∑ Yᵢ‖_p ≤ c (√p σ + p ρ)` (Proposition D.1, p. 1439, with `c₁ = √6`); the remainder is
controlled by the Hoffmann-Jørgensen inequality (Ledoux and Talagrand 1991, Proposition 6.8),
Talagrand's inequality `‖∑ Zᵢ‖_{ψ_β} ≤ K_β (‖∑ Zᵢ‖_1 + ‖max_i |Zᵢ|‖_{ψ_β})` for `β ≤ 1`
(Ledoux and Talagrand 1991, Theorem 6.21) with `β = α*`, and
`‖max_{i ≤ n} |Xᵢ|‖_{ψ_α} ≲ (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α}`. None of this is
formalized here. The theorems below leave `c₁` and `C` free. The value `c₁ = √6` is proved
for every `α > 0` (`subWeibullVarianceMomentBound_sqrt_six`) in
`EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix`. Moments are those of `|∑ Xᵢ|`,
`(∫⁻ |·| ^ p) ^ (1 / p)`. -/
def SubWeibullVarianceMomentBound (α c₁ C : ℝ) : Prop :=
  0 < α → ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i, ∫ ω, X i ω ∂μ = 0) → (∀ i, orliczNorm (psiExp α) (X i) μ < ⊤) →
    ∀ p : ℝ, 1 ≤ p →
      (∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ p) ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (c₁ * √p * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ) +
          C * Real.log (n + 1) ^ (1 / α) * (⨆ i, (orliczNorm (psiExp α) (X i) μ).toReal) *
            p ^ (1 / min α 1))

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : ℝ} {X : Ω → ℝ}

/-- Display (C.7) (p. 1435) with `C₁ ≥ 0` and `C₂ > 0`: if `‖X‖_p ≤ C₁ √p + C₂ p ^ (1 / β)` for
all `p ≥ 1`, then `P(|X| ≥ e (C₁ √t + C₂ t ^ (1 / β))) ≤ e · e^{-t}` for all real `t`.
(`meas_ge_le_of_moment_growth` is the case `C₁ > 0`, `C₂ ≥ 0`.) -/
theorem meas_ge_le_of_moment_growth_of_nonneg [IsProbabilityMeasure μ] {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hX : AEMeasurable X μ)
    (hmom : ∀ p : ℝ, 1 ≤ p → (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (C₁ * √p + C₂ * p ^ (1 / β)))
    (t : ℝ) :
    μ {ω | Real.exp 1 * (C₁ * √t + C₂ * t ^ (1 / β)) ≤ |X ω|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  by_cases h1 : t < 1
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  rw [not_lt] at h1
  have ht0 : 0 < t := by linarith
  set m := C₁ * √t + C₂ * t ^ (1 / β)
  have hm : 0 < m := add_pos_of_nonneg_of_pos (mul_nonneg hC₁ (Real.sqrt_nonneg t))
    (mul_pos hC₂ (Real.rpow_pos_of_pos ht0 _))
  have hint : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ t) ∂μ ≤ ENNReal.ofReal (m ^ t) := by
    have := ENNReal.rpow_le_rpow (hmom t h1) ht0.le
    rwa [one_div, ENNReal.rpow_inv_rpow ht0.ne',
      ENNReal.ofReal_rpow_of_nonneg hm.le ht0.le] at this
  set a := Real.exp 1 * m
  have ha : 0 < a := mul_pos (Real.exp_pos 1) hm
  have hat : 0 < a ^ t := Real.rpow_pos_of_pos ha t
  have hma : m ^ t = a ^ t * Real.exp (-t) := by
    rw [Real.mul_rpow (Real.exp_pos 1).le hm.le, Real.exp_one_rpow, mul_comm (Real.exp t),
      mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (|X ω| ^ t)) μ := by fun_prop
  have hsub : {ω | a ≤ |X ω|} ⊆ {ω | ENNReal.ofReal (a ^ t) ≤ ENNReal.ofReal (|X ω| ^ t)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le hω ht0.le)
  have key : ENNReal.ofReal (a ^ t) * μ {ω | a ≤ |X ω|} ≤
      ENNReal.ofReal (a ^ t) * ENNReal.ofReal (Real.exp (-t)) := by
    calc ENNReal.ofReal (a ^ t) * μ {ω | a ≤ |X ω|}
        ≤ ENNReal.ofReal (a ^ t) *
          μ {ω | ENNReal.ofReal (a ^ t) ≤ ENNReal.ofReal (|X ω| ^ t)} := by
          gcongr
      _ ≤ _ := (mul_meas_ge_le_lintegral₀ hf _).trans hint
      _ = _ := by rw [hma, ENNReal.ofReal_mul hat.le]
  have := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hat).ne'
    ENNReal.ofReal_ne_top).1 key
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

end Tail

section Norm

variable {α c₁ C : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {X : Fin n → Ω → ℝ}

/-- **Theorems 3.2 and 3.3** (p. 1398), with `α* = min {α, 1}`: given the moment inequality
`SubWeibullVarianceMomentBound α c₁ C` (true for some `c₁, C` depending on `α`; the paper's
`c₁ = √6`), for independent mean-zero `Xᵢ` with `‖Xᵢ‖_{ψ_α} < ∞` and
`σ = (∑ E Xᵢ²) ^ (1 / 2) > 0`, `‖∑ Xᵢ‖_{Ψ_{α*, L}} ≤ 2e c₁ σ` with
`L = 4 ^ (1 / α*) C (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} / (2 c₁ σ)`. With `c₁ = √6` this is
the paper's `2e√6 σ` and `L_n(α)` (with `C` in place of `K_α C_α` for `α ≤ 1`, and of
`4 ^ (1 / α - 1) C_α` for `α ≥ 1`). The proof is Proposition C.1 (p. 1435). -/
theorem orliczNorm_psiGBO_sum_le_of_varianceMomentBound (hα : 0 < α) (hc₁ : 0 < c₁)
    (hC : 0 ≤ C) (hmb : SubWeibullVarianceMomentBound α c₁ C)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤)
    (hσ : 0 < √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) :
    orliczNorm (psiGBO (min α 1) (4 ^ (1 / min α 1) * C * Real.log (n + 1) ^ (1 / α) *
        (⨆ i, (orliczNorm (psiExp α) (X i) μ).toReal) / (2 * c₁ * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ))))
      (fun ω => ∑ i, X i ω) μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * c₁ * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) := by
  set σ := √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)
  set K := ⨆ i, (orliczNorm (psiExp α) (X i) μ).toReal
  set l := Real.log (n + 1) ^ (1 / α)
  have hK : 0 ≤ K := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
  have hl : 0 ≤ l := Real.rpow_nonneg (Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)) _
  have hS : AEMeasurable (fun ω => ∑ i, X i ω) μ :=
    (Finset.measurable_fun_sum _ fun i _ => hXm i).aemeasurable
  have := orliczNorm_psiGBO_le_of_moment (α := min α 1) (lt_min hα one_pos)
    (C₁ := c₁ * σ) (C₂ := C * l * K) (mul_pos hc₁ hσ) (by positivity) hS fun p hp =>
      (hmb hα μ n X hXm hind hmean hfin p hp).trans_eq (congrArg ENNReal.ofReal (by ring))
  have e1 : 4 ^ (1 / min α 1) * C * l * K / (2 * c₁ * σ) =
      4 ^ (1 / min α 1) * (C * l * K) / (2 * (c₁ * σ)) := by ring
  have e2 : 2 * Real.exp 1 * c₁ * σ = 2 * Real.exp 1 * (c₁ * σ) := by ring
  rw [e1, e2]
  exact this

/-- **Theorem 3.2** (p. 1398), the case `0 < α ≤ 1`:
`‖∑ Xᵢ‖_{Ψ_{α, L}} ≤ 2e c₁ σ` with
`L = 4 ^ (1 / α) C (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} / (2 c₁ σ)`, given
`SubWeibullVarianceMomentBound α c₁ C`. -/
theorem orliczNorm_psiGBO_sum_le_of_varianceMomentBound_of_le_one (hα : 0 < α) (hα1 : α ≤ 1)
    (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hmb : SubWeibullVarianceMomentBound α c₁ C)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤)
    (hσ : 0 < √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) :
    orliczNorm (psiGBO α (4 ^ (1 / α) * C * Real.log (n + 1) ^ (1 / α) *
        (⨆ i, (orliczNorm (psiExp α) (X i) μ).toReal) / (2 * c₁ * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ))))
      (fun ω => ∑ i, X i ω) μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * c₁ * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) := by
  have := orliczNorm_psiGBO_sum_le_of_varianceMomentBound hα hc₁ hC hmb hXm hind hmean hfin hσ
  rwa [min_eq_left hα1] at this

/-- **Theorem 3.3** (p. 1398), the case `α ≥ 1`: `‖∑ Xᵢ‖_{Ψ_{1, L}} ≤ 2e c₁ σ` with
`L = 4 C (log (n + 1)) ^ (1 / α) max_i ‖Xᵢ‖_{ψ_α} / (2 c₁ σ)`, given
`SubWeibullVarianceMomentBound α c₁ C`. -/
theorem orliczNorm_psiGBO_sum_le_of_varianceMomentBound_of_one_le (hα : 1 ≤ α)
    (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hmb : SubWeibullVarianceMomentBound α c₁ C)
    (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hfin : ∀ i, orliczNorm (psiExp α) (X i) μ < ⊤)
    (hσ : 0 < √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) :
    orliczNorm (psiGBO 1 (4 * C * Real.log (n + 1) ^ (1 / α) *
        (⨆ i, (orliczNorm (psiExp α) (X i) μ).toReal) / (2 * c₁ * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ))))
      (fun ω => ∑ i, X i ω) μ ≤
      ENNReal.ofReal (2 * Real.exp 1 * c₁ * √(∑ i, ∫ ω, X i ω ^ 2 ∂μ)) := by
  have := orliczNorm_psiGBO_sum_le_of_varianceMomentBound (by linarith) hc₁ hC hmb hXm hind
    hmean hfin hσ
  rwa [min_eq_right hα, div_one, Real.rpow_one] at this

end Norm

section Maximum

variable {α c₁ C : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 3.4** (p. 1399), with general constants. Let `X₁, …, Xₙ` be independent mean-zero
random vectors in `ℝ^q` (`n, q ≥ 1`) whose coordinates satisfy `‖Xᵢ(j)‖_{ψ_α} ≤ K`, and let
`Γ ≥ max_j n⁻¹ ∑ᵢ E Xᵢ(j)²`. Given `SubWeibullVarianceMomentBound α c₁ C` with `C > 0`, for
every real `t`, with `s = t + log q` and `α* = min {α, 1}`,
`P(max_j |n⁻¹ ∑ᵢ Xᵢ(j)| ≥ e c₁ √(Γ s / n) + e C K (log (n + 1)) ^ (1 / α) s ^ (1 / α*) / n)`
`≤ e · e^{-t}`. The proof is the paper's: the tail bound (C.7) for each coordinate and the
union bound. -/
theorem meas_exists_abs_avg_ge_le_of_varianceMomentBound (hα : 0 < α) (hc₁ : 0 ≤ c₁)
    (hC : 0 < C) (hmb : SubWeibullVarianceMomentBound α c₁ C) {n q : ℕ} (hn : 0 < n)
    (hq : 0 < q) {X : Fin n → Ω → Fin q → ℝ} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i j, ∫ ω, X i ω j ∂μ = 0) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {Γ : ℝ} (hΓ : ∀ j, (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) / n ≤ Γ) (t : ℝ) :
    μ {ω | ∃ j, Real.exp 1 * c₁ * √(Γ * (t + Real.log q) / n) +
        Real.exp 1 * C * K * Real.log (n + 1) ^ (1 / α) * (t + Real.log q) ^ (1 / min α 1) / n ≤
        |(∑ i, X i ω j) / n|} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set s := t + Real.log q
  set β := min α 1
  have hβ : 0 < β := lt_min hα one_pos
  set l := Real.log (n + 1) ^ (1 / α)
  have hl : 0 < l := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hΓ0 : 0 ≤ Γ := by
    refine le_trans ?_ (hΓ ⟨0, hq⟩)
    exact div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _)
      hn0.le
  set C₁ := c₁ * (n * √(Γ / n))
  set C₂ := C * l * K
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have hcoord : ∀ j : Fin q, μ {ω | Real.exp 1 * (C₁ * √s + C₂ * s ^ (1 / β)) ≤
      |∑ i, X i ω j|} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-s)) := by
    intro j
    set Y : Fin n → Ω → ℝ := fun i ω => X i ω j
    have hYm : ∀ i, Measurable (Y i) := fun i => (measurable_pi_apply j).comp (hXm i)
    have hYind : iIndepFun Y μ := hind.comp (fun _ v => v j) fun _ => measurable_pi_apply j
    have hYfin : ∀ i, orliczNorm (psiExp α) (Y i) μ < ⊤ :=
      fun i => (hKX i j).trans_lt ENNReal.ofReal_lt_top
    have hKj : (⨆ i, (orliczNorm (psiExp α) (Y i) μ).toReal) ≤ K :=
      ciSup_le fun i => ENNReal.toReal_le_of_le_ofReal hK.le (hKX i j)
    have hσj : √(∑ i, ∫ ω, Y i ω ^ 2 ∂μ) ≤ n * √(Γ / n) := by
      have h1 : ∑ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ (n : ℝ) ^ 2 * (Γ / n) := by
        have := (div_le_iff₀ hn0).1 (hΓ j)
        have e : (n : ℝ) ^ 2 * (Γ / n) = Γ * n := by field_simp
        rw [e]
        exact this
      calc √(∑ i, ∫ ω, Y i ω ^ 2 ∂μ) ≤ √((n : ℝ) ^ 2 * (Γ / n)) := Real.sqrt_le_sqrt h1
        _ = n * √(Γ / n) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn0.le]
    have hS : AEMeasurable (fun ω => ∑ i, Y i ω) μ :=
      (Finset.measurable_fun_sum _ fun i _ => hYm i).aemeasurable
    refine meas_ge_le_of_moment_growth_of_nonneg hC₁ hC₂ hS (fun p hp => ?_) s
    refine (hmb hα μ n Y hYm hYind (fun i => hmean i j) hYfin p hp).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hp0 : 0 ≤ p ^ (1 / β) := Real.rpow_nonneg (by linarith) _
    have h1 : c₁ * √p * √(∑ i, ∫ ω, Y i ω ^ 2 ∂μ) ≤ c₁ * √p * (n * √(Γ / n)) :=
      mul_le_mul_of_nonneg_left hσj (by positivity)
    have h2 : C * l * (⨆ i, (orliczNorm (psiExp α) (Y i) μ).toReal) * p ^ (1 / β) ≤
        C * l * K * p ^ (1 / β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKj (by positivity)) hp0
    simp only [C₁, C₂]
    nlinarith
  have hsub : {ω | ∃ j, Real.exp 1 * c₁ * √(Γ * s / n) +
      Real.exp 1 * C * K * l * s ^ (1 / β) / n ≤ |(∑ i, X i ω j) / n|} ⊆
      ⋃ j : Fin q, {ω | Real.exp 1 * (C₁ * √s + C₂ * s ^ (1 / β)) ≤ |∑ i, X i ω j|} := by
    intro ω hω
    obtain ⟨j, hj⟩ := hω
    refine mem_iUnion.2 ⟨j, ?_⟩
    simp only [mem_ofPred_eq]
    rw [abs_div, abs_of_pos hn0, le_div_iff₀ hn0] at hj
    have e : √(Γ * s / n) = √(Γ / n) * √s := by
      rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg hΓ0 hn0.le)]
    rw [e] at hj
    have e2 : (Real.exp 1 * c₁ * (√(Γ / n) * √s) +
        Real.exp 1 * C * K * l * s ^ (1 / β) / n) * n =
        Real.exp 1 * (C₁ * √s + C₂ * s ^ (1 / β)) := by
      simp only [C₁, C₂]
      field_simp
    rw [e2] at hj
    exact hj
  calc μ {ω | ∃ j, Real.exp 1 * c₁ * √(Γ * s / n) +
        Real.exp 1 * C * K * l * s ^ (1 / β) / n ≤ |(∑ i, X i ω j) / n|}
      ≤ μ (⋃ j : Fin q, {ω | Real.exp 1 * (C₁ * √s + C₂ * s ^ (1 / β)) ≤ |∑ i, X i ω j|}) :=
        measure_mono hsub
    _ ≤ ∑ j : Fin q, μ {ω | Real.exp 1 * (C₁ * √s + C₂ * s ^ (1 / β)) ≤ |∑ i, X i ω j|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin q, ENNReal.ofReal (Real.exp 1 * Real.exp (-s)) :=
        Finset.sum_le_sum fun j _ => hcoord j
    _ = ENNReal.ofReal (Real.exp 1 * Real.exp (-t)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [show -s = -t + -Real.log q by simp only [s]; ring, Real.exp_add,
          Real.exp_neg (Real.log _), Real.exp_log hq0]
        field_simp

/-- **Theorem 3.4** (p. 1399) in the paper's form: given `SubWeibullVarianceMomentBound α √6 C`
(the paper's Gaussian constant; see the docstring of that hypothesis), with probability at
least `1 - 3e^{-t}`, `max_j |n⁻¹ ∑ᵢ Xᵢ(j)|` is below
`7 √(Γ (t + log q) / n) + C_α K (log (2n)) ^ (1 / α) (t + log q) ^ (1 / α*) / n` with
`C_α = e C`. That the moment inequality holds with `c₁ = √6` rests on Proposition D.1
(p. 1439) and a truncation argument; it is proved (by a different truncation) in
`EmpiricalProcess.Literature.SubWeibullVarianceSqrtSix`
(`subWeibullVarianceMomentBound_sqrt_six`), and the general theorem
`meas_exists_abs_avg_ge_le_of_varianceMomentBound` leaves `c₁` free. -/
theorem meas_exists_abs_avg_ge_le_of_varianceMomentBound_sqrt_six (hα : 0 < α) (hC : 0 < C)
    (hmb : SubWeibullVarianceMomentBound α √6 C) {n q : ℕ} (hn : 0 < n)
    (hq : 0 < q) {X : Fin n → Ω → Fin q → ℝ} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i j, ∫ ω, X i ω j ∂μ = 0) {K : ℝ} (hK : 0 < K)
    (hKX : ∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K)
    {Γ : ℝ} (hΓ : ∀ j, (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) / n ≤ Γ) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j, 7 * √(Γ * (t + Real.log q) / n) +
        Real.exp 1 * C * K * Real.log (2 * n) ^ (1 / α) * (t + Real.log q) ^ (1 / min α 1) /
          n ≤ |(∑ i, X i ω j) / n|} ≤ ENNReal.ofReal (3 * Real.exp (-t)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (measure_mono fun ω hω => ?_).trans ((meas_exists_abs_avg_ge_le_of_varianceMomentBound
    hα (Real.sqrt_nonneg 6) hC hmb hn hq hXm hind hmean hK hKX hΓ t).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le)))
  obtain ⟨j, hj⟩ := hω
  refine ⟨j, le_trans ?_ hj⟩
  have hs : 0 ≤ t + Real.log q := add_nonneg ht (Real.log_nonneg (by exact_mod_cast hq))
  have h6 : Real.exp 1 * √6 ≤ 7 := by
    have : √(6 : ℝ) ≤ 2.45 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.sqrt_nonneg (6 : ℝ)]
  have hlog : Real.log (n + 1) ^ (1 / α) ≤ Real.log (2 * n) ^ (1 / α) := by
    refine Real.rpow_le_rpow (Real.log_nonneg (by linarith))
      (Real.log_le_log (by linarith) (by linarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]))
      (by positivity)
  have h1 : Real.exp 1 * √6 * √(Γ * (t + Real.log q) / n) ≤ 7 * √(Γ * (t + Real.log q) / n) :=
    mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
  have h2 : Real.exp 1 * C * K * Real.log (n + 1) ^ (1 / α) * (t + Real.log q) ^ (1 / min α 1)
      / n ≤ Real.exp 1 * C * K * Real.log (2 * n) ^ (1 / α) * (t + Real.log q) ^ (1 / min α 1)
      / n := by
    refine div_le_div_of_nonneg_right ?_ hn0.le
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs _)
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

end Maximum

/-! ### Non-vacuity -/

section Example

/-- The fair coin on `Bool`: the Bernoulli law with parameter `1 / 2`. -/
private noncomputable abbrev bernoulliHalf : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- A Rademacher variable on `Bool`: `1` on `true`, `-1` on `false`. -/
private noncomputable def rademacherBool (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_rademacherBool (b : Bool) : |rademacherBool b| = 1 := by
  cases b <;> simp [rademacherBool]

private theorem orliczNorm_psiExp_rademacherBool_lt_top {α : ℝ} (hα : 0 < α) :
    orliczNorm (psiExp α) rademacherBool bernoulliHalf < ⊤ := by
  refine (isSubWeibull_iff_moment hα (measurable_of_finite _).aemeasurable).2
    ⟨1, one_pos, fun p hp => ?_⟩
  simp only [abs_rademacherBool, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, ENNReal.one_rpow, one_mul]
  exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) (by positivity))

private theorem integral_rademacherBool_sq :
    ∫ ω, rademacherBool ω ^ 2 ∂bernoulliHalf = 1 := by
  have : ∀ b : Bool, rademacherBool b ^ 2 = 1 := fun b => by
    rw [← sq_abs, abs_rademacherBool, one_pow]
  simp [this]

/-- The hypotheses of Theorems 3.2 and 3.3 (`orliczNorm_psiGBO_sum_le_of_varianceMomentBound`)
other than the moment inequality hold for one Rademacher variable, with `σ = 1 > 0`; so the
theorem is not vacuous given `SubWeibullVarianceMomentBound α c₁ C`, which holds for some
`c₁, C`. -/
example {α : ℝ} (hα : 0 < α) :
    (∀ i : Fin 1, Measurable ((fun _ => rademacherBool) i)) ∧
      iIndepFun (fun _ : Fin 1 => rademacherBool) bernoulliHalf ∧
      (∫ ω, rademacherBool ω ∂bernoulliHalf) = 0 ∧
      orliczNorm (psiExp α) rademacherBool bernoulliHalf < ⊤ ∧
      0 < √(∑ _i : Fin 1, ∫ ω, rademacherBool ω ^ 2 ∂bernoulliHalf) := by
  refine ⟨fun _ => measurable_of_finite _, iIndepFun.of_subsingleton, ?_,
    orliczNorm_psiExp_rademacherBool_lt_top hα, ?_⟩
  · rw [bernoulliHalf, integral_bernoulliMeasure]
    norm_num [rademacherBool]
  · simp [integral_rademacherBool_sq]

/-- The hypotheses of Theorem 3.4 (`meas_exists_abs_avg_ge_le_of_varianceMomentBound`) other
than the moment inequality hold for `n = q = 1` and a Rademacher vector, with
`K = ‖X‖_{ψ_α} + 1 > 0` and `Γ = 1`. -/
example {α : ℝ} (hα : 0 < α) :
    (∀ i : Fin 1, Measurable ((fun (_ : Fin 1) (b : Bool) (_ : Fin 1) => rademacherBool b) i)) ∧
      iIndepFun (fun (_ : Fin 1) (b : Bool) (_ : Fin 1) => rademacherBool b) bernoulliHalf ∧
      (∀ (_ : Fin 1) (_ : Fin 1), ∫ ω, rademacherBool ω ∂bernoulliHalf = 0) ∧
      (∀ (_ : Fin 1) (_ : Fin 1), orliczNorm (psiExp α) (fun ω => rademacherBool ω)
        bernoulliHalf ≤ ENNReal.ofReal
          ((orliczNorm (psiExp α) rademacherBool bernoulliHalf).toReal + 1)) ∧
      (∀ _ : Fin 1, (∑ _i : Fin 1, ∫ ω, rademacherBool ω ^ 2 ∂bernoulliHalf) / (1 : ℕ) ≤ 1) := by
  refine ⟨fun _ => measurable_of_finite _, iIndepFun.of_subsingleton, fun _ _ => ?_,
    fun _ _ => ?_, fun _ => by simp [integral_rademacherBool_sq]⟩
  · rw [bernoulliHalf, integral_bernoulliMeasure]
    norm_num [rademacherBool]
  · exact (lt_ofReal_toReal_add (orliczNorm_psiExp_rademacherBool_lt_top hα) one_pos).le

end Example

end EmpiricalProcess
