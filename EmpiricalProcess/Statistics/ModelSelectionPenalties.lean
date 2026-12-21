/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ModelSelectionConcentration
import EmpiricalProcess.Maximal.VCLemma

/-!
# Structural risk minimization: the expectation bound and deterministic penalties

van der Vaart and Wellner (2023), §3.5.2 (printed pp. 483–485): Theorem 3.5.11 in the form of its
displayed conclusion, the deterministic penalties of p. 484, and Example 3.5.13 for classes of
indicators (VC penalty via Lemma 2.14.22).

The setting is that of `EmpiricalProcess.ModelSelection`: a sample of size `n` from `P`, contrast
functions `m_θ` with `|m_θ| ≤ B` on countably many countable models `Θₖ`, and a penalized
selector `θ̂ ∈ Θ_{k̂}` (`IsPenalizedSelector`) for the empirical contrast `ℙₙ m_θ` with a (possibly
random) penalty `J` and slack `ε`.

## Main results

* `outerExp_le_integral_add_of_outerLIntegral_le`: if `E*(X − Y)⁺ ≤ c` with `X` bounded and `Y`
  measurable and integrable, then `E* X ≤ E Y + c`.
* `structural_risk_minimization_expectation`: **Theorem 3.5.11** (p. 483), the displayed
  conclusion `E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + E J(k) + E ε + √(2π)(B + C)/√n` for every `k`
  and every `θ ∈ Θₖ` (hence with the infimum over `k` and `θ ∈ Θₖ` on the right).
* `structural_risk_minimization_deterministic`: the deterministic penalties of p. 484
  (`C = 0`): `√n J(k) ≥ E* sup_{Θₖ} 𝔾ₙ(−m_θ) + B√(2xₖ)` suffices.
* `negContrastSupMean_le_of_shift`: the mean `E* sup_{Θₖ} 𝔾ₙ(−m_θ)` is at most any bound on
  `E ‖𝔾ₙ‖_𝓕` for a class `𝓕` whose shifts contain the contrasts.
* `structural_risk_minimization_vcIndicator`: **Example 3.5.13** (pp. 484–485) for indicators
  `m_θ = 1_{S_θ} − 1/2` (`B = 1/2`): with `Vₖ` a bound on the size of the sets shattered by
  `{S_θ : θ ∈ Θₖ}`, `1 ≤ Vₖ ≤ 2n`, the deterministic penalty
  `J(k) = 2√(2Vₖ(1 + log(n/Vₖ)))/√n + √(xₖ/(2n))` is valid and
  `E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + J(k) + E ε + √(2π)/(2√n)`.
* Non-vacuity: a threshold classifier with two candidate thresholds and an exact minimizer.

## Relation to the book

* The book states Theorem 3.5.11 with `E J(k)` and the infimum over `k` of
  `P(m_{θₖ*} − m_θ*)`; here every `θ ∈ Θₖ` may serve as comparison point, `θ₀` (the book's `θ*`)
  is arbitrary, and the slack `ε` is kept (the book: `ε = 0`). The constant `√(2π)(B + C)/√n` is
  the book's. Only `B + C > 0` is required
  (the book: `C > 0`), which admits the book's choice `C = 0` for deterministic penalties.
* The models `Θₖ` and the index set `K` are countable (the book: a metric index space, with
  outer expectations); the book's `J ≥ 0` is not required.
* The penalty `J(·, k)` and the slack are assumed measurable and integrable (the book takes
  `E J(k)` without comment).
* Example 3.5.13 is formalized for indicator classes, with the explicit bound of Lemma 2.14.22 in
  the reading `2√(2V(1 + log(n/V)))` proved in `EmpiricalProcess.Maximal.VCLemma` (the book prints
  `1 + log(n/V)` here, consistent with that reading). The book's range is `n ≥ Vₖ`; here
  `1 ≤ Vₖ ≤ 2n`.

## Elsewhere

* Example 3.5.13 for general VC-subgraph classes of functions, with a universal constant `c`
  (`E‖𝔾ₙ‖ ≤ c√(V + 1) ‖F‖_{P,2}`, from Theorem 2.14.1 and the uniform entropy bound of
  Theorem 2.6.7 with explicit constants), is in `EmpiricalProcess.ModelSelectionVC`, through
  `negContrastSupMean_le_of_shift`. The data-dependent penalty with the empirical number of
  patterns (cited from Massart (2000)) is in `EmpiricalProcess.ModelSelectionMassart`, with the
  concentration of the empirical VC-entropy as an explicit hypothesis. The book's data-dependent
  penalty with its constants, and the `‖Δ₂ₙ‖_∞` penalty, are in
  `EmpiricalProcess.ModelSelectionEntropyPenalty`.
-/

namespace EmpiricalProcess.ModelSelectionPenalties

open MeasureTheory Set Real
open EmpiricalProcess.ModelSelection EmpiricalProcess.ModelSelectionConcentration
open scoped ENNReal

variable {Θ K : Type*}

/-! ### From the excess form to an expectation bound -/

section Outer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If `E*(X − Y)⁺ ≤ c` (an outer integral), `X` is bounded and `Y` is measurable and integrable,
then `E* X ≤ E Y + c`. -/
theorem outerExp_le_integral_add_of_outerLIntegral_le {X Y : Ω → ℝ} (hX : IsBoundedMap X)
    (hYm : Measurable Y) (hYi : Integrable Y μ) {c : ℝ} (hc : 0 ≤ c)
    (h : outerLIntegral μ (fun ω => ENNReal.ofReal (X ω - Y ω)) ≤ ENNReal.ofReal c) :
    outerExp μ X ≤ ∫ ω, Y ω ∂μ + c := by
  obtain ⟨M, hM⟩ := hX
  set T : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (X ω - Y ω) with hT
  set Cv := measurableCover μ T with hCv
  have hCm : Measurable Cv := measurable_measurableCover μ T
  have hCint : ∫⁻ ω, Cv ω ∂μ ≤ ENNReal.ofReal c := by
    rw [← outerLIntegral_eq_lintegral_measurableCover]; exact h
  have hfin : ∫⁻ ω, Cv ω ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCint
  have hae : ∀ᵐ ω ∂μ, Cv ω < ⊤ := ae_lt_top hCm hfin
  have hCi : Integrable (fun ω => (Cv ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hCm.aemeasurable hfin
  set V : Ω → ℝ := fun ω => if Cv ω = ⊤ then M else (Cv ω).toReal + Y ω with hV
  have hset : MeasurableSet {ω | Cv ω = ⊤} := (measurableSet_singleton _).preimage hCm
  have hVm : Measurable V := Measurable.ite hset measurable_const (hCm.ennreal_toReal.add hYm)
  have hVae : V =ᵐ[μ] fun ω => (Cv ω).toReal + Y ω :=
    hae.mono fun ω hω => by simp [V, hω.ne]
  have hVi : Integrable V μ := (hCi.add hYi).congr hVae.symm
  have hXV : X ≤ V := fun ω => by
    by_cases hω : Cv ω = ⊤
    · simp only [V, hω, ite_true]; exact (le_abs_self _).trans (hM ω)
    · simp only [V, hω, ite_false]
      have h1 : T ω ≤ Cv ω := le_measurableCover μ T ω
      have h2 := (ENNReal.ofReal_le_iff_le_toReal hω).1 h1
      linarith
  have hle := outerExp_le_integral ⟨M, hM⟩ hVm hVi hXV
  rw [integral_congr_ae hVae, integral_add hCi hYi] at hle
  have hc' : ∫ ω, (Cv ω).toReal ∂μ ≤ c := by
    rw [integral_toReal hCm.aemeasurable hae]
    calc (∫⁻ ω, Cv ω ∂μ).toReal ≤ (ENNReal.ofReal c).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hCint
      _ = c := ENNReal.toReal_ofReal hc
  linarith

end Outer

/-! ### Empirical-process helpers -/

section EmpProc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {n : ℕ}

theorem measurable_empProc_sample {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable fun y : Fin n → 𝒳 => empProc P f y := by
  unfold empProc
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    (hf.comp (measurable_pi_apply i)).sub measurable_const)

/-- `E 𝔾ₙ f = 0` for integrable `f`. -/
theorem integral_empProc [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hf : Integrable f P) :
    ∫ y, empProc P f y ∂(Measure.pi fun _ : Fin n => P) = 0 := by
  have hmp := fun i : Fin n => measurePreserving_eval (fun _ : Fin n => P) i
  have hii : ∀ i : Fin n, Integrable (fun y : Fin n → 𝒳 => f (y i))
      (Measure.pi fun _ : Fin n => P) := fun i => (hmp i).integrable_comp_of_integrable hf
  have hgi : ∀ i : Fin n, ∫ y, f (y i) ∂(Measure.pi fun _ : Fin n => P) = ∫ x, f x ∂P :=
    fun i => by
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        (by rw [(hmp i).map_eq]; exact hf.aestronglyMeasurable), (hmp i).map_eq]
  unfold empProc
  rw [integral_const_mul, integral_finsetSum]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [integral_sub (hii i) (integrable_const _), hgi i, integral_const]
    simp
  · intro i _
    exact (hii i).sub (integrable_const _)

theorem abs_integral_le_of_forall_abs_le [IsProbabilityMeasure P] {f : 𝒳 → ℝ} {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) : |∫ x, f x ∂P| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := P)
    (Filter.Eventually.of_forall fun x => (by simpa [Real.norm_eq_abs] using hf x : ‖f x‖ ≤ B))
  simpa [Real.norm_eq_abs] using this

/-- `𝔾ₙ(f + a) = 𝔾ₙ f` for an integrable `f` and a constant `a`. -/
theorem empProc_add_const [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hf : Integrable f P) (a : ℝ)
    (y : Fin n → 𝒳) : empProc P (fun z => f z + a) y = empProc P f y := by
  unfold empProc
  rw [integral_add hf (integrable_const a)]
  simp

end EmpProc

/-! ### Theorem 3.5.11: the displayed expectation bound -/

section SRM

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable K]

/-- **Theorem 3.5.11** (p. 483), excess form, for countable models: as
`structural_risk_minimization_countable`, with `0 < B + C` in place of `0 < C`. -/
theorem srm_countable_outerLIntegral (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable) (m : Θ → 𝒳 → ℝ)
    (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) {B : ℝ} (hB : 0 ≤ B)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B)
    (J : (Fin n → 𝒳) → K → ℝ) (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K)
    (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (J y) (ε y)
      (kh y) (θh y))
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) {C : ℝ} (hBC : 0 < B + C)
    (hpen : ∀ k ξ, 0 < ξ → (Measure.pi fun _ : Fin n => P)
      {y | √n * J y k < negContrastSupMean P n (Θk k) m + B * √(2 * x k) - C * √(2 * ξ)} ≤
      ENNReal.ofReal (exp (-(x k + ξ))))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => ENNReal.ofReal
      (∫ z, m (θh y) z ∂P - (∫ z, m θ z ∂P + J y k + ε y + empProc P (m θ) y / √n))) ≤
      ENNReal.ofReal (√(2 * π) * (B + C) / √n) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine srm_outerLIntegral Θk (fun θ => ∫ z, m θ z ∂P) (fun y θ => empProc P (m θ) y) hs J ε
    kh θh (fun y => (hsel y).congr fun k' θ' _ => mean_eq_integral_add_empProc hn (m θ') y) hx
    (fun k => negContrastSupMean P n (Θk k) m) hB hBC (fun k ξ hξ => ?_) hpen hθ
  exact srm_conc_countable (Θk k) (hΘc k) (hm k) hB (hmB k)
    (by linarith [nonneg_of_tsum_exp_neg_le_one hx k])

/-- **Theorem 3.5.11** (p. 483), the book's displayed conclusion. Let `θ̂` be a penalized selector
(slack `ε`) for `ℙₙ m_θ` over countably many countable models `Θₖ`, with `|m_θ| ≤ B` on the
models, `∑ₖ e^{−xₖ} ≤ 1`, and a (possibly random) penalty `J` satisfying, for every `ξ > 0`,
`Pⁿ(√n J(k) < E* sup_{Θₖ} 𝔾ₙ(−m_θ) + B√(2xₖ) − C√(2ξ)) ≤ e^{−xₖ−ξ}`, where `B + C > 0`
(the book: `C > 0`). If `J(·, k)` and `ε` are measurable and integrable, then for every
`θ₀ ∈ Θ` and every `θ ∈ Θₖ`,
`E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + E J(k) + E ε + √(2π)(B + C)/√n`.
The book's display has `θ₀ = θ*`, `θ = θₖ*`, `ε = 0`, and the infimum over `k` on the right; the
bound for every `k` and `θ ∈ Θₖ` is equivalent to the bound with the infimum. -/
theorem structural_risk_minimization_expectation (P : Measure 𝒳) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable) (m : Θ → 𝒳 → ℝ)
    (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) {B : ℝ} (hB : 0 ≤ B)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B)
    (J : (Fin n → 𝒳) → K → ℝ) (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K)
    (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (J y) (ε y)
      (kh y) (θh y))
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) {C : ℝ} (hBC : 0 < B + C)
    (hpen : ∀ k ξ, 0 < ξ → (Measure.pi fun _ : Fin n => P)
      {y | √n * J y k < negContrastSupMean P n (Θk k) m + B * √(2 * x k) - C * √(2 * ξ)} ≤
      ENNReal.ofReal (exp (-(x k + ξ))))
    {k : K} (hJm : Measurable fun y => J y k)
    (hJi : Integrable (fun y => J y k) (Measure.pi fun _ : Fin n => P))
    (hεm : Measurable ε) (hεi : Integrable ε (Measure.pi fun _ : Fin n => P))
    {θ : Θ} (hθ : θ ∈ Θk k) (θ₀ : Θ) :
    outerExp (Measure.pi fun _ : Fin n => P) (fun y => ∫ z, m (θh y) z ∂P - ∫ z, m θ₀ z ∂P) ≤
      ∫ z, m θ z ∂P - ∫ z, m θ₀ z ∂P + ∫ y, J y k ∂(Measure.pi fun _ : Fin n => P) +
        ∫ y, ε y ∂(Measure.pi fun _ : Fin n => P) + √(2 * π) * (B + C) / √n := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  have hX : IsBoundedMap fun y => ∫ z, m (θh y) z ∂P :=
    ⟨B, fun y => abs_integral_le_of_forall_abs_le (hmB _ _ (hsel y).mem)⟩
  have hmi : Integrable (m θ) P :=
    (integrable_const B).mono' (hm k θ hθ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hmB k θ hθ z)
  have hEi : Integrable (fun y => empProc P (m θ) y) Pn := by
    refine (integrable_const (√n * (2 * B))).mono'
      (measurable_empProc_sample (hm k θ hθ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact BoundedDifference.abs_empProc_le (hm k θ hθ) (fun z z' => by
      have := abs_le.1 (hmB k θ hθ z); have := abs_le.1 (hmB k θ hθ z'); linarith) y
  set Y : (Fin n → 𝒳) → ℝ := fun y => ∫ z, m θ z ∂P + J y k + ε y + empProc P (m θ) y / √n
    with hY
  have hYm : Measurable Y :=
    ((measurable_const.add hJm).add hεm).add ((measurable_empProc_sample (hm k θ hθ)).div_const _)
  have h1 : Integrable (fun y => ∫ z, m θ z ∂P + J y k) Pn := (integrable_const _).add hJi
  have h2 : Integrable (fun y => ∫ z, m θ z ∂P + J y k + ε y) Pn := h1.add hεi
  have h3 : Integrable (fun y => empProc P (m θ) y / √n) Pn := hEi.div_const _
  have hYi : Integrable Y Pn := h2.add h3
  have hYint : ∫ y, Y y ∂Pn = ∫ z, m θ z ∂P + ∫ y, J y k ∂Pn + ∫ y, ε y ∂Pn := by
    rw [hY, integral_add h2 h3, integral_add h1 hεi, integral_add (integrable_const _) hJi,
      integral_div, integral_empProc hmi]
    simp
  have hc : 0 ≤ √(2 * π) * (B + C) / √n := by positivity
  have h := outerExp_le_integral_add_of_outerLIntegral_le hX hYm hYi hc
    (srm_countable_outerLIntegral P hn Θk hΘc m hm hB hmB J ε kh θh hsel hx hBC hpen hθ)
  have hsub : outerExp Pn (fun y => ∫ z, m (θh y) z ∂P - ∫ z, m θ₀ z ∂P) =
      outerExp Pn (fun y => ∫ z, m (θh y) z ∂P) - ∫ z, m θ₀ z ∂P := by
    simp_rw [sub_eq_add_neg]
    exact outerExp_add_const hX _
  rw [hsub]
  rw [hYint] at h
  linarith

/-- The deterministic penalties of p. 484 (the book's choice `C = ξ = 0` in Theorem 3.5.11): if
`B > 0` and the penalty `J : K → ℝ` is deterministic with
`√n J(k) ≥ E* sup_{Θₖ} 𝔾ₙ(−m_θ) + B√(2xₖ)` for every `k`, then for every `θ₀`, `k` and
`θ ∈ Θₖ`, `E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + J(k) + E ε + √(2π) B/√n`. -/
theorem structural_risk_minimization_deterministic (P : Measure 𝒳) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable) (m : Θ → 𝒳 → ℝ)
    (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) {B : ℝ} (hB : 0 < B)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B) {x : K → ℝ}
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) (J : K → ℝ)
    (hJ : ∀ k, negContrastSupMean P n (Θk k) m + B * √(2 * x k) ≤ √n * J k)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) J (ε y)
      (kh y) (θh y))
    (hεm : Measurable ε) (hεi : Integrable ε (Measure.pi fun _ : Fin n => P))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) (θ₀ : Θ) :
    outerExp (Measure.pi fun _ : Fin n => P) (fun y => ∫ z, m (θh y) z ∂P - ∫ z, m θ₀ z ∂P) ≤
      ∫ z, m θ z ∂P - ∫ z, m θ₀ z ∂P + J k + ∫ y, ε y ∂(Measure.pi fun _ : Fin n => P) +
        √(2 * π) * B / √n := by
  have h := structural_risk_minimization_expectation P hn Θk hΘc m hm hB.le hmB
    (fun _ => J) ε kh θh hsel hx (C := 0) (by linarith)
    (fun k' ξ _ => by
      have hempty : {y : Fin n → 𝒳 | √n * J k' <
          negContrastSupMean P n (Θk k') m + B * √(2 * x k') - 0 * √(2 * ξ)} = ∅ := by
        ext y; simp only [mem_ofPred_eq, zero_mul, sub_zero, mem_empty_iff_false, iff_false,
          not_lt]
        exact hJ k'
      rw [hempty, measure_empty]; exact zero_le)
    (k := k) measurable_const (integrable_const _) hεm hεi hθ θ₀
  simpa using h

end SRM

/-! ### Bounding the mean `E* sup 𝔾ₙ(−m_θ)` -/

section Mean

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- `|n⁻¹ ∑ (f(yᵢ) − P f)| ≤ 2D` for `|f| ≤ D` (no measurability needed). -/
theorem abs_mean_sub_integral_le {f : 𝒳 → ℝ} {D : ℝ} (hf : ∀ z, |f z| ≤ D) (hD : 0 ≤ D)
    (y : Fin n → 𝒳) : |(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ 2 * D := by
  have hPf := abs_integral_le_of_forall_abs_le (P := P) hf
  have hsum : |∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ n * (2 * D) := by
    calc |∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ ∑ i, |f (y i) - ∫ z, f z ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, 2 * D := Finset.sum_le_sum fun i _ => by
          have := hf (y i)
          calc |f (y i) - ∫ z, f z ∂P| ≤ |f (y i)| + |∫ z, f z ∂P| := abs_sub _ _
            _ ≤ 2 * D := by linarith
      _ = n * (2 * D) := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_of_pos (inv_pos.2 hn'), inv_mul_le_iff₀ hn']
  exact hsum

omit [IsProbabilityMeasure P] in
/-- `|𝔾ₙ f| ≤ √n |n⁻¹ ∑ (f(yᵢ) − P f)|`, the bridge between `empProc` and `empiricalSup`. -/
theorem abs_empProc_le_sqrt_mul (f : 𝒳 → ℝ) (y : Fin n → 𝒳) :
    |empProc P f y| ≤ √(n : ℝ) * ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ.toReal := by
  rw [toReal_eNorm, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empProc]
  have hs : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
  unfold empProc
  rw [hs, mul_assoc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma negContrast_pointwise {𝓕 : Set (𝒳 → ℝ)} {f m : 𝒳 → ℝ}
    (hf : f ∈ 𝓕) (hi : Integrable f P) (a : ℝ) (hm : m = fun z => f z + a)
    (y : Fin n → 𝒳) (ht : empiricalSup P 𝓕 n y ≠ ⊤) :
    empProc P (fun z => -m z) y ≤
      (ENNReal.ofReal √(n : ℝ) * empiricalSup P 𝓕 n y).toReal := by
  rw [empProc_neg', hm, empProc_add_const hi a]
  refine (neg_le_abs _).trans ((abs_empProc_le_sqrt_mul f y).trans ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact ENNReal.toReal_mono ht
    (le_iSup₂ (f := fun g (_ : g ∈ 𝓕) =>
      ‖(n : ℝ)⁻¹ * ∑ i, (g (y i) - ∫ z, g z ∂P)‖ₑ) f hf)

private theorem negContrast_empProc_bound {S : Set Θ} {m : Θ → 𝒳 → ℝ}
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {D : ℝ} (hD : 0 ≤ D) (h𝓕D : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ D)
    (hshift : ∀ θ ∈ S, ∃ f ∈ 𝓕, ∃ a : ℝ, ∀ z, m θ z = f z + a) {b : ℝ} (hb : 0 ≤ b)
    (hbound : ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y
        ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal b) :
    ∃ U : (Fin n → 𝒳) → ℝ, Measurable U ∧ Integrable U (Measure.pi fun _ => P) ∧
      (∫ y, U y ∂(Measure.pi fun _ => P)) ≤ b ∧ (∀ y, 0 ≤ U y) ∧
      ∀ θ ∈ S, ∀ y, empProc P (fun z => -m θ z) y ≤ U y := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set G : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y
    with hG
  have hfi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    (integrable_const D).mono' (h𝓕m f hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using h𝓕D f hf z)
  have hempm : Measurable (empiricalSup P 𝓕 n) :=
    Measurable.biSup _ h𝓕c fun g hg => (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      ((h𝓕m g hg).comp (measurable_pi_apply i)).sub measurable_const)).eNorm
  have hGm : Measurable G := measurable_const.mul hempm
  -- `‖ℙₙ − P‖_𝓕 ≤ 2D`
  have hterm : ∀ f ∈ 𝓕, ∀ y : Fin n → 𝒳,
      |(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)| ≤ 2 * D := fun f hf y =>
    abs_mean_sub_integral_le (h𝓕D f hf) hD y
  have hemp_le : ∀ y, empiricalSup P 𝓕 n y ≤ ENNReal.ofReal (2 * D) := fun y =>
    iSup₂_le fun f hf => by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hterm f hf y)
  have hG_le : ∀ y, G y ≤ ENNReal.ofReal (√(n : ℝ) * (2 * D)) := fun y => by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul_right (hemp_le y) _
  have hGfin : ∀ y, G y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hG_le y)
  set U : (Fin n → 𝒳) → ℝ := fun y => (G y).toReal with hU
  have hUm : Measurable U := hGm.ennreal_toReal
  have hUi : Integrable U Pn := by
    refine (integrable_const (√(n : ℝ) * (2 * D))).mono' hUm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hG_le y)
  have hUint : ∫ y, U y ∂Pn ≤ b := by
    rw [integral_toReal hGm.aemeasurable (Filter.Eventually.of_forall fun y => (hGfin y).lt_top)]
    exact ENNReal.toReal_le_of_le_ofReal hb hbound
  -- the pointwise bound
  have hpt : ∀ θ ∈ S, ∀ y, empProc P (fun z => -m θ z) y ≤ U y := fun θ hθ y => by
    obtain ⟨f, hf, a, hfa⟩ := hshift θ hθ
    have hmf : m θ = fun z => f z + a := funext hfa
    exact negContrast_pointwise hf (hfi f hf) a hmf y
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hemp_le y))
  exact ⟨U, hUm, hUi, hUint, fun _ => ENNReal.toReal_nonneg, hpt⟩

/-- The mean `E* sup_{θ ∈ S} 𝔾ₙ(−m_θ)` is at most `E ‖𝔾ₙ‖_𝓕` for any countable class `𝓕` of
measurable functions bounded by `D` such that every contrast `m_θ`, `θ ∈ S`, is a member of `𝓕`
plus a constant. Here `E ‖𝔾ₙ‖_𝓕 = E √n ‖ℙₙ − P‖_𝓕`, as in
`EmpiricalProcess.Maximal.VCLemma`. -/
theorem negContrastSupMean_le_of_shift {S : Set Θ} {m : Θ → 𝒳 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B) {𝓕 : Set (𝒳 → ℝ)} (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {D : ℝ} (hD : 0 ≤ D) (h𝓕D : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ D)
    (hshift : ∀ θ ∈ S, ∃ f ∈ 𝓕, ∃ a : ℝ, ∀ z, m θ z = f z + a) {b : ℝ} (hb : 0 ≤ b)
    (hbound : ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P 𝓕 n y
        ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal b) :
    negContrastSupMean P n S m ≤ b := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  obtain ⟨U, hUm, hUi, hUint, hUnn, hpt⟩ :=
    negContrast_empProc_bound (S := S) (m := m) h𝓕c h𝓕m hD h𝓕D hshift hb hbound
  have hTB : ∀ y, ∀ g : ((fun θ x => -m θ x) '' S), |empProc P (g : 𝒳 → ℝ) y| ≤ √n * (2 * B) :=
    fun y g => by
      obtain ⟨g, θ, hθ, rfl⟩ := g
      refine (abs_empProc_le_sqrt_mul _ y).trans (mul_le_mul_of_nonneg_left ?_
        (Real.sqrt_nonneg _))
      rw [toReal_eNorm, Real.norm_eq_abs]
      exact abs_mean_sub_integral_le (fun z => by rw [abs_neg]; exact hmB θ hθ z) hB y
  set T : (Fin n → 𝒳) → ℝ := fun y => ⨆ g : ((fun θ x => -m θ x) '' S), empProc P (g : 𝒳 → ℝ) y
    with hT
  have hbdd : ∀ y, BddAbove (range fun g : ((fun θ x => -m θ x) '' S) =>
      empProc P (g : 𝒳 → ℝ) y) := fun y =>
    ⟨√n * (2 * B), by rintro _ ⟨g, rfl⟩; exact (le_abs_self _).trans (hTB y g)⟩
  have hTb : IsBoundedMap T := by
    refine ⟨√n * (2 * B), fun y => ?_⟩
    rcases isEmpty_or_nonempty ((fun θ x => -m θ x) '' S) with he | hne
    · simp only [hT, Real.iSup_of_isEmpty, abs_zero]; positivity
    obtain ⟨g₀⟩ := id hne
    refine abs_le.2 ⟨?_, ciSup_le fun g => (le_abs_self _).trans (hTB y g)⟩
    exact (neg_le_of_abs_le (hTB y g₀)).trans (le_ciSup (hbdd y) g₀)
  have hTU : T ≤ U := fun y => by
    rcases isEmpty_or_nonempty ((fun θ x => -m θ x) '' S) with he | hne
    · simp only [hT, Real.iSup_of_isEmpty]; exact hUnn y
    refine ciSup_le fun g => ?_
    obtain ⟨g, θ, hθ, rfl⟩ := g
    exact hpt θ hθ y
  exact (outerExp_le_integral hTb hUm hUi hTU).trans hUint

/-- The mean `E* sup_{θ ∈ S} 𝔾ₙ(−m_θ)` for the shifted indicators `m_θ = 1_{A_θ} − 1/2` of a
countable family of measurable sets picking out no set of more than `V` points, `1 ≤ V ≤ 2n`:
by Lemma 2.14.22 (p. 343) it is at most `2√(2V(1 + log(n/V)))` (Example 3.5.13, pp. 484–485). -/
theorem negContrastSupMean_indicator_le {S : Set Θ} (hSc : S.Countable) (A : Θ → Set 𝒳)
    (hA : ∀ θ ∈ S, MeasurableSet (A θ)) {V : ℕ}
    (hV : ∀ s : Finset 𝒳, Shatters (A '' S) s → s.card ≤ V) (hV1 : 1 ≤ V) (hV2 : V ≤ 2 * n) :
    negContrastSupMean P n S (fun θ z => (A θ).indicator 1 z - 1 / 2) ≤
      2 * √(2 * V * (1 + Real.log (n / V))) := by
  have hind : ∀ (C : Set 𝒳) (z : 𝒳), C.indicator (1 : 𝒳 → ℝ) z = 0 ∨
      C.indicator (1 : 𝒳 → ℝ) z = 1 := fun C z => by
    by_cases h : z ∈ C <;> simp [h]
  refine negContrastSupMean_le_of_shift (B := 1 / 2) (by norm_num) (fun θ _ z => ?_)
    ((hSc.image A).image fun C : Set 𝒳 => C.indicator (1 : 𝒳 → ℝ)) ?_ zero_le_one ?_ ?_
    (by positivity) (lintegral_empiricalSup_indicator_le_vc_of_le P (hSc.image A) ?_ hV hV1 hV2)
  · rcases hind (A θ) z with h | h <;> rw [h] <;> norm_num [abs_of_nonneg, abs_of_nonpos]
  · rintro _ ⟨C, ⟨θ, hθ, rfl⟩, rfl⟩
    exact measurable_const.indicator (hA θ hθ)
  · rintro _ ⟨C, -, rfl⟩ z
    simp only
    rcases hind C z with h | h <;> rw [h] <;> norm_num
  · intro θ hθ
    exact ⟨_, ⟨A θ, ⟨θ, hθ, rfl⟩, rfl⟩, -1 / 2, fun z => by ring⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hA θ hθ

end Mean

/-! ### Example 3.5.13: VC penalties for indicators -/

section VC

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable K]

/-- The penalty of Example 3.5.13 (p. 485) for a class of VC-dimension at most `V`:
`2√(2V(1 + log(n/V))/n) + √(x/(2n))`, written as `2√(2V(1 + log(n/V)))/√n + √(x/(2n))`. -/
noncomputable def vcIndicatorPenalty (n V : ℕ) (x : ℝ) : ℝ :=
  2 * √(2 * V * (1 + Real.log (n / V))) / √(n : ℝ) + √(x / (2 * n))

/-- **Example 3.5.13** (pp. 484–485) for indicators: structural risk minimization with the
deterministic VC penalty. The contrasts are the shifted indicators `m_θ = 1_{A_θ} − 1/2`
(`B = 1/2`, the book's shift), the models `Θₖ` are countable, the sets `A_θ` measurable, and
`{A_θ : θ ∈ Θₖ}` shatters no set of more than `Vₖ` points, `1 ≤ Vₖ ≤ 2n` (the book: `Vₖ ≤ n`).
With `∑ₖ e^{−xₖ} ≤ 1` and `θ̂` a penalized selector with the penalty
`J(k) = 2√(2Vₖ(1 + log(n/Vₖ))/n) + √(xₖ/(2n))` (`vcIndicatorPenalty`) and measurable integrable
slack `ε`, for every `θ₀`, `k` and `θ ∈ Θₖ`,
`E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + J(k) + E ε + √(2π)/(2√n)`. -/
theorem structural_risk_minimization_vcIndicator (P : Measure 𝒳) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable) (A : Θ → Set 𝒳)
    (hA : ∀ k, ∀ θ ∈ Θk k, MeasurableSet (A θ)) (V : K → ℕ)
    (hV : ∀ k, ∀ s : Finset 𝒳, Shatters (A '' Θk k) s → s.card ≤ V k) (hV1 : ∀ k, 1 ≤ V k)
    (hV2 : ∀ k, V k ≤ 2 * n) {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk
      (fun θ => (n : ℝ)⁻¹ * ∑ i, ((A θ).indicator 1 (y i) - 1 / 2))
      (fun k => vcIndicatorPenalty n (V k) (x k)) (ε y) (kh y) (θh y))
    (hεm : Measurable ε) (hεi : Integrable ε (Measure.pi fun _ : Fin n => P))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) (θ₀ : Θ) :
    outerExp (Measure.pi fun _ : Fin n => P) (fun y =>
        ∫ z, ((A (θh y)).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P) ≤
      ∫ z, ((A θ).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P +
        vcIndicatorPenalty n (V k) (x k) + ∫ y, ε y ∂(Measure.pi fun _ : Fin n => P) +
        √(2 * π) * (1 / 2) / √n := by
  have hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |(A θ).indicator (1 : 𝒳 → ℝ) z - 1 / 2| ≤ 1 / 2 :=
    fun _ θ _ z => by
      by_cases h : z ∈ A θ <;> norm_num [h, abs_of_nonneg, abs_of_nonpos]
  refine structural_risk_minimization_deterministic P hn Θk hΘc
    (fun θ z => (A θ).indicator 1 z - 1 / 2)
    (fun k θ hθ => (measurable_const.indicator (hA k θ hθ)).sub measurable_const)
    (by norm_num) hmB hx (fun k => vcIndicatorPenalty n (V k) (x k)) (fun k => ?_) ε kh θh hsel
    hεm hεi hθ θ₀
  have hx0 := nonneg_of_tsum_exp_neg_le_one hx k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h1 := negContrastSupMean_indicator_le (P := P) (hΘc k) A (hA k) (hV k) (hV1 k) (hV2 k)
  have h2 : 1 / 2 * √(2 * x k) = √(n : ℝ) * √(x k / (2 * n)) := by
    rw [← Real.sqrt_mul hn'.le, show (n : ℝ) * (x k / (2 * n)) = (1 / 2) ^ 2 * (2 * x k) by
      field_simp, Real.sqrt_mul' _ (by positivity : (0 : ℝ) ≤ 2 * x k),
      Real.sqrt_sq (by norm_num)]
  have h3 : √(n : ℝ) * vcIndicatorPenalty n (V k) (x k) =
      2 * √(2 * V k * (1 + Real.log (n / V k))) + √(n : ℝ) * √(x k / (2 * n)) := by
    rw [vcIndicatorPenalty, mul_add, mul_div_cancel₀ _ hs.ne']
  rw [h3]
  linarith

end VC

/-! ### Non-vacuity -/

/-- The indicators of half-lines `(−∞, θ]` form a chain, so they shatter at most one point. -/
theorem card_le_one_of_shatters_Iic (S : Set ℝ) (s : Finset ℝ)
    (h : Shatters ((fun θ : ℝ => Iic θ) '' S) s) : s.card ≤ 1 := by
  refine card_le_one_of_isChain ?_ h
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ -
  rcases le_total a b with hab | hab
  · exact Or.inl (Iic_subset_Iic.2 hab)
  · exact Or.inr (Iic_subset_Iic.2 hab)

/-- Non-vacuity of `structural_risk_minimization_vcIndicator`: under any law `P` on `ℝ` and for
every `n ≥ 1`, the threshold classifier choosing between `θ = 0` and `θ = 1` by minimizing the
empirical contrast `ℙₙ(1_{(−∞, θ]} − 1/2)` (one model, `V = 1`, `x = 0`) has excess risk
`E* P(m_θ̂ − m_0) ≤ J + √(2π)/(2√n)` with `J = 2√(2(1 + log n))/√n + 0`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    let m : ℝ → ℝ → ℝ := fun θ z => (Iic θ).indicator 1 z - 1 / 2
    let θh : (Fin n → ℝ) → ℝ := fun y =>
      if (n : ℝ)⁻¹ * ∑ i, m 0 (y i) ≤ (n : ℝ)⁻¹ * ∑ i, m 1 (y i) then 0 else 1
    outerExp (Measure.pi fun _ : Fin n => P)
        (fun y => ∫ z, m (θh y) z ∂P - ∫ z, m 0 z ∂P) ≤
      vcIndicatorPenalty n 1 0 + √(2 * π) * (1 / 2) / √n := by
  intro m θh
  have h := structural_risk_minimization_vcIndicator (K := Unit) (Θ := ℝ) P hn
    (fun _ => {0, 1}) (fun _ => (countable_singleton 1).insert 0) (fun θ => Iic θ)
    (fun _ _ _ => measurableSet_Iic) (fun _ => 1)
    (fun _ s hs => card_le_one_of_shatters_Iic _ s hs) (fun _ => le_rfl) (fun _ => by omega)
    (x := fun _ => 0) (by simp) (fun _ => 0) (fun _ => ()) θh (fun y => ?_) measurable_const
    (integrable_const _) (k := ()) (θ := 0) (by simp) 0
  · simpa [m] using h
  refine ⟨?_, fun _ θ hθ => ?_⟩
  · simp only [θh]; split_ifs <;> simp
  · simp only [mem_insert_iff, mem_singleton_iff] at hθ
    simp only [θh, add_zero]
    split_ifs with hle
    · rcases hθ with rfl | rfl
      · exact le_rfl
      · simpa [m] using hle
    · rcases hθ with rfl | rfl
      · have := le_of_lt (not_le.1 hle); simpa [m] using this
      · exact le_rfl

end EmpiricalProcess.ModelSelectionPenalties
