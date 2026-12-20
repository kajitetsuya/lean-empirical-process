/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ModelSelectionPenalties

/-!
# The oracle inequality simultaneously in the models

van der Vaart and Wellner (2023), §3.5.1, the last display of the proof of Theorem 3.5.4
(printed p. 482): with probability at least `1 − 2e^{−ξ}`,
`P(m_θ̂ − m_θ*) ≲ inf_k (P(m_{θₖ*} − m_θ*) + J(k)) + e^{ξ/2}/n`, on one event for all models.

## Main results

* `measure_iUnion₂_union_iUnion_le`: the union bound over pairs `(k, k')` of events with
  probabilities at most `e^{−xₖ−xₖ'−ξ}` and over single events with probabilities at most
  `e^{−xₖ−ξ}`, when `∑ₖ e^{−xₖ} ≤ 1`.
* `oracle_inequality_tail_uniform`: **Theorem 3.5.4**, tail form simultaneously in `k`: for a
  choice of comparison points `θ(k) ∈ Θₖ` (the book: `θₖ*`) and every `ξ > 0`,
  `Pⁿ(∃ k: P(m_θ̂ − m_θ*) > 3 P(m_θ(k) − m_θ*) + 4 J(k) + 2ε + 4e^{ξ/2}/n) ≤ 2e^{−ξ}`.
* `oracle_inequality_tail_of_uniform`: a consistency check; the bound for one fixed `(k, θ)`
  (`EmpiricalProcess.ModelSelection.oracle_inequality_tail`, restated) follows.
* Non-vacuity: a point-mass `example` (degenerate); the hypotheses are those of
  `oracle_inequality_tail`, discharged nondegenerately in `EmpiricalProcess.ModelSelection`.

## Relation to the book

The hypotheses and the constants (`200000` in the penalty, `3`, `4`, `2`, `4e^{ξ/2}/n` in the
conclusion) are those of `EmpiricalProcess.ModelSelection.oracle_inequality_tail` (the library's
constants; the book's `≲`), including the library's corrections of the book's penalty (the term
`Cₖ⁻¹ δₖ²` and `log⁺(Bₖ + Cₖ) + 1` in place of `log(Bₖ + Cₖ)`; see the docstring there). As in
the book, the Bernstein bound for `𝔾ₙ(m_θ(k) − m_θ̄ₖ')` is taken at level `xₖ + xₖ' + ξ`, so that
it holds for all pairs `(k, k')` at once, and the co-monotonicity of `(xₖ, Bₖ)` and `(xₖ, Cₖ)`
separates the contributions of `k` and `k'`. The models are countable and `Θ` is a pseudometric
space (the book: separable processes and a metric space). Lemma 2.15.10 enters as the
hypothesis `TalagrandSimplifiedBound P n`, which is proved for every `P` and `n` as
`EmpiricalProcess.TalagrandProof.talagrandSimplifiedBound`.
-/

namespace EmpiricalProcess.ModelSelectionOracleUniform

open MeasureTheory Set Real
open EmpiricalProcess.ModelSelection EmpiricalProcess.ModelSelectionConcentration
  EmpiricalProcess.ModelSelectionPenalties
open scoped ENNReal

variable {Θ K : Type*}

/-! ### The union bound over pairs of models -/

section Union

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The union bound over pairs of models: for events `A k k'` with probabilities at most
`e^{−xₖ−xₖ'−ξ}` and `B k` with probabilities at most `e^{−xₖ−ξ}`, when `∑ₖ e^{−xₖ} ≤ 1`, the
union of all of them has probability at most `2e^{−ξ}`. -/
theorem measure_iUnion₂_union_iUnion_le [Countable K] {x : K → ℝ}
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1) {ξ : ℝ} (A : K → K → Set Ω) (B : K → Set Ω)
    (hA : ∀ k k', μ (A k k') ≤ ENNReal.ofReal (exp (-(x k + x k' + ξ))))
    (hB : ∀ k, μ (B k) ≤ ENNReal.ofReal (exp (-(x k + ξ)))) :
    μ ((⋃ k, ⋃ k', A k k') ∪ ⋃ k, B k) ≤ ENNReal.ofReal (2 * exp (-ξ)) := by
  set a : K → ℝ≥0∞ := fun k => ENNReal.ofReal (exp (-x k)) with ha
  set c := ENNReal.ofReal (exp (-ξ)) with hc
  have he2 : ∀ k k', ENNReal.ofReal (exp (-(x k + x k' + ξ))) = a k * (a k' * c) := by
    intro k k'
    rw [ha, hc, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add, ← exp_add]
    ring_nf
  have he1 : ∀ k, ENNReal.ofReal (exp (-(x k + ξ))) = a k * c := by
    intro k
    rw [ha, hc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    ring_nf
  have h1 : μ (⋃ k, ⋃ k', A k k') ≤ c :=
    calc μ (⋃ k, ⋃ k', A k k') ≤ ∑' k, μ (⋃ k', A k k') := measure_iUnion_le _
      _ ≤ ∑' k, ∑' k', μ (A k k') := ENNReal.tsum_le_tsum fun k => measure_iUnion_le _
      _ ≤ ∑' k, ∑' k', a k * (a k' * c) :=
          ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun k' => (hA k k').trans
            (le_of_eq (he2 k k'))
      _ = (∑' k, a k) * ((∑' k', a k') * c) := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun k => ?_
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ ≤ 1 * (1 * c) := by gcongr
      _ = c := by rw [one_mul, one_mul]
  have h2 : μ (⋃ k, B k) ≤ c :=
    calc μ (⋃ k, B k) ≤ ∑' k, μ (B k) := measure_iUnion_le _
      _ ≤ ∑' k, a k * c := ENNReal.tsum_le_tsum fun k => (hB k).trans (le_of_eq (he1 k))
      _ = (∑' k, a k) * c := ENNReal.tsum_mul_right
      _ ≤ 1 * c := by gcongr
      _ = c := one_mul _
  calc μ ((⋃ k, ⋃ k', A k k') ∪ ⋃ k, B k) ≤ μ (⋃ k, ⋃ k', A k k') + μ (⋃ k, B k) :=
        measure_union_le _ _
    _ ≤ c + c := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * exp (-ξ)) := by
        rw [hc, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, two_mul]

end Union

/-! ### Arithmetic -/

section Arith

private theorem log_le_ten' : log 9882 ≤ 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h10 : exp 10 = exp 1 ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h10]
  have : (2.7 : ℝ) ^ 10 ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
  norm_num at this ⊢
  linarith

private theorem logPos_mul_le' (y : ℝ) : logPos (9882 * y) ≤ 10 + logPos y := by
  unfold logPos
  have h1 : max (9882 * y) 1 ≤ 9882 * max y 1 :=
    max_le (by nlinarith [le_max_left y 1]) (by nlinarith [le_max_right y 1])
  calc log (max (9882 * y) 1) ≤ log (9882 * max y 1) :=
        log_le_log (lt_max_of_lt_right one_pos) h1
    _ = log 9882 + log (max y 1) :=
        log_mul (by norm_num) (lt_max_of_lt_right one_pos).ne'
    _ ≤ 10 + log (max y 1) := by linarith [log_le_ten']

/-- The penalty arithmetic of the uniform bound: the terms charged to one model are at most
`200000` times the penalty scale. -/
private theorem pen_le' {B C D δ x n : ℝ} (hn : 0 < n) (hB : 0 ≤ B) (hC : 0 < C)
    (hx : 0 ≤ x) :
    9720 * δ ^ 2 * (C * D ^ 2 + C⁻¹) + ((126 * B + 10206 * C) * x
      + 2 * (122 * B + 9882 * C) * logPos (122 * B + 9882 * C)) / n ≤
    200000 * (δ ^ 2 * (C * D ^ 2 + C⁻¹) + (B + C) * (x + logPos (B + C) + 1) / n) := by
  have hBC : 0 ≤ B + C := by linarith
  have ha : 122 * B + 9882 * C ≤ 9882 * (B + C) := by linarith
  have hlp := logPos_mono ha
  have hlp2 := logPos_mul_le' (B + C)
  have hl0 := logPos_nonneg (122 * B + 9882 * C)
  have hl1 := logPos_nonneg (B + C)
  have h1 : (122 * B + 9882 * C) * logPos (122 * B + 9882 * C) ≤
      9882 * (B + C) * (10 + logPos (B + C)) :=
    mul_le_mul ha (hlp.trans hlp2) hl0 (by positivity)
  have h2 : (126 * B + 10206 * C) * x ≤ 200000 * ((B + C) * x) := by nlinarith
  have h3 : 0 ≤ δ ^ 2 * (C * D ^ 2 + C⁻¹) := by positivity
  have h4 : (126 * B + 10206 * C) * x + 2 * (122 * B + 9882 * C) * logPos (122 * B + 9882 * C)
      ≤ 200000 * ((B + C) * (x + logPos (B + C) + 1)) := by
    nlinarith [mul_nonneg hBC hl1]
  have h5 := div_le_div_of_nonneg_right h4 hn.le
  have e : 200000 * (δ ^ 2 * (C * D ^ 2 + C⁻¹) + (B + C) * (x + logPos (B + C) + 1) / n) =
      200000 * (δ ^ 2 * (C * D ^ 2 + C⁻¹)) +
        200000 * ((B + C) * (x + logPos (B + C) + 1)) / n := by ring
  rw [e]
  nlinarith [h3]

private theorem two_mul_le' (a v : ℝ) {c : ℝ} (hc : 0 < c) :
    2 * a * v ≤ a ^ 2 / c + c * v ^ 2 := by
  rw [div_add' _ _ _ hc.ne', le_div_iff₀ hc]
  nlinarith [sq_nonneg (a - c * v)]

private theorem max_sq_le' (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg a]
  · rw [max_eq_left h]; nlinarith [sq_nonneg b]

end Arith

/-! ### The empirical process -/

section EmpProc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {n : ℕ}

private theorem empProc_sub' {f g : 𝒳 → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (y : Fin n → 𝒳) : empProc P (fun x => f x - g x) y = empProc P f y - empProc P g y := by
  simp only [empProc, integral_sub hf hg, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem integrable_of_abs_le'' [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f P :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

end EmpProc

/-! ### Theorem 3.5.4, simultaneously in the models -/

section Oracle

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace Θ] [Countable K]

/-- **Theorem 3.5.4** (oracle inequality, p. 478), tail form simultaneously in the models (the
last display of the proof, p. 482).

Setting and hypotheses as in `EmpiricalProcess.ModelSelection.oracle_inequality_tail`: `Θ` a
pseudometric space, countably many countable models `Θₖ ⊆ Θ`, measurable `m_θ`, a point `θ*`,
projections `θ̄ₖ ∈ Θₖ` of `θ*` onto `Θₖ`; (3.5.5) `P(m_θ − m_θ')² ≤ d²(θ, θ')` on the models;
(3.5.6) `|m_θ| ≤ Bₖ` on `Θₖ`; (3.5.7) `d²(θ, θ*) ≤ Cₖ P(m_θ − m_θ*)` on `Θₖ`; (3.5.8)
`E sup_{θ ∈ Θₖ, d(θ, θ̄ₖ) < δ} (𝔾ₙ(m_θ̄ₖ − m_θ))⁺ ≤ φₖ(δ)` for `δ ≥ δₖ`, with `φₖ ≥ 0` and
`φₖ(δ)/δ` nonincreasing on `[δₖ, ∞)`; (3.5.1) `φₖ(δₖ) ≤ Dₖ √n δₖ²`; `∑ₖ e^{−xₖ} ≤ 1` with
`(xₖ, Bₖ)` and `(xₖ, Cₖ)` co-monotone; and a (possibly random) penalty
`J(k) ≥ 200000 (δₖ² (Cₖ Dₖ² + Cₖ⁻¹) + (Bₖ + Cₖ)(xₖ + log⁺(Bₖ + Cₖ) + 1)/n)`. Assuming
Lemma 2.15.10 (`TalagrandSimplifiedBound`), for every penalized selector `θ̂` with slack `ε`,
every choice of comparison points `θ(k) ∈ Θₖ` (the book: `θₖ*`) and every `ξ > 0`, outside an
event of probability at most `2e^{−ξ}`, for all `k` at once,
`P(m_θ̂ − m_θ*) ≤ 3 P(m_θ(k) − m_θ*) + 4 J(k) + 2ε + 4 e^{ξ/2}/n`.
The constants are the library's (the book's `≲`); see `oracle_inequality_tail` for the
corrections of the book's penalty. -/
theorem oracle_inequality_tail_uniform (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) (hT : TalagrandSimplifiedBound P n) (Θk : K → Set Θ)
    (hΘc : ∀ k, (Θk k).Countable)
    (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) (θs : Θ) (θb : K → Θ)
    (hθb : ∀ k, θb k ∈ Θk k) (hproj : ∀ k, ∀ θ ∈ Θk k, dist (θb k) θs ≤ dist θ θs)
    (B C D δ x : K → ℝ) (φ : K → ℝ → ℝ) (hB0 : ∀ k, 0 ≤ B k) (hC0 : ∀ k, 0 < C k)
    (hδ0 : ∀ k, 0 < δ k)
    (hL2 : ∀ k k', ∀ θ ∈ Θk k, ∀ θ' ∈ Θk k', ∫ z, (m θ z - m θ' z) ^ 2 ∂P ≤ dist θ θ' ^ 2)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B k)
    (hCk : ∀ k, ∀ θ ∈ Θk k, dist θ θs ^ 2 ≤ C k * (∫ z, m θ z ∂P - ∫ z, m θs z ∂P))
    (hφ0 : ∀ k δ', δ k ≤ δ' → 0 ≤ φ k δ')
    (hφ : ∀ k δ' δ'', δ k ≤ δ' → δ' ≤ δ'' → φ k δ'' / δ'' ≤ φ k δ' / δ')
    (hmod : ∀ k δ', δ k ≤ δ' → ∫⁻ y, ⨆ θ ∈ Θk k ∩ {θ | dist θ (θb k) < δ'},
      ENNReal.ofReal (empProc P (fun z => m (θb k) z - m θ z) y)
        ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (φ k δ'))
    (hrate : ∀ k, φ k (δ k) ≤ D k * √n * δ k ^ 2)
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (hcoB : ∀ k k', x k * B k' ≤ max (x k * B k) (x k' * B k'))
    (hcoC : ∀ k k', x k * C k' ≤ max (x k * C k) (x k' * C k'))
    (J : (Fin n → 𝒳) → K → ℝ)
    (hJ : ∀ y k, 200000 * (δ k ^ 2 * (C k * D k ^ 2 + (C k)⁻¹) +
      (B k + C k) * (x k + logPos (B k + C k) + 1) / n) ≤ J y k)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (J y) (ε y)
      (kh y) (θh y))
    (θc : K → Θ) (hθc : ∀ k, θc k ∈ Θk k) {ξ : ℝ} (hξ : 0 < ξ) :
    (Measure.pi fun _ : Fin n => P) {y | ∃ k, 3 * (∫ z, m (θc k) z ∂P - ∫ z, m θs z ∂P) +
      4 * J y k + 2 * ε y + 4 * exp (ξ / 2) / n < ∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P} ≤
      ENNReal.ofReal (2 * exp (-ξ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsn2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have hx0 := nonneg_of_tsum_exp_neg_le_one hx
  have hint : ∀ k', ∀ θ ∈ Θk k', Integrable (m θ) P := fun k' θ hθ =>
    integrable_of_abs_le'' (hm k' θ hθ) (hmB k' θ hθ)
  -- the exceptional events: Bernstein (Lemma 2.15.10 for one function) for every pair of
  -- models, and Lemma 3.5.9 for every model
  obtain ⟨Aset, hAset⟩ : ∃ A : K → K → Set (Fin n → 𝒳), A = fun k k' =>
      {y | ∃ f ∈ ({fun z => m (θc k) z - m (θb k') z} : Set (𝒳 → ℝ)),
        (∫ y', (⨆ g : ({fun z => m (θc k) z - m (θb k') z} : Set (𝒳 → ℝ)),
          empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) +
        (B k + B k') * (x k + x k' + ξ) / √n +
          (dist (θc k) θs + dist (θb k') θs) * √(x k + x k' + ξ) <
        empProc P f y / 2} := ⟨_, rfl⟩
  obtain ⟨Bset, hBset⟩ : ∃ A : K → Set (Fin n → 𝒳), A = fun k' =>
      {y | ∃ θ ∈ Θk k', 20 * (1 / 162 / C k') * dist θ (θb k') ^ 2 +
        60 * (δ k' ^ 2 * max (D k') (1 / 162 / C k') ^ 2 / (1 / 162 / C k') +
          (2 * B k' + 1 / (1 / 162 / C k')) * (x k' + ξ) / n) <
        empProc P (fun z => m (θb k') z - m θ z) y / √n} := ⟨_, rfl⟩
  have hA : ∀ k k', (Measure.pi fun _ : Fin n => P) (Aset k k') ≤
      ENNReal.ofReal (exp (-(x k + x k' + ξ))) := by
    intro k k'
    rw [hAset]
    refine hT _ _ _ _ (countable_singleton _) ?_ (by linarith [hB0 k, hB0 k']) (by positivity)
      (by linarith [hx0 k, hx0 k']) ?_ ?_
    · rintro f rfl; exact (hm k _ (hθc k)).sub (hm k' _ (hθb k'))
    · rintro f rfl z
      calc |m (θc k) z - m (θb k') z| ≤ |m (θc k) z| + |m (θb k') z| := abs_sub _ _
        _ ≤ B k + B k' := add_le_add (hmB k _ (hθc k) z) (hmB k' _ (hθb k') z)
    · rintro f rfl
      calc ∫ z, (m (θc k) z - m (θb k') z) ^ 2 ∂P ≤ dist (θc k) (θb k') ^ 2 :=
            hL2 k k' _ (hθc k) _ (hθb k')
        _ ≤ (dist (θc k) θs + dist (θb k') θs) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ _) 2
  have hBs : ∀ k', (Measure.pi fun _ : Fin n => P) (Bset k') ≤
      ENNReal.ofReal (exp (-(x k' + ξ))) := by
    intro k'
    rw [hBset]
    have hC := hC0 k'
    exact peeling_ratio hT hn (hΘc k') (g := fun θ z => m (θb k') z - m θ z)
      (fun θ hθ => (hm k' _ (hθb k')).sub (hm k' θ hθ)) (by linarith [hB0 k'] : 0 ≤ 2 * B k')
      (fun θ hθ z => by
        calc |m (θb k') z - m θ z| ≤ |m (θb k') z| + |m θ z| := abs_sub _ _
          _ ≤ 2 * B k' := by linarith [hmB k' _ (hθb k') z, hmB k' θ hθ z])
      (fun θ hθ => by
        calc ∫ z, (m (θb k') z - m θ z) ^ 2 ∂P ≤ dist (θb k') θ ^ 2 :=
              hL2 k' k' _ (hθb k') θ hθ
          _ = dist θ (θb k') ^ 2 := by rw [dist_comm])
      (hδ0 k') (hφ0 k') (hφ k') (hmod k')
      (le_trans (hrate k') (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left (D k') (1 / 162 / C k')) (Real.sqrt_nonneg _)) (sq_nonneg _)))
      (by positivity) (le_max_right _ _) (by linarith [hx0 k'])
  refine le_trans (measure_mono ?_) (measure_iUnion₂_union_iUnion_le hx Aset Bset hA hBs)
  intro y hy
  simp only [mem_ofPred_eq] at hy
  obtain ⟨k, hy⟩ := hy
  by_contra hcon
  have hyA : y ∉ Aset k (kh y) := fun h =>
    hcon (Or.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨kh y, h⟩⟩))
  have hyB : y ∉ Bset (kh y) := fun h => hcon (Or.inr (mem_iUnion.2 ⟨kh y, h⟩))
  rw [hAset] at hyA
  rw [hBset] at hyB
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hyA hyB
  have hthm : θh y ∈ Θk (kh y) := (hsel y).mem
  have hA1 := hyA _ (mem_singleton _)
  have hB1 := hyB _ hthm
  -- `E 𝔾ₙ f = 0` for the single function
  have hE0 : (∫ y', (⨆ g : ({fun z => m (θc k) z - m (θb (kh y)) z} : Set (𝒳 → ℝ)),
      empProc P (g : 𝒳 → ℝ) y') ∂(Measure.pi fun _ : Fin n => P)) = 0 := by
    have e : (fun y' : Fin n → 𝒳 => ⨆ g : ({fun z => m (θc k) z - m (θb (kh y)) z} :
        Set (𝒳 → ℝ)),
        empProc P (g : 𝒳 → ℝ) y') =
        fun y' : Fin n → 𝒳 => empProc P (fun z => m (θc k) z - m (θb (kh y)) z) y' :=
      funext fun y' => ciSup_unique
    rw [e]
    exact integral_empProc ((hint k _ (hθc k)).sub (hint _ _ (hθb (kh y))))
  rw [hE0, zero_add] at hA1
  -- the basic inequality (3.5.10)
  have hsel' : IsPenalizedSelector Θk (fun θ => (∫ z, m θ z ∂P) + empProc P (m θ) y / √n)
      (J y) (ε y) (kh y) (θh y) :=
    (hsel y).congr fun k' θ' _ => mean_eq_integral_add_empProc hn (m θ') y
  have hb := basic_ineq (R := fun θ => ∫ z, m θ z ∂P) (Z := fun θ => empProc P (m θ) y)
    (s := √n) hsel' (hθc k)
  have e1 := empProc_sub' (n := n) (hint k _ (hθc k)) (hint _ _ (hθb (kh y))) y
  have e2 := empProc_sub' (n := n) (hint _ _ (hθb (kh y))) (hint _ _ hthm) y
  have hsplit : (empProc P (m (θc k)) y - empProc P (m (θh y)) y) / √n =
      empProc P (fun z => m (θc k) z - m (θb (kh y)) z) y / √n +
        empProc P (fun z => m (θb (kh y)) z - m (θh y) z) y / √n := by
    rw [e1, e2]; ring
  -- abbreviations
  set kk := kh y with hkk
  set th := θh y with hth
  set tc := θc k with htc
  set L := ∫ z, m th z ∂P - ∫ z, m θs z ∂P with hL
  set L0 := ∫ z, m tc z ∂P - ∫ z, m θs z ∂P with hL0
  set W := (x kk + ξ) / n with hW
  set W' := (x k + x kk + ξ) / n with hW'
  set v := √(x k + x kk + ξ) / √n with hv
  have hxk := hx0 kk
  have hxk' := hx0 k
  have hCk' := hC0 k
  have hCh := hC0 kk
  have hBk := hB0 k
  have hBh := hB0 kk
  have hv2 : v ^ 2 = W' := by
    rw [hv, hW', div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hn'.le]
  have hd0 : dist tc θs ^ 2 ≤ C k * L0 := hCk k tc (hθc k)
  have hdh : dist th θs ^ 2 ≤ C kk * L := hCk kk th hthm
  have hdb : dist (θb kk) θs ≤ dist th θs := hproj kk th hthm
  have hL0nn : 0 ≤ L0 := by
    have := sq_nonneg (dist tc θs)
    by_contra h
    rw [not_le] at h
    linarith [mul_neg_of_pos_of_neg hCk' h]
  -- the Bernstein term
  have hT1 : empProc P (fun z => m tc z - m (θb kk) z) y / √n ≤
      2 * (B k + B kk) * W' + 2 * (dist tc θs + dist (θb kk) θs) * v := by
    calc empProc P (fun z => m tc z - m (θb kk) z) y / √n
        = empProc P (fun z => m tc z - m (θb kk) z) y / 2 * 2 / √n := by ring
      _ ≤ ((B k + B kk) * (x k + x kk + ξ) / √n +
            (dist tc θs + dist (θb kk) θs) * √(x k + x kk + ξ)) * 2 / √n := by
          refine div_le_div_of_nonneg_right ?_ hsn.le
          linarith
      _ = 2 * (B k + B kk) * (x k + x kk + ξ) / (√n * √n) +
          2 * (dist tc θs + dist (θb kk) θs) * (√(x k + x kk + ξ) / √n) := by ring
      _ = _ := by rw [hsn2, hW', hv]; ring
  have s1 : 2 * dist tc θs * v ≤ L0 / 162 + 162 * C k * W' := by
    have h := two_mul_le' (dist tc θs) v (by positivity : (0 : ℝ) < 162 * C k)
    have h' : dist tc θs ^ 2 / (162 * C k) ≤ L0 / 162 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show L0 / 162 * (162 * C k) = C k * L0 by ring]
    rw [hv2] at h
    linarith
  have s2 : 2 * dist (θb kk) θs * v ≤ L / 162 + 162 * C kk * W' := by
    have h := two_mul_le' (dist (θb kk) θs) v (by positivity : (0 : ℝ) < 162 * C kk)
    have hdb2 : dist (θb kk) θs ^ 2 ≤ dist th θs ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdb 2
    have h' : dist (θb kk) θs ^ 2 / (162 * C kk) ≤ L / 162 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show L / 162 * (162 * C kk) = C kk * L by ring]
    rw [hv2] at h
    linarith
  -- the modulus term
  have s3 : 20 * (1 / 162 / C kk) * dist th (θb kk) ^ 2 ≤ 80 / 162 * L := by
    have hr : dist th (θb kk) ≤ 2 * dist th θs := by
      have := dist_triangle_right th (θb kk) θs
      linarith
    have hr2 : dist th (θb kk) ^ 2 ≤ 4 * dist th θs ^ 2 :=
      calc dist th (θb kk) ^ 2 ≤ (2 * dist th θs) ^ 2 := pow_le_pow_left₀ dist_nonneg hr 2
        _ = 4 * dist th θs ^ 2 := by ring
    have e : 20 * (1 / 162 / C kk) * dist th (θb kk) ^ 2 =
        20 / 162 * (dist th (θb kk) ^ 2 / C kk) := by ring
    have h : dist th (θb kk) ^ 2 / C kk ≤ 4 * L := by
      rw [div_le_iff₀ hCh]
      linarith [show 4 * L * C kk = 4 * (C kk * L) by ring]
    rw [e]
    linarith
  have s4 : δ kk ^ 2 * max (D kk) (1 / 162 / C kk) ^ 2 / (1 / 162 / C kk) ≤
      162 * (δ kk ^ 2 * (C kk * D kk ^ 2 + (C kk)⁻¹)) := by
    have hm2 := max_sq_le' (D kk) (1 / 162 / C kk)
    have hc2 : (1 / 162 / C kk) ^ 2 ≤ ((C kk)⁻¹) ^ 2 := by
      have h0 : 0 ≤ 1 / 162 / C kk := by positivity
      have h1 : 1 / 162 / C kk ≤ (C kk)⁻¹ := by
        rw [div_le_iff₀ hCh, inv_mul_cancel₀ hCh.ne']; norm_num
      exact pow_le_pow_left₀ h0 h1 2
    rw [div_le_iff₀ (by positivity)]
    have e : 162 * (δ kk ^ 2 * (C kk * D kk ^ 2 + (C kk)⁻¹)) * (1 / 162 / C kk) =
        δ kk ^ 2 * (D kk ^ 2 + ((C kk)⁻¹) ^ 2) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hm2.trans (by linarith)) (sq_nonneg _)
  have s5 : (2 * B kk + 1 / (1 / 162 / C kk)) * (x kk + ξ) / n =
      (2 * B kk + 162 * C kk) * W := by
    rw [hW]; field_simp
  have hT2 : empProc P (fun z => m (θb kk) z - m th z) y / √n ≤
      80 / 162 * L + 60 * (162 * (δ kk ^ 2 * (C kk * D kk ^ 2 + (C kk)⁻¹))) +
        60 * ((2 * B kk + 162 * C kk) * W) := by
    rw [← s5]
    linarith
  -- co-monotonicity, Problem 3.5.2 and the penalty
  have hco : (2 * B k + 162 * C k) * x kk ≤
      (2 * B k + 162 * C k) * x k + (2 * B kk + 162 * C kk) * x kk := by
    have h1 := (hcoB kk k).trans (max_le_add_of_nonneg (by positivity) (by positivity))
    have h2 := (hcoC kk k).trans (max_le_add_of_nonneg (by positivity) (by positivity))
    linarith
  have hco2 : (2 * B kk + 162 * C kk) * x k ≤
      (2 * B k + 162 * C k) * x k + (2 * B kk + 162 * C kk) * x kk := by
    have h1 := (hcoB k kk).trans (max_le_add_of_nonneg (by positivity) (by positivity))
    have h2 := (hcoC k kk).trans (max_le_add_of_nonneg (by positivity) (by positivity))
    linarith
  have hco' := div_le_div_of_nonneg_right hco hn'.le
  have hco2' := div_le_div_of_nonneg_right hco2 hn'.le
  have hYk := div_le_div_of_nonneg_right
    (mul_le_two_mul_logPos_add_exp_half (by positivity : 0 ≤ 2 * B k + 162 * C k) ξ) hn'.le
  have hYh := div_le_div_of_nonneg_right
    (mul_le_two_mul_logPos_add_exp_half (by positivity : 0 ≤ 122 * B kk + 9882 * C kk) ξ)
    hn'.le
  have hPh := (pen_le' (D := D kk) (δ := δ kk) hn' hBh hCh hxk).trans (hJ y kk)
  have hPk : ((6 * B k + 486 * C k) * x k +
      2 * (2 * B k + 162 * C k) * logPos (2 * B k + 162 * C k)) / n ≤ J y k := by
    refine le_trans ?_ ((pen_le' (D := D k) (δ := δ k) hn' hBk hCk' hxk').trans (hJ y k))
    have h0 : 0 ≤ 9720 * δ k ^ 2 * (C k * D k ^ 2 + (C k)⁻¹) := by positivity
    have h1 : (6 * B k + 486 * C k) * x k ≤ (126 * B k + 10206 * C k) * x k :=
      mul_le_mul_of_nonneg_right (by linarith) hxk'
    have h2 : (2 * B k + 162 * C k) * logPos (2 * B k + 162 * C k) ≤
        (122 * B k + 9882 * C k) * logPos (122 * B k + 9882 * C k) :=
      mul_le_mul (by linarith) (logPos_mono (by linarith)) (logPos_nonneg _) (by positivity)
    have h3 := div_le_div_of_nonneg_right (add_le_add h1 (by linarith : 2 *
      (2 * B k + 162 * C k) * logPos (2 * B k + 162 * C k) ≤ 2 * (122 * B k + 9882 * C k) *
        logPos (122 * B k + 9882 * C k))) hn'.le
    linarith
  -- combine
  have hWx : W = x kk / n + ξ / n := by rw [hW, add_div]
  have hWx' : W' = x k / n + x kk / n + ξ / n := by rw [hW', add_div, add_div]
  rw [hWx'] at hT1 s1 s2
  rw [hWx] at hT2
  have hL' : L ≤ L0 + J y k - J y kk + ε y +
      (empProc P (fun z => m tc z - m (θb kk) z) y / √n +
        empProc P (fun z => m (θb kk) z - m th z) y / √n) := by
    rw [← hsplit, hL, hL0]; linarith
  clear_value L L0 v W W'
  have hfin : L ≤ 3 * L0 + 4 * J y k + 2 * ε y + 4 * exp (ξ / 2) / n := by
    simp only [div_eq_mul_inv] at hL' hT1 hT2 s1 s2 hco' hco2' hYk hYh hPh hPk ⊢
    linarith only [hL', hT1, hT2, s1, s2, hco', hco2', hYk, hYh, hPh, hPk, hL0nn]
  rw [hL, hL0] at hfin
  linarith

/-- A consistency check: the fixed-model tail bound, which restates
`EmpiricalProcess.ModelSelection.oracle_inequality_tail` verbatim, follows from the uniform one
(take `θ(k) = θ` for the given model and `θ(k') = θ̄ₖ'` for the others). -/
theorem oracle_inequality_tail_of_uniform (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) (hT : TalagrandSimplifiedBound P n) (Θk : K → Set Θ)
    (hΘc : ∀ k, (Θk k).Countable)
    (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) (θs : Θ) (θb : K → Θ)
    (hθb : ∀ k, θb k ∈ Θk k) (hproj : ∀ k, ∀ θ ∈ Θk k, dist (θb k) θs ≤ dist θ θs)
    (B C D δ x : K → ℝ) (φ : K → ℝ → ℝ) (hB0 : ∀ k, 0 ≤ B k) (hC0 : ∀ k, 0 < C k)
    (hδ0 : ∀ k, 0 < δ k)
    (hL2 : ∀ k k', ∀ θ ∈ Θk k, ∀ θ' ∈ Θk k', ∫ z, (m θ z - m θ' z) ^ 2 ∂P ≤ dist θ θ' ^ 2)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B k)
    (hCk : ∀ k, ∀ θ ∈ Θk k, dist θ θs ^ 2 ≤ C k * (∫ z, m θ z ∂P - ∫ z, m θs z ∂P))
    (hφ0 : ∀ k δ', δ k ≤ δ' → 0 ≤ φ k δ')
    (hφ : ∀ k δ' δ'', δ k ≤ δ' → δ' ≤ δ'' → φ k δ'' / δ'' ≤ φ k δ' / δ')
    (hmod : ∀ k δ', δ k ≤ δ' → ∫⁻ y, ⨆ θ ∈ Θk k ∩ {θ | dist θ (θb k) < δ'},
      ENNReal.ofReal (empProc P (fun z => m (θb k) z - m θ z) y)
        ∂(Measure.pi fun _ : Fin n => P) ≤ ENNReal.ofReal (φ k δ'))
    (hrate : ∀ k, φ k (δ k) ≤ D k * √n * δ k ^ 2)
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (hcoB : ∀ k k', x k * B k' ≤ max (x k * B k) (x k' * B k'))
    (hcoC : ∀ k k', x k * C k' ≤ max (x k * C k) (x k' * C k'))
    (J : (Fin n → 𝒳) → K → ℝ)
    (hJ : ∀ y k, 200000 * (δ k ^ 2 * (C k * D k ^ 2 + (C k)⁻¹) +
      (B k + C k) * (x k + logPos (B k + C k) + 1) / n) ≤ J y k)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i)) (J y) (ε y)
      (kh y) (θh y))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) {ξ : ℝ} (hξ : 0 < ξ) :
    (Measure.pi fun _ : Fin n => P) {y | 3 * (∫ z, m θ z ∂P - ∫ z, m θs z ∂P) + 4 * J y k +
      2 * ε y + 4 * exp (ξ / 2) / n < ∫ z, m (θh y) z ∂P - ∫ z, m θs z ∂P} ≤
      ENNReal.ofReal (2 * exp (-ξ)) := by
  classical
  refine le_trans (measure_mono fun y hy => ?_) (oracle_inequality_tail_uniform P hn hT Θk hΘc
    m hm θs θb hθb hproj B C D δ x φ hB0 hC0 hδ0 hL2 hmB hCk hφ0 hφ hmod hrate hx hcoB hcoC J
    hJ ε kh θh hsel (Function.update θb k θ) (fun k' => ?_) hξ)
  · exact ⟨k, by simpa using hy⟩
  · by_cases h : k' = k
    · subst h; simpa using hθ
    · simpa [h] using hθb k'

/-- Non-vacuity of `oracle_inequality_tail_uniform`: every hypothesis is met by a point mass and
a single one-point model (with the hypothesis of Lemma 2.15.10 discharged by
`talagrandSimplifiedBound_dirac`). This instance is degenerate. The hypotheses of
`oracle_inequality_tail_uniform` are verbatim those of
`EmpiricalProcess.ModelSelection.oracle_inequality_tail` (apart from the choice of comparison
points `θ(k) ∈ Θₖ`), and all of them are discharged in a nondegenerate model (any law on `ℝ`,
a quadratic contrast on three finite grids) in the section "A nondegenerate instance of
Theorem 3.5.4" of `EmpiricalProcess.Statistics.ModelSelection`. -/
example {ξ : ℝ} (hξ : 0 < ξ) : (Measure.pi fun _ : Fin 1 => Measure.dirac ())
    {y | ∃ _k : Unit, 3 * ((∫ _z, (0 : ℝ) ∂Measure.dirac ()) - ∫ _z, (0 : ℝ) ∂Measure.dirac ()) +
      4 * (10 ^ 7 : ℝ) + 2 * (fun _ : Fin 1 → Unit => (0 : ℝ)) y +
        4 * exp (ξ / 2) / (1 : ℕ) <
      (∫ _z, (0 : ℝ) ∂Measure.dirac ()) - ∫ _z, (0 : ℝ) ∂Measure.dirac ()} ≤
      ENNReal.ofReal (2 * exp (-ξ)) := by
  refine oracle_inequality_tail_uniform (K := Unit) (Θ := Unit) (Measure.dirac ()) one_pos
    (talagrandSimplifiedBound_dirac () 1) (fun _ => univ) (fun _ => countable_univ)
    (fun _ _ => 0) (fun _ _ _ => measurable_const) () (fun _ => ()) (fun _ => mem_univ _)
    (fun _ _ _ => le_rfl) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (fun _ δ' => δ') (fun _ => le_rfl) (fun _ => one_pos) (fun _ => one_pos)
    (fun _ _ _ _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ δ' h => by linarith) (fun _ δ' δ'' h1 h2 => by
      rw [div_self (by linarith), div_self (by linarith)])
    (fun _ δ' h => by simp [empProc]) (fun _ => by simp) (by simp) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => 10 ^ 7) (fun _ _ => ?_) (fun _ => 0) (fun _ => ())
    (fun _ => ()) (fun _ => ⟨mem_univ _, fun _ _ _ => by simp⟩) (fun _ => ()) (fun _ => mem_univ _)
    hξ
  simp only [one_pow, mul_one, inv_one, zero_add, Nat.cast_one, div_one]
  have : logPos 1 = 0 := by simp [logPos]
  rw [this]
  norm_num

end Oracle

end EmpiricalProcess.ModelSelectionOracleUniform
