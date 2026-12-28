/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ModelSelectionRademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Structural risk minimization with the empirical VC-entropy penalty

van der Vaart and Wellner (2023), §3.5.2, the data-dependent penalty at the end of
Example 3.5.13 (printed p. 485), for classes of indicators.

For a class `𝒞` of sets and a sample `y = (y₁, …, yₙ)`, `Δₙ(𝒞, y)` (`patternCount`) is the
number of subsets of `{y₁, …, yₙ}` picked out by `𝒞`, counted as patterns
`(1{yᵢ ∈ C})ᵢ ∈ {0, 1}ⁿ` (with ties among the `yᵢ` the patterns are in bijection with the traces,
so this is the book's `Δₙ(𝒞, X₁, …, Xₙ)`). The contrasts are the shifted indicators
`m_θ = 1_{A_θ} − 1/2` (`B = 1/2`).

## Main results

* `PatternEntropyLowerTail`: the lower tail inequality for the VC-entropy
  `Z = log₂ Δₙ(𝒞, X₁, …, Xₙ)`, `P(Z ≤ E Z − t) ≤ exp(−t²/(2 E Z))` for `t ≥ 0`, an explicit
  hypothesis from the literature (Boucheron, Lugosi and Massart (2000)), not proved here.
* `measure_two_mul_log_patternCount_lt_le`: the book's display (p. 485), with probability at
  least `1 − e^{−ξ}`, `2 log Δₙ(𝒞, X) ≥ E log Δₙ(𝒞, X) − 2 (log 2) ξ`, derived from it.
* `negContrastSupMean_le_sqrt_log_patternCount`: `E* sup_{Θₖ} 𝔾ₙ(−m_θ) ≤ √(2 log 2 + 2 E log Δₙ)`
  (symmetrization, the finite maximal inequality for Rademacher sums at the observed patterns,
  and Jensen's inequality).
* `measure_sqrt_mul_massartPenalty_lt_le`: the penalty
  `J(k) = √(2 log(2 Δₙ(𝓜ₖ, X)²)/n) + c₁ √(xₖ/(2n))`, `c₁ = 1 + 2√(2 log 2)` (`massartPenalty`),
  satisfies the condition of Theorem 3.5.11 with `C = √(2 log 2)`.
* `structural_risk_minimization_massart`: **Example 3.5.13** (data-dependent penalty) with
  **Theorem 3.5.11**:
  `E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + E J(k) + E ε + √(2π)(1/2 + √(2 log 2))/√n`.
* `patternEntropyLowerTail_of_forall_eq` and a non-vacuity example (two constant classifiers).

## Relation to the book

* The book states the concentration display with a reference to Massart (2000), Section 2.1.3,
  and does not prove it; here it is derived from the lower tail inequality for self-bounding
  functions of Boucheron, Lugosi and Massart (2000), which enters as the hypothesis
  `PatternEntropyLowerTail` (a true statement for every countable class of measurable sets; see
  its docstring).
* The book's penalty is `J(k) = 4 √(log Δₙ(𝓜ₖ, X)/n) + c₁ √(xₖ/(2n))` with `C = 2√(log 2)` and
  `c₁ = 4.1`, without a derivation. The derivation here gives `√(2 log(2Δ²)/n)` in place of
  `4 √(log Δ/n)`, `c₁ = 1 + 2√(2 log 2)` (about `3.36`) and `C = √(2 log 2)`. Since
  `√(2 log(2Δ²)) = √(2 log 2 + 4 log Δ) ≤ 4 √(log Δ)` when `Δ ≥ 2`, and the book's `c₁` and `C`
  are larger than those here, the book's penalty dominates the one here on `{Δₙ(𝓜ₖ, X) ≥ 2}`,
  so it satisfies the condition of Theorem 3.5.11 except possibly on the event
  `{Δₙ(𝓜ₖ, X) = 1}`, where it reduces to `c₁ √(xₖ/(2n))`. That the book's penalty (with its
  constants) satisfies the condition everywhere is proved in
  `EmpiricalProcess.ModelSelectionEntropyPenalty`
  (`structural_risk_minimization_of_patternEntropy`), through one-sided symmetrization and a
  one-sided maximal inequality. The extra `√(2 log 2/n)` here comes from the factor `2` in
  `E max_{v ∈ V} |∑ εᵢ vᵢ| ≤ σ √(2 log(2|V|))` (absolute values).
* The models are countable and nonempty and the sets measurable (the book: separable processes).
-/

namespace EmpiricalProcess.ModelSelectionMassart

open MeasureTheory Set Real
open EmpiricalProcess.ModelSelection EmpiricalProcess.ModelSelectionConcentration
  EmpiricalProcess.ModelSelectionPenalties EmpiricalProcess.ModelSelectionRademacher
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The number of patterns -/

open Classical in
/-- `Δₙ(𝒞, y)`: the number of patterns `p ∈ {0, 1}ⁿ` with `p = (1{yᵢ ∈ C})ᵢ` for some `C ∈ 𝒞`,
i.e. the number of subsets of `{y₁, …, yₙ}` picked out by `𝒞` (p. 485). It equals the
cardinality of the library's `trace 𝒞` on the set of sample points (`patternCount_eq_card_trace`).
-/
noncomputable def patternCount (𝒞 : Set (Set 𝒳)) {n : ℕ} (y : Fin n → 𝒳) : ℕ :=
  (Finset.univ.filter fun p : Fin n → Bool => ∃ C ∈ 𝒞, ∀ i, (y i ∈ C ↔ p i = true)).card

omit [MeasurableSpace 𝒳] in
open Classical in
/-- `Δₙ(𝒞, y)` is the number of subsets of `{y₁, …, yₙ}` picked out by `𝒞`: the cardinality of
`trace 𝒞 {y₁, …, yₙ}` (p. 200), also when the `yᵢ` have ties. -/
theorem patternCount_eq_card_trace (𝒞 : Set (Set 𝒳)) {n : ℕ} (y : Fin n → 𝒳) :
    patternCount 𝒞 y = (trace 𝒞 (Finset.univ.image y)).card := by
  classical
  symm
  unfold patternCount
  refine Finset.card_bij (fun t _ => fun i => decide (y i ∈ t)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨-, c, hc, hct⟩ := mem_trace.1 ht
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, fun i => ?_⟩
    have : y i ∈ (t : Set 𝒳) ↔ y i ∈ c := by
      rw [← hct]; simp
    simpa using this.symm
  · intro t₁ h₁ t₂ h₂ heq
    have hs₁ := (mem_trace.1 h₁).1
    have hs₂ := (mem_trace.1 h₂).1
    ext a
    constructor
    · intro ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hs₁ ha)
      have := congrFun heq i
      simpa [ha] using this
    · intro ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hs₂ ha)
      have := congrFun heq i
      simpa [ha] using this.symm
  · intro p hp
    obtain ⟨c, hc, hpc⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨(Finset.univ.image y).filter (· ∈ c), filter_mem_trace hc, ?_⟩
    funext i
    have := hpc i
    by_cases h : y i ∈ c <;> simp_all

omit [MeasurableSpace 𝒳] in
theorem patternCount_le (𝒞 : Set (Set 𝒳)) {n : ℕ} (y : Fin n → 𝒳) :
    patternCount 𝒞 y ≤ 2 ^ n := by
  classical
  unfold patternCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp

omit [MeasurableSpace 𝒳] in
open Classical in
/-- The pattern of a member of `𝒞` is counted. -/
theorem mem_filter_pattern {𝒞 : Set (Set 𝒳)} {C : Set 𝒳} (hC : C ∈ 𝒞) {n : ℕ}
    (y : Fin n → 𝒳) :
    (fun i => decide (y i ∈ C)) ∈
      Finset.univ.filter fun p : Fin n → Bool => ∃ C ∈ 𝒞, ∀ i, (y i ∈ C ↔ p i = true) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, C, hC, fun i => by simp⟩

omit [MeasurableSpace 𝒳] in
theorem one_le_patternCount {𝒞 : Set (Set 𝒳)} (h𝒞 : 𝒞.Nonempty) {n : ℕ} (y : Fin n → 𝒳) :
    1 ≤ patternCount 𝒞 y := by
  classical
  obtain ⟨C, hC⟩ := h𝒞
  exact Finset.card_pos.2 ⟨_, mem_filter_pattern hC y⟩

/-- `y ↦ Δₙ(𝒞, y)` is measurable for a countable class of measurable sets. -/
theorem measurable_patternCount {𝒞 : Set (Set 𝒳)} (h𝒞c : 𝒞.Countable)
    (h𝒞m : ∀ C ∈ 𝒞, MeasurableSet C) (n : ℕ) :
    Measurable fun y : Fin n → 𝒳 => (patternCount 𝒞 y : ℝ) := by
  classical
  have hE : ∀ p : Fin n → Bool,
      MeasurableSet {y : Fin n → 𝒳 | ∃ C ∈ 𝒞, ∀ i, (y i ∈ C ↔ p i = true)} := by
    intro p
    have : {y : Fin n → 𝒳 | ∃ C ∈ 𝒞, ∀ i, (y i ∈ C ↔ p i = true)} =
        ⋃ C ∈ 𝒞, ⋂ i, {y : Fin n → 𝒳 | y i ∈ C ↔ p i = true} := by
      ext y; simp
    rw [this]
    refine MeasurableSet.biUnion h𝒞c fun C hC => MeasurableSet.iInter fun i => ?_
    have hm : MeasurableSet {y : Fin n → 𝒳 | y i ∈ C} := measurable_pi_apply i (h𝒞m C hC)
    cases h : p i
    · have : {y : Fin n → 𝒳 | y i ∈ C ↔ false = true} = {y | y i ∈ C}ᶜ := by ext y; simp
      rw [this]; exact hm.compl
    · simpa using hm
  have heq : (fun y : Fin n → 𝒳 => (patternCount 𝒞 y : ℝ)) = fun y =>
      ∑ p : Fin n → Bool, ({y : Fin n → 𝒳 | ∃ C ∈ 𝒞, ∀ i, (y i ∈ C ↔ p i = true)}.indicator
        (fun _ => (1 : ℝ)) y) := by
    funext y
    rw [patternCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : ∃ C ∈ 𝒞, ∀ i, (y i ∈ C ↔ p i = true)
    · simp [h]
    · simp [h]
  rw [heq]
  exact Finset.measurable_sum _ fun p _ => measurable_const.indicator (hE p)

/-! ### Concentration of the empirical VC-entropy -/

/-- **The lower tail of the VC-entropy**: with `Z = log₂ Δₙ(𝒞, X₁, …, Xₙ)` for an i.i.d. sample
from `P`, for every `t ≥ 0`, `P(Z ≤ E Z − t) ≤ exp(−t²/(2 E Z))`. This is the lower-tail
inequality for self-bounding functions of Boucheron, Lugosi and Massart (2000), "A sharp
concentration inequality with applications", Random Structures Algorithms 16, 277–292 (see also
their 2013 monograph *Concentration Inequalities*, Chapter 6), applied to the VC-entropy, which
they show to be self-bounding; van der Vaart and Wellner (2023, p. 485) refer to Massart (2000),
Section 2.1.3, for its consequence `measure_two_mul_log_patternCount_lt_le`.

It is a hypothesis here, not proved. It holds for every countable class `𝒞` of measurable sets:
removing one sample point lowers `Z` by at most `1` (a pattern on `n − 1` points has at most two
extensions), the decreases sum to at most `Z` (Han's inequality), and when `E Z = 0` the right
side is `1` under Lean's convention `t²/0 = 0`. -/
def PatternEntropyLowerTail (P : Measure 𝒳) (n : ℕ) (𝒞 : Set (Set 𝒳)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (Measure.pi fun _ : Fin n => P)
    {y | Real.logb 2 (patternCount 𝒞 y) ≤
      (∫ y', Real.logb 2 (patternCount 𝒞 y') ∂(Measure.pi fun _ : Fin n => P)) - t} ≤
    ENNReal.ofReal (exp (-(t ^ 2 /
      (2 * ∫ y', Real.logb 2 (patternCount 𝒞 y') ∂(Measure.pi fun _ : Fin n => P)))))

omit [MeasurableSpace 𝒳] in
theorem logb_patternCount_nonneg (𝒞 : Set (Set 𝒳)) {n : ℕ} (y : Fin n → 𝒳) :
    0 ≤ Real.logb 2 (patternCount 𝒞 y) := by
  rcases Nat.eq_zero_or_pos (patternCount 𝒞 y) with h | h
  · simp [h]
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)

omit [MeasurableSpace 𝒳] in
theorem log_patternCount_eq (𝒞 : Set (Set 𝒳)) {n : ℕ} (y : Fin n → 𝒳) :
    Real.log (patternCount 𝒞 y) = Real.log 2 * Real.logb 2 (patternCount 𝒞 y) := by
  rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- **The concentration display of p. 485**: under `PatternEntropyLowerTail`, for every
`ξ ≥ 0`, with probability at least `1 − e^{−ξ}`,
`2 log Δₙ(𝒞, X) ≥ E log Δₙ(𝒞, X) − 2 (log 2) ξ`. The book's `2 log 2ξ` is read as
`2 (log 2) ξ`, the form that follows from the lower-tail inequality. -/
theorem measure_two_mul_log_patternCount_lt_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    {n : ℕ} {𝒞 : Set (Set 𝒳)} (hT : PatternEntropyLowerTail P n 𝒞) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (Measure.pi fun _ : Fin n => P)
      {y | 2 * Real.log (patternCount 𝒞 y) <
        (∫ y', Real.log (patternCount 𝒞 y') ∂(Measure.pi fun _ : Fin n => P)) -
          2 * Real.log 2 * ξ} ≤ ENNReal.ofReal (exp (-ξ)) := by
  set Pn := Measure.pi fun _ : Fin n => P
  set Z : (Fin n → 𝒳) → ℝ := fun y => Real.logb 2 (patternCount 𝒞 y) with hZ
  set a := ∫ y, Z y ∂Pn with ha
  have hZ0 : ∀ y, 0 ≤ Z y := logb_patternCount_nonneg 𝒞
  have ha0 : 0 ≤ a := integral_nonneg hZ0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint : ∫ y, Real.log (patternCount 𝒞 y) ∂Pn = Real.log 2 * a := by
    simp_rw [log_patternCount_eq]; rw [integral_const_mul]
  have hsub : {y | 2 * Real.log (patternCount 𝒞 y) <
      (∫ y', Real.log (patternCount 𝒞 y') ∂Pn) - 2 * Real.log 2 * ξ} ⊆
      {y | Z y ≤ a - (a / 2 + ξ)} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    rw [hint, log_patternCount_eq] at hy
    have : Real.log 2 * (2 * Z y) < Real.log 2 * (a - 2 * ξ) := by linarith
    have := lt_of_mul_lt_mul_left this hl2.le
    linarith
  rcases ha0.lt_or_eq with hapos | ha0'
  · refine (measure_mono hsub).trans ((hT _ (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a / 2 - ξ)]
  · have hempty : {y | Z y ≤ a - (a / 2 + ξ)} ⊆ {y | Z y < 0 ∨ ξ = 0 ∧ Z y = 0} := by
      intro y hy
      simp only [mem_ofPred_eq, ← ha0'] at hy ⊢
      rcases hξ.lt_or_eq with h | h
      · left; linarith
      · right; exact ⟨h.symm, le_antisymm (by linarith) (hZ0 y)⟩
    refine (measure_mono (hsub.trans hempty)).trans ?_
    rcases hξ.lt_or_eq with h | h
    · have : {y | Z y < 0 ∨ ξ = 0 ∧ Z y = 0} = ∅ := by
        ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_or, not_and]
        exact ⟨not_lt.2 (hZ0 y), fun h' => absurd h' h.ne'⟩
      rw [this, measure_empty]; exact zero_le
    · rw [← h, neg_zero, exp_zero, ENNReal.ofReal_one]; exact prob_le_one

/-- `PatternEntropyLowerTail` holds trivially when `Δₙ(𝒞, y)` does not depend on the sample
`y` (non-vacuity of the hypothesis). -/
theorem patternEntropyLowerTail_of_forall_eq {P : Measure 𝒳} [IsProbabilityMeasure P]
    {n : ℕ} {𝒞 : Set (Set 𝒳)} {d : ℕ} (h : ∀ y : Fin n → 𝒳, patternCount 𝒞 y = d) :
    PatternEntropyLowerTail P n 𝒞 := by
  intro t ht
  simp_rw [h, integral_const, probReal_univ, one_smul]
  rcases ht.lt_or_eq with htp | ht0
  · have : {y : Fin n → 𝒳 | Real.logb 2 d ≤ Real.logb 2 d - t} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]; linarith
    rw [this, measure_empty]; exact zero_le
  · rw [← ht0]; simp

/-! ### The mean of the supremum through the observed patterns -/

section Mean

variable {Θ : Type*}

omit [MeasurableSpace 𝒳] in
open Classical in
/-- At a fixed sample `y`, `E_ε √n ‖ℙₙ°‖_M ≤ (1/2) √(2 log(2 Δₙ(𝓜, y)))` for the shifted
indicators `m_θ = 1_{A_θ} − 1/2`, `θ ∈ S` nonempty: the vectors `(m_θ(yᵢ)/√n)ᵢ` take at most
`Δₙ` values and have Euclidean norm `1/2` (`sum_sup_abs_rademacher_le`). -/
theorem integral_scaledRademacherSup_le {S : Set Θ} (hS : S.Nonempty) (A : Θ → Set 𝒳) {n : ℕ}
    (hn : 0 < n) (y : Fin n → 𝒳) :
    ∫ e, scaledRademacherSup n S (fun θ z => (A θ).indicator 1 z - 1 / 2) (y, e)
        ∂(rademacherMeasure n) ≤ 1 / 2 * √(2 * Real.log (2 * patternCount (A '' S) y)) := by
  have hav : ∀ f : (Fin n → Bool) → ℝ,
      ∫ e, f e ∂(rademacherMeasure n) = ((2 : ℝ) ^ n)⁻¹ * ∑ e, f e := fun f => by
    rw [rademacherMeasure, integral_smul_measure, integral_count]
    simp [smul_eq_mul, ENNReal.toReal_inv]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set F := Finset.univ.filter fun p : Fin n → Bool => ∃ C ∈ A '' S, ∀ i, (y i ∈ C ↔ p i = true)
    with hF
  set φ : (Fin n → Bool) → (Fin n → ℝ) :=
    fun p i => (√(n : ℝ))⁻¹ * (if p i then 1 / 2 else -1 / 2) with hφ
  set V := F.image φ with hV
  obtain ⟨θ₀, hθ₀⟩ := hS
  have hpat : ∀ θ ∈ S, φ (fun i => decide (y i ∈ A θ)) ∈ V := fun θ hθ =>
    Finset.mem_image_of_mem φ (mem_filter_pattern (𝒞 := A '' S) (C := A θ) ⟨θ, hθ, rfl⟩ y)
  have hVne : V.Nonempty := ⟨φ (fun i => decide (y i ∈ A θ₀)), hpat θ₀ hθ₀⟩
  have hv : ∀ v ∈ V, ∑ i, v i ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    intro v hvV
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hvV
    have h1 : ∀ i, (φ p i) ^ 2 = (n : ℝ)⁻¹ * (1 / 4) := fun i => by
      simp only [hφ, mul_pow, inv_pow, Real.sq_sqrt hn'.le]
      split_ifs <;> norm_num
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  have hcard : (V.card : ℝ) ≤ patternCount (A '' S) y := by
    have := Finset.card_image_le (s := F) (f := φ)
    exact_mod_cast this
  have hpt : ∀ e, scaledRademacherSup n S (fun θ z => (A θ).indicator 1 z - 1 / 2) (y, e) ≤
      V.sup' hVne (fun v => |∑ i, boolSign (e i) * v i|) := by
    intro e
    have : Nonempty S := ⟨⟨θ₀, hθ₀⟩⟩
    unfold scaledRademacherSup
    refine ciSup_le fun θ => ?_
    have heq : (√(n : ℝ))⁻¹ * ∑ i, boolSign (e i) * ((A θ).indicator 1 (y i) - 1 / 2) =
        ∑ i, boolSign (e i) * φ (fun i => decide (y i ∈ A θ)) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hφ]
      by_cases h : y i ∈ A θ
      · simp only [h, Set.indicator_of_mem, Pi.one_apply, decide_true, ite_true]; ring
      · simp only [h, not_false_eq_true, Set.indicator_of_notMem, decide_false]; norm_num; ring
    calc |(√(n : ℝ))⁻¹ * ∑ i, boolSign ((y, e).2 i) *
          ((A θ).indicator 1 ((y, e).1 i) - 1 / 2)|
        = |∑ i, boolSign (e i) * φ (fun i => decide (y i ∈ A θ)) i| := by rw [← heq]
      _ ≤ _ := Finset.le_sup' (fun v => |∑ i, boolSign (e i) * v i|) (hpat θ θ.2)
  rw [hav]
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ e, scaledRademacherSup n S
        (fun θ z => (A θ).indicator 1 z - 1 / 2) (y, e)
      ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ e : Fin n → Bool,
          V.sup' hVne (fun v => |∑ i, boolSign (e i) * v i|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hpt e) (by positivity)
    _ ≤ 1 / 2 * √(2 * Real.log (2 * V.card)) :=
        sum_sup_abs_rademacher_le V hVne (by norm_num) hv
    _ ≤ 1 / 2 * √(2 * Real.log (2 * patternCount (A '' S) y)) := by
        have hV1 : (1 : ℝ) ≤ V.card := by exact_mod_cast hVne.card_pos
        gcongr

omit [MeasurableSpace 𝒳] in
theorem log_patternCount_le (𝒞 : Set (Set 𝒳)) {n : ℕ} (y : Fin n → 𝒳) :
    Real.log (patternCount 𝒞 y) ≤ n * Real.log 2 := by
  rcases Nat.eq_zero_or_pos (patternCount 𝒞 y) with h | h
  · simp only [h, Nat.cast_zero, Real.log_zero]; positivity
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast patternCount_le 𝒞 y)

theorem integrable_log_patternCount (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝒞 : Set (Set 𝒳)} (h𝒞c : 𝒞.Countable) (h𝒞m : ∀ C ∈ 𝒞, MeasurableSet C) (n : ℕ) :
    Integrable (fun y => Real.log (patternCount 𝒞 y)) (Measure.pi fun _ : Fin n => P) :=
  (integrable_const ((n : ℝ) * Real.log 2)).mono'
    (measurable_patternCount h𝒞c h𝒞m n).log.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact log_patternCount_le 𝒞 y)

/-- **The mean through the empirical VC-entropy** (Example 3.5.13, p. 485): for a countable
nonempty model `S` and measurable sets `A_θ`, with `m_θ = 1_{A_θ} − 1/2`,
`E* sup_{θ ∈ S} 𝔾ₙ(−m_θ) ≤ √(2 log 2 + 2 E log Δₙ(𝓜, X))`, `𝓜 = {A_θ : θ ∈ S}`. -/
theorem negContrastSupMean_le_sqrt_log_patternCount (P : Measure 𝒳) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {S : Set Θ} (hSc : S.Countable) (hS : S.Nonempty) (A : Θ → Set 𝒳)
    (hA : ∀ θ ∈ S, MeasurableSet (A θ)) :
    negContrastSupMean P n S (fun θ z => (A θ).indicator 1 z - 1 / 2) ≤
      √(2 * Real.log 2 + 2 * ∫ y, Real.log (patternCount (A '' S) y)
        ∂(Measure.pi fun _ : Fin n => P)) := by
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  set m : Θ → 𝒳 → ℝ := fun θ z => (A θ).indicator 1 z - 1 / 2 with hmdef
  have h𝒞c : (A '' S).Countable := hSc.image A
  have h𝒞m : ∀ C ∈ A '' S, MeasurableSet C := by rintro _ ⟨θ, hθ, rfl⟩; exact hA θ hθ
  have hΔ1 : ∀ y : Fin n → 𝒳, (1 : ℝ) ≤ patternCount (A '' S) y := fun y => by
    exact_mod_cast one_le_patternCount (hS.image A) y
  have hm : ∀ θ ∈ S, Measurable (m θ) := fun θ hθ =>
    (measurable_const.indicator (hA θ hθ)).sub measurable_const
  have hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ 1 / 2 := fun θ _ z => by
    by_cases h : z ∈ A θ <;> norm_num [hmdef, h, abs_of_nonneg, abs_of_nonpos]
  have h1 := negContrastSupMean_le_two_mul_integral (P := P) hn hSc hm (by norm_num) hmB
  set T := scaledRademacherSup n S m with hT
  have hTm : Measurable T := measurable_scaledRademacherSup hSc hm
  have hTi : Integrable T (Pn.prod (rademacherMeasure n)) :=
    (integrable_const (√(n : ℝ) * (1 / 2))).mono' hTm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (scaledRademacherSup_nonneg ω)]
        exact scaledRademacherSup_le (by norm_num) hmB ω)
  -- the bound at each sample
  set G : (Fin n → 𝒳) → ℝ := fun y => 2 * Real.log (2 * patternCount (A '' S) y) with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y => by
    have := hΔ1 y
    simp only [hG]
    exact mul_nonneg zero_le_two (Real.log_nonneg (by linarith))
  have hGeq : ∀ y, G y = 2 * Real.log 2 + 2 * Real.log (patternCount (A '' S) y) := fun y => by
    simp only [hG]
    rw [Real.log_mul two_ne_zero (by linarith [hΔ1 y])]; ring
  have hLi : Integrable (fun y => Real.log (patternCount (A '' S) y)) Pn :=
    integrable_log_patternCount P h𝒞c h𝒞m n
  have hGfun : G = fun y => 2 * Real.log 2 + 2 * Real.log (patternCount (A '' S) y) :=
    funext hGeq
  have hGi : Integrable G Pn := by
    rw [hGfun]; exact (integrable_const _).add (hLi.const_mul 2)
  have hsGi : Integrable (fun y => √(G y)) Pn := by
    have hGm : Measurable G := by
      rw [hGfun]
      exact measurable_const.add
        (measurable_const.mul (measurable_patternCount h𝒞c h𝒞m n).log)
    refine (hGi.add (integrable_const 1)).mono'
      (Real.continuous_sqrt.measurable.comp hGm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    show √(G y) ≤ G y + 1
    have := hG0 y
    nlinarith [Real.sq_sqrt this, sq_nonneg (√(G y) - 1)]
  have hpt : ∀ y, ∫ e, T (y, e) ∂(rademacherMeasure n) ≤ 1 / 2 * √(G y) := fun y =>
    integral_scaledRademacherSup_le ⟨_, hS.some_mem⟩ A hn y
  have hJ : ∫ y, √(G y) ∂Pn ≤ √(∫ y, G y ∂Pn) :=
    Real.strictConcaveOn_sqrt.concaveOn.le_map_integral (Real.continuous_sqrt.continuousOn)
      isClosed_Ici (Filter.Eventually.of_forall fun y => hG0 y) hGi hsGi
  have hGint : ∫ y, G y ∂Pn =
      2 * Real.log 2 + 2 * ∫ y, Real.log (patternCount (A '' S) y) ∂Pn := by
    rw [hGfun, integral_add (integrable_const _) (hLi.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  calc negContrastSupMean P n S m ≤ 2 * ∫ ω, T ω ∂(Pn.prod (rademacherMeasure n)) := h1
    _ = 2 * ∫ y, ∫ e, T (y, e) ∂(rademacherMeasure n) ∂Pn := by rw [integral_prod T hTi]
    _ ≤ 2 * ∫ y, 1 / 2 * √(G y) ∂Pn := by
        exact mul_le_mul_of_nonneg_left
          (integral_mono hTi.integral_prod_left (hsGi.const_mul _) hpt) (by norm_num)
    _ = ∫ y, √(G y) ∂Pn := by rw [integral_const_mul]; ring
    _ ≤ _ := hJ.trans (le_of_eq (by rw [hGint]))

end Mean

/-! ### The data-dependent penalty -/

section Penalty

variable {Θ : Type*}

-- A private copy of `EmpiricalProcess.ModelSelectionVC.sqrt_mul_sqrt_div`, kept so that this
-- file does not depend on the uniform-entropy machinery imported by `ModelSelectionVC`.
private theorem sqrt_mul_sqrt_div_aux {n : ℕ} (hn : 0 < n) (a : ℝ) :
    √(n : ℝ) * √(a / n) = √a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_mul hn'.le, mul_div_cancel₀ _ hn'.ne']

/-- The constant `c₁ = 1 + 2√(2 log 2)` (about `3.36`) of the data-dependent penalty. -/
noncomputable def massartConst : ℝ := 1 + 2 * √(2 * Real.log 2)

/-- The data-dependent penalty of Example 3.5.13 (p. 485), in the form derived here:
`J = √(2 log(2 Δₙ(𝒞, y)²)/n) + c₁ √(x/(2n))`, `c₁ = massartConst`. -/
noncomputable def massartPenalty (𝒞 : Set (Set 𝒳)) {n : ℕ} (x : ℝ) (y : Fin n → 𝒳) : ℝ :=
  √(2 * Real.log (2 * (patternCount 𝒞 y : ℝ) ^ 2) / n) + massartConst * √(x / (2 * n))

/-- **Example 3.5.13** (p. 485), the data-dependent penalty satisfies the condition of
Theorem 3.5.11 with `C = √(2 log 2)`: for a countable nonempty model `S`, measurable sets `A_θ`,
`m_θ = 1_{A_θ} − 1/2` (`B = 1/2`), `x ≥ 0` and `ξ > 0`, under `PatternEntropyLowerTail` for
`𝓜 = {A_θ : θ ∈ S}`,
`P(√n J < E* sup_S 𝔾ₙ(−m_θ) + (1/2)√(2x) − √(2 log 2) √(2ξ)) ≤ e^{−x−ξ}`. -/
theorem measure_sqrt_mul_massartPenalty_lt_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {S : Set Θ} (hSc : S.Countable) (hS : S.Nonempty) (A : Θ → Set 𝒳)
    (hA : ∀ θ ∈ S, MeasurableSet (A θ)) (hT : PatternEntropyLowerTail P n (A '' S)) {x ξ : ℝ}
    (hx : 0 ≤ x) (hξ : 0 < ξ) :
    (Measure.pi fun _ : Fin n => P)
      {y | √(n : ℝ) * massartPenalty (A '' S) x y <
        negContrastSupMean P n S (fun θ z => (A θ).indicator 1 z - 1 / 2) + 1 / 2 * √(2 * x) -
          √(2 * Real.log 2) * √(2 * ξ)} ≤ ENNReal.ofReal (exp (-(x + ξ))) := by
  set Pn := Measure.pi fun _ : Fin n => P
  set L := ∫ y, Real.log (patternCount (A '' S) y) ∂Pn with hL
  have hM := negContrastSupMean_le_sqrt_log_patternCount P hn hSc hS A hA
  refine (measure_mono fun y hy => ?_).trans
    (measure_two_mul_log_patternCount_lt_le hT (ξ := x + ξ) (by linarith))
  simp only [mem_ofPred_eq] at hy ⊢
  by_contra hcon
  push Not at hcon
  -- `L ≤ 2 log Δ + 2 log 2 (x + ξ)` on the complement of the bad event
  set ℓ := Real.log (patternCount (A '' S) y) with hℓ
  have hΔ1 : (1 : ℝ) ≤ patternCount (A '' S) y := by
    exact_mod_cast one_le_patternCount (hS.image A) y
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hΔ1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- `√n J`
  have hJ : √(n : ℝ) * massartPenalty (A '' S) x y =
      √(2 * Real.log 2 + 4 * ℓ) + massartConst * √(x / 2) := by
    rw [massartPenalty, mul_add, ← mul_assoc, mul_comm (√(n : ℝ)) massartConst, mul_assoc,
      show x / (2 * n) = (x / 2) / n by ring, sqrt_mul_sqrt_div_aux hn,
      sqrt_mul_sqrt_div_aux hn, Real.log_mul two_ne_zero (by positivity),
      Real.log_pow]
    congr 2
    push_cast; ring
  -- the mean
  have hM' : negContrastSupMean P n S (fun θ z => (A θ).indicator 1 z - 1 / 2) ≤
      √(2 * Real.log 2 + 4 * ℓ) + √(4 * Real.log 2 * x) + √(4 * Real.log 2 * ξ) := by
    refine hM.trans ?_
    have h1 : 2 * Real.log 2 + 2 * L ≤
        (2 * Real.log 2 + 4 * ℓ) + 4 * Real.log 2 * x + 4 * Real.log 2 * ξ := by nlinarith
    calc √(2 * Real.log 2 + 2 * L)
        ≤ √((2 * Real.log 2 + 4 * ℓ) + 4 * Real.log 2 * x + 4 * Real.log 2 * ξ) :=
          Real.sqrt_le_sqrt h1
      _ ≤ √((2 * Real.log 2 + 4 * ℓ) + 4 * Real.log 2 * x) + √(4 * Real.log 2 * ξ) :=
          sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
      _ ≤ _ := by
          gcongr
          exact sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
  have hx2 : √(4 * Real.log 2 * x) = 2 * √(2 * Real.log 2) * √(x / 2) := by
    have : (2 * √(2 * Real.log 2) * √(x / 2)) ^ 2 = 4 * Real.log 2 * x := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [← this, Real.sqrt_sq (by positivity)]
  have hξ2 : √(4 * Real.log 2 * ξ) = √(2 * Real.log 2) * √(2 * ξ) := by
    have : (√(2 * Real.log 2) * √(2 * ξ)) ^ 2 = 4 * Real.log 2 * ξ := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [← this, Real.sqrt_sq (by positivity)]
  have hx3 : 1 / 2 * √(2 * x) = √(x / 2) := by
    rw [show 2 * x = 2 ^ 2 * (x / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; ring
  rw [hJ, hx3] at hy
  rw [hx2, hξ2] at hM'
  have : massartConst * √(x / 2) = √(x / 2) + 2 * √(2 * Real.log 2) * √(x / 2) := by
    rw [massartConst]; ring
  linarith

/-- `y ↦ J(y)` is measurable for a countable class of measurable sets. -/
theorem measurable_massartPenalty {𝒞 : Set (Set 𝒳)} (h𝒞c : 𝒞.Countable)
    (h𝒞m : ∀ C ∈ 𝒞, MeasurableSet C) (n : ℕ) (x : ℝ) :
    Measurable fun y : Fin n → 𝒳 => massartPenalty 𝒞 x y := by
  unfold massartPenalty
  exact (Real.continuous_sqrt.measurable.comp ((measurable_const.mul
    (measurable_const.mul ((measurable_patternCount h𝒞c h𝒞m n).pow_const 2)).log).div_const
      _)).add measurable_const

omit [MeasurableSpace 𝒳] in
theorem abs_massartPenalty_le (𝒞 : Set (Set 𝒳)) {n : ℕ} (x : ℝ) (y : Fin n → 𝒳) :
    |massartPenalty 𝒞 x y| ≤
      √(2 * Real.log (2 * ((2 : ℝ) ^ n) ^ 2) / n) + |massartConst * √(x / (2 * n))| := by
  unfold massartPenalty
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos (patternCount 𝒞 y) with h | h
  · simp only [h, Nat.cast_zero]
    norm_num
    exact Real.log_nonneg (by
      have : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
      linarith)
  · have h1 : (1 : ℝ) ≤ patternCount 𝒞 y := by exact_mod_cast h
    have h2 : (patternCount 𝒞 y : ℝ) ≤ 2 ^ n := by exact_mod_cast patternCount_le 𝒞 y
    gcongr

/-- **Example 3.5.13** (data-dependent penalty, p. 485) with **Theorem 3.5.11** (p. 483). Let
`θ̂` be a penalized selector (slack `ε`, measurable and integrable) for `ℙₙ m_θ` over countably
many countable nonempty models `Θₖ`, with the shifted indicators `m_θ = 1_{A_θ} − 1/2` of
measurable sets, `∑ₖ e^{−xₖ} ≤ 1`, and the penalty
`J(k) = √(2 log(2 Δₙ(𝓜ₖ, X)²)/n) + c₁ √(xₖ/(2n))`, `𝓜ₖ = {A_θ : θ ∈ Θₖ}`, `c₁ = 1 + 2√(2 log 2)`
(`massartPenalty`). If the empirical VC-entropy of every `𝓜ₖ` satisfies
`PatternEntropyLowerTail` (Boucheron, Lugosi and Massart (2000)), then for every `θ₀`, `k`
and `θ ∈ Θₖ`,
`E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + E J(k) + E ε + √(2π)(1/2 + √(2 log 2))/√n`. -/
theorem structural_risk_minimization_massart {K : Type*} [Countable K] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable)
    (hΘne : ∀ k, (Θk k).Nonempty) (A : Θ → Set 𝒳) (hA : ∀ k, ∀ θ ∈ Θk k, MeasurableSet (A θ))
    (hT : ∀ k, PatternEntropyLowerTail P n (A '' Θk k))
    {x : K → ℝ} (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (ε : (Fin n → 𝒳) → ℝ) (kh : (Fin n → 𝒳) → K) (θh : (Fin n → 𝒳) → Θ)
    (hsel : ∀ y, IsPenalizedSelector Θk
      (fun θ => (n : ℝ)⁻¹ * ∑ i, ((A θ).indicator 1 (y i) - 1 / 2))
      (fun k => massartPenalty (A '' Θk k) (x k) y) (ε y) (kh y) (θh y))
    (hεm : Measurable ε) (hεi : Integrable ε (Measure.pi fun _ : Fin n => P))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) (θ₀ : Θ) :
    outerExp (Measure.pi fun _ : Fin n => P) (fun y =>
        ∫ z, ((A (θh y)).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P) ≤
      ∫ z, ((A θ).indicator 1 z - 1 / 2) ∂P - ∫ z, ((A θ₀).indicator 1 z - 1 / 2) ∂P +
        ∫ y, massartPenalty (A '' Θk k) (x k) y ∂(Measure.pi fun _ : Fin n => P) +
        ∫ y, ε y ∂(Measure.pi fun _ : Fin n => P) +
        √(2 * π) * (1 / 2 + √(2 * Real.log 2)) / √n := by
  have hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |(A θ).indicator (1 : 𝒳 → ℝ) z - 1 / 2| ≤ 1 / 2 :=
    fun _ θ _ z => by
      by_cases h : z ∈ A θ <;> norm_num [h, abs_of_nonneg, abs_of_nonpos]
  have h𝒞c : (A '' Θk k).Countable := (hΘc k).image A
  have h𝒞m : ∀ C ∈ A '' Θk k, MeasurableSet C := by
    rintro _ ⟨θ', hθ', rfl⟩; exact hA k θ' hθ'
  refine structural_risk_minimization_expectation P hn Θk hΘc
    (fun θ z => (A θ).indicator 1 z - 1 / 2)
    (fun k θ hθ => (measurable_const.indicator (hA k θ hθ)).sub measurable_const)
    (by norm_num) hmB (fun y k => massartPenalty (A '' Θk k) (x k) y) ε kh θh hsel hx
    (C := √(2 * Real.log 2)) (by positivity) (fun k' ξ hξ => ?_)
    (measurable_massartPenalty h𝒞c h𝒞m n (x k))
    ((integrable_const _).mono' (measurable_massartPenalty h𝒞c h𝒞m n (x k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact abs_massartPenalty_le _ (x k) y)) hεm hεi hθ θ₀
  exact measure_sqrt_mul_massartPenalty_lt_le hn (hΘc k') (hΘne k') A (hA k') (hT k')
    (nonneg_of_tsum_exp_neg_le_one hx k') hξ

end Penalty

/-! ### Non-vacuity -/

omit [MeasurableSpace 𝒳] in
/-- The class `{∅, 𝒳}` picks out the same patterns from every sample. -/
theorem patternCount_empty_univ {n : ℕ} (y y' : Fin n → 𝒳) :
    patternCount ({∅, univ} : Set (Set 𝒳)) y = patternCount ({∅, univ} : Set (Set 𝒳)) y' := by
  classical
  unfold patternCount
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  simp

/-- Non-vacuity of `structural_risk_minimization_massart`: two constant classifiers
(`A₀ = ∅`, `A₁ = 𝒳`) in one model, `x = 0`, any law `P` and `n ≥ 1`; the VC-entropy hypothesis
holds because `Δₙ({∅, 𝒳}, y)` does not depend on `y`. The selector minimizes
`ℙₙ(1_{A_θ} − 1/2)` over `θ ∈ {0, 1}`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    let A : ℕ → Set ℝ := fun θ => if θ = 0 then ∅ else univ
    let m : ℕ → ℝ → ℝ := fun θ z => (A θ).indicator 1 z - 1 / 2
    let θh : (Fin n → ℝ) → ℕ := fun y =>
      if (n : ℝ)⁻¹ * ∑ i, m 0 (y i) ≤ (n : ℝ)⁻¹ * ∑ i, m 1 (y i) then 0 else 1
    outerExp (Measure.pi fun _ : Fin n => P)
        (fun y => ∫ z, m (θh y) z ∂P - ∫ z, m 0 z ∂P) ≤
      ∫ y, massartPenalty (A '' {0, 1}) 0 y ∂(Measure.pi fun _ : Fin n => P) +
        √(2 * π) * (1 / 2 + √(2 * Real.log 2)) / √n := by
  intro A m θh
  have hA01 : A '' {0, 1} = ({∅, univ} : Set (Set ℝ)) := by
    ext C; simp [A, eq_comm]
  have hT : PatternEntropyLowerTail P n (A '' {0, 1}) := by
    rw [hA01]
    exact patternEntropyLowerTail_of_forall_eq (d := patternCount ({∅, univ} : Set (Set ℝ))
      (fun _ : Fin n => (0 : ℝ))) fun y => patternCount_empty_univ y _
  have h := structural_risk_minimization_massart (K := Unit) (Θ := ℕ) P hn
    (fun _ => {0, 1}) (fun _ => (countable_singleton 1).insert 0) (fun _ => ⟨0, by simp⟩) A
    (fun _ θ _ => by
      simp only [A]; split_ifs
      · exact MeasurableSet.empty
      · exact MeasurableSet.univ)
    (fun _ => hT) (x := fun _ => 0) (by simp) (fun _ => 0) (fun _ => ()) θh (fun y => ?_)
    measurable_const (integrable_const _) (k := ()) (θ := 0) (by simp) 0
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

end EmpiricalProcess.ModelSelectionMassart
