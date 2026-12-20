/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ModelSelectionPenalties
import EmpiricalProcess.Donsker.Rademacher
import EmpiricalProcess.Bootstrap.Inequality

/-!
# Structural risk minimization with Rademacher penalties

van der Vaart and Wellner (2023), §3.5.2, Example 3.5.12 (printed p. 484).

The sample `X₁, …, Xₙ` and independent Rademacher signs `ε₁, …, εₙ` live on
`(𝒳ⁿ, Pⁿ) × ({±1}ⁿ, uniform)`, as in the library's symmetrization lemma (Lemma 2.3.1). With
`M = {m_θ : θ ∈ S}` and `‖ℙₙ°‖_M = sup_{θ ∈ S} |n⁻¹ ∑ εᵢ m_θ(Xᵢ)|`, the Rademacher penalty is
`J(k) = 2 ‖ℙₙ°‖_{M_k} + 3B√(2xₖ/n)` (`rademacherPenalty`).

## Main results

* `negContrastSupMean_le_two_mul_integral`: `E* sup_S 𝔾ₙ(−m_θ) ≤ 2 E √n ‖ℙₙ°‖_M`
  (symmetrization, Lemma 2.3.1).
* `measure_lt_integral_sub_scaledRademacherSup_le`: the bounded difference inequality
  (Proposition 2.15.3) for `√n ‖ℙₙ°‖_M` as a function of the `n` pairs `(Xᵢ, εᵢ)`:
  `P(√n ‖ℙₙ°‖_M ≤ E √n ‖ℙₙ°‖_M − B√(2t)) ≤ e^{−t}`.
* `measure_sqrt_mul_rademacherPenalty_lt_le`: the penalty condition of Theorem 3.5.11 with
  `C = 2B`: `P(√n J(k) < E* sup_{Θₖ} 𝔾ₙ(−m_θ) + B√(2xₖ) − 2B√(2ξ)) ≤ e^{−xₖ−ξ}`.
* `structural_risk_minimization_rademacher`: **Example 3.5.12** with **Theorem 3.5.11**:
  for every `k` and `θ ∈ Θₖ`,
  `E*(P m_θ̂ − P m_θ − J(k) − ε − 𝔾ₙ m_θ/√n)⁺ ≤ 3√(2π) B/√n`;
  `structural_risk_minimization_rademacher_expectation` is the displayed form
  `E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + E J(k) + E ε + 3√(2π) B/√n`.

## Relation to the book

* The models are countable (the book: separable processes); `B > 0` (for `B = 0` the contrasts
  vanish and there is nothing to prove).
* The book derives the bound `2E ‖ℙₙ°‖ ≤ 2‖ℙₙ°‖ + 2B√(2x_k + 2ξ)/√n` from the bounded difference
  inequality; here the range of `εᵢ m_θ(Xᵢ)` is `2B`, so each pair changes `√n ‖ℙₙ°‖_M` by at most
  `2B/√n`, which gives exactly this bound. The penalty `J(k)` is the book's.
* The sample space carries the signs as a second factor, so the penalty is a random variable on
  the product space; the conclusion is an outer integral over the product space.
-/

namespace EmpiricalProcess.ModelSelectionRademacher

open MeasureTheory Set Real
open EmpiricalProcess.ModelSelection EmpiricalProcess.ModelSelectionConcentration
  EmpiricalProcess.ModelSelectionPenalties
open scoped ENNReal

variable {Θ K : Type*} {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `√n ‖ℙₙ°‖_M = sup_{θ ∈ S} |n^{−1/2} ∑ εᵢ m_θ(Xᵢ)|` at the sample and signs `ω`. -/
noncomputable def scaledRademacherSup (n : ℕ) (S : Set Θ) (m : Θ → 𝒳 → ℝ)
    (ω : (Fin n → 𝒳) × (Fin n → Bool)) : ℝ :=
  ⨆ θ : S, |(√(n : ℝ))⁻¹ * ∑ i, boolSign (ω.2 i) * m θ (ω.1 i)|

/-- The Rademacher penalty of Example 3.5.12 (p. 484),
`J = 2 ‖ℙₙ°‖_M + 3B√(2x/n)` with `‖ℙₙ°‖_M = sup_{θ ∈ S} |n⁻¹ ∑ εᵢ m_θ(Xᵢ)|`. -/
noncomputable def rademacherPenalty (n : ℕ) (S : Set Θ) (m : Θ → 𝒳 → ℝ) (B x : ℝ)
    (ω : (Fin n → 𝒳) × (Fin n → Bool)) : ℝ :=
  2 * (⨆ θ : S, |(n : ℝ)⁻¹ * ∑ i, boolSign (ω.2 i) * m θ (ω.1 i)|) + 3 * B * √(2 * x / n)

omit [MeasurableSpace 𝒳] in
/-- `|n^{−1/2} ∑ εᵢ g(xᵢ)| ≤ √n B` for `|g| ≤ B`. -/
theorem abs_inv_sqrt_mul_sum_le {n : ℕ} {g : 𝒳 → ℝ} {B : ℝ} (hg : ∀ z, |g z| ≤ B)
    (ω : (Fin n → 𝒳) × (Fin n → Bool)) :
    |(√(n : ℝ))⁻¹ * ∑ i, boolSign (ω.2 i) * g (ω.1 i)| ≤ √(n : ℝ) * B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsum : |∑ i, boolSign (ω.2 i) * g (ω.1 i)| ≤ n * B := by
    calc |∑ i, boolSign (ω.2 i) * g (ω.1 i)| ≤ ∑ i, |boolSign (ω.2 i) * g (ω.1 i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_boolSign, one_mul]; exact hg _
      _ = n * B := by simp
  rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
  calc |∑ i, boolSign (ω.2 i) * g (ω.1 i)| ≤ n * B := hsum
    _ = √(n : ℝ) * (√(n : ℝ) * B) := by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

section Process

variable {n : ℕ} {S : Set Θ} {m : Θ → 𝒳 → ℝ} {B : ℝ}

omit [MeasurableSpace 𝒳] in
theorem bddAbove_scaledRademacherSup (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B)
    (ω : (Fin n → 𝒳) × (Fin n → Bool)) :
    BddAbove (range fun θ : S => |(√(n : ℝ))⁻¹ * ∑ i, boolSign (ω.2 i) * m θ (ω.1 i)|) :=
  ⟨√(n : ℝ) * B, by
    rintro _ ⟨θ, rfl⟩; exact abs_inv_sqrt_mul_sum_le (hmB θ θ.2) ω⟩

omit [MeasurableSpace 𝒳] in
theorem scaledRademacherSup_nonneg (ω : (Fin n → 𝒳) × (Fin n → Bool)) :
    0 ≤ scaledRademacherSup n S m ω :=
  Real.iSup_nonneg fun _ => abs_nonneg _

omit [MeasurableSpace 𝒳] in
theorem scaledRademacherSup_le (hB : 0 ≤ B) (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B)
    (ω : (Fin n → 𝒳) × (Fin n → Bool)) : scaledRademacherSup n S m ω ≤ √(n : ℝ) * B := by
  rcases isEmpty_or_nonempty S with he | hne
  · simp only [scaledRademacherSup, Real.iSup_of_isEmpty]; positivity
  exact ciSup_le fun θ => abs_inv_sqrt_mul_sum_le (hmB θ θ.2) ω

/-- `ω ↦ sup_{θ ∈ S} |c ∑ εᵢ m_θ(Xᵢ)|` is measurable for a countable model. -/
theorem measurable_iSup_abs_mul_sum (hSc : S.Countable) (hm : ∀ θ ∈ S, Measurable (m θ))
    (c : ℝ) : Measurable fun ω : (Fin n → 𝒳) × (Fin n → Bool) =>
      ⨆ θ : S, |c * ∑ i, boolSign (ω.2 i) * m θ (ω.1 i)| := by
  have := hSc.to_subtype
  refine Measurable.iSup fun θ => continuous_abs.measurable.comp ?_
  refine (measurable_const (a := c)).mul (Finset.measurable_sum Finset.univ
    (f := fun i (ω : (Fin n → 𝒳) × (Fin n → Bool)) => boolSign (ω.2 i) * m θ (ω.1 i))
    fun i _ => ?_)
  exact ((measurable_of_countable boolSign).comp ((measurable_pi_apply i).comp measurable_snd)).mul
    ((hm θ θ.2).comp ((measurable_pi_apply i).comp measurable_fst))

theorem measurable_scaledRademacherSup (hSc : S.Countable) (hm : ∀ θ ∈ S, Measurable (m θ)) :
    Measurable (scaledRademacherSup n S m) :=
  measurable_iSup_abs_mul_sum hSc hm _

theorem measurable_rademacherPenalty (hSc : S.Countable) (hm : ∀ θ ∈ S, Measurable (m θ))
    (x : ℝ) : Measurable (rademacherPenalty n S m B x) :=
  (measurable_const.mul (measurable_iSup_abs_mul_sum hSc hm _)).add measurable_const

omit [MeasurableSpace 𝒳] in
/-- `0 ≤ J ≤ 2B + 3B√(2x/n)` for `n ≥ 1`. -/
theorem abs_rademacherPenalty_le (hn : 0 < n) (hB : 0 ≤ B) (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B)
    (x : ℝ) (ω : (Fin n → 𝒳) × (Fin n → Bool)) :
    |rademacherPenalty n S m B x ω| ≤ 2 * B + 3 * B * √(2 * x / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hterm : ∀ θ : S, |(n : ℝ)⁻¹ * ∑ i, boolSign (ω.2 i) * m θ (ω.1 i)| ≤ B := fun θ => by
    have h := abs_inv_sqrt_mul_sum_le (hmB θ θ.2) ω
    have hinv : (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn'.le]
    rw [hinv, mul_assoc, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs]
    exact h
  have h0 : 0 ≤ ⨆ θ : S, |(n : ℝ)⁻¹ * ∑ i, boolSign (ω.2 i) * m θ (ω.1 i)| :=
    Real.iSup_nonneg fun _ => abs_nonneg _
  have h1 : (⨆ θ : S, |(n : ℝ)⁻¹ * ∑ i, boolSign (ω.2 i) * m θ (ω.1 i)|) ≤ B := by
    rcases isEmpty_or_nonempty S with he | hne
    · simp only [Real.iSup_of_isEmpty]; exact hB
    exact ciSup_le hterm
  rw [rademacherPenalty, abs_of_nonneg (by positivity)]
  linarith

omit [MeasurableSpace 𝒳] in
/-- `√n J = 2 √n ‖ℙₙ°‖_M + 3B√(2x)` for `n ≥ 1`. -/
theorem sqrt_mul_rademacherPenalty (hn : 0 < n) (x : ℝ)
    (ω : (Fin n → 𝒳) × (Fin n → Bool)) :
    √(n : ℝ) * rademacherPenalty n S m B x ω =
      2 * scaledRademacherSup n S m ω + 3 * B * √(2 * x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h1 : √(n : ℝ) * (⨆ θ : S, |(n : ℝ)⁻¹ * ∑ i, boolSign (ω.2 i) * m θ (ω.1 i)|) =
      scaledRademacherSup n S m ω := by
    rw [Real.mul_iSup_of_nonneg hs.le, scaledRademacherSup]
    refine iSup_congr fun θ => ?_
    rw [← abs_of_pos hs, ← abs_mul, ← mul_assoc, abs_of_pos hs]
    congr 2
    rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
  have h2 : √(n : ℝ) * √(2 * x / n) = √(2 * x) := by
    rw [← Real.sqrt_mul hn'.le]; congr 1; field_simp
  rw [rademacherPenalty, mul_add, ← mul_assoc, mul_comm (√(n : ℝ)) 2, mul_assoc, h1,
    show √(n : ℝ) * (3 * B * √(2 * x / n)) = 3 * B * (√(n : ℝ) * √(2 * x / n)) by ring, h2]

end Process

/-! ### Symmetrization -/

section Symmetrization

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- **Symmetrization** in Example 3.5.12 (p. 484, via Lemma 2.3.1):
`E* sup_{θ ∈ S} 𝔾ₙ(−m_θ) ≤ 2 E √n ‖ℙₙ°‖_M` for a countable model `S` with measurable contrasts
bounded by `B`. -/
theorem negContrastSupMean_le_two_mul_integral (hn : 0 < n) {S : Set Θ} (hSc : S.Countable)
    {m : Θ → 𝒳 → ℝ} (hm : ∀ θ ∈ S, Measurable (m θ)) {B : ℝ} (hB : 0 ≤ B)
    (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B) :
    negContrastSupMean P n S m ≤
      2 * ∫ ω, scaledRademacherSup n S m ω
        ∂((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)) := by
  set μ := (Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n) with hμ
  set T := scaledRademacherSup n S m with hT
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hTm : Measurable T := measurable_scaledRademacherSup hSc hm
  have hTi : Integrable T μ :=
    (integrable_const (√(n : ℝ) * B)).mono' hTm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (scaledRademacherSup_nonneg ω)]
        exact scaledRademacherSup_le hB hmB ω)
  have ha : 0 ≤ ∫ ω, T ω ∂μ := integral_nonneg fun ω => scaledRademacherSup_nonneg ω
  have h𝓕m : ∀ f ∈ m '' S, Measurable f := by rintro _ ⟨θ, hθ, rfl⟩; exact hm θ hθ
  have h𝓕i : ∀ f ∈ m '' S, Integrable f P := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact (integrable_const B).mono' (hm θ hθ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hmB θ hθ z)
  -- the symmetrized supremum is dominated by `T/√n`
  have hpt : ∀ ω, symmetrizedSup (m '' S) n ω ≤ ENNReal.ofReal ((√(n : ℝ))⁻¹ * T ω) :=
    fun ω => by
      refine iSup₂_le fun f hf => ?_
      obtain ⟨θ, hθ, rfl⟩ := hf
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv : (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn'.le]
      rw [hinv, mul_assoc, abs_mul, abs_of_pos (inv_pos.2 hs)]
      exact mul_le_mul_of_nonneg_left
        (le_ciSup (bddAbove_scaledRademacherSup hmB ω) ⟨θ, hθ⟩) (inv_pos.2 hs).le
  have hsym : outerLIntegral μ (symmetrizedSup (m '' S) n) ≤
      ENNReal.ofReal ((√(n : ℝ))⁻¹ * ∫ ω, T ω ∂μ) := by
    refine (outerLIntegral_le_lintegral (ENNReal.measurable_ofReal.comp
      (measurable_const.mul hTm)) hpt).trans (le_of_eq ?_)
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hTi.const_mul _)
      (Filter.Eventually.of_forall fun ω => mul_nonneg (inv_pos.2 hs).le
        (scaledRademacherSup_nonneg ω))]
    rfl
  refine negContrastSupMean_le_of_shift hB hmB (hSc.image m) h𝓕m hB
    (by rintro _ ⟨θ, hθ, rfl⟩; exact hmB θ hθ) (fun θ hθ => ⟨m θ, ⟨θ, hθ, rfl⟩, 0, by simp⟩)
    (by positivity) ?_
  calc ∫⁻ y, ENNReal.ofReal (√(n : ℝ)) * empiricalSup P (m '' S) n y
        ∂(Measure.pi fun _ : Fin n => P)
      = ENNReal.ofReal (√(n : ℝ)) * ∫⁻ y, empiricalSup P (m '' S) n y
          ∂(Measure.pi fun _ : Fin n => P) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (√(n : ℝ)) * (2 * outerLIntegral μ (symmetrizedSup (m '' S) n)) :=
        mul_le_mul_right ((lintegral_le_outerLIntegral _ _).trans
          (outerLIntegral_empiricalSup_le P h𝓕m h𝓕i n)) _
    _ ≤ ENNReal.ofReal (√(n : ℝ)) *
          (2 * ENNReal.ofReal ((√(n : ℝ))⁻¹ * ∫ ω, T ω ∂μ)) :=
        mul_le_mul_right (mul_le_mul_right hsym _) _
    _ = ENNReal.ofReal (2 * ∫ ω, T ω ∂μ) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul hs.le]
        congr 1
        field_simp

end Symmetrization

/-! ### The bounded difference inequality for the Rademacher supremum -/

section Concentration

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- The Rademacher supremum as a function of the `n` pairs `(Xᵢ, εᵢ)`. -/
theorem scaledRademacherSup_arrowProdEquivProdArrow (S : Set Θ) (m : Θ → 𝒳 → ℝ)
    (z : Fin n → 𝒳 × Bool) :
    scaledRademacherSup n S m (MeasurableEquiv.arrowProdEquivProdArrow 𝒳 Bool (Fin n) z) =
      ⨆ θ : S, |(√(n : ℝ))⁻¹ * ∑ i, boolSign (z i).2 * m θ (z i).1| := rfl

omit [MeasurableSpace 𝒳] in
/-- Changing one pair `(Xᵢ, εᵢ)` changes `n^{−1/2} ∑ εᵢ g(Xᵢ)` by at most `2B/√n`. -/
theorem hasBoundedDifferences_rademacher {g : 𝒳 → ℝ} {B : ℝ} (hg : ∀ z, |g z| ≤ B) :
    BoundedDifference.HasBoundedDifferences
      (fun z : Fin n → 𝒳 × Bool => (√(n : ℝ))⁻¹ * ∑ i, boolSign (z i).2 * g (z i).1)
      (fun _ => 2 * B / √(n : ℝ)) := by
  intro i z z' h
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    show _ ≤ 2 * B / √(n : ℝ)
    rw [div_eq_inv_mul]
    gcongr
    have h1 : |boolSign (z i).2 * g (z i).1| ≤ B := by
      rw [abs_mul, abs_boolSign, one_mul]; exact hg _
    have h2 : |boolSign (z' i).2 * g (z' i).1| ≤ B := by
      rw [abs_mul, abs_boolSign, one_mul]; exact hg _
    calc |boolSign (z i).2 * g (z i).1 - boolSign (z' i).2 * g (z' i).1|
        ≤ |boolSign (z i).2 * g (z i).1| + |boolSign (z' i).2 * g (z' i).1| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  · intro j _ hj; rw [h j hj]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The bounded difference inequality (Proposition 2.15.3, p. 365) for the Rademacher supremum
(Example 3.5.12, p. 484): for a countable model `S` with measurable contrasts `|m_θ| ≤ B`,
`B > 0`, and `t ≥ 0`, `P(√n ‖ℙₙ°‖_M ≤ E √n ‖ℙₙ°‖_M − B√(2t)) ≤ e^{−t}`. -/
theorem measure_lt_integral_sub_scaledRademacherSup_le (hn : 0 < n) {S : Set Θ}
    (hSc : S.Countable) {m : Θ → 𝒳 → ℝ} (hm : ∀ θ ∈ S, Measurable (m θ)) {B : ℝ} (hB : 0 < B)
    (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
      {ω | scaledRademacherSup n S m ω -
          ∫ ω', scaledRademacherSup n S m ω' ∂((Measure.pi fun _ : Fin n => P).prod
            (rademacherMeasure n)) ≤ -(B * √(2 * t))} ≤ ENNReal.ofReal (exp (-t)) := by
  set μ := (Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n) with hμ
  set Φ := MeasurableEquiv.arrowProdEquivProdArrow 𝒳 Bool (Fin n) with hΦ
  have hΦm : MeasurePreserving Φ (Measure.pi fun _ : Fin n => P.prod boolUniform) μ := by
    rw [hμ, rademacherMeasure_eq_pi]
    exact measurePreserving_arrowProdEquivProdArrow 𝒳 Bool (Fin n) (fun _ => P)
      (fun _ => boolUniform)
  set T := scaledRademacherSup n S m with hT
  have hTm : Measurable T := measurable_scaledRademacherSup hSc hm
  have hT'm : Measurable fun z => T (Φ z) := hTm.comp Φ.measurable
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hbd : BoundedDifference.HasBoundedDifferences (fun z => T (Φ z))
      (fun _ => 2 * B / √(n : ℝ)) := by
    have := hSc.to_subtype
    exact BoundedDifference.hasBoundedDifferences_ciSup (fun _ => by positivity)
      (fun θ => (hasBoundedDifferences_rademacher (hmB θ θ.2)).abs)
      (B := √(n : ℝ) * B) fun θ z => abs_inv_sqrt_mul_sum_le (hmB θ θ.2) (Φ z)
  have hint : ∫ z, T (Φ z) ∂(Measure.pi fun _ : Fin n => P.prod boolUniform) =
      ∫ ω, T ω ∂μ := by
    rw [← hΦm.map_eq, integral_map Φ.measurable.aemeasurable hTm.aestronglyMeasurable]
  have hmc := BoundedDifference.measureReal_sub_integral_le_neg_le
    (fun _ : Fin n => P.prod boolUniform) hT'm hbd (t := B * √(2 * t)) (by positivity)
  have hexp : -2 * (B * √(2 * t)) ^ 2 / ∑ _i : Fin n, (2 * B / √(n : ℝ)) ^ 2 = -t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hn'.le]
    field_simp
  rw [hexp] at hmc
  have hset : MeasurableSet {ω | T ω - ∫ ω', T ω' ∂μ ≤ -(B * √(2 * t))} :=
    measurableSet_le (hTm.sub measurable_const) measurable_const
  rw [← hΦm.measure_preimage hset.nullMeasurableSet, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hmc)
  congr 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq]
  rw [hint]

end Concentration

/-! ### Example 3.5.12 -/

section Penalty

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

/-- **Example 3.5.12** (p. 484): the Rademacher penalty satisfies the condition of Theorem 3.5.11
with `C = 2B`: for a countable model `S` with measurable contrasts `|m_θ| ≤ B`, `B > 0`, `x ≥ 0`
and `ξ > 0`,
`P(√n J < E* sup_S 𝔾ₙ(−m_θ) + B√(2x) − 2B√(2ξ)) ≤ e^{−x−ξ}`, `J = 2‖ℙₙ°‖_M + 3B√(2x/n)`. -/
theorem measure_sqrt_mul_rademacherPenalty_lt_le (hn : 0 < n) {S : Set Θ} (hSc : S.Countable)
    {m : Θ → 𝒳 → ℝ} (hm : ∀ θ ∈ S, Measurable (m θ)) {B : ℝ} (hB : 0 < B)
    (hmB : ∀ θ ∈ S, ∀ z, |m θ z| ≤ B) {x ξ : ℝ} (hx : 0 ≤ x) (hξ : 0 < ξ) :
    ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
      {ω | √(n : ℝ) * rademacherPenalty n S m B x ω <
          negContrastSupMean P n S m + B * √(2 * x) - 2 * B * √(2 * ξ)} ≤
        ENNReal.ofReal (exp (-(x + ξ))) := by
  have he := negContrastSupMean_le_two_mul_integral (P := P) hn hSc hm hB.le hmB
  refine le_trans (measure_mono fun ω hω => ?_)
    (measure_lt_integral_sub_scaledRademacherSup_le (P := P) hn hSc hm hB hmB
      (t := x + ξ) (by linarith))
  simp only [mem_ofPred_eq] at hω ⊢
  rw [sqrt_mul_rademacherPenalty hn x] at hω
  have hsq := sqrt_add_le_sqrt_add_sqrt (by positivity : 0 ≤ 2 * x) (by positivity : 0 ≤ 2 * ξ)
  have : √(2 * (x + ξ)) = √(2 * x + 2 * ξ) := by ring_nf
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hsq hB.le]

/-- **Example 3.5.12** with **Theorem 3.5.11** (pp. 483–484), excess form. On the product of the
sample space and the sign space, let `θ̂` be a penalized selector (slack `ε`) for `ℙₙ m_θ` over
countably many countable models `Θₖ`, with measurable contrasts `|m_θ| ≤ B` (`B > 0`) on the
models, `∑ₖ e^{−xₖ} ≤ 1`, and the Rademacher penalty
`J(k) = 2 ‖ℙₙ°‖_{M_k} + 3B√(2xₖ/n)`. Then for every `k` and `θ ∈ Θₖ`,
`E*(P m_θ̂ − P m_θ − J(k) − ε − 𝔾ₙ m_θ/√n)⁺ ≤ 3√(2π) B/√n`. -/
theorem structural_risk_minimization_rademacher [Countable K] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable)
    (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) {B : ℝ} (hB : 0 < B)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B) {x : K → ℝ}
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (ε : (Fin n → 𝒳) × (Fin n → Bool) → ℝ) (kh : (Fin n → 𝒳) × (Fin n → Bool) → K)
    (θh : (Fin n → 𝒳) × (Fin n → Bool) → Θ)
    (hsel : ∀ ω, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (ω.1 i))
      (fun k => rademacherPenalty n (Θk k) m B (x k) ω) (ε ω) (kh ω) (θh ω))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
      (fun ω => ENNReal.ofReal (∫ z, m (θh ω) z ∂P - (∫ z, m θ z ∂P +
        rademacherPenalty n (Θk k) m B (x k) ω + ε ω + empProc P (m θ) ω.1 / √n))) ≤
      ENNReal.ofReal (√(2 * π) * (3 * B) / √n) := by
  set μ := (Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n) with hμ
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h := srm_outerLIntegral (μ := μ) Θk (fun θ => ∫ z, m θ z ∂P)
    (fun ω θ => empProc P (m θ) ω.1) hs (fun ω k => rademacherPenalty n (Θk k) m B (x k) ω) ε
    kh θh (fun ω => (hsel ω).congr fun k' θ' _ => mean_eq_integral_add_empProc hn (m θ') ω.1)
    hx (fun k => negContrastSupMean P n (Θk k) m) hB.le (C := 2 * B) (by linarith)
    (fun k ξ hξ => ?_) (fun k ξ hξ => measure_sqrt_mul_rademacherPenalty_lt_le hn (hΘc k) (hm k)
      hB (hmB k) (nonneg_of_tsum_exp_neg_le_one hx k) hξ) hθ
  · rwa [show B + 2 * B = 3 * B by ring] at h
  -- the concentration step depends on the sample only
  have hfst : μ.map Prod.fst = Measure.pi fun _ : Fin n => P := by
    rw [hμ, Measure.map_fst_prod, measure_univ, one_smul]
  calc μ {ω | ∃ θ ∈ Θk k, negContrastSupMean P n (Θk k) m + B * √(2 * x k + 2 * ξ) <
        -empProc P (m θ) ω.1}
      = μ (Prod.fst ⁻¹' {y | ∃ θ ∈ Θk k, negContrastSupMean P n (Θk k) m +
          B * √(2 * x k + 2 * ξ) < -empProc P (m θ) y}) := rfl
    _ ≤ μ.map Prod.fst {y | ∃ θ ∈ Θk k, negContrastSupMean P n (Θk k) m +
          B * √(2 * x k + 2 * ξ) < -empProc P (m θ) y} :=
        Measure.le_map_apply measurable_fst.aemeasurable _
    _ ≤ _ := by
        rw [hfst]
        exact srm_conc_countable (Θk k) (hΘc k) (hm k) hB.le (hmB k)
          (by linarith [nonneg_of_tsum_exp_neg_le_one hx k])

/-- **Example 3.5.12** with **Theorem 3.5.11** (pp. 483–484), the displayed form: under the
hypotheses of `structural_risk_minimization_rademacher`, with a measurable integrable slack `ε`,
for every `θ₀`, `k` and `θ ∈ Θₖ`,
`E* P(m_θ̂ − m_θ₀) ≤ P(m_θ − m_θ₀) + E J(k) + E ε + 3√(2π) B/√n`, where
`E J(k) = 2 E‖ℙₙ°‖_{M_k} + 3B√(2xₖ/n)`. -/
theorem structural_risk_minimization_rademacher_expectation [Countable K] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (Θk : K → Set Θ) (hΘc : ∀ k, (Θk k).Countable)
    (m : Θ → 𝒳 → ℝ) (hm : ∀ k, ∀ θ ∈ Θk k, Measurable (m θ)) {B : ℝ} (hB : 0 < B)
    (hmB : ∀ k, ∀ θ ∈ Θk k, ∀ z, |m θ z| ≤ B) {x : K → ℝ}
    (hx : ∑' k, ENNReal.ofReal (exp (-x k)) ≤ 1)
    (ε : (Fin n → 𝒳) × (Fin n → Bool) → ℝ) (kh : (Fin n → 𝒳) × (Fin n → Bool) → K)
    (θh : (Fin n → 𝒳) × (Fin n → Bool) → Θ)
    (hsel : ∀ ω, IsPenalizedSelector Θk (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (ω.1 i))
      (fun k => rademacherPenalty n (Θk k) m B (x k) ω) (ε ω) (kh ω) (θh ω))
    (hεm : Measurable ε)
    (hεi : Integrable ε ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)))
    {k : K} {θ : Θ} (hθ : θ ∈ Θk k) (θ₀ : Θ) :
    outerExp ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        (fun ω => ∫ z, m (θh ω) z ∂P - ∫ z, m θ₀ z ∂P) ≤
      ∫ z, m θ z ∂P - ∫ z, m θ₀ z ∂P +
        ∫ ω, rademacherPenalty n (Θk k) m B (x k) ω
          ∂((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)) +
        ∫ ω, ε ω ∂((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)) +
        √(2 * π) * (3 * B) / √n := by
  set μ := (Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n) with hμ
  have hX : IsBoundedMap fun ω => ∫ z, m (θh ω) z ∂P :=
    ⟨B, fun ω => abs_integral_le_of_forall_abs_le (hmB _ _ (hsel ω).mem)⟩
  have hmθ := hm k θ hθ
  have hmi : Integrable (m θ) P :=
    (integrable_const B).mono' hmθ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hmB k θ hθ z)
  have hJm := measurable_rademacherPenalty (n := n) (B := B) (hΘc k) (hm k) (x k)
  have hJi : Integrable (rademacherPenalty n (Θk k) m B (x k)) μ :=
    (integrable_const (2 * B + 3 * B * √(2 * x k / n))).mono' hJm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_rademacherPenalty_le hn hB.le (hmB k) (x k) ω)
  have hEm : Measurable fun ω : (Fin n → 𝒳) × (Fin n → Bool) => empProc P (m θ) ω.1 :=
    (measurable_empProc_sample hmθ).comp measurable_fst
  have hEi : Integrable (fun ω : (Fin n → 𝒳) × (Fin n → Bool) => empProc P (m θ) ω.1) μ := by
    refine (integrable_const (√n * (2 * B))).mono' hEm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact BoundedDifference.abs_empProc_le hmθ (fun z z' => by
      have := abs_le.1 (hmB k θ hθ z); have := abs_le.1 (hmB k θ hθ z'); linarith) ω.1
  have hE0 : ∫ ω, empProc P (m θ) ω.1 ∂μ = 0 := by
    have hfst : μ.map Prod.fst = Measure.pi fun _ : Fin n => P := by
      rw [hμ, Measure.map_fst_prod, measure_univ, one_smul]
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_empProc_sample hmθ).aestronglyMeasurable, hfst, integral_empProc hmi]
  set Y : (Fin n → 𝒳) × (Fin n → Bool) → ℝ := fun ω => ∫ z, m θ z ∂P +
    rademacherPenalty n (Θk k) m B (x k) ω + ε ω + empProc P (m θ) ω.1 / √n with hY
  have hYm : Measurable Y :=
    ((measurable_const.add hJm).add hεm).add (hEm.div_const _)
  have h1 : Integrable (fun ω => ∫ z, m θ z ∂P + rademacherPenalty n (Θk k) m B (x k) ω) μ :=
    (integrable_const _).add hJi
  have h2 : Integrable (fun ω => ∫ z, m θ z ∂P + rademacherPenalty n (Θk k) m B (x k) ω +
      ε ω) μ := h1.add hεi
  have h3 : Integrable (fun ω : (Fin n → 𝒳) × (Fin n → Bool) =>
      empProc P (m θ) ω.1 / √n) μ := hEi.div_const _
  have hYi : Integrable Y μ := h2.add h3
  have hYint : ∫ ω, Y ω ∂μ = ∫ z, m θ z ∂P + ∫ ω, rademacherPenalty n (Θk k) m B (x k) ω ∂μ +
      ∫ ω, ε ω ∂μ := by
    rw [hY, integral_add h2 h3, integral_add h1 hεi, integral_add (integrable_const _) hJi,
      integral_div, hE0]
    simp
  have hc : 0 ≤ √(2 * π) * (3 * B) / √n := by positivity
  have h := outerExp_le_integral_add_of_outerLIntegral_le hX hYm hYi hc
    (structural_risk_minimization_rademacher P hn Θk hΘc m hm hB hmB hx ε kh θh hsel hθ)
  have hsub : outerExp μ (fun ω => ∫ z, m (θh ω) z ∂P - ∫ z, m θ₀ z ∂P) =
      outerExp μ (fun ω => ∫ z, m (θh ω) z ∂P) - ∫ z, m θ₀ z ∂P := by
    simp_rw [sub_eq_add_neg]
    exact outerExp_add_const hX _
  rw [hsub]
  rw [hYint] at h
  linarith

end Penalty

/-! ### Non-vacuity -/

/-- Non-vacuity of `structural_risk_minimization_rademacher_expectation`: under any law `P` on
`ℝ` and for every `n ≥ 1`, the threshold classifier choosing between `θ = 0` and `θ = 1` by
minimizing `ℙₙ(1_{(−∞, θ]} − 1/2)` (one model, `x = 0`, the Rademacher penalty) has
`E* P(m_θ̂ − m_0) ≤ E J + 3√(2π)/(2√n)`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    let m : ℝ → ℝ → ℝ := fun θ z => (Iic θ).indicator 1 z - 1 / 2
    let θh : (Fin n → ℝ) × (Fin n → Bool) → ℝ := fun ω =>
      if (n : ℝ)⁻¹ * ∑ i, m 0 (ω.1 i) ≤ (n : ℝ)⁻¹ * ∑ i, m 1 (ω.1 i) then 0 else 1
    outerExp ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        (fun ω => ∫ z, m (θh ω) z ∂P - ∫ z, m 0 z ∂P) ≤
      ∫ ω, rademacherPenalty n ({0, 1} : Set ℝ) m (1 / 2) 0 ω
          ∂((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)) +
        √(2 * π) * (3 * (1 / 2)) / √n := by
  intro m θh
  have hmB : ∀ θ z, |m θ z| ≤ 1 / 2 := fun θ z => by
    by_cases h : z ∈ Iic θ <;> norm_num [m, h, abs_of_nonneg, abs_of_nonpos]
  have h := structural_risk_minimization_rademacher_expectation (K := Unit) (Θ := ℝ) P hn
    (fun _ => {0, 1}) (fun _ => (countable_singleton 1).insert 0) m
    (fun _ θ _ => (measurable_const.indicator measurableSet_Iic).sub measurable_const)
    (by norm_num) (fun _ θ _ z => hmB θ z) (x := fun _ => 0) (by simp) (fun _ => 0) (fun _ => ())
    θh (fun ω => ?_) measurable_const (integrable_const _) (k := ()) (θ := 0) (by simp) 0
  · simpa using h
  refine ⟨?_, fun _ θ hθ => ?_⟩
  · simp only [θh]; split_ifs <;> simp
  · simp only [mem_insert_iff, mem_singleton_iff] at hθ
    simp only [θh, add_zero]
    split_ifs with hle
    · rcases hθ with rfl | rfl
      · exact le_rfl
      · simpa using hle
    · rcases hθ with rfl | rfl
      · have := le_of_lt (not_le.1 hle); simpa using this
      · exact le_rfl

end EmpiricalProcess.ModelSelectionRademacher
