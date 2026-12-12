/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MaximumLikelihood.HellingerBounds

/-!
# Maximum likelihood: the finite-sample peeling bound

The non-asymptotic core of the rate theory of maximum likelihood (van der Vaart and Wellner
2023, §3.4.4, Theorem 3.4.12, p. 443, proved there through Theorem 3.4.1), in a form that holds
for one sample size `n`, one model `S`, one rate `a > 0` and an arbitrary estimator.

**Theorem** (`measure_hdist_gt_le`). Let `X₀, X₁, …` be i.i.d. with law `P₀ = p₀ · μ`, let `S` be
a set of probability densities, `p̂ : Ω → S` an arbitrary (possibly nonmeasurable) map, and let
`Z : Ω → [0, ∞]`, `G ⊆ Ω` be such that almost surely, off `G` and where `Z < ∞`,
`ℙₙ m_{p̂} ≥ −Z` (`m_p = log((p₀ + p)/(2p₀))`). Then for every `k`,
`Pr*{h(p₀, p̂) > 2^{k/2} a} ≤ Pr*{Z > 2^k a²/32} + Pr*(G) + 7680 (Tₖ + Tₖ²)`,
`Tₖ = Σ_{j ≥ k, s_j < √2} J̃_[](√2 s_j, Aⱼ, h)/(√n s_j²)`, `s_j = 2^{j/2} a`,
`Aⱼ = {p ∈ S : s_j < h(p₀, p) ≤ √2 s_j}`.

The maximal inequality is the package's proof of van der Vaart and Wellner's
Theorem 2.14.18′ with constant `80` (`outerLIntegral_sample_empProcSup_le`); it is not a
hypothesis. The constant `7680 = 32 · 3 · 80` and the annular normalization are the library's
own. No measurability of `p̂`, `Z` or `G` is assumed; probabilities are outer probabilities.

The file also contains the calculus of `OuterBigO` and Chebyshev's bound for i.i.d. sample means.
-/

namespace EmpiricalProcess.MaximumLikelihood

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Outer Markov -/

/-- Outer Markov: `t Pr*{Z ≥ t} ≤ E* Z`. -/
theorem mul_measure_ge_le_outerLIntegral {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    (Z : Ω → ℝ≥0∞) (t : ℝ≥0∞) : t * Pr {ω | t ≤ Z ω} ≤ outerLIntegral Pr Z :=
  le_iInf₂ fun _ hg ↦ le_iInf fun hZg ↦
    (mul_le_mul_of_nonneg_left (measure_mono fun _ hω ↦ le_trans hω (hZg _)) zero_le).trans
      (mul_meas_ge_le_lintegral₀ hg.aemeasurable t)

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The annular maximal bound -/

/-- **Annular maximal bound.** For the transformed class of the annulus `A` of radius `s > 0`,
`Pr*{‖𝔾ₙ‖_{m(A)} ≥ √n s²/32} ≤ 7680 (u + u²)` with `u = K/(√n s²)`, `K` the annular entropy.
Theorem 2.14.18′ (p. 339) is applied with Bernstein radius `3√2 s`
(`bernsteinFun_mixLog_le`) and the entropy transfer `bBracketingIntegral_mixLogClass_le`. -/
theorem measure_annulus_empProcSup_le {μ : Measure 𝒳} {p₀ : 𝒳 → ℝ≥0}
    (hp₀ : IsProbDensity μ p₀) {S : Set (𝒳 → ℝ≥0)} (hS : ∀ p ∈ S, IsProbDensity μ p)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X Pr)
    (hlaw : ∀ i, Pr.map (X i) = law μ p₀) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    Pr {ω | ENNReal.ofReal (32⁻¹ * (Real.sqrt n * s ^ 2)) ≤
        empProcSup (law μ p₀) (mixLogClass p₀ (annulus μ p₀ S s)) fun i : Fin n ↦ X i ω} ≤
      7680 * (annulusEntropy μ p₀ S s / ENNReal.ofReal (Real.sqrt n * s ^ 2) +
        (annulusEntropy μ p₀ S s / ENNReal.ofReal (Real.sqrt n * s ^ 2)) ^ 2) := by
  classical
  have : IsProbabilityMeasure (law μ p₀) := isProbabilityMeasure_law hp₀
  set P₀ := law μ p₀
  set A := annulus μ p₀ S s with hA
  set M := mixLogClass p₀ A with hM
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hα0 : 0 < Real.sqrt n * s ^ 2 := by positivity
  set α := ENNReal.ofReal (Real.sqrt n * s ^ 2) with hαdef
  have hα : α ≠ 0 := by rw [hαdef]; exact (ENNReal.ofReal_pos.mpr hα0).ne'
  have hαt : α ≠ ⊤ := ENNReal.ofReal_ne_top
  set t := ENNReal.ofReal (32⁻¹ * (Real.sqrt n * s ^ 2)) with htdef
  have ht : t = ENNReal.ofReal 32⁻¹ * α := by
    rw [htdef, hαdef, ENNReal.ofReal_mul (by norm_num)]
  have htpos : 0 < t := ENNReal.ofReal_pos.mpr (by positivity)
  by_cases hAe : A = ∅
  · have : {ω | t ≤ empProcSup P₀ M fun i : Fin n ↦ X i ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have : (empProcSup P₀ M fun i : Fin n ↦ X i ω) = 0 := by
        simp [empProcSup, hM, mixLogClass, hAe]
      rw [this]; exact htpos
    rw [this, measure_empty]; exact zero_le
  set K := annulusEntropy μ p₀ S s with hKdef
  have hKeq : K = hBracketingIntegral μ (Real.sqrt 2 * s) A := by
    rw [hKdef, annulusEntropy, ite_eq_right_iff.mpr (absurd · hAe)]
  set u := K / α with hudef
  have hKu : K = u * α := (ENNReal.div_mul_cancel hα hαt).symm
  set r := Real.sqrt 2 * s with hr
  have hr0 : 0 < r := by positivity
  have hclass : ∀ f ∈ M, Measurable f ∧ bernsteinFun P₀ f ≤ ENNReal.ofReal (3 * r) := by
    rintro f ⟨p, hpA, rfl⟩
    have hp := hS p hpA.1
    refine ⟨measurable_mixLog hp₀.measurable hp.measurable, ?_⟩
    calc bernsteinFun P₀ (mixLog p₀ p) ≤ 3 * hdist μ p₀ p :=
          bernsteinFun_mixLog_le hp₀.measurable hp.measurable
      _ ≤ 3 * ENNReal.ofReal r := by gcongr; exact hpA.2.2
      _ = ENNReal.ofReal (3 * r) := by
        rw [ENNReal.ofReal_mul (p := (3 : ℝ)) (q := r) (by norm_num), ENNReal.ofReal_ofNat]
  have hmax := outerLIntegral_sample_empProcSup_le hX hind hlaw M (n := n) hn
    (by positivity : (0 : ℝ) < 3 * r) hclass
  have hJ : bBracketingIntegral P₀ (3 * r) M ≤ 3 * K := by
    rw [hKeq]; exact bBracketingIntegral_mixLogClass_le hp₀ A r
  have hden : ENNReal.ofReal ((3 * r) ^ 2 * Real.sqrt n) = 18 * α := by
    rw [hαdef, show (18 : ℝ≥0∞) = ENNReal.ofReal 18 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [hr, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hfrac : bBracketingIntegral P₀ (3 * r) M /
      ENNReal.ofReal ((3 * r) ^ 2 * Real.sqrt n) ≤ u := by
    rw [hden]
    calc bBracketingIntegral P₀ (3 * r) M / (18 * α) ≤ 3 * K / (18 * α) := by gcongr
      _ ≤ 3 * K / (3 * α) := by gcongr; norm_num
      _ = u := by rw [hudef, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  have houter : outerLIntegral Pr (fun ω ↦ empProcSup P₀ M fun i : Fin n ↦ X i ω) ≤
      3 * 80 * (u + u ^ 2) * α := by
    calc _ ≤ ((80 : ℝ≥0) : ℝ≥0∞) * bBracketingIntegral P₀ (3 * r) M *
          (1 + bBracketingIntegral P₀ (3 * r) M /
            ENNReal.ofReal ((3 * r) ^ 2 * Real.sqrt n)) := hmax
      _ ≤ ((80 : ℝ≥0) : ℝ≥0∞) * (3 * K) * (1 + u) := by gcongr
      _ = 3 * 80 * (u + u ^ 2) * α := by rw [hKu]; push_cast; ring
  have hmarkov := (mul_measure_ge_le_outerLIntegral Pr
    (fun ω ↦ empProcSup P₀ M fun i : Fin n ↦ X i ω) t).trans houter
  set Q := Pr {ω | t ≤ empProcSup P₀ M fun i : Fin n ↦ X i ω}
  have hQ : ENNReal.ofReal 32⁻¹ * Q ≤ 3 * 80 * (u + u ^ 2) := by
    rw [ht, mul_comm (ENNReal.ofReal 32⁻¹) α, mul_assoc] at hmarkov
    rw [mul_comm _ α] at hmarkov
    exact (ENNReal.mul_le_mul_iff_right hα hαt).mp hmarkov
  have h32 : (32 : ℝ≥0∞) * ENNReal.ofReal 32⁻¹ = 1 := by
    rw [show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc Q = 32 * (ENNReal.ofReal 32⁻¹ * Q) := by rw [← mul_assoc, h32, one_mul]
    _ ≤ 32 * (3 * 80 * (u + u ^ 2)) := by gcongr
    _ = 7680 * (u + u ^ 2) := by ring

/-! ### The finite-sample peeling bound -/

/-- **Finite-sample peeling bound** for maximum likelihood type estimators (see the module
docstring). This is the non-asymptotic content of van der Vaart and Wellner (2023),
Theorem 3.4.12 (p. 443), generalized: one sample size, an arbitrary model `S` of probability
densities, an arbitrary rate `a > 0`, an arbitrary estimator `p̂ ∈ S`, and an arbitrary
comparator `Z` with exceptional event `G` in the basic inequality `ℙₙ m_{p̂} ≥ −Z`. The entropy
enters only through the annular shell sum `shellSum`. -/
theorem measure_hdist_gt_le {μ : Measure 𝒳} {p₀ : 𝒳 → ℝ≥0} (hp₀ : IsProbDensity μ p₀)
    {S : Set (𝒳 → ℝ≥0)} (hS : ∀ p ∈ S, IsProbDensity μ p)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X Pr)
    (hlaw : ∀ i, Pr.map (X i) = law μ p₀) {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (phat : Ω → 𝒳 → ℝ≥0) (hphat : ∀ ω, phat ω ∈ S) (Z : Ω → ℝ≥0∞) (G : Set Ω)
    (hlow : ∀ᵐ ω ∂Pr, ω ∉ G → Z ω ≠ ⊤ →
      -(Z ω).toReal ≤ sampleMean X n (mixLog p₀ (phat ω)) ω) (k : ℕ) :
    Pr {ω | ENNReal.ofReal (shellScale a k) < hdist μ p₀ (phat ω)} ≤
      Pr {ω | ENNReal.ofReal (32⁻¹ * 2 ^ k * a ^ 2) < Z ω} + Pr G +
        7680 * (shellSum μ p₀ S n a k + shellSum μ p₀ S n a k ^ 2) := by
  classical
  have : IsProbabilityMeasure (law μ p₀) := isProbabilityMeasure_law hp₀
  set cond : ℕ → Prop := fun j ↦ k ≤ j ∧ shellScale a j < Real.sqrt 2 with hcond
  set E : ℕ → Set Ω := fun j ↦ {ω | ENNReal.ofReal (32⁻¹ * (Real.sqrt n * shellScale a j ^ 2)) ≤
      empProcSup (law μ p₀) (mixLogClass p₀ (annulus μ p₀ S (shellScale a j)))
        fun i : Fin n ↦ X i ω} with hE
  set E' : ℕ → Set Ω := fun j ↦ if cond j then E j else ∅ with hE'
  set B := {ω | ENNReal.ofReal (32⁻¹ * 2 ^ k * a ^ 2) < Z ω} with hB
  set Gb := {ω | ¬ (ω ∉ G → Z ω ≠ ⊤ →
      -(Z ω).toReal ≤ sampleMean X n (mixLog p₀ (phat ω)) ω)} with hGb
  have hGbnull : Pr Gb = 0 := ae_iff.mp hlow
  have hsub : {ω | ENNReal.ofReal (shellScale a k) < hdist μ p₀ (phat ω)} ⊆
      B ∪ G ∪ Gb ∪ ⋃ j, E' j := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_cases hωB : ω ∈ B
    · exact Or.inl (Or.inl (Or.inl hωB))
    by_cases hωG : ω ∈ G
    · exact Or.inl (Or.inl (Or.inr hωG))
    by_cases hωGb : ω ∈ Gb
    · exact Or.inl (Or.inr hωGb)
    refine Or.inr (mem_iUnion.mpr ?_)
    simp only [hB, mem_ofPred_eq, not_lt] at hωB
    simp only [hGb, mem_ofPred_eq, not_not] at hωGb
    have hZfin : Z ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hωB
    have hZle : (Z ω).toReal ≤ 32⁻¹ * 2 ^ k * a ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hωB
    have hlowerS := hωGb hωG hZfin
    have hp := hS _ (hphat ω)
    obtain ⟨j, hkj, hsj, hlo, hup⟩ := exists_shell ha hω (hdist_le_sqrt_two μ hp₀ hp)
    refine ⟨j, ?_⟩
    simp only [hE', hcond, hkj, hsj, and_self, ite_true]
    have hmem : phat ω ∈ annulus μ p₀ S (shellScale a j) := ⟨hphat ω, hlo, hup⟩
    obtain ⟨-, hcurv⟩ := integral_mixLog_le hp₀ hp
    have hHfin := hellingerFunSq_ne_top μ hp₀ hp
    have hH : shellScale a j ^ 2 < (hellingerFunSq μ p₀ (phat ω)).toReal := by
      have hs0 : 0 ≤ shellScale a j := (shellScale_pos ha j).le
      have h2 : ENNReal.ofReal (shellScale a j) ^ (2 : ℝ) <
          (hellingerFunSq μ p₀ (phat ω) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_lt_rpow hlo (by norm_num)
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hs0 (by norm_num), Real.rpow_two] at h2
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hHfin).mp h2
    rw [shellScale_sq] at hH
    have h2kj : (2 : ℝ) ^ k ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hkj
    have hgap : 32⁻¹ * (2 ^ j * a ^ 2) ≤
        sampleMean X n (mixLog p₀ (phat ω)) ω - ∫ x, mixLog p₀ (phat ω) x ∂(law μ p₀) := by
      have : 32⁻¹ * 2 ^ k * a ^ 2 ≤ 32⁻¹ * 2 ^ j * a ^ 2 := by gcongr
      nlinarith
    have hsqn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    simp only [hE, mem_ofPred_eq]
    rw [shellScale_sq]
    refine le_trans ?_ (le_iSup₂_of_le (mixLog p₀ (phat ω)) ⟨phat ω, hmem, rfl⟩ le_rfl)
    refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans' ?_)
    rw [empProc_eq_sqrt_mul]
    change 32⁻¹ * (Real.sqrt n * (2 ^ j * a ^ 2)) ≤
      Real.sqrt n * (sampleMean X n (mixLog p₀ (phat ω)) ω -
        ∫ y, mixLog p₀ (phat ω) y ∂(law μ p₀))
    nlinarith
  have hU : Pr (⋃ j, E' j) ≤
      7680 * (shellSum μ p₀ S n a k + shellSum μ p₀ S n a k ^ 2) := by
    set v : ℕ → ℝ≥0∞ := fun j ↦ if cond j then shellTerm μ p₀ S n a j else 0 with hv
    have hT : shellSum μ p₀ S n a k = ∑' j, v j := rfl
    have hEj : ∀ j, Pr (E' j) ≤ 7680 * (v j + v j ^ 2) := by
      intro j
      simp only [hE', hv]
      split_ifs with hc
      · exact measure_annulus_empProcSup_le hp₀ hS hX hind hlaw hn (shellScale_pos ha j)
      · simp
    calc Pr (⋃ j, E' j) ≤ ∑' j, Pr (E' j) := measure_iUnion_le _
      _ ≤ ∑' j, 7680 * (v j + v j ^ 2) := ENNReal.tsum_le_tsum hEj
      _ = 7680 * ((∑' j, v j) + ∑' j, v j ^ 2) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ 7680 * ((∑' j, v j) + (∑' j, v j) ^ 2) := by
          gcongr; exact tsum_sq_le_sq_tsum v
      _ = _ := by rw [hT]
  calc _ ≤ Pr (B ∪ G ∪ Gb ∪ ⋃ j, E' j) := measure_mono hsub
    _ ≤ Pr B + Pr G + Pr Gb + Pr (⋃ j, E' j) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ Pr B + Pr G + 0 + 7680 * (shellSum μ p₀ S n a k + shellSum μ p₀ S n a k ^ 2) := by
        rw [hGbnull]; gcongr
    _ = _ := by rw [add_zero]

/-! ### The calculus of `OuterBigO` -/

section OuterBigO

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {Z Z' : ℕ → Ω → ℝ≥0∞}
  {b b' : ℕ → ℝ}

/-- Eventual pointwise domination transfers `OuterBigO`. -/
theorem OuterBigO.mono (h : OuterBigO Pr Z' b) (hle : ∃ N, ∀ n ≥ N, ∀ ω, Z n ω ≤ Z' n ω) :
    OuterBigO Pr Z b := by
  intro ε hε
  obtain ⟨K, hK, N, hN⟩ := h ε hε
  obtain ⟨N', hN'⟩ := hle
  refine ⟨K, hK, max N N', fun n hn ↦ ?_⟩
  refine (measure_mono fun ω hω ↦ ?_).trans (hN n (le_of_max_le_left hn))
  exact lt_of_lt_of_le hω (hN' n (le_of_max_le_right hn) ω)

/-- A larger rate, eventually, preserves `OuterBigO`. -/
theorem OuterBigO.rate_mono (h : OuterBigO Pr Z b) (hb : ∃ N, ∀ n ≥ N, b n ≤ b' n) :
    OuterBigO Pr Z b' := by
  intro ε hε
  obtain ⟨K, hK, N, hN⟩ := h ε hε
  obtain ⟨N', hN'⟩ := hb
  refine ⟨K, hK, max N N', fun n hn ↦ (measure_mono fun ω hω ↦ ?_).trans
    (hN n (le_of_max_le_left hn))⟩
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hN' n (le_of_max_le_right hn)) hK.le)) hω

/-- A deterministic bound `Zₙ ≤ c bₙ` gives `OuterBigO`. -/
theorem OuterBigO.of_le (hb : ∀ n, 0 ≤ b n) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∃ N, ∀ n ≥ N, ∀ ω, Z n ω ≤ ENNReal.ofReal (c * b n)) : OuterBigO Pr Z b := by
  intro ε hε
  obtain ⟨N, hN⟩ := hle
  refine ⟨c + 1, by linarith, N, fun n hn ↦ ?_⟩
  have : {ω | ENNReal.ofReal ((c + 1) * b n) < Z n ω} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (hN n hn ω).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (hb n)))
  rw [this, measure_empty]
  exact zero_le

/-- Sums of `O*_P(bₙ)` terms are `O*_P(bₙ)`. -/
theorem OuterBigO.add (h₁ : OuterBigO Pr Z b) (h₂ : OuterBigO Pr Z' b) (hb : ∀ n, 0 ≤ b n) :
    OuterBigO Pr (Z + Z') b := by
  intro ε hε
  obtain ⟨K₁, hK₁, N₁, hN₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨K₂, hK₂, N₂, hN₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨K₁ + K₂, by linarith, max N₁ N₂, fun n hn ↦ ?_⟩
  have hsub : {ω | ENNReal.ofReal ((K₁ + K₂) * b n) < (Z + Z') n ω} ⊆
      {ω | ENNReal.ofReal (K₁ * b n) < Z n ω} ∪ {ω | ENNReal.ofReal (K₂ * b n) < Z' n ω} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    simp only [mem_ofPred_eq, Pi.add_apply] at hω
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg hK₁.le (hb n)) (mul_nonneg hK₂.le (hb n))] at hω
    exact absurd (add_le_add hcon.1 hcon.2) (not_le.mpr hω)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      add_le_add (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-- Constant multiples of `O*_P(bₙ)` terms are `O*_P(bₙ)`. -/
theorem OuterBigO.const_mul (h : OuterBigO Pr Z b) (c : ℝ≥0) :
    OuterBigO Pr (fun n ω ↦ (c : ℝ≥0∞) * Z n ω) b := by
  intro ε hε
  obtain ⟨K, hK, N, hN⟩ := h ε hε
  refine ⟨(c + 1) * K, by positivity, N, fun n hn ↦
    (measure_mono fun ω hω ↦ ?_).trans (hN n hn)⟩
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  rw [not_lt] at hcon
  have : (c : ℝ≥0∞) * Z n ω ≤ ENNReal.ofReal ((c + 1) * K * b n) := by
    calc (c : ℝ≥0∞) * Z n ω ≤ ENNReal.ofReal (c + 1) * ENNReal.ofReal (K * b n) := by
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by simp)
      _ = ENNReal.ofReal ((c + 1) * K * b n) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact absurd hω (not_lt.mpr this)

/-- **Bridge to the package's encoding.** If `Zₙ` is finite and `bₙ > 0` eventually,
`OuterBigO Pr Z b` gives `Zₙ / bₙ = O*_P(1)` in the sense of `MEstimators.BoundedOuterProb`. -/
theorem OuterBigO.boundedOuterProb (h : OuterBigO Pr Z b) (hfin : ∀ n ω, Z n ω ≠ ⊤)
    (hb : ∃ N, ∀ n ≥ N, 0 < b n) :
    MEstimators.BoundedOuterProb (fun _ : ℕ ↦ Pr) fun n ω ↦ (Z n ω).toReal / b n := by
  intro ε hε
  obtain ⟨K, hK, N, hN⟩ := h ε hε
  obtain ⟨N', hN'⟩ := hb
  refine ⟨K, Filter.eventually_atTop.2 ⟨max N N', fun n hn ↦ ?_⟩⟩
  refine (measure_mono fun ω hω ↦ ?_).trans (hN n (le_of_max_le_left hn))
  have hbn := hN' n (le_of_max_le_right hn)
  simp only [mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hbn.le), lt_div_iff₀ hbn] at hω
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hfin n ω)).2 hω

end OuterBigO

/-! ### Chebyshev for i.i.d. sample means -/

section Chebyshev

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ℕ → Ω → 𝒳}

theorem variance_sampleMean_le [IsProbabilityMeasure Pr] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X Pr)
    (hlaw : ∀ i, Pr.map (X i) = P) {f : 𝒳 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 P)
    {n : ℕ} (hn : 1 ≤ n) :
    MemLp (sampleMean X n f) 2 Pr ∧ Pr[sampleMean X n f] = ∫ x, f x ∂P ∧
      variance (sampleMean X n f) Pr ≤ (n : ℝ)⁻¹ * ∫ x, f x ^ 2 ∂P := by
  set g : Fin n → Ω → ℝ := fun i ↦ f ∘ X i with hg
  have hmem : ∀ i, MemLp (g i) 2 Pr := fun i ↦
    (memLp_map_measure_iff hfm.aestronglyMeasurable (hX i).aemeasurable).mp
      (by rw [hlaw i]; exact hf)
  have hint : ∀ i, ∫ ω, g i ω ∂Pr = ∫ x, f x ∂P := fun i ↦ by
    rw [← hlaw i, integral_map (hX i).aemeasurable hfm.aestronglyMeasurable]; rfl
  have hvar : ∀ i, variance (g i) Pr = variance f P := fun i ↦ by
    rw [← hlaw i, variance_map hfm.aemeasurable (hX i).aemeasurable]
  have hfun : sampleMean X n f = fun ω ↦ (n : ℝ)⁻¹ * (∑ i, g i) ω := by
    ext ω; simp [sampleMean, g, Finset.sum_apply]
  have hsum : MemLp (∑ i, g i) 2 Pr := memLp_finsetSum' _ fun i _ ↦ hmem i
  have hindn : iIndepFun g Pr :=
    (hind.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective).comp (fun _ ↦ f) fun _ ↦ hfm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]; exact hsum.const_mul _
  · rw [hfun, integral_const_mul]
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hmem i).integrable one_le_two]
    simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [hfun, variance_const_mul,
      IndepFun.variance_sum (X := g) (s := Finset.univ) (fun i _ ↦ hmem i)
        (fun i _ j _ hij ↦ hindn.indepFun hij)]
    simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle : variance f P ≤ ∫ x, f x ^ 2 ∂P := by
      simpa using variance_le_expectation_sq hfm.aestronglyMeasurable (μ := P)
    calc (n : ℝ)⁻¹ ^ 2 * (n * variance f P) = (n : ℝ)⁻¹ * variance f P := by field_simp
      _ ≤ (n : ℝ)⁻¹ * ∫ x, f x ^ 2 ∂P := by gcongr

/-- Chebyshev for i.i.d. sample means: if `P fₙ² ≤ C n bₙ²` eventually, then
`ℙₙ fₙ − P fₙ = O*_P(bₙ)`. A zero rate is allowed. -/
theorem outerBigO_sampleMean [IsProbabilityMeasure Pr] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X Pr) (hlaw : ∀ i, Pr.map (X i) = P)
    {f : ℕ → 𝒳 → ℝ} (hfm : ∀ n, Measurable (f n)) (hf : ∀ n, MemLp (f n) 2 P)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∃ N, ∀ n ≥ N, ∫ x, f n x ^ 2 ∂P ≤ C * n * b n ^ 2) :
    OuterBigO Pr (fun n ω ↦ ENNReal.ofReal |sampleMean X n (f n) ω - ∫ x, f n x ∂P|) b := by
  intro ε hε
  obtain ⟨N, hN⟩ := hbound
  set K : ℝ := Real.sqrt (C / ε) + 1 with hKdef
  have hK : 0 < K := by positivity
  have hK2 : C / K ^ 2 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have : C / ε ≤ K ^ 2 := by
      have h1 : Real.sqrt (C / ε) ≤ K := by linarith
      calc C / ε = Real.sqrt (C / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ K ^ 2 := by gcongr
    rw [div_le_iff₀ hε] at this; linarith
  refine ⟨K, hK, max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  obtain ⟨hY, hmean, hvar⟩ := variance_sampleMean_le hX hind hlaw (hfm n) (hf n) hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hvarC : variance (sampleMean X n (f n)) Pr ≤ C * b n ^ 2 := by
    calc _ ≤ (n : ℝ)⁻¹ * ∫ x, f n x ^ 2 ∂P := hvar
      _ ≤ (n : ℝ)⁻¹ * (C * n * b n ^ 2) := by gcongr; exact hN n (le_of_max_le_left hn)
      _ = C * b n ^ 2 := by field_simp
  have hset : {ω | ENNReal.ofReal (K * b n) <
      ENNReal.ofReal |sampleMean X n (f n) ω - ∫ x, f n x ∂P|} ⊆
      {ω | 0 < |sampleMean X n (f n) ω - Pr[sampleMean X n (f n)]| ∧
        K * b n ≤ |sampleMean X n (f n) ω - Pr[sampleMean X n (f n)]|} := by
    intro ω hω
    simp only [mem_ofPred_eq, hmean] at hω ⊢
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hK.le (hb n))).mp hω
    exact ⟨lt_of_le_of_lt (mul_nonneg hK.le (hb n)) this, this.le⟩
  rcases (hb n).eq_or_lt with hb0 | hbpos
  · have hvar0 : variance (sampleMean X n (f n)) Pr ≤ 0 := by
      simpa [← hb0] using hvarC
    have hnull : Pr {ω | 0 < |sampleMean X n (f n) ω - Pr[sampleMean X n (f n)]|} = 0 := by
      have hU : {ω | 0 < |sampleMean X n (f n) ω - Pr[sampleMean X n (f n)]|} =
          ⋃ m : ℕ, {ω | ((m : ℝ) + 1)⁻¹ ≤
            |sampleMean X n (f n) ω - Pr[sampleMean X n (f n)]|} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt h
          exact ⟨m, by rw [← one_div]; exact hm.le⟩
        · rintro ⟨m, hm⟩
          exact lt_of_lt_of_le (by positivity) hm
      rw [hU]
      refine measure_iUnion_null fun m ↦ le_antisymm ?_ zero_le
      calc _ ≤ ENNReal.ofReal (variance (sampleMean X n (f n)) Pr / (((m : ℝ) + 1)⁻¹) ^ 2) :=
            meas_ge_le_variance_div_sq hY (by positivity)
        _ = 0 := by
          rw [ENNReal.ofReal_eq_zero]
          exact div_nonpos_of_nonpos_of_nonneg hvar0 (by positivity)
    calc _ ≤ _ := measure_mono (hset.trans fun ω hω ↦ hω.1)
      _ = 0 := hnull
      _ ≤ _ := zero_le
  · calc _ ≤ _ := measure_mono (hset.trans fun ω hω ↦ hω.2)
      _ ≤ ENNReal.ofReal (variance (sampleMean X n (f n)) Pr / (K * b n) ^ 2) :=
          meas_ge_le_variance_div_sq hY (by positivity)
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc variance (sampleMean X n (f n)) Pr / (K * b n) ^ 2
              ≤ C * b n ^ 2 / (K * b n) ^ 2 := by gcongr
            _ = C / K ^ 2 := by field_simp
            _ ≤ ε := hK2

end Chebyshev

end EmpiricalProcess.MaximumLikelihood
