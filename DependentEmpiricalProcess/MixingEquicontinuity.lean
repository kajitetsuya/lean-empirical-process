/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.UniformEntropy

/-!
# Asymptotic equicontinuity for classes with finite entropy in `L₁`

* `exists_forall_lintegral_iSup_centeredSum_sub_center_le`: the maximal inequality for large samples.
* `exists_cells_forall_majorant_of_hasUniformL1Entropy`: small oscillation in mean on finitely many cells, with the same cells
  and the same sample size for the observations at any increasing sequence of times.
* `lintegral_iSup_centeredSum_le_of_hasUniformL1Entropy`: a bound for all sample sizes, for a class with uniform entropy and a
  bounded envelope, of the order of the square root of the integral of the envelope under the mixing measure.
* `exists_cells_eventually_measure_le_of_hasUniformL1Entropy`: small oscillation on finitely many cells, for a class with
  uniform entropy and an envelope `F` with `∑ i, 2 ^ i √Q(F > 2 ^ i) < ∞`, where `Q` is the mixing measure.
* `exists_cells_of_forall_tendsto`: the extension from a countable subclass to a pointwise measurable class.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} {X : ℕ → Ω → 𝒳} {T : Type*}
  {lag : ℕ → Measure 𝒳}
  [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem integrable_comp_of_map_eq (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0)) {g : 𝒳 → ℝ} (hg : Measurable g)
    (hgi : Integrable g (μ.map (X 0))) (i : ℕ) : Integrable (fun ω => g (X i ω)) μ := by
  rw [← hid i] at hgi
  exact (integrable_map_measure hg.aestronglyMeasurable (hXm i).aemeasurable).1 hgi

omit [IsProbabilityMeasure μ] in
theorem centeredSum_eq_of_map_eq (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0)) {g : 𝒳 → ℝ} (hg : Measurable g)
    (n : ℕ) (ω : Ω) :
    centeredSum μ X n g ω = ∑ i ∈ Finset.range n, (g (X i ω) - ∫ x, g x ∂μ.map (X 0)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hid i, integral_map (hXm i).aemeasurable hg.aestronglyMeasurable]

omit [IsProbabilityMeasure μ] in
theorem IsStationary.integrable_comp (hst : IsStationary μ X) (hXm : ∀ i, Measurable (X i)) {g : 𝒳 → ℝ} (hg : Measurable g)
    (hgi : Integrable g (μ.map (X 0))) (i : ℕ) : Integrable (fun ω => g (X i ω)) μ :=
  integrable_comp_of_map_eq hXm (hst.map_eq hXm) hg hgi i

omit [IsProbabilityMeasure μ] in
theorem IsStationary.centeredSum_eq (hst : IsStationary μ X) (hXm : ∀ i, Measurable (X i)) {g : 𝒳 → ℝ} (hg : Measurable g)
    (n : ℕ) (ω : Ω) :
    centeredSum μ X n g ω = ∑ i ∈ Finset.range n, (g (X i ω) - ∫ x, g x ∂μ.map (X 0)) :=
  centeredSum_eq_of_map_eq hXm (hst.map_eq hXm) hg n ω

omit [IsProbabilityMeasure μ] in
theorem measurable_iSup_centeredSum [Countable T] (hXm : ∀ i, Measurable (X i)) {f : T → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t))
    (n : ℕ) : Measurable fun ω => ⨆ t, ‖centeredSum μ X n (f t) ω‖ₑ :=
  .iSup fun t => (measurable_centeredSum hXm n (hf t)).eNorm

omit [IsProbabilityMeasure μ] in
/-- Markov's inequality in the form used below. -/
theorem measure_lt_le_of_lintegral_le {W : Ω → ℝ≥0∞} (hW : Measurable W) {n : ℕ} (hn : 0 < n) {x B : ℝ} (hx : 0 < x)
    (h : ∫⁻ ω, W ω ∂μ ≤ ENNReal.ofReal (√n * B)) :
    μ {ω | ENNReal.ofReal (x * √n) ≤ W ω} ≤ ENNReal.ofReal (B / x) := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 : 0 < x * √n := by positivity
  refine (meas_ge_le_lintegral_div hW.aemeasurable (ENNReal.ofReal_pos.2 h1).ne' ENNReal.ofReal_ne_top).trans ?_
  refine (ENNReal.div_le_div_right h _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos h1]
  congr 1; field_simp

omit [IsProbabilityMeasure μ] [MeasurableSpace 𝒳] in
/-- From a bound in mean on the oscillation within cells to a bound in probability. -/
theorem measure_exists_lt_le_of_majorant {m n : ℕ} {f : T → 𝒳 → ℝ} {cell : T → Fin m} {Ψ : Ω → ℝ≥0∞} {x η : ℝ} (hn : 0 < n)
    (hx : 0 < x) (hΨm : Measurable Ψ)
    (hΨ : ∀ s t, cell s = cell t → ∀ ω, ‖centeredSum μ X n (fun y => f s y - f t y) ω‖ₑ ≤ Ψ ω)
    (hΨi : ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * x * √n)) :
    μ {ω | ∃ s t, cell s = cell t ∧ x * √n < |centeredSum μ X n (fun y => f s y - f t y) ω|} ≤ ENNReal.ofReal η := by
  refine (measure_mono fun ω hω => ?_).trans ((measure_lt_le_of_lintegral_le hΨm hn hx
    (hΨi.trans_eq (by rw [mul_comm]))).trans (le_of_eq (by rw [mul_div_cancel_right₀ _ hx.ne'])))
  obtain ⟨s, t, hst, hlt⟩ := hω
  refine le_trans ?_ (hΨ s t hst ω)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hlt.le

section Levels

variable [StandardBorelSpace 𝒳] [Countable T]

omit [Countable T] in
/-- The maximal inequality for large samples. The sample size from which it holds does not depend on the class, and it is the
same for all sequences `Y` with the marginal distribution of `X 0` and couplings with the same measures `lag`. -/
theorem exists_forall_lintegral_iSup_centeredSum_sub_center_le (X : ℕ → Ω → 𝒳)
    [IsFiniteMeasure (lagSum μ X lag)] {E : 𝒳 → ℝ} (hE : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (hE1 : ∀ x, E x ≤ 1)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {H : ℕ → ℝ} (hHm : Monotone H) (hH0 : 1 ≤ H 0) (hsum : Summable fun j => √(δ₀ / 2 ^ j * H j)) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ Y : ℕ → Ω → 𝒳, (∀ i, Measurable (Y i)) → (∀ i, μ.map (Y i) = μ.map (X 0)) →
      HasBlockCoupling μ Y lag → ∀ (T : Type*) [Countable T] (f : T → 𝒳 → ℝ), (∀ t, Measurable (f t)) →
      ∀ C : ChainingLevels (lagSum μ X lag) f E δ₀ H,
        ∫⁻ ω, ⨆ t, ‖centeredSum μ Y n (fun y => f t y - C.center 0 (C.cell 0 t) y) ω‖ₑ ∂μ ≤
          ENNReal.ofReal (√n * (207 * ∑' j, √(δ₀ / 2 ^ j * H j))) := by
  set S := ∑' j, √(δ₀ / 2 ^ j * H j) with hS
  have hS0 : 0 < S := by
    refine lt_of_lt_of_le ?_ (hsum.le_tsum 0 fun _ _ => Real.sqrt_nonneg _)
    rw [pow_zero, div_one]; exact Real.sqrt_pos.2 (by positivity)
  set a : ℕ → ℝ≥0∞ := fun k => ∫⁻ x, ENNReal.ofReal (E x) ∂lag k with ha
  have hasum : ∑' k, a k ≠ ∞ := by
    have h1 : ∑' k, a k ≤ ∫⁻ x, ENNReal.ofReal (E x) ∂lagSum μ X lag := by
      rw [lintegral_lagSum]; exact le_add_self
    refine ne_top_of_le_ne_top ?_ h1
    refine ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hE1 x)).trans_lt ?_).ne
    rw [ENNReal.ofReal_one, lintegral_one]; exact measure_lt_top _ _
  set c := ENNReal.ofReal (2 * √(H 0 / δ₀)) with hc
  have htail : ∀ᶠ q : ℕ in atTop, c * ∑' k, a (q + k) ≤ ENNReal.ofReal S := by
    have h1 := ENNReal.Tendsto.const_mul (a := c) (ENNReal.tendsto_sum_nat_add a hasum) (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine (h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hS0))).mono fun q hq => ?_
    simpa only [add_comm q] using hq
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 htail
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((4 * (q₀ : ℝ) ^ 2 * H 0 + H 0) / δ₀)
  refine ⟨n₀, fun n hn Y hYm hY hcp T _ f hf C => ?_⟩
  have e : lagSum μ Y lag = lagSum μ X lag := by rw [lagSum, lagSum, hY]
  have hid : ∀ i, μ.map (Y i) = μ.map (Y 0) := fun i => (hY i).trans (hY 0).symm
  have hfin : IsFiniteMeasure (lagSum μ Y lag) := e ▸ inferInstance
  revert C
  rw [← e]
  intro C
  have hnδ : 4 * (q₀ : ℝ) ^ 2 * H 0 + H 0 < n * δ₀ := by
    rw [div_le_iff₀ hδ₀] at hn₀
    have : (n₀ : ℝ) < n := by exact_mod_cast hn
    nlinarith
  have hq2 : 0 ≤ 4 * (q₀ : ℝ) ^ 2 * H 0 := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_lintegral_iSup_sum_range_le hYm hid hcp hf hE hE0 hE1 hδ₀ hHm hsum C (R := n) (by linarith)
  have hqq : q₀ ≤ q := by
    by_contra h
    have h1 : (q : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ 2 := by gcongr; omega
    nlinarith
  have hhm : ∀ t, Measurable fun x => f t x - C.center 0 (C.cell 0 t) x := fun t => (hf t).sub (C.measurable_center _ _)
  have h1 : ∀ ω, (⨆ t, ‖centeredSum μ Y n (fun y => f t y - C.center 0 (C.cell 0 t) y) ω‖ₑ) =
      ⨆ t, ‖∑ i ∈ Finset.range n, ((f t (Y i ω) - C.center 0 (C.cell 0 t) (Y i ω)) -
        ∫ x, (f t x - C.center 0 (C.cell 0 t) x) ∂μ.map (Y 0))‖ₑ := fun ω =>
    iSup_congr fun t => by rw [centeredSum_eq_of_map_eq hYm hid (hhm t)]
  simp only [h1]
  refine hq2.trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine mul_le_mul_right ((add_le_add le_rfl (hq₀ q hqq)).trans ?_) _
  rw [← ENNReal.ofReal_add (by positivity) hS0.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **A bound for all sample sizes**, for a class with uniform entropy and an envelope of at most `1 / 2`. -/
theorem lintegral_iSup_centeredSum_le_of_hasUniformL1Entropy (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag)
    [IsFiniteMeasure (lagSum μ X lag)] {f : T → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1 / 2) {N : ℕ → ℕ} (hNm : Monotone N)
    (hN : HasUniformL1Entropy f F N) (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) (n : ℕ) :
    ∫⁻ ω, ⨆ t, ‖centeredSum μ X n (f t) ω‖ₑ ∂μ ≤
      ENNReal.ofReal (√n * (208 * √(∫ x, 2 * F x ∂lagSum μ X lag) * ∑' j, √(entropyNumber N j / 2 ^ j))) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have hP : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  set Q := lagSum μ X lag with hQ
  have hFi : ∀ (σ : Measure 𝒳) [IsFiniteMeasure σ], Integrable F σ := fun σ _ =>
    .of_bound hF.aestronglyMeasurable (1 / 2) (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]; exact hF1 x)
  set I := ∫ x, 2 * F x ∂Q with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => mul_nonneg zero_le_two (hF0 x)
  set S := ∑' j, √(entropyNumber N j / 2 ^ j) with hS
  have hS1 : √(entropyNumber N 0) ≤ S := by
    have := hsum.le_tsum 0 fun _ _ => Real.sqrt_nonneg _
    simpa only [pow_zero, div_one] using this
  have hH0 := one_le_entropyNumber N 0
  have hS0 : 0 ≤ S := (Real.sqrt_nonneg _).trans hS1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases lt_or_ge (n * I) (entropyNumber N 0) with hsmall | hlarge
  · -- few observations fall where the envelope is positive
    have hem : ∀ i, Measurable fun ω => ENNReal.ofReal (F (X i ω)) := fun i => (hF.comp (hXm i)).ennreal_ofReal
    have hFP : ∫ x, F x ∂μ.map (X 0) ≤ I / 2 := by
      have := integral_mono_measure (map_le_lagSum (μ := μ) (X := X) (lag := lag)) (.of_forall hF0) (hFi Q)
      rw [hI, integral_const_mul]; linarith
    have hF00 : 0 ≤ ∫ x, F x ∂μ.map (X 0) := integral_nonneg hF0
    have h1 : ∫⁻ ω, ⨆ t, ‖centeredSum μ X n (f t) ω‖ₑ ∂μ ≤ ENNReal.ofReal (n * I) := by
      calc ∫⁻ ω, ⨆ t, ‖centeredSum μ X n (f t) ω‖ₑ ∂μ
          ≤ ∫⁻ ω, ∑ i ∈ Finset.range n, (ENNReal.ofReal (F (X i ω)) + ENNReal.ofReal (∫ x, F x ∂μ.map (X 0))) ∂μ := by
            refine lintegral_mono fun ω => iSup_le fun t => ?_
            rw [centeredSum_eq_of_map_eq hXm hid (hf t)]
            refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (hF0 _) hF00]
            refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hfF _ _) ?_))
            exact abs_integral_le_integral_abs.trans
              (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hFi _) (.of_forall (hfF t)))
        _ = ∑ i ∈ Finset.range n, ENNReal.ofReal (2 * ∫ x, F x ∂μ.map (X 0)) := by
            rw [lintegral_finsetSum _ fun i _ => show Measurable fun ω => ENNReal.ofReal (F (X i ω)) +
              ENNReal.ofReal (∫ x, F x ∂μ.map (X 0)) from (hem i).add measurable_const]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, two_mul,
              ENNReal.ofReal_add hF00 hF00]
            congr 1
            rw [ofReal_integral_eq_lintegral_ofReal (hFi _) (.of_forall hF0), ← hid i,
              lintegral_map hF.ennreal_ofReal (hXm _)]
        _ ≤ _ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hn0)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : √(n * I) ≤ S := (Real.sqrt_le_sqrt hsmall.le).trans hS1
    calc n * I = √(n * I) * √(n * I) := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ √(n * I) * S := by gcongr
      _ = √n * (√I * S) := by rw [Real.sqrt_mul hn0]; ring
      _ ≤ √n * (208 * √I * S) := by
          gcongr
          linarith [Real.sqrt_nonneg I]
  · -- the maximal inequality
    have hI1 : 0 < I := by
      by_contra h
      have : I = 0 := le_antisymm (not_lt.1 h) hI0
      rw [this, mul_zero] at hlarge; linarith
    obtain ⟨C, hC⟩ := hN.levelsZero (Q := Q) hf hF hfF hF0 (hFi Q)
    have hterm : ∀ j, √(I / 2 ^ j * entropyNumber N j) = √I * √(entropyNumber N j / 2 ^ j) := fun j => by
      rw [← Real.sqrt_mul hI0]; congr 1; ring
    have hsum' : Summable fun j => √(I / 2 ^ j * entropyNumber N j) := by
      simp only [hterm]; exact hsum.mul_left _
    obtain ⟨q, -, hq⟩ := exists_lintegral_iSup_sum_range_le hXm hid hcp hf (hF.const_mul 2) (fun x => by linarith [hF0 x])
      (fun x => by linarith [hF1 x]) hI1 (monotone_entropyNumber hNm) hsum' C (R := n) hlarge
    simp only [hC, sub_zero] at hq
    have h1 : ∀ ω, (⨆ t, ‖centeredSum μ X n (f t) ω‖ₑ) =
        ⨆ t, ‖∑ i ∈ Finset.range n, (f t (X i ω) - ∫ x, f t x ∂μ.map (X 0))‖ₑ := fun ω =>
      iSup_congr fun t => by rw [centeredSum_eq_of_map_eq hXm hid (hf t)]
    simp only [h1]
    refine hq.trans ?_
    simp only [hterm]
    rw [tsum_mul_left, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine mul_le_mul_right ?_ _
    have h2 : ∑' k, ∫⁻ x, ENNReal.ofReal (2 * F x) ∂lag (q + k) ≤ ENNReal.ofReal I := by
      rw [hI, ofReal_integral_eq_lintegral_ofReal ((hFi Q).const_mul 2) (.of_forall fun x => by
        simp only [Pi.zero_apply]; linarith [hF0 x]), hQ, lintegral_lagSum]
      refine le_trans ?_ le_add_self
      exact tsum_comp_le_tsum_of_injective (add_right_injective q)
        fun k => ∫⁻ x, ENNReal.ofReal (2 * F x) ∂lag k
    refine (add_le_add le_rfl (mul_le_mul_right h2 _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : √(entropyNumber N 0 / I) * I = √I * √(entropyNumber N 0) := by
      rw [Real.sqrt_div' _ hI0, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 hI1).ne']
      nth_rewrite 1 [← Real.mul_self_sqrt hI0]; ring
    have h4 : √I * √(entropyNumber N 0) ≤ √I * S := by gcongr
    rw [mul_assoc 2, h3]
    linarith

omit [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳] [Countable T] [MeasurableSpace 𝒳] in
theorem centeredSum_const_mul (a : ℝ) (g : 𝒳 → ℝ) (n : ℕ) (ω : Ω) :
    centeredSum μ X n (fun x => a * g x) ω = a * centeredSum μ X n g ω := by
  simp only [centeredSum, integral_const_mul, ← mul_sub, ← Finset.mul_sum]

/-- The same bound for an envelope of at most `A`. -/
theorem lintegral_iSup_centeredSum_le_of_envelope_le (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag)
    [IsFiniteMeasure (lagSum μ X lag)] {f : T → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF0 : ∀ x, 0 ≤ F x) {A : ℝ} (hA : 0 < A) (hF1 : ∀ x, F x ≤ A) {N : ℕ → ℕ} (hNm : Monotone N)
    (hN : HasUniformL1Entropy f F N) (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) (n : ℕ) :
    ∫⁻ ω, ⨆ t, ‖centeredSum μ X n (f t) ω‖ₑ ∂μ ≤
      ENNReal.ofReal (√n * (416 * A * √((∫ x, F x ∂lagSum μ X lag) / A) * ∑' j, √(entropyNumber N j / 2 ^ j))) := by
  set a := 1 / (2 * A) with ha
  have ha0 : 0 < a := by positivity
  have h1 := lintegral_iSup_centeredSum_le_of_hasUniformL1Entropy hXm hid hcp (f := fun t x => a * f t x)
    (fun t => (hf t).const_mul a) (F := fun x => a * F x) (hF.const_mul a)
    (fun t x => by rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left (hfF t x) ha0.le)
    (fun x => mul_nonneg ha0.le (hF0 x))
    (fun x => by rw [ha, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]; linarith [hF1 x])
    hNm (hN.const_mul ha0) hsum n
  have h2 : ∫ x, 2 * (a * F x) ∂lagSum μ X lag = (∫ x, F x ∂lagSum μ X lag) / A := by
    rw [integral_const_mul, integral_const_mul, ha]; field_simp
  rw [h2] at h1
  have h3 : ∀ ω, (⨆ t, ‖centeredSum μ X n (f t) ω‖ₑ) =
      ENNReal.ofReal (2 * A) * ⨆ t, ‖centeredSum μ X n (fun x => a * f t x) ω‖ₑ := fun ω => by
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun t => ?_
    rw [centeredSum_const_mul, eNorm_mul, ← mul_assoc, Real.eNorm_eq_ofReal ha0.le, ← ENNReal.ofReal_mul (by positivity),
      show 2 * A * a = 1 by rw [ha]; field_simp, ENNReal.ofReal_one, one_mul]
  simp only [h3]
  rw [lintegral_const_mul _ (measurable_iSup_centeredSum hXm (fun t => (hf t).const_mul a) n)]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- **The part of the class above a level of the envelope.** -/
theorem lintegral_iSup_centeredSum_indicator_le (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag)
    [IsFiniteMeasure (lagSum μ X lag)] {f : T → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F (μ.map (X 0))) {N : ℕ → ℕ} (hNm : Monotone N)
    (hN : HasUniformL1Entropy f F N) (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j))
    (htail : Summable fun i : ℕ => 2 ^ i * √((lagSum μ X lag).real {x | 2 ^ i < F x})) (J n : ℕ) :
    ∫⁻ ω, ⨆ t, ‖centeredSum μ X n ({x | 2 ^ J < F x}.indicator (f t)) ω‖ₑ ∂μ ≤
      ENNReal.ofReal (√n * (832 * (∑' i : ℕ, 2 ^ (i + J) * √((lagSum μ X lag).real {x | 2 ^ (i + J) < F x})) *
        ∑' j, √(entropyNumber N j / 2 ^ j))) := by
  set Q := lagSum μ X lag with hQ
  set S := ∑' j, √(entropyNumber N j / 2 ^ j) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => Real.sqrt_nonneg _
  let A : ℕ → Set 𝒳 := fun i => {x | 2 ^ (i + J) < F x ∧ F x ≤ 2 ^ (i + J + 1)}
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    (measurableSet_lt measurable_const hF).inter (measurableSet_le hF measurable_const)
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have : (2 : ℝ) ^ (i + J + 1) ≤ 2 ^ (j + J) := pow_le_pow_right₀ one_le_two (by omega)
      linarith [hi.2, hj.1]
    · have : (2 : ℝ) ^ (j + J + 1) ≤ 2 ^ (i + J) := pow_le_pow_right₀ one_le_two (by omega)
      linarith [hj.2, hi.1]
  have hAu : ⋃ i, A i = {x | 2 ^ J < F x} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, A]
    constructor
    · rintro ⟨i, hi, -⟩
      exact lt_of_le_of_lt (pow_le_pow_right₀ one_le_two (by omega)) hi
    · intro hx
      have hex : ∃ m : ℕ, F x ≤ 2 ^ (m + J) := by
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (F x) (one_lt_two (α := ℝ))
        exact ⟨m, hm.le.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
      have h0 : Nat.find hex ≠ 0 := fun h => by
        have := Nat.find_spec hex
        rw [h, zero_add] at this; linarith
      refine ⟨Nat.find hex - 1, not_le.1 (Nat.find_min hex (m := Nat.find hex - 1) (by omega)), ?_⟩
      have := Nat.find_spec hex
      rwa [show Nat.find hex - 1 + J + 1 = Nat.find hex + J by omega]
  have hBm : MeasurableSet {x | 2 ^ J < F x} := measurableSet_lt measurable_const hF
  have hfi : ∀ t, Integrable (f t) (μ.map (X 0)) := fun t =>
    hFi.mono' (hf t).aestronglyMeasurable (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF t x)
  -- the sum over the layers
  have hser : ∀ t ω, HasSum (fun i => centeredSum μ X n ((A i).indicator (f t)) ω)
      (centeredSum μ X n ({x | 2 ^ J < F x}.indicator (f t)) ω) := fun t ω => by
    simp only [centeredSum_eq_of_map_eq hXm hid ((hf t).indicator (hAm _)), centeredSum_eq_of_map_eq hXm hid ((hf t).indicator hBm)]
    refine hasSum_sum fun k _ => HasSum.sub ?_ ?_
    · rw [← hAu]
      by_cases hx : X k ω ∈ ⋃ i, A i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        rw [indicator_of_mem hx]
        have h2 := hasSum_ite_eq i (f t (X k ω))
        refine h2.congr_fun fun j => ?_
        split_ifs with hj
        · rw [hj, indicator_of_mem hi]
        · rw [indicator_of_notMem fun h => (Set.disjoint_left.1 (hAd hj)) h hi]
      · rw [indicator_of_notMem hx]
        refine (hasSum_zero).congr_fun fun j => ?_
        exact indicator_of_notMem (fun h => hx (mem_iUnion.2 ⟨j, h⟩)) _
    · rw [← hAu, integral_indicator (MeasurableSet.iUnion hAm)]
      simp only [integral_indicator (hAm _)]
      exact hasSum_integral_iUnion hAm hAd (hfi t).integrableOn
  have hlayer : ∀ i, ∫⁻ ω, ⨆ t, ‖centeredSum μ X n ((A i).indicator (f t)) ω‖ₑ ∂μ ≤
      ENNReal.ofReal (√n * (832 * (2 ^ (i + J) * √(Q.real {x | 2 ^ (i + J) < F x})) * S)) := fun i => by
    have hp : (0 : ℝ) < 2 ^ (i + J) := by positivity
    have hle : ∀ x, (A i).indicator F x ≤ 2 ^ (i + J + 1) := fun x => by
      by_cases hx : x ∈ A i
      · rw [indicator_of_mem hx]; exact hx.2
      · rw [indicator_of_notMem hx]; positivity
    refine (lintegral_iSup_centeredSum_le_of_envelope_le hXm hid hcp (fun t => (hf t).indicator (hAm i)) (hF.indicator (hAm i))
      (fun t x => ?_) (fun x => indicator_nonneg (fun x _ => hF0 x) x) (A := 2 ^ (i + J + 1)) (by positivity) hle hNm
      (hN.indicator (hAm i)) hsum n).trans (ENNReal.ofReal_le_ofReal ?_)
    · by_cases hx : x ∈ A i <;> simp [hx, hfF t x]
    · have h2 : (∫ x, (A i).indicator F x ∂Q) / 2 ^ (i + J + 1) ≤ Q.real {x | 2 ^ (i + J) < F x} := by
        rw [div_le_iff₀ (by positivity)]
        have h3 : ∫ x, (A i).indicator F x ∂Q ≤ ∫ x, (A i).indicator (fun _ => (2 : ℝ) ^ (i + J + 1)) x ∂Q := by
          refine integral_mono_of_nonneg (.of_forall fun x => indicator_nonneg (fun x _ => hF0 x) x)
            ((integrable_const _).indicator (hAm i)) (.of_forall fun x => ?_)
          by_cases hx : x ∈ A i
          · rw [indicator_of_mem hx, indicator_of_mem hx]; exact hx.2
          · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        rw [integral_indicator_const _ (hAm i), smul_eq_mul] at h3
        refine h3.trans ?_
        have h5 : Q.real (A i) ≤ Q.real {x | 2 ^ (i + J) < F x} := by
          refine measureReal_mono ?_
          intro x hx; exact hx.1
        exact mul_le_mul_of_nonneg_right h5 (by positivity)
      calc √n * (416 * 2 ^ (i + J + 1) * √((∫ x, (A i).indicator F x ∂Q) / 2 ^ (i + J + 1)) * S)
          ≤ √n * (416 * 2 ^ (i + J + 1) * √(Q.real {x | 2 ^ (i + J) < F x}) * S) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have htail' : Summable fun i : ℕ => 2 ^ (i + J) * √(Q.real {x | 2 ^ (i + J) < F x}) :=
    (summable_nat_add_iff J).2 htail
  calc ∫⁻ ω, ⨆ t, ‖centeredSum μ X n ({x | 2 ^ J < F x}.indicator (f t)) ω‖ₑ ∂μ
      ≤ ∫⁻ ω, ∑' i, ⨆ t, ‖centeredSum μ X n ((A i).indicator (f t)) ω‖ₑ ∂μ := lintegral_mono fun ω => iSup_le fun t => by
        rw [← (hser t ω).tsum_eq]
        exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun i =>
          le_iSup (fun t => ‖centeredSum μ X n ((A i).indicator (f t)) ω‖ₑ) t)
    _ = ∑' i, ∫⁻ ω, ⨆ t, ‖centeredSum μ X n ((A i).indicator (f t)) ω‖ₑ ∂μ :=
        lintegral_tsum fun i => (measurable_iSup_centeredSum hXm (fun t => (hf t).indicator (hAm i)) n).aemeasurable
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (√n * (832 * (2 ^ (i + J) * √(Q.real {x | 2 ^ (i + J) < F x})) * S)) := tsum_le_tsum hlayer
    _ = _ := by
        have h4 := ((htail'.mul_left 832).mul_right S).mul_left √(n : ℝ)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) h4, tsum_mul_left, tsum_mul_right, tsum_mul_left]

/-- **Small oscillation on finitely many cells**, for a countable class with uniform entropy in `L₁`, in mean. The cells and
the sample size are the same for all sequences `Y` with the marginal distribution of `X 0` and couplings with the same
measures `lag`, such as the observations at any increasing sequence of times. -/
theorem exists_cells_forall_majorant_of_hasUniformL1Entropy {X : ℕ → Ω → 𝒳} (hXm : Measurable (X 0))
    [IsFiniteMeasure (lagSum μ X lag)] {f : T → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F (μ.map (X 0))) {N : ℕ → ℕ} (hNm : Monotone N)
    (hN : HasUniformL1Entropy f F N) (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j))
    (htail : Summable fun i : ℕ => 2 ^ i * √((lagSum μ X lag).real {x | 2 ^ i < F x})) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (cell : T → Fin m) (n₀ : ℕ), ∀ n > n₀, ∀ Y : ℕ → Ω → 𝒳, (∀ i, Measurable (Y i)) →
      (∀ i, μ.map (Y i) = μ.map (X 0)) → HasBlockCoupling μ Y lag → ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧
        (∀ s t, cell s = cell t → ∀ ω, ‖centeredSum μ Y n (fun y => f s y - f t y) ω‖ₑ ≤ Ψ ω) ∧
        ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * √n) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨0, fun t => isEmptyElim t, 0, fun n _ Y _ _ _ => ⟨0, measurable_const, fun s => isEmptyElim s, by simp⟩⟩
  have hP : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  set Q := lagSum μ X lag with hQ
  set S := ∑' j, √(entropyNumber N j / 2 ^ j) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => Real.sqrt_nonneg _
  -- the level of truncation
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 832 * (∑' i : ℕ, 2 ^ (i + J) * √(Q.real {x | 2 ^ (i + J) < F x})) * S * 2 ≤ η / 2 := by
    have h1 := tendsto_sum_nat_add fun i : ℕ => 2 ^ i * √(Q.real {x | 2 ^ i < F x})
    have h2 := (((h1.const_mul 832).mul_const S).mul_const 2)
    simp only [mul_zero, zero_mul] at h2
    exact (h2.eventually (ge_mem_nhds (half_pos hη))).exists
  set A : ℝ := 2 ^ J with hA
  have hA0 : 0 < A := by positivity
  set B := {y | A < F y} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hF
  -- the bounded part
  set a := 1 / (2 * A) with ha
  have ha0 : 0 < a := by positivity
  let g : T → 𝒳 → ℝ := fun t y => a * Bᶜ.indicator (f t) y
  have hg : ∀ t, Measurable (g t) := fun t => ((hf t).indicator hBm.compl).const_mul a
  have hGle : ∀ y, a * Bᶜ.indicator F y ≤ 1 / 2 := fun y => by
    have : Bᶜ.indicator F y ≤ A := by
      by_cases hy : y ∈ Bᶜ
      · rw [indicator_of_mem hy]; exact not_lt.1 hy
      · rw [indicator_of_notMem hy]; exact hA0.le
    calc a * Bᶜ.indicator F y ≤ a * A := by gcongr
      _ = 1 / 2 := by rw [ha]; field_simp
  have hG0 : ∀ y, 0 ≤ Bᶜ.indicator F y := fun y => indicator_nonneg (fun y _ => hF0 y) y
  have hfG : ∀ (C : Set 𝒳) t y, |C.indicator (f t) y| ≤ C.indicator F y := fun C t y => by
    by_cases hy : y ∈ C <;> simp [hy, hfF t y]
  have hgN : HasUniformL1Entropy g (fun _ => 1 / 2) N :=
    ((hN.indicator hBm.compl).const_mul ha0).mono_envelope ((hF.indicator hBm.compl).const_mul a)
      (fun y => mul_nonneg ha0.le (hG0 y)) hGle
  have hgb : ∀ t y, |g t y| ≤ 1 / 2 := fun t y => by
    refine le_trans ?_ (hGle y)
    rw [abs_mul, abs_of_pos ha0]
    exact mul_le_mul_of_nonneg_left (hfG _ t y) ha0.le
  set u := ∫ _, 2 * (1 / 2 : ℝ) ∂Q with hu
  have hu0 : 0 < u := by
    have h1 : (μ.map (X 0)) univ ≤ Q univ := map_le_lagSum _
    rw [measure_univ] at h1
    have h2 : Q ≠ 0 := fun h => by rw [h] at h1; simp at h1
    have : NeZero Q := ⟨h2⟩
    rw [hu, integral_const, smul_eq_mul]
    have := measureReal_univ_pos (μ := Q)
    linarith
  have hterm : ∀ k j, √(u / 2 ^ k / 2 ^ j * entropyNumber N (j + k)) = √u * √(entropyNumber N (j + k) / 2 ^ (j + k)) := fun k j => by
    rw [← Real.sqrt_mul hu0.le, pow_add]; congr 1; field_simp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 207 * (√u * ∑' j, √(entropyNumber N (j + k) / 2 ^ (j + k))) * (4 * A) ≤ η / 2 := by
    have h1 := tendsto_sum_nat_add fun j : ℕ => √(entropyNumber N j / 2 ^ j)
    have h2 := (((h1.const_mul √u).const_mul 207).mul_const (4 * A))
    simp only [mul_zero, zero_mul] at h2
    exact (h2.eventually (ge_mem_nhds (half_pos hη))).exists
  obtain ⟨C⟩ := hgN.levels (Q := Q) hg measurable_const hgb (fun _ => by norm_num) (integrable_const _) k
  have hsum' : Summable fun j => √(u / 2 ^ k / 2 ^ j * entropyNumber N (j + k)) := by
    simp only [hterm]; exact ((summable_nat_add_iff k).2 hsum).mul_left _
  have hH0 := one_le_entropyNumber N (0 + k)
  obtain ⟨n₀, hn₀⟩ := exists_forall_lintegral_iSup_centeredSum_sub_center_le (μ := μ) (lag := lag) X
    (E := fun _ => 2 * (1 / 2)) measurable_const (fun _ => by norm_num) (fun _ => by norm_num) (by positivity : 0 < u / 2 ^ k)
    (H := fun j => entropyNumber N (j + k)) (fun i j hij => monotone_entropyNumber hNm (by omega)) hH0 hsum'
  refine ⟨C.N 0, C.cell 0, n₀, fun n hn Y hYm hY hcp => ?_⟩
  have hlow := hn₀ n hn Y hYm hY hcp T g hg C
  simp only [hterm, tsum_mul_left] at hlow
  have e : lagSum μ Y lag = Q := by rw [hQ, lagSum, lagSum, hY]
  have hid : ∀ i, μ.map (Y i) = μ.map (Y 0) := fun i => (hY i).trans (hY 0).symm
  have : IsFiniteMeasure (lagSum μ Y lag) := e ▸ inferInstance
  rw [← hY 0] at hFi
  have hhigh := lintegral_iSup_centeredSum_indicator_le hYm hid hcp hf hF hfF hF0 hFi hNm hN hsum (by rw [e]; exact htail) J n
  rw [e] at hhigh
  have hfi : ∀ (C : Set 𝒳), MeasurableSet C → ∀ t i, Integrable (fun ω => C.indicator (f t) (Y i ω)) μ := fun C hC t =>
    integrable_comp_of_map_eq hYm hid ((hf t).indicator hC) (hFi.mono' ((hf t).indicator hC).aestronglyMeasurable
      (.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact (hfG C t y).trans (indicator_le_self' (fun _ _ => hF0 _) y)))
  have hgi : ∀ t i, Integrable (fun ω => g t (Y i ω)) μ := fun t i => (hfi _ hBm.compl t i).const_mul a
  let d : T → 𝒳 → ℝ := fun t y => g t y - C.center 0 (C.cell 0 t) y
  have hdm : ∀ t, Measurable (d t) := fun t => (hg t).sub (C.measurable_center _ _)
  have : IsProbabilityMeasure (μ.map (Y 0)) := (Measure.isProbabilityMeasure_map_iff (hYm 0).aemeasurable).2 inferInstance
  have hdi : ∀ t i, Integrable (fun ω => d t (Y i ω)) μ := fun t => integrable_comp_of_map_eq hYm hid (hdm t)
    (.of_bound (hdm t).aestronglyMeasurable (2 * (1 / 2)) (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact (C.abs_sub_le 0 t x).trans ((C.isLevel 0).le_envelope t x)))
  have m1 := measurable_iSup_centeredSum (μ := μ) hYm hdm n
  have m2 := measurable_iSup_centeredSum (μ := μ) hYm (fun t => (hf t).indicator hBm) n
  refine ⟨fun ω => ENNReal.ofReal (4 * A) * (⨆ t, ‖centeredSum μ Y n (d t) ω‖ₑ) +
    2 * ⨆ t, ‖centeredSum μ Y n (B.indicator (f t)) ω‖ₑ, (m1.const_mul _).add (m2.const_mul _), fun s t hst ω => ?_, ?_⟩
  · have h1 : (fun y => f s y - f t y) = fun y => (2 * A * d s y - 2 * A * d t y) + (B.indicator (f s) y - B.indicator (f t) y) := by
      ext y
      have h7 : ∀ t, 2 * A * (a * Bᶜ.indicator (f t) y) = f t y - B.indicator (f t) y := fun t => by
        rw [← indicator_self_add_compl_apply B (f t) y, ha]; field_simp; ring
      simp only [d, g, hst, mul_sub, h7]; ring
    rw [h1, centeredSum_add (f := fun y => 2 * A * d s y - 2 * A * d t y) (g := fun y => B.indicator (f s) y - B.indicator (f t) y)
      (fun i => ((hdi s i).const_mul _).sub ((hdi t i).const_mul _)) (fun i => (hfi B hBm s i).sub (hfi B hBm t i)),
      centeredSum_sub (f := fun y => 2 * A * d s y) (g := fun y => 2 * A * d t y) (fun i => (hdi s i).const_mul _)
        (fun i => (hdi t i).const_mul _), centeredSum_sub (hfi B hBm s) (hfi B hBm t), centeredSum_const_mul, centeredSum_const_mul]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← mul_sub, eNorm_mul, Real.eNorm_eq_ofReal (by positivity : 0 ≤ 2 * A), show 4 * A = 2 * A * 2 by ring,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A), mul_assoc, ENNReal.ofReal_ofNat, two_mul (⨆ t, _)]
      exact mul_le_mul_right (eNorm_sub_le.trans (add_le_add (le_iSup (fun t => ‖centeredSum μ Y n (d t) ω‖ₑ) s)
        (le_iSup (fun t => ‖centeredSum μ Y n (d t) ω‖ₑ) t))) _
    · rw [two_mul]
      exact eNorm_sub_le.trans (add_le_add (le_iSup (fun t => ‖centeredSum μ Y n (B.indicator (f t)) ω‖ₑ) s)
        (le_iSup (fun t => ‖centeredSum μ Y n (B.indicator (f t)) ω‖ₑ) t))
  · rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2]
    refine (add_le_add (mul_le_mul_right hlow _) (mul_le_mul_right hhigh _)).trans ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have p1 : 0 ≤ ∑' j, √(entropyNumber N (j + k) / 2 ^ (j + k)) := tsum_nonneg fun _ => Real.sqrt_nonneg _
    have p2 : 0 ≤ ∑' i : ℕ, 2 ^ (i + J) * √(Q.real {x | 2 ^ (i + J) < F x}) := tsum_nonneg fun _ => by positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hk hJ) (Real.sqrt_nonneg (n : ℝ))
    calc _ = _ := ?_
      _ ≤ _ := h1
      _ = _ := by ring
    ring

/-- **Small oscillation on finitely many cells**, for a countable class with uniform entropy in `L₁`. -/
theorem exists_cells_eventually_measure_le_of_hasUniformL1Entropy (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag)
    [IsFiniteMeasure (lagSum μ X lag)] {f : T → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ} (hF : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F (μ.map (X 0))) {N : ℕ → ℕ} (hNm : Monotone N)
    (hN : HasUniformL1Entropy f F N) (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j))
    (htail : Summable fun i : ℕ => 2 ^ i * √((lagSum μ X lag).real {x | 2 ^ i < F x})) {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ (m : ℕ) (cell : T → Fin m), ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ s t, cell s = cell t ∧ x * √n < |centeredSum μ X n (fun y => f s y - f t y) ω|} ≤ ENNReal.ofReal η := by
  obtain ⟨m, cell, n₀, h⟩ := exists_cells_forall_majorant_of_hasUniformL1Entropy (μ := μ) (lag := lag) (hXm 0) hf hF hfF hF0 hFi hNm
    hN hsum htail (mul_pos hη hx)
  refine ⟨m, cell, (eventually_gt_atTop n₀).mono fun n hn => ?_⟩
  obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := h n hn X hXm hid hcp
  exact measure_exists_lt_le_of_majorant (by omega) hx hΨm hΨ hΨi

end Levels

/-! ### From a countable subclass to the class -/

/-- Cells of a countable subclass whose sequences reach every member of the class pointwise extend to the class, with the
same bounds on the oscillation. The cells serve all members of a family of sequences, each with a common marginal distribution. -/
theorem exists_cells_of_forall_tendsto_family {κ : Type*} {Ω : κ → Type*} {mΩ : ∀ r, MeasurableSpace (Ω r)}
    {μ : ∀ r, Measure (Ω r)} {X : ∀ r, ℕ → Ω r → 𝒳} (hXm : ∀ r i, Measurable (X r i)) (hid : ∀ r i, (μ r).map (X r i) = (μ r).map (X r 0)) {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓖 : 𝓖 ⊆ 𝓕) (hfm : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hFi : ∀ r, Integrable F ((μ r).map (X r 0)))
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧ ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    {m : ℕ} (cell : 𝓖 → Fin m) :
    ∃ cell' : 𝓕 → Fin m, ∀ (r : κ) (n : ℕ) (y : ℝ) (ω : Ω r),
      (∃ f g : 𝓕, cell' f = cell' g ∧ y < |centeredSum (μ r) (X r) n (fun x => f.1 x - g.1 x) ω|) →
      ∃ s t : 𝓖, cell s = cell t ∧ y < |centeredSum (μ r) (X r) n (fun x => s.1 x - t.1 x) ω| := by
  have h1 : ∀ f : 𝓕, ∃ (c : Fin m) (g : ℕ → 𝓖), (∀ k, cell (g k) = c) ∧
      ∀ x, Tendsto (fun k => (g k).1 x) atTop (𝓝 (f.1 x)) := fun f => by
    obtain ⟨g, hg, hgt⟩ := happrox f f.2
    have h2 : ∃ c, ∃ᶠ k in atTop, cell ⟨g k, hg k⟩ = c := by
      by_contra hcon
      push Not at hcon
      have h3 := eventually_all.2 hcon
      obtain ⟨k, hk⟩ := h3.exists
      exact hk _ rfl
    obtain ⟨c, hc⟩ := h2
    obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop hc
    exact ⟨c, fun k => ⟨g (φ k), hg _⟩, hφc, fun x => (hgt x).comp hφ.tendsto_atTop⟩
  choose cell' g hgc hgt using h1
  refine ⟨cell', fun r n y ω => ?_⟩
  rintro ⟨f, f', hff, hlt⟩
  have hi : ∀ h ∈ 𝓕, Integrable h ((μ r).map (X r 0)) := fun h hh =>
    (hFi r).mono' (hfm h hh).aestronglyMeasurable (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF h hh x)
  have hlim : ∀ f : 𝓕, Tendsto (fun k => centeredSum (μ r) (X r) n (g f k).1 ω) atTop (𝓝 (centeredSum (μ r) (X r) n f.1 ω)) := fun f => by
    simp only [centeredSum_eq_of_map_eq (hXm r) (hid r) (hfm _ (h𝓖 (g f _).2)), centeredSum_eq_of_map_eq (hXm r) (hid r) (hfm _ f.2)]
    refine tendsto_finsetSum _ fun i _ => (hgt f _).sub ?_
    exact tendsto_integral_of_dominated_convergence F (fun k => (hfm _ (h𝓖 (g f k).2)).aestronglyMeasurable) (hFi r)
      (fun k => .of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF _ (h𝓖 (g f k).2) x) (.of_forall (hgt f))
  have hsub : ∀ h ∈ 𝓕, ∀ h' ∈ 𝓕, centeredSum (μ r) (X r) n (fun x => h x - h' x) ω = centeredSum (μ r) (X r) n h ω - centeredSum (μ r) (X r) n h' ω :=
    fun h hh h' hh' => centeredSum_sub (integrable_comp_of_map_eq (hXm r) (hid r) (hfm _ hh) (hi _ hh))
      (integrable_comp_of_map_eq (hXm r) (hid r) (hfm _ hh') (hi _ hh')) ω
  rw [hsub _ f.2 _ f'.2] at hlt
  obtain ⟨k, hk⟩ := (((hlim f).sub (hlim f')).abs.eventually (lt_mem_nhds hlt)).exists
  exact ⟨g f k, g f' k, by rw [hgc, hgc, hff], by rwa [hsub _ (h𝓖 (g f k).2) _ (h𝓖 (g f' k).2)]⟩

omit [IsProbabilityMeasure μ] in
/-- Cells of a countable subclass whose sequences reach every member of the class pointwise extend to the class, with the
same bounds on the oscillation. -/
theorem exists_cells_of_forall_tendsto (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓖 : 𝓖 ⊆ 𝓕) (hfm : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hFi : Integrable F (μ.map (X 0)))
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧ ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    {m : ℕ} (cell : 𝓖 → Fin m) :
    ∃ cell' : 𝓕 → Fin m, ∀ (n : ℕ) (y : ℝ) (ω : Ω),
      (∃ f g : 𝓕, cell' f = cell' g ∧ y < |centeredSum μ X n (fun x => f.1 x - g.1 x) ω|) →
      ∃ s t : 𝓖, cell s = cell t ∧ y < |centeredSum μ X n (fun x => s.1 x - t.1 x) ω| := by
  obtain ⟨cell', h⟩ := exists_cells_of_forall_tendsto_family (κ := Unit) (fun _ => hXm) (fun _ => hst.map_eq hXm) h𝓖 hfm hfF
    (fun _ => hFi) happrox cell
  exact ⟨cell', h ()⟩

end DependentEmpiricalProcess
