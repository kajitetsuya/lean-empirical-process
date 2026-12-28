/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.CompactParameter
import EmpiricalProcess.Bracketing.GlivenkoCantelli
import MartingaleLimit.Ergodic.Birkhoff

/-!
# Uniform laws of large numbers from pointwise laws

A class with finite `L₁(P)` bracketing numbers satisfies a uniform law of large numbers along every sequence, dependent
or not, for which each integrable function satisfies the law of large numbers with limit `P g`. The uniform law holds
almost surely or in probability, according to the pointwise law. The marginal distributions of the sequence need not be
`P`, so the result covers sequences that are only asymptotically stationary.

Stationary ergodic sequences satisfy the pointwise law by Birkhoff's theorem. Families of functions that are continuous
in a parameter from a compact space and have an integrable envelope have finite bracketing numbers
(`EmpiricalProcess.l1BracketingNumber_ne_top_of_continuous_of_compactSpace`).
-/

open MeasureTheory ProbabilityTheory Filter Topology EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {μ : Measure Ω} {P : Measure 𝒳} {X : ℕ → Ω → 𝒳}
  {F : Set (𝒳 → ℝ)}

/-- The uniform deviation over a class with finite bracketing numbers has measurable majorants, which are controlled by
the deviations of finitely many functions. -/
theorem exists_majorant_le_sum_abs_empDev (hX : ∀ i, Measurable (X i)) (hFm : ∀ f ∈ F, Measurable f)
    (hN : ∀ ε : ℝ, 0 < ε → l1BracketingNumber P (ENNReal.ofReal ε) F ≠ ⊤) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ F, ENNReal.ofReal |empDev P X n f ω|) ≤ Δ n ω) ∧
      ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (∀ g ∈ S, Measurable g ∧ Integrable g P) ∧
        ∀ n ω, Δ n ω ≤ ENNReal.ofReal (2 * ∑ g ∈ S, |empDev P X n g ω| + ε) := by
  classical
  set e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hedef
  have he : ∀ m, 0 < e m := fun m => by positivity
  choose b hb using fun m => exists_cover_of_bracketingNumber_ne_top (hN (e m) (he m))
  set S : ℕ → Finset (𝒳 → ℝ) := fun m => Finset.univ.image (fun i => (b m i).1) ∪ Finset.univ.image fun i => (b m i).2
  have hS : ∀ m, ∀ g ∈ S m, Measurable g ∧ Integrable g P := fun m g hg => by
    rcases Finset.mem_union.1 hg with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact ⟨((hb m).1 i).1.1, ((hb m).1 i).1.2.2.1⟩
    · exact ⟨((hb m).1 i).1.2.1, ((hb m).1 i).1.2.2.2⟩
  set D : ℕ → ℕ → Ω → ℝ := fun n m ω => 2 * ∑ g ∈ S m, |empDev P X n g ω| with hD
  have hDm : ∀ n m, Measurable (D n m) := fun n m => (Finset.measurable_sum _ fun g hg =>
    continuous_abs.measurable.comp (measurable_empDev P hX n (hS m g hg).1)).const_mul _
  refine ⟨fun n ω => ⨅ m, ENNReal.ofReal (D n m ω + e m), fun n => ?_, fun n ω => ?_, fun ε hε => ?_⟩
  · exact Measurable.iInf fun m => ENNReal.measurable_ofReal.comp ((hDm n m).add_const _)
  · refine iSup₂_le fun f hf => le_iInf fun m => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨i, hli, hui⟩ := (hb m).2 f hf
    obtain ⟨⟨hlm, hum, hlI, huI⟩, -, hsz⟩ := (hb m).1 i
    have hfI : Integrable f P := by
      refine ((hlI.abs).add (huI.abs)).mono' (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      have h1 := hli z; have h2 := hui z
      show ‖f z‖ ≤ |(b m i).1 z| + |(b m i).2 z|
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le ((b m i).1 z), le_abs_self ((b m i).2 z), abs_nonneg ((b m i).1 z),
        abs_nonneg ((b m i).2 z)]
    have hbd := abs_empDev_le_of_bracket X n hfI hlI huI hli hui
      (integral_sub_le_of_l1BracketSize_lt hlI huI (he m).le hsz) ω
    have h1 : |empDev P X n (b m i).1 ω| ≤ ∑ g ∈ S m, |empDev P X n g ω| :=
      Finset.single_le_sum (f := fun g => |empDev P X n g ω|) (fun g _ => abs_nonneg _)
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
    have h2 : |empDev P X n (b m i).2 ω| ≤ ∑ g ∈ S m, |empDev P X n g ω| :=
      Finset.single_le_sum (f := fun g => |empDev P X n g ω|) (fun g _ => abs_nonneg _)
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
    simp only [hD]
    linarith
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact ⟨S m, hS m, fun n ω => (iInf_le _ m).trans (ENNReal.ofReal_le_ofReal (by simp only [hD]; linarith))⟩

/-- **Uniform strong law from the pointwise strong law.** If every integrable function satisfies the strong law of large
numbers along `X` with limit `P g`, then so does, uniformly, every class with finite `L₁(P)` bracketing numbers. -/
theorem exists_majorant_ae_tendsto_of_l1Bracketing (hX : ∀ i, Measurable (X i)) (hFm : ∀ f ∈ F, Measurable f)
    (hN : ∀ ε : ℝ, 0 < ε → l1BracketingNumber P (ENNReal.ofReal ε) F ≠ ⊤)
    (hlaw : ∀ g : 𝒳 → ℝ, Measurable g → Integrable g P → ∀ᵐ ω ∂μ, Tendsto (fun n => empDev P X n g ω) atTop (𝓝 0)) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ F, ENNReal.ofReal |empDev P X n f ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) := by
  obtain ⟨Δ, h1, h2, h3⟩ := exists_majorant_le_sum_abs_empDev hX hFm hN
  refine ⟨Δ, h1, h2, ?_⟩
  choose S hS hle using fun k : ℕ => h3 (1 / ((k : ℝ) + 1)) (by positivity)
  have hall : ∀ᵐ ω ∂μ, ∀ k, ∀ g ∈ S k, Tendsto (fun n => empDev P X n g ω) atTop (𝓝 0) :=
    ae_all_iff.2 fun k => (ae_ball_iff (S k).countable_toSet).2 fun g hg => hlaw g (hS k g hg).1 (hS k g hg).2
  filter_upwards [hall] with ω hω
  have hlim : ∀ k, Tendsto (fun n => ENNReal.ofReal (2 * ∑ g ∈ S k, |empDev P X n g ω| + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal (1 / ((k : ℝ) + 1)))) := fun k => by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have := ((tendsto_finsetSum (S k) fun g hg => (hω k g hg).abs).const_mul 2).add_const (1 / ((k : ℝ) + 1))
    simpa using this
  have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ENNReal.tendsto_nhds_zero.2 fun c hc => ?_
  obtain ⟨k, hk⟩ := ((tendsto_order.1 h0).2 c hc).exists
  filter_upwards [(tendsto_order.1 (hlim k)).2 c hk] with n hn using (hle k n ω).trans hn.le

/-- **Uniform weak law from the pointwise weak law.** If every integrable function satisfies the weak law of large
numbers along `X` with limit `P g`, then so does, uniformly, every class with finite `L₁(P)` bracketing numbers. -/
theorem exists_majorant_tendsto_measure_of_l1Bracketing (hX : ∀ i, Measurable (X i)) (hFm : ∀ f ∈ F, Measurable f)
    (hN : ∀ ε : ℝ, 0 < ε → l1BracketingNumber P (ENNReal.ofReal ε) F ≠ ⊤)
    (hlaw : ∀ g : 𝒳 → ℝ, Measurable g → Integrable g P → ∀ c : ℝ, 0 < c →
      Tendsto (fun n => μ {ω | c ≤ |empDev P X n g ω|}) atTop (𝓝 0)) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ F, ENNReal.ofReal |empDev P X n f ω|) ≤ Δ n ω) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun n => μ {ω | ENNReal.ofReal c ≤ Δ n ω}) atTop (𝓝 0) := by
  obtain ⟨Δ, h1, h2, h3⟩ := exists_majorant_le_sum_abs_empDev hX hFm hN
  refine ⟨Δ, h1, h2, fun c hc => ?_⟩
  obtain ⟨S, hS, hle⟩ := h3 (c / 2) (by positivity)
  set d : ℝ := c / 4 / (S.card + 1) with hd
  have hd0 : 0 < d := by positivity
  have hsum : Tendsto (fun n => ∑ g ∈ S, μ {ω | d ≤ |empDev P X n g ω|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S fun g hg => hlaw g (hS g hg).1 (hS g hg).2 d hd0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (measure_biUnion_finset_le S _)
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
  have h4 : ∑ g ∈ S, |empDev P X n g ω| ≤ S.card * d :=
    (Finset.sum_le_card_nsmul S _ d fun g hg => (hcon g hg).le).trans_eq (nsmul_eq_mul _ _)
  have h5 : S.card * d < c / 4 := by
    rw [hd, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have h6 := (hω : ENNReal.ofReal c ≤ Δ n ω).trans (hle n ω)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  linarith

/-! ### Stationary ergodic sequences -/

/-- The strong law of large numbers for a stationary ergodic sequence, as a statement on the empirical measure. -/
theorem ae_tendsto_empDev_of_ergodic [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Ergodic T μ) {Y : Ω → 𝒳}
    (hY : Measurable Y) {g : 𝒳 → ℝ} (hgm : Measurable g) (hg : Integrable g (μ.map Y)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empDev (μ.map Y) (fun i ω => Y (T^[i] ω)) n g ω) atTop (𝓝 0) := by
  have hg' : Integrable (g ∘ Y) μ := (integrable_map_measure hgm.aestronglyMeasurable hY.aemeasurable).1 hg
  filter_upwards [MartingaleLimit.ae_tendsto_birkhoffAverage_integral_of_ergodic hT hg'] with ω hω
  have h1 := hω.sub_const (∫ y, (g ∘ Y) y ∂μ)
  rw [sub_self] at h1
  refine h1.congr fun n => ?_
  simp only [empDev, birkhoffAverage, birkhoffSum, integral_map hY.aemeasurable hgm.aestronglyMeasurable,
    Function.comp_apply, smul_eq_mul]

/-- **Uniform ergodic theorem with bracketing.** Along a stationary ergodic sequence, a class with finite `L₁`
bracketing numbers under the marginal distribution satisfies the uniform strong law of large numbers. -/
theorem exists_majorant_ae_tendsto_of_ergodic [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Ergodic T μ) {Y : Ω → 𝒳}
    (hY : Measurable Y) (hFm : ∀ f ∈ F, Measurable f)
    (hN : ∀ ε : ℝ, 0 < ε → l1BracketingNumber (μ.map Y) (ENNReal.ofReal ε) F ≠ ⊤) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ F, ENNReal.ofReal |empDev (μ.map Y) (fun i ω => Y (T^[i] ω)) n f ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) :=
  exists_majorant_ae_tendsto_of_l1Bracketing (fun i => hY.comp (hT.measurable.iterate i)) hFm hN
    fun _ hgm hg => ae_tendsto_empDev_of_ergodic hT hY hgm hg

end DependentEmpiricalProcess
