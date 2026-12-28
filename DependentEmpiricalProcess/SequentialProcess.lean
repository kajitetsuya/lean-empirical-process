/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.Equicontinuity
import DependentEmpiricalProcess.MixingEquicontinuity
import DependentEmpiricalProcess.OttavianiMixing
import DependentEmpiricalProcess.SequentialFidi
import EmpiricalProcess.Donsker.SequentialDonsker

/-!
# The sequential empirical process of strongly mixing triangular arrays

* `seqProcLInf`: the sequential empirical process `(s, f) ↦ N ^ (-1/2) ∑_{i < ⌊N s⌋} (f (X i) - E f (X i))` as an element
  of `ℓ^∞([0, 1] × 𝓕)`.
* `exists_forall_measure_max_le`: the maximal inequality over time, for block lengths chosen by the envelope condition.
* `exists_weakConv_seqProcLInf`: if the oscillation of the empirical process within the cells of finite partitions is
  small uniformly over the sample sizes up to `N n`, the sequential empirical process converges weakly to a tight
  Gaussian process with the covariances `min s t` times the long-run covariances of the functions.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing LongRunVariance EmpiricalProcess
open scoped ENNReal NNReal

namespace DependentEmpiricalProcess

section Def

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → 𝒳} {𝓕 : Set (𝒳 → ℝ)}

/-- The suprema over the class of the centered functions at the observations are finite. -/
def IsCenteredBounded (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∀ i ω, BddAbove (range fun f : 𝓕 => |(f : 𝒳 → ℝ) (X i ω) - ∫ ω, (f : 𝒳 → ℝ) (X i ω) ∂μ|)

theorem isCenteredBounded_of_envelope [IsProbabilityMeasure μ] {F : 𝒳 → ℝ} (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hF : ∀ i, Integrable (fun ω => F (X i ω)) μ) : IsCenteredBounded μ X 𝓕 := fun i ω => by
  refine ⟨F (X i ω) + ∫ ω, F (X i ω) ∂μ, ?_⟩
  rintro _ ⟨f, rfl⟩
  refine (abs_sub _ _).trans (add_le_add (hfF _ f.2 _) (abs_integral_le_integral_abs.trans ?_))
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hF i) (.of_forall fun ω => hfF _ f.2 _)

/-- **The sequential empirical process** with sample size `N`, as an element of `ℓ^∞([0, 1] × 𝓕)`. -/
noncomputable def seqProcLInf (hB : IsCenteredBounded μ X 𝓕) (N : ℕ) (ω : Ω) : LInf (Icc (0 : ℝ) 1 × 𝓕) :=
  ⟨fun p => (√(N : ℝ))⁻¹ * centeredSum μ X ⌊(N : ℝ) * (p.1 : ℝ)⌋₊ p.2.1 ω, memℓp_infty_iff.2
    ⟨(√(N : ℝ))⁻¹ * ∑ i ∈ Finset.range N, max (hB i ω).choose 0, by
      rintro _ ⟨p, rfl⟩
      simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), centeredSum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (inv_nonneg.2 (Real.sqrt_nonneg _))
      refine (Finset.sum_le_sum fun i _ => ((hB i ω).choose_spec ⟨p.2, rfl⟩).trans (le_max_left _ 0)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (natFloor_mul_le_self p.1.2.2))
        fun _ _ _ => le_max_right _ _⟩⟩

@[simp]
theorem seqProcLInf_apply (hB : IsCenteredBounded μ X 𝓕) (N : ℕ) (ω : Ω) (p : Icc (0 : ℝ) 1 × 𝓕) :
    seqProcLInf hB N ω p = (√(N : ℝ))⁻¹ * centeredSum μ X ⌊(N : ℝ) * (p.1 : ℝ)⌋₊ p.2.1 ω := rfl

end Def

section Stationary

variable {Ω 𝒳 T : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}

theorem IsStationary.measure_shift_mem (hst : IsStationary μ X) (hXm : ∀ i, Measurable (X i)) {A : Set (ℕ → 𝒳)}
    (hA : MeasurableSet A) (j : ℕ) : μ {ω | (fun i => X (j + i) ω) ∈ A} = μ {ω | (fun i => X i ω) ∈ A} := by
  have h1 : ∀ s, Measurable fun ω i => X (s + i) ω := fun s => measurable_pi_iff.2 fun i => hXm _
  have h2 : (μ.map fun ω i => X (j + i) ω) A = (μ.map fun ω i => X i ω) A := by rw [hst.map_shift hXm j]
  rwa [Measure.map_apply (h1 j) hA, Measure.map_apply (measurable_pi_iff.2 hXm) hA] at h2

/-- The suprema of the sums over a time interval have the distribution of those over an initial interval. -/
theorem IsStationary.measure_exists_lt_abs_sum_Ico [Countable T] (hst : IsStationary μ X) (hXm : ∀ i, Measurable (X i))
    {φ : T → 𝒳 → ℝ} (hφ : ∀ t, Measurable (φ t)) (y : ℝ) (j : ℕ) (K : Set ℕ) :
    μ {ω | ∃ k ∈ K, ∃ t, y < |∑ i ∈ Finset.Ico j (j + k), (φ t (X i ω) - ∫ ω, φ t (X i ω) ∂μ)|} =
      μ {ω | ∃ k ∈ K, ∃ t, y < |centeredSum μ X k (φ t) ω|} := by
  let c : T → ℝ := fun t => ∫ x, φ t x ∂μ.map (X 0)
  have hc : ∀ t i, ∫ ω, φ t (X i ω) ∂μ = c t := fun t i => by
    simp only [c]; rw [← hst.map_eq hXm i, integral_map (hXm i).aemeasurable (hφ t).aestronglyMeasurable]
  let A : Set (ℕ → 𝒳) := ⋃ k ∈ K, ⋃ t, {x | y < |∑ i ∈ Finset.range k, (φ t (x i) - c t)|}
  have hA : MeasurableSet A := .biUnion K.to_countable fun k _ => .iUnion fun t => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun i _ => ((hφ t).comp (measurable_pi_apply i)).sub_const _))
  convert hst.measure_shift_mem hXm hA j using 2
  · ext ω
    simp only [mem_ofPred_eq, A, hc, mem_iUnion, exists_prop]
    refine exists_congr fun k => and_congr_right fun _ => exists_congr fun t => ?_
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  · ext ω
    simp only [mem_ofPred_eq, A, centeredSum, hc, mem_iUnion, exists_prop]

end Stationary

section Array

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {𝒢 ℱ : ∀ n, ℕ → MeasurableSpace (Ω n)} {X : ∀ n, ℕ → Ω n → 𝒳} {b : ℕ → ℝ} {F : 𝒳 → ℝ}

/-- An envelope for the centered differences of functions. -/
theorem IsUniformEnvelope.exists_centered_envelope
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) [Nonempty ι] :
    ∃ G : 𝒳 → ℝ, IsUniformEnvelope (fun n => (μ n).map (X n 0)) b G ∧ ∀ n i ω (φ : 𝒳 → ℝ), Measurable φ →
      (∀ x, |φ x| ≤ 2 * F x) → |φ (X n i ω) - ∫ ω, φ (X n i ω) ∂μ n| ≤ G (X n i ω) := by
  obtain ⟨n₀⟩ := ‹Nonempty ι›
  have hP : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff ((hX n).measurable 0).aemeasurable).2 inferInstance
  obtain ⟨C, hC0, hC⟩ := hF.exists_forall_integral_le
  refine ⟨fun x => 2 * (F x + C), hF.mul_add (hX n₀).rate_nonneg hb zero_le_two hC0, fun n i ω φ hφ hφF => ?_⟩
  have h1 : |∫ ω, φ (X n i ω) ∂μ n| ≤ 2 * C := by
    rw [← integral_map ((hX n).measurable i).aemeasurable hφ.aestronglyMeasurable, (hst n).map_eq (hX n).measurable i]
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (((hF.memLp_two n).integrable one_le_two).const_mul 2) (.of_forall hφF)).trans ?_)
    rw [integral_const_mul]; linarith [hC n]
  refine (abs_sub _ _).trans ?_
  linarith [hφF (X n i ω)]

/-- **The maximum over time.** For a countable family of functions that are dominated by the envelope, the maximum over
`k ≤ L` of the suprema of the partial sums has the same tail as the last sum, up to a term that is arbitrarily small for
large `L`, uniformly over the rows of the array and over the families. -/
theorem exists_forall_measure_max_le [Nonempty ι] (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2)
    (hst : ∀ n, IsStationary (μ n) (X n)) (hb : Summable b)
    (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {y η : ℝ} (hy : 0 < y) (hη : 0 < η) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ (n : ι) (M L : ℕ), L₀ ≤ L → L ≤ M → ∀ (T : Type*) [Countable T] (φ : T → 𝒳 → ℝ),
      (∀ t, Measurable (φ t)) → (∀ t x, |φ t x| ≤ 2 * F x) →
      (∀ m ≤ L, μ n {ω | ∃ t, y * √M < |centeredSum (μ n) (X n) m (φ t) ω|} ≤ 1 / 2) →
      μ n {ω | ∃ k ≤ L, ∃ t, 4 * (y * √M) < |centeredSum (μ n) (X n) k (φ t) ω|} ≤
        2 * μ n {ω | ∃ t, y * √M < |centeredSum (μ n) (X n) L (φ t) ω|} + ENNReal.ofReal η := by
  obtain ⟨n₁⟩ := ‹Nonempty ι›
  have hP : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff ((hX n).measurable 0).aemeasurable).2 inferInstance
  have : Nonempty ι := ⟨n₁⟩
  obtain ⟨G, hG, hφG⟩ := hF.exists_centered_envelope hX hst hb
  set ε := min (y / 2) (min (y * η / 12) (η / 4)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨L₀, hL₀, hblock⟩ := hG.exists_blockLength (hX n₁).antitone_rate hb.tendsto_atTop_zero hε0
  refine ⟨L₀, hL₀, fun n M L hL hLM T _ φ hφ hφF hhalf => ?_⟩
  obtain ⟨q, hq0, hqL, hqb, hqG⟩ := hblock L hL n
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL₀.trans_le hL
  have hM0 : (0 : ℝ) < M := hL0.trans_le (by exact_mod_cast hLM)
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  have hsLM : √(L : ℝ) ≤ √M := Real.sqrt_le_sqrt (by exact_mod_cast hLM)
  let Y : ℕ → T → Ω n → ℝ := fun i t ω => φ t (X n i ω) - ∫ ω, φ t (X n i ω) ∂μ n
  have hXm := (hX n).measurable
  have hmain := measure_exists_lt_abs_sum_range_le (Y := Y) (y := y * √M) (n := L) (hX n).past_mono (hX n).past_le (hX n).future_anti
    (fun i t => ((hφ t).comp ((hX n).measurable_past i)).sub_const _)
    (fun i t => ((hφ t).comp ((hX n).measurable_future i)).sub_const _) (hX n).mixing hq0 (by positivity) fun j hj => by
      refine le_trans ?_ (hhalf (L - j) (Nat.sub_le _ _))
      have h1 := (hst n).measure_exists_lt_abs_sum_Ico hXm hφ (y * √M) j {L - j}
      simp only [mem_singleton_iff, exists_eq_left, Nat.add_sub_cancel' hj] at h1
      exact h1.le
  refine hmain.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hwin := measure_exists_window_le (μ := μ n) (Y := Y) (G := fun i ω => G (X n i ω)) (n := L) (q := q)
    (M := ε * √L / q) (y := y * √M) (fun i => hG.measurable.comp (hXm i)) (fun i t ω => hφG n i ω _ (hφ t) (hφF t))
    (by positivity) (by positivity) (by
      rw [mul_div_cancel₀ _ hq.ne']
      have : ε ≤ y / 2 := min_le_left _ _
      calc ε * √L ≤ y / 2 * √M := by gcongr
        _ = _ := by ring)
  have hsum : ENNReal.ofReal (2 / (y * √M)) * ∑ i ∈ Finset.range L, ∫⁻ ω in {ω | ε * √L / q < G (X n i ω)},
      ENNReal.ofReal (G (X n i ω)) ∂μ n ≤ ENNReal.ofReal (η / 6) := by
    have h1 : ∀ i, ∫⁻ ω in {ω | ε * √L / q < G (X n i ω)}, ENNReal.ofReal (G (X n i ω)) ∂μ n =
        ∫⁻ x in {x | ε * √L / q < G x}, ENNReal.ofReal (G x) ∂(μ n).map (X n 0) := fun i => by
      rw [← (hst n).map_eq hXm i, setLIntegral_map (measurableSet_lt measurable_const hG.measurable)
        hG.measurable.ennreal_ofReal (hXm i)]
      rfl
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (L : ℝ≥0∞) = ENNReal.ofReal √L * ENNReal.ofReal √L := by
      rw [← ENNReal.ofReal_mul hsL.le, Real.mul_self_sqrt hL0.le, ENNReal.ofReal_natCast]
    rw [h2, mul_assoc, ← mul_assoc]
    refine (mul_le_mul_right hqG _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ε ≤ y * η / 12 := (min_le_right _ _).trans (min_le_left _ _)
    calc 2 / (y * √M) * √L * ε ≤ 2 / (y * √M) * √M * (y * η / 12) := by gcongr
      _ = η / 6 := by field_simp; ring
  have hrate : ((L / q + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (b q / 2) ≤ ENNReal.ofReal (η / 4) := by
    have hbq := (hX n).rate_nonneg q
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((L / q + 1 : ℕ) : ℝ) ≤ 2 * (L / q) := by
      push_cast
      have h2 : ((L / q : ℕ) : ℝ) ≤ L / q := Nat.cast_div_le
      have h3 : (1 : ℝ) ≤ L / q := by rw [le_div_iff₀ hq, one_mul]; exact_mod_cast hqL
      linarith
    have h4 : ε ≤ η / 4 := (min_le_right _ _).trans (min_le_right _ _)
    calc ((L / q + 1 : ℕ) : ℝ) * (b q / 2) ≤ 2 * (L / q) * (b q / 2) := by gcongr
      _ = L * b q / q := by ring
      _ ≤ ε := by rw [div_le_iff₀ hq]; exact hqb
      _ ≤ _ := h4
  calc _ ≤ 3 * ENNReal.ofReal (η / 6) + 2 * ENNReal.ofReal (η / 4) :=
        add_le_add (mul_le_mul_right (hwin.trans hsum) _) (mul_le_mul_right hrate _)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **The oscillation over time and within the cells of a partition.** Uniform bounds for each sample size up to `N n`
give bounds for the maximum. -/
theorem exists_cells_max [l.NeBot] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (hfm : ∀ f ∈ 𝓕, Measurable f) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧ ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (hosc : ∀ x > 0, ∀ η > 0, ∃ (m : ℕ) (cell : 𝓕 → Fin m), ∀ᶠ n in l, ∀ k ≤ N n,
      μ n {ω | ∃ f g : 𝓕, cell f = cell g ∧ x * √(N n) < |centeredSum (μ n) (X n) k (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η) {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ (m : ℕ) (cell : 𝓕 → Fin m), ∀ᶠ n in l,
      μ n {ω | ∃ k ≤ N n, ∃ f g : 𝓕, cell f = cell g ∧
        x * √(N n) < |centeredSum (μ n) (X n) k (fun y => f.1 y - g.1 y) ω|} ≤ ENNReal.ofReal η := by
  have hι : Nonempty ι := l.nonempty_of_neBot
  have hP : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff ((hX n).measurable 0).aemeasurable).2 inferInstance
  have := h𝓖c.to_subtype
  obtain ⟨m, cell₀, hcell₀⟩ := hosc (x / 4) (by positivity) (min (1 / 2) (η / 4)) (by positivity)
  obtain ⟨L₀, hL₀, hmax⟩ := exists_forall_measure_max_le hX hst hb hF (y := x / 4) (η := η / 2) (by positivity) (by positivity)
  let cell₁ : 𝓖 → Fin m := fun g => cell₀ ⟨g.1, h𝓖 g.2⟩
  obtain ⟨cell, hcell⟩ := exists_cells_of_forall_tendsto_family (fun n => (hX n).measurable)
    (fun n => (hst n).map_eq (hX n).measurable) h𝓖 hfm hfF
    (fun n => (hF.memLp_two n).integrable one_le_two) happrox cell₁
  refine ⟨m, cell, ?_⟩
  filter_upwards [hcell₀, hN.eventually_ge_atTop L₀] with n hn hnL
  let T := {p : 𝓖 × 𝓖 // cell₁ p.1 = cell₁ p.2}
  let φ : T → 𝒳 → ℝ := fun p y => p.1.1.1 y - p.1.2.1 y
  have hle : ∀ k ≤ N n, μ n {ω | ∃ t, x / 4 * √(N n) < |centeredSum (μ n) (X n) k (φ t) ω|} ≤
      ENNReal.ofReal (min (1 / 2) (η / 4)) := fun k hk => (measure_mono fun ω hω => by
        obtain ⟨t, ht⟩ := hω
        exact ⟨⟨_, h𝓖 t.1.1.2⟩, ⟨_, h𝓖 t.1.2.2⟩, t.2, ht⟩).trans (hn k hk)
  have h1 := hmax n (N n) (N n) hnL le_rfl T φ
    (fun t => (hfm _ (h𝓖 t.1.1.2)).sub (hfm _ (h𝓖 t.1.2.2)))
    (fun t y => (abs_sub _ _).trans (by linarith [hfF _ (h𝓖 t.1.1.2) y, hfF _ (h𝓖 t.1.2.2) y]))
    fun k hk => (hle k hk).trans ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp))
  refine (measure_mono ?_).trans (h1.trans ?_)
  · rintro ω ⟨k, hk, f, g, hfg, hlt⟩
    obtain ⟨s, t, hst, h2⟩ := hcell n k _ ω ⟨f, g, hfg, hlt⟩
    refine ⟨k, hk, ⟨(s, t), hst⟩, ?_⟩
    rw [show 4 * (x / 4 * √(N n : ℝ)) = x * √(N n) by ring]
    exact h2
  · calc 2 * μ n _ + ENNReal.ofReal (η / 2) ≤ 2 * ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 2) :=
          add_le_add (mul_le_mul_right ((hle _ le_rfl).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) _) le_rfl
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

theorem tendsto_mul_gaussianReal_tail {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    Tendsto (fun K : ℕ => (K : ℝ) * (2 * Real.exp (-(y ^ 2 / (2 * (σ / K)))))) atTop (𝓝 0) := by
  have hc : 0 < y ^ 2 / (2 * σ) := by positivity
  have h2 := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul (2 / (y ^ 2 / (2 * σ))))
  rw [mul_zero] at h2
  refine h2.congr fun K => ?_
  simp only [Function.comp_apply, pow_one]
  rw [show -(y ^ 2 / (2 * σ) * (K : ℝ)) = -(y ^ 2 / (2 * (σ / K))) by
    rcases eq_or_ne (K : ℝ) 0 with h | h
    · simp [h]
    · field_simp]
  field_simp

theorem gaussianReal_abs_ge_le {v : ℝ≥0} {w y : ℝ} (hvw : (v : ℝ) ≤ w) (hw : 0 < w) (hy : 0 ≤ y) :
    gaussianReal 0 v {x | y ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(y ^ 2 / (2 * w)))) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → t * y ≥ 0 := fun t ht => mul_nonneg ht hy
  have key : ∀ s : ℝ, |s| = 1 → (gaussianReal 0 v).real {x | y ≤ s * x} ≤ Real.exp (-(y ^ 2 / (2 * w))) := fun s hs => by
    have hmgf : ∀ t, mgf (fun x : ℝ => s * x) (gaussianReal 0 v) t = Real.exp (v * t ^ 2 / 2) := fun t => by
      have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (t * s)
      have h3 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      simp only [mgf, id] at h2 ⊢
      rw [show (fun x : ℝ => Real.exp (t * (s * x))) = fun x => Real.exp (t * s * x) by ext x; ring_nf, h2]
      congr 1; rw [mul_pow, h3]; ring
    have h4 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := fun x => s * x) y (t := y / w) (by positivity) (by
      have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (y / w * s)
      refine this.congr (.of_forall fun x => ?_)
      simp only; congr 1; ring)
    refine h4.trans ?_
    rw [hmgf, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    calc -(y / w) * y + v * (y / w) ^ 2 / 2 ≤ -(y / w) * y + w * (y / w) ^ 2 / 2 := by gcongr
      _ = _ := by field_simp; ring
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : {x : ℝ | y ≤ |x|} ⊆ {x | y ≤ 1 * x} ∪ {x | y ≤ -1 * x} := fun x hx => by
    rcases le_abs.1 (show y ≤ |x| from hx) with h | h
    · left; simpa using h
    · right; simpa using h
  refine (measureReal_mono h5).trans ((measureReal_union_le _ _).trans ?_)
  linarith [key 1 (by simp), key (-1) (by simp)]

/-- The index of the time interval that contains `s`, when `[0, 1]` is divided into `K` intervals. -/
noncomputable def timeCell (K : ℕ) (s : ℝ) : ℕ := min ⌊(K : ℝ) * s⌋₊ (K - 1)

theorem timeCell_lt {K : ℕ} (hK : 0 < K) (s : ℝ) : timeCell K s < K := (min_le_right _ _).trans_lt (by omega)

/-- **The oscillation over time.** For one function the increments of the partial sum process over short time intervals
are uniformly small. -/
theorem exists_forall_timeCell [l.NeBot] [l.IsCountablyGenerated] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {h : 𝒳 → ℝ} (hh : Measurable h)
    (hhF : ∀ x, |h x| ≤ F x) {γ : ℕ → ℝ}
    (hγ : ∀ k, Tendsto (fun n => cov[fun ω => h (X n 0 ω), fun ω => h (X n k ω); μ n]) l (𝓝 (γ k)))
    {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n in l, μ n {ω | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, timeCell K s = timeCell K t ∧
      x * √(N n) < |centeredSum (μ n) (X n) ⌊(N n : ℝ) * s⌋₊ h ω - centeredSum (μ n) (X n) ⌊(N n : ℝ) * t⌋₊ h ω|} ≤
        ENNReal.ofReal η := by
  have hι : Nonempty ι := l.nonempty_of_neBot
  have hP : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff ((hX n).measurable 0).aemeasurable).2 inferInstance
  have hNr : Tendsto (fun n => (N n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  set y := x / 8 with hy
  have hy0 : 0 < y := by positivity
  set σ := 2 * (|γ 0 + ∑' k, (γ (k + 1) + γ (k + 1))| + 1) with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨B, hB0, hB⟩ := hF.exists_forall_betaNormSq_le
  have hcheb : ∀ n m, ∀ M : ℕ, 0 < M → μ n {ω | y * √M < |centeredSum (μ n) (X n) m h ω|} ≤
      ENNReal.ofReal (m * (512 * B) / (y ^ 2 * M)) := fun n m M hM => by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 := (lintegral_centeredSum_sq_le (hX n) (fun i => (hst n).map_eq (hX n).measurable i) hh m).trans
      (mul_le_mul_right (mul_le_mul_right ((betaNormSq_mono_ae (.of_forall fun z => (hhF z).trans (le_abs_self _))).trans (hB n)) _) _)
    have h2 := mul_meas_ge_le_lintegral₀ (μ := μ n) ((measurable_centeredSum (μ := μ n) (hX n).measurable m hh).eNorm.pow_const 2).aemeasurable
      (ENNReal.ofReal (y ^ 2 * M))
    have h3 : μ n {ω | y * √M < |centeredSum (μ n) (X n) m h ω|} ≤
        μ n {ω | ENNReal.ofReal (y ^ 2 * M) ≤ ‖centeredSum (μ n) (X n) m h ω‖ₑ ^ 2} := measure_mono fun ω hω => by
      have h4 : (y * √M) ^ 2 ≤ |centeredSum (μ n) (X n) m h ω| ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt (show y * √M < _ from hω)) 2
      rw [mul_pow, Real.sq_sqrt hM0.le] at h4
      change ENNReal.ofReal (y ^ 2 * M) ≤ ‖centeredSum (μ n) (X n) m h ω‖ₑ ^ 2
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h4
    have h5 := ((mul_le_mul_right h3 _).trans h2).trans h1
    rw [← ofReal_measureReal (measure_ne_top (μ n) _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 512),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    rw [← ofReal_measureReal (measure_ne_top (μ n) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]; exact h5
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 ((tendsto_order.1 (tendsto_mul_gaussianReal_tail hσ0 hy0)).2 (η / 8) (by positivity))
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge (2048 * B / y ^ 2)
  refine ⟨max (max K₁ K₂) 2, by simp, fun K hK => ?_⟩
  have hKK₁ : K₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hKK₂ : (K₂ : ℝ) ≤ K := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hK2 : 2 ≤ K := (le_max_right _ _).trans hK
  have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hK0 : (0 : ℝ) < K := by linarith
  have hs : 2 / (K : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hK0]; exact hK2r⟩
  let L : ι → ℕ := fun n => ⌊(N n : ℝ) * (2 / K)⌋₊
  have hLN : ∀ n, L n ≤ N n := fun n => natFloor_mul_le_self hs.2
  have hLt : Tendsto L l atTop := tendsto_nat_floor_atTop.comp (hNr.atTop_mul_const (by positivity))
  -- the last sum in a block
  have hlast : ∀ᶠ n in l, μ n {ω | y * √(N n) < |centeredSum (μ n) (X n) (L n) h ω|} ≤ ENNReal.ofReal (η / (4 * K)) := by
    have h1 := tendstoInDistribution_partialSum hN hX (fun n => (hst n).isPairwiseStationary (hX n).measurable) hb hF hh hhF hγ hs
    have hcl : IsClosed {v : ℝ | y ≤ |v|} := isClosed_le continuous_const continuous_abs
    have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h1.tendsto hcl
    set v := (2 / (K : ℝ) * (γ 0 + ∑' k, (γ (k + 1) + γ (k + 1)))).toNNReal with hv
    have hvw : (v : ℝ) ≤ σ / K := by
      rw [hv, Real.coe_toNNReal']
      refine max_le ?_ (by positivity)
      calc 2 / (K : ℝ) * (γ 0 + ∑' k, (γ (k + 1) + γ (k + 1))) ≤ 2 / (K : ℝ) * (|γ 0 + ∑' k, (γ (k + 1) + γ (k + 1))| + 1) := by
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
        _ = σ / K := by rw [hσ]; ring
    have h3 : gaussianReal 0 v {v : ℝ | y ≤ |v|} < ENNReal.ofReal (η / (4 * K)) := by
      refine (gaussianReal_abs_ge_le hvw (by positivity) hy0.le).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
      have := hK₁ K hKK₁
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h4 : l.limsup (fun n => μ n {ω | y ≤ |(√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) (L n) h ω|}) <
        ENNReal.ofReal (η / (4 * K)) := by
      refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h2) (lt_of_le_of_lt (le_of_eq ?_) h3)
      · refine congrArg (limsup · l) (funext fun n => ?_)
        change _ = (μ n).map _ _
        rw [Measure.map_apply_of_aemeasurable (h1.forall_aemeasurable n) hcl.measurableSet]
        rfl
      · change (gaussianReal 0 v).map id _ = _
        rw [Measure.map_id]
    filter_upwards [eventually_lt_of_limsup_lt h4, hN.eventually_ge_atTop 1] with n hn hn1
    have hsN : 0 < √(N n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    refine (measure_mono fun ω hω => ?_).trans hn.le
    change y ≤ |(√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) (L n) h ω|
    rw [abs_mul, abs_of_pos (inv_pos.2 hsN), inv_mul_eq_div, le_div_iff₀ hsN]
    exact le_of_lt hω
  obtain ⟨L₀, hL₀, hmax⟩ := exists_forall_measure_max_le hX hst hb hF hy0 (show 0 < η / (2 * K) by positivity)
  filter_upwards [hlast, hLt.eventually_ge_atTop L₀, hNr.eventually_ge_atTop (2 * K)] with n hn hnL hnN
  have hN0 : (0 : ℝ) < N n := by linarith
  have hblock : μ n {ω | ∃ k ≤ L n, 4 * (y * √(N n)) < |centeredSum (μ n) (X n) k h ω|} ≤ ENNReal.ofReal (η / K) := by
    have h1 := hmax n (N n) (L n) hnL (hLN n) Unit (fun _ => h) (fun _ => hh)
      (fun _ z => (hhF z).trans (by linarith [hF.nonneg z])) fun m hm => by
        simp only [exists_const]
        refine (hcheb n m (N n) (by exact_mod_cast hN0)).trans ?_
        have h2 : (m : ℝ) ≤ N n * (2 / K) := (Nat.cast_le.2 hm).trans (Nat.floor_le (by positivity))
        have h3 : 2048 * B ≤ K * y ^ 2 := by
          have := hK₂.trans hKK₂; rwa [div_le_iff₀ (by positivity)] at this
        rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity)]
        calc (m : ℝ) * (512 * B) ≤ N n * (2 / K) * (512 * B) := by gcongr
          _ = N n / (2 * K) * (2048 * B) := by field_simp; ring
          _ ≤ N n / (2 * K) * (K * y ^ 2) := by gcongr
          _ = _ := by field_simp
    simp only [exists_const] at h1
    refine h1.trans ((add_le_add (mul_le_mul_right hn _) le_rfl).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp; ring
  let E : ℕ → Set (Ω n) := fun j => {ω | ∃ k ≤ L n, 4 * (y * √(N n)) <
    |∑ i ∈ Finset.Ico (N n * j / K) (N n * j / K + k), (h (X n i ω) - ∫ ω, h (X n i ω) ∂μ n)|}
  have hE : ∀ j, μ n (E j) ≤ ENNReal.ofReal (η / K) := fun j => by
    have h1 := (hst n).measure_exists_lt_abs_sum_Ico (T := Unit) (hX n).measurable (φ := fun _ => h) (fun _ => hh)
      (4 * (y * √(N n))) (N n * j / K) (Iic (L n))
    simp only [exists_const, mem_Iic] at h1
    exact h1.le.trans hblock
  have hKn : 0 < K := by omega
  have hsub : {ω | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, timeCell K s = timeCell K t ∧
      x * √(N n) < |centeredSum (μ n) (X n) ⌊(N n : ℝ) * s⌋₊ h ω - centeredSum (μ n) (X n) ⌊(N n : ℝ) * t⌋₊ h ω|} ⊆
      ⋃ j ∈ Finset.range K, E j := by
    rintro ω ⟨s, hs, t, ht, hst', hlt⟩
    set j := timeCell K s with hj
    refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (timeCell_lt hKn s), ?_⟩
    by_contra hcon
    have h1 : ∀ k ≤ L n, |∑ i ∈ Finset.Ico (N n * j / K) (N n * j / K + k), (h (X n i ω) - ∫ ω, h (X n i ω) ∂μ n)| ≤
        4 * (y * √(N n)) := fun k hk => not_lt.1 fun h => hcon ⟨k, hk, h⟩
    have h2 : ∀ r ∈ Icc (0 : ℝ) 1, timeCell K r = j → |centeredSum (μ n) (X n) ⌊(N n : ℝ) * r⌋₊ h ω -
        centeredSum (μ n) (X n) (N n * j / K) h ω| ≤ 4 * (y * √(N n)) := fun r hr hrj => by
      obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 (natFloor_mem_block (n := N n) hKn hr.1 hr.2 hrj)
      have h5 : ⌊(N n : ℝ) * r⌋₊ - N n * j / K ≤ L n := by
        have h6 : (⌊(N n : ℝ) * r⌋₊ : ℝ) ≤ N n * (j + 1) / K := by
          refine (Nat.cast_le.2 (h4.trans (min_le_right _ _))).trans (Nat.cast_div_le.trans (le_of_eq ?_)); push_cast; rfl
        have h7 : (N n * j : ℝ) / K < (N n * j / K : ℕ) + 1 := by
          rw [div_lt_iff₀ hK0, add_mul, one_mul]; exact_mod_cast Nat.lt_div_mul_add hKn
        have h8 : (N n : ℝ) * (2 / K) < L n + 1 := Nat.lt_floor_add_one _
        have h9 : (2 : ℝ) ≤ N n / K := by rw [le_div_iff₀ hK0]; exact hnN
        have h10 : (⌊(N n : ℝ) * r⌋₊ : ℝ) < (L n : ℝ) + (N n * j / K : ℕ) + 1 := by
          have e1 : (N n : ℝ) * (j + 1) / K = N n * j / K + N n / K := by ring
          have e2 : (N n : ℝ) * (2 / K) = N n / K + N n / K := by ring
          rw [e1] at h6; rw [e2] at h8; linarith
        have h11 : ⌊(N n : ℝ) * r⌋₊ < L n + N n * j / K + 1 := by exact_mod_cast h10
        omega
      have h6 := h1 _ h5
      rw [Nat.add_sub_cancel' h3] at h6
      have h7 := Finset.sum_range_add_sum_Ico (fun i => h (X n i ω) - ∫ ω, h (X n i ω) ∂μ n) h3
      rw [centeredSum, centeredSum, ← h7, add_sub_cancel_left]
      exact h6
    have h3 := h2 s hs rfl
    have h4 := h2 t ht hst'.symm
    rw [abs_sub_comm] at h4
    have h5 := abs_sub_le (centeredSum (μ n) (X n) ⌊(N n : ℝ) * s⌋₊ h ω) (centeredSum (μ n) (X n) (N n * j / K) h ω)
      (centeredSum (μ n) (X n) ⌊(N n : ℝ) * t⌋₊ h ω)
    have h6 : x * √(N n) = 4 * (y * √(N n)) + 4 * (y * √(N n)) := by rw [hy]; ring
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => hE j).trans (le_of_eq ?_)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hK0.le]
  congr 1; field_simp

/-- **The sequential empirical process of a strongly mixing triangular array.** The rows are strictly stationary, with a
common mixing rate, the class is pointwise measurable with an envelope `F`, and the covariances at each lag converge. If
the oscillation of the empirical process within the cells of finite partitions of the class is small uniformly over the
sample sizes up to `N n`, the sequential empirical process converges weakly in `ℓ^∞([0, 1] × 𝓕)` to a tight limit. The
finite-dimensional distributions of the limit are normal, with the covariances `min s t` times the long-run covariances of
the functions.

Functions that depend on the row are covered: replace the observations by the pairs of the row and the observation. -/
theorem exists_weakConv_seqProcLInf [l.NeBot] [l.IsCountablyGenerated] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hfm : ∀ f ∈ 𝓕, Measurable f) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧ ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    {Γ : ℕ → Matrix 𝓕 𝓕 ℝ}
    (hΓ : ∀ k (f g : 𝓕), Tendsto (fun n => cov[fun ω => f.1 (X n 0 ω), fun ω => g.1 (X n k ω); μ n]) l (𝓝 (Γ k f g)))
    (hosc : ∀ x > 0, ∀ η > 0, ∃ (m : ℕ) (cell : 𝓕 → Fin m), ∀ᶠ n in l, ∀ k ≤ N n,
      μ n {ω | ∃ f g : 𝓕, cell f = cell g ∧ x * √(N n) < |centeredSum (μ n) (X n) k (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η) (hB : ∀ n, IsCenteredBounded (μ n) (X n) 𝓕) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv μ (fun n ω => seqProcLInf (hB n) (N n) ω) l ν ∧
      ∀ k (φ : Fin k → Icc (0 : ℝ) 1 × 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
        (Matrix.of fun i j => min ((φ i).1 : ℝ) (φ j).1 * longRunCovariance Γ (φ i).2 (φ j).2) := by
  classical
  have hI : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hP : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff ((hX n).measurable 0).aemeasurable).2 inferInstance
  have hXm := fun n => (hX n).measurable
  refine exists_weakConv_of_tendstoInDistribution (Z := fun n ω => seqProcLInf (hB n) (N n) ω)
    (fun n p => (measurable_centeredSum (hXm n) _ (hfm _ p.2.2)).const_mul _)
    (fun k φ => multivariateGaussian 0
      (Matrix.of fun i j => min ((φ i).1 : ℝ) (φ j).1 * longRunCovariance Γ (φ i).2 (φ j).2)) (fun k φ => ?_)
    fun x hx η hη => ?_
  · exact tendstoInDistribution_partialSums (h := fun j => (φ j).2.1) (Γ := fun r => Matrix.of fun i j => Γ r (φ i).2 (φ j).2)
      (s := fun j => (φ j).1) hN hX (fun n => (hst n).isPairwiseStationary (hXm n)) hb hF (fun j => hfm _ (φ j).2.2)
      (fun j => hfF _ (φ j).2.2) (fun r i j => hΓ r _ _) fun j => (φ j).1.2
  obtain ⟨m, cell, hcell⟩ := exists_cells_max hN hX hst hb hF hfm hfF h𝓖 h𝓖c happrox hosc (x := x / 3) (η := η / 2)
    (by positivity) (by positivity)
  -- one function in each cell
  have hrep : ∀ c : Fin m, ∃ f : 𝓕, (∃ g, cell g = c) → cell f = c := fun c => by
    by_cases h : ∃ g, cell g = c
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary _, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  have hη' : 0 < η / (2 * (m + 1)) := by positivity
  have htime := fun c : Fin m => exists_forall_timeCell hN hX hst hb hF (hfm _ (rep c).2) (hfF _ (rep c).2)
    (fun k => hΓ k (rep c) (rep c)) (show 0 < x / 3 by positivity) hη'
  choose K₀ hK₀0 hK₀ using htime
  set K := Finset.univ.sup K₀ + 1 with hK
  have hKpos : 0 < K := Nat.succ_pos _
  have hKc : ∀ c, K₀ c ≤ K := fun c => (Finset.le_sup (Finset.mem_univ c)).trans (Nat.le_succ _)
  refine ⟨K * m, fun p => finProdFinEquiv (⟨timeCell K p.1, timeCell_lt hKpos _⟩, cell p.2), ?_⟩
  filter_upwards [hcell, eventually_all.2 fun c => hK₀ c K (hKc c), hN.eventually_ge_atTop 1] with n h1 h2 hn1
  have hsN : 0 < √(N n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  let A := {ω | ∃ k ≤ N n, ∃ f g : 𝓕, cell f = cell g ∧
    x / 3 * √(N n) < |centeredSum (μ n) (X n) k (fun y => f.1 y - g.1 y) ω|}
  let B : Fin m → Set (Ω n) := fun c => {ω | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, timeCell K s = timeCell K t ∧
    x / 3 * √(N n) < |centeredSum (μ n) (X n) ⌊(N n : ℝ) * s⌋₊ (rep c).1 ω - centeredSum (μ n) (X n) ⌊(N n : ℝ) * t⌋₊ (rep c).1 ω|}
  have hint : ∀ f ∈ 𝓕, ∀ i, Integrable (fun ω => f (X n i ω)) (μ n) := fun f hf => (hst n).integrable_comp (hXm n) (hfm f hf)
    (((hF.memLp_two n).integrable one_le_two).mono' (hfm f hf).aestronglyMeasurable (.of_forall (hfF f hf)))
  have hsub : {ω | ∃ p q : Icc (0 : ℝ) 1 × 𝓕,
      finProdFinEquiv ((⟨timeCell K p.1, timeCell_lt hKpos _⟩ : Fin K), cell p.2) =
        finProdFinEquiv ((⟨timeCell K q.1, timeCell_lt hKpos _⟩ : Fin K), cell q.2) ∧
      x < |seqProcLInf (hB n) (N n) ω p - seqProcLInf (hB n) (N n) ω q|} ⊆ A ∪ ⋃ c, B c := by
    rintro ω ⟨p, q, hpq, hlt⟩
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨hA, hBn⟩ := hcon
    obtain ⟨ht, hc⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective hpq)
    replace ht : timeCell K p.1 = timeCell K q.1 := congrArg Fin.val ht
    replace hc : cell p.2 = cell q.2 := hc
    set f := rep (cell p.2) with hf
    have hfc : cell f = cell p.2 := hrep _ ⟨_, rfl⟩
    have h3 : ∀ r : Icc (0 : ℝ) 1 × 𝓕, cell r.2 = cell f → |centeredSum (μ n) (X n) ⌊(N n : ℝ) * (r.1 : ℝ)⌋₊ r.2.1 ω -
        centeredSum (μ n) (X n) ⌊(N n : ℝ) * (r.1 : ℝ)⌋₊ f.1 ω| ≤ x / 3 * √(N n) := fun r hr => by
      rw [← centeredSum_sub (hint _ r.2.2) (hint _ f.2)]
      exact not_lt.1 fun h => hA ⟨_, natFloor_mul_le_self r.1.2.2, r.2, f, hr, h⟩
    have h4 := h3 p hfc.symm
    have h5 := h3 q (hc.symm.trans hfc.symm)
    have h6 : |centeredSum (μ n) (X n) ⌊(N n : ℝ) * (p.1 : ℝ)⌋₊ f.1 ω - centeredSum (μ n) (X n) ⌊(N n : ℝ) * (q.1 : ℝ)⌋₊ f.1 ω| ≤
        x / 3 * √(N n) := not_lt.1 fun h => hBn (cell p.2) ⟨p.1, p.1.2, q.1, q.1.2, ht, h⟩
    rw [seqProcLInf_apply, seqProcLInf_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hsN), inv_mul_eq_div,
      lt_div_iff₀ hsN] at hlt
    rw [abs_le] at h4 h5 h6
    rcases lt_abs.1 hlt with h | h <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun c _ => h2 c))).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (m : ℝ) * (η / (2 * (m + 1))) ≤ η / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith

/-- **Small sample sizes do not matter.** If the oscillation at the scale `√k` is small for all sample sizes `k ≥ n₀`, the
oscillation at the scale `√(N n)` is small for all sample sizes `k ≤ N n`. -/
theorem eventually_forall_measure_le (hN : Tendsto N l atTop) (hXm : ∀ n i, Measurable (X n i))
    (hPi : ∀ n i, (μ n).map (X n i) = (μ n).map (X n 0)) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F)
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hfm : ∀ f ∈ 𝓕, Measurable f) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {x η : ℝ} (hx : 0 < x)
    (hη : 0 < η) {m : ℕ} {cell : 𝓕 → Fin m} {n₀ : ℕ} (h : ∀ᶠ n in l, ∀ k ≥ n₀, k ≤ N n →
      μ n {ω | ∃ f g : 𝓕, cell f = cell g ∧ x * √k < |centeredSum (μ n) (X n) k (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η) :
    ∀ᶠ n in l, ∀ k ≤ N n,
      μ n {ω | ∃ f g : 𝓕, cell f = cell g ∧ x * √(N n) < |centeredSum (μ n) (X n) k (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η := by
  have hP : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hXm n 0).aemeasurable).2 inferInstance
  obtain ⟨C, hC0, hC⟩ := hF.exists_forall_integral_le
  have hF0 := hF.nonneg
  have hFX : ∀ n i, Integrable (fun ω => F (X n i ω)) (μ n) := fun n i => by
    have h1 : Integrable F ((μ n).map (X n i)) := by rw [hPi n i]; exact (hF.memLp_two n).integrable one_le_two
    exact h1.comp_measurable (hXm n i)
  have hFC : ∀ n i, ∫ ω, F (X n i ω) ∂μ n ≤ C := fun n i => by
    rw [← integral_map (hXm n i).aemeasurable hF.measurable.aestronglyMeasurable, hPi n i]; exact hC n
  have hfX : ∀ f ∈ 𝓕, ∀ n i, Integrable (fun ω => f (X n i ω)) (μ n) := fun f hf n i =>
    (hFX n i).mono' ((hfm f hf).comp (hXm n i)).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hfF f hf _)
  -- the sums over the first `n₀` observations
  set W : ∀ n, Ω n → ℝ := fun n ω => ∑ i ∈ Finset.range n₀, 2 * (F (X n i ω) + C) with hW
  have hW0 : ∀ n ω, 0 ≤ W n ω := fun n ω => Finset.sum_nonneg fun i _ => mul_nonneg zero_le_two (add_nonneg (hF0 _) hC0)
  have hFi : ∀ n i, Integrable (fun ω => 2 * (F (X n i ω) + C)) (μ n) := fun n i =>
    ((hFX n i).add (integrable_const C)).const_mul 2
  have hWi : ∀ n, Integrable (W n) (μ n) := fun n => integrable_finsetSum _ fun i _ => hFi n i
  have hWC : ∀ n, ∫ ω, W n ω ∂μ n ≤ n₀ * (4 * C) := fun n => by
    simp only [hW]
    rw [integral_finsetSum _ fun i _ => hFi n i]
    refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ 4 * C)).trans (by simp)
    rw [integral_const_mul, integral_add (hFX n i) (integrable_const C)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [hFC n i]
  have hWle : ∀ n, ∀ k ≤ n₀, ∀ ω, ∀ f g : 𝓕, |centeredSum (μ n) (X n) k (fun y => f.1 y - g.1 y) ω| ≤ W n ω :=
    fun n k hk ω f g => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun i _ _ =>
        mul_nonneg zero_le_two (add_nonneg (hF0 _) hC0)))
    have h2 : ∀ h : 𝓕, |h.1 (X n i ω) - ∫ ω, h.1 (X n i ω) ∂μ n| ≤ F (X n i ω) + C := fun h =>
      (abs_sub _ _).trans (add_le_add (hfF _ h.2 _) (abs_integral_le_integral_abs.trans
        ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hFX n i)
          (.of_forall fun ω => hfF _ h.2 _)).trans (hFC n i))))
    rw [integral_sub (hfX _ f.2 n i) (hfX _ g.2 n i), show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) from
      fun _ _ _ _ => by ring]
    exact (abs_sub _ _).trans (by linarith [h2 f, h2 g])
  have hlim : Tendsto (fun n => x * √(N n : ℝ)) l atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp hN).const_mul_atTop hx
  filter_upwards [h, hlim.eventually_ge_atTop ((n₀ * (4 * C) + 1) / η)] with n h1 h2 k hk
  have hpos : 0 < x * √(N n : ℝ) := lt_of_lt_of_le (by positivity) h2
  rcases le_total k n₀ with hk0 | hk0
  · refine (measure_mono (t := {ω | x * √(N n : ℝ) ≤ W n ω}) ?_).trans ?_
    · rintro ω ⟨f, g, -, h⟩
      exact (h.trans_le (hWle n k hk0 ω f g)).le
    · have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall (hW0 n)) (hWi n) (x * √(N n : ℝ))
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hη] at h2
      have h4 := hWC n
      by_contra hcon
      have h5 := mul_lt_mul_of_pos_left (not_le.1 hcon) hpos
      linarith
  refine (measure_mono ?_).trans (h1 k hk0 hk)
  rintro ω ⟨f, g, hfg, h⟩
  refine ⟨f, g, hfg, lt_of_le_of_lt ?_ h⟩
  have : √(k : ℝ) ≤ √(N n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk)
  exact mul_le_mul_of_nonneg_left this hx.le

end Array

end DependentEmpiricalProcess
