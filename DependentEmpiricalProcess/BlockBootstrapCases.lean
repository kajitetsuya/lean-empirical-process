/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BlockBootstrap
import DependentEmpiricalProcess.DistributionFunction

/-!
# The block bootstrap: classes of functions and choices of blocks

Classes with small oscillation over finite sets of times:
* `hasSmallOscillation_orthant`: the indicators of lower orthants, in any dimension and with atoms allowed, under strong mixing
  with coefficients of order `k ^ (-α)`, `α > 1`.
* `hasSmallOscillation_of_betaBracketing` (in `DependentEmpiricalProcess.TimeSubsets`): classes with a finite bracketing
  integral, under absolute regularity.

Starting points of the blocks, for a sample of size `n` and `n / ℓ n` draws, if `ℓ n → ∞` and `ℓ n / n → 0`:
* `eventually_card_moving_le`: moving blocks, which start at the times `0, 1, …, n - ℓ n`.
* `eventually_card_nonoverlapping_le`: nonoverlapping blocks, which start at the multiples of `ℓ n`.

Theorems:
* `exists_weakConv_and_isBlockBootstrapConsistent_of_betaBracketing`: the Donsker theorem of Doukhan, Massart, and Rio with a
  consistent block bootstrap.
* `exists_weakConv_and_isBlockBootstrapConsistent_Iic_pi`: the same for multivariate empirical distribution functions of
  strongly mixing sequences.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

section Starts

variable {ℓ : ℕ → ℕ}

/-- A window of length `ℓ` holds at most `ℓ` starting points of moving blocks. -/
theorem card_moving_le (M a : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) : (Finset.univ.filter fun i : Fin M => (i : ℕ) / ℓ = a).card ≤ ℓ := by
  have h1 : (Finset.univ.filter fun i : Fin M => (i : ℕ) / ℓ = a).map Fin.valEmbedding ⊆ Finset.Ico (a * ℓ) (a * ℓ + ℓ) :=
    fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      have h2 : (i : ℕ) / ℓ = a := (Finset.mem_filter.1 hi).2
      rw [Fin.valEmbedding_apply, Finset.mem_Ico, ← h2]
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hℓ⟩
  have h2 := Finset.card_le_card h1
  rwa [Finset.card_map, Nat.card_Ico, Nat.add_sub_cancel_left] at h2

/-- A window of length `ℓ` holds at most one starting point of nonoverlapping blocks. -/
theorem card_nonoverlapping_le (M a : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (Finset.univ.filter fun i : Fin M => (i : ℕ) * ℓ / ℓ = a).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj => Fin.ext ?_
  have h1 := (Finset.mem_filter.1 hi).2
  have h2 := (Finset.mem_filter.1 hj).2
  rw [Nat.mul_div_cancel _ hℓ] at h1 h2
  rw [h1, h2]

/-- The number of blocks tends to infinity if their length is of smaller order than the size of the sample. -/
theorem tendsto_div_atTop_of_tendsto_div_zero (hℓ : Tendsto ℓ atTop atTop) (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => n / ℓ n) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [hℓ.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hℓn.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (K + 1) by positivity))] with n h1 h2 h3
  have h2' : (0 : ℝ) < n := by exact_mod_cast h2
  rw [Nat.le_div_iff_mul_le h1]
  rw [div_lt_div_iff₀ h2' (by positivity), one_mul] at h3
  have h4 : (K * ℓ n : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) (ℓ n)]
  exact_mod_cast h4

/-- **Moving blocks**: no window holds more than twice its share of the starting points `0, 1, …, n - ℓ n`. -/
theorem eventually_card_moving_le (hℓ : Tendsto ℓ atTop atTop) (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ a, ((n / ℓ n : ℕ) : ℝ) * ((Finset.univ.filter fun i : Fin (n - ℓ n + 1) => (i : ℕ) / ℓ n = a).card : ℝ) ≤
      2 * ((n - ℓ n + 1 : ℕ) : ℝ) := by
  filter_upwards [hℓ.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hℓn.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n h1 h2 h3 a
  have h2' : (0 : ℝ) < n := by exact_mod_cast h2
  rw [div_lt_div_iff₀ h2' two_pos, one_mul] at h3
  have h4 : ℓ n * 2 < n := by exact_mod_cast h3
  have h5 := Nat.mul_le_mul_left (n / ℓ n) (card_moving_le (n - ℓ n + 1) a h1)
  have h6 := Nat.div_mul_le_self n (ℓ n)
  exact_mod_cast (h5.trans h6).trans (by omega)

/-- **Nonoverlapping blocks**: every window holds at most its share of the starting points. -/
theorem eventually_card_nonoverlapping_le (hℓ : Tendsto ℓ atTop atTop) :
    ∀ᶠ n in atTop, ∀ a, ((n / ℓ n : ℕ) : ℝ) *
      ((Finset.univ.filter fun i : Fin (n / ℓ n) => (i : ℕ) * ℓ n / ℓ n = a).card : ℝ) ≤ 1 * ((n / ℓ n : ℕ) : ℝ) := by
  filter_upwards [hℓ.eventually_gt_atTop 0] with n h1 a
  have h5 := Nat.mul_le_mul_left (n / ℓ n) (card_nonoverlapping_le (n / ℓ n) a h1)
  rw [mul_one] at h5
  rw [one_mul]
  exact_mod_cast h5

end Starts

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {F : 𝒳 → ℝ} {𝓕 : Set (𝒳 → ℝ)} {a : ℕ → ℝ} {c α : ℝ}

/-- **The oscillation of empirical distribution functions over finite sets of times.** The variables are identically
distributed and strongly mixing with coefficients of order `k ^ (-α)`, `α > 1`. -/
theorem hasSmallOscillation_orthant {ι : Type*} [Fintype ι] {φ : ι → 𝒳 → ℝ} (hφ : ∀ j, Measurable (φ j))
    (hX : IsStronglyMixing μ 𝒢 ℱ X a) {P : Measure 𝒳} (hP : ∀ i, μ.map (X i) = P) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α))
    (h𝓕 : 𝓕 = range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ)) : HasSmallOscillation μ X 𝓕 := by
  classical
  intro η hη
  have hPp : IsProbabilityMeasure P := hP 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hc : 0 ≤ c := by simpa using (hX.mixing 0 0).nonneg.trans (ha 0)
  let e := Fintype.equivFin ι
  let ψ : Fin (Fintype.card ι) → 𝒳 → ℝ := fun i => φ (e.symm i)
  have hψ : ∀ i, Measurable (ψ i) := fun i => hφ _
  have ho : ∀ u : ι → ℝ, orthant φ u = orthant ψ fun i => u (e.symm i) := fun u => by
    ext y; exact ⟨fun h i => h _, fun h j => by simpa [ψ] using h (e j)⟩
  obtain ⟨K, n₀, hmain⟩ := exists_majorant_orthant_sub_below μ P hα hc ha hψ (show 0 < η / 2 by positivity)
  have hu : ∀ f : 𝓕, ∃ u : Fin (Fintype.card ι) → ℝ, (orthant ψ u).indicator (1 : 𝒳 → ℝ) = f.1 := fun f => by
    obtain ⟨u, hu⟩ := h𝓕.subset f.2
    exact ⟨fun i => u (e.symm i), by rw [← ho]; exact hu⟩
  choose u hu using hu
  let e' := Fintype.equivFin (Fin (Fintype.card ι) → Fin (2 ^ K + 1))
  let idx : 𝓕 → Fin (Fintype.card ι) → Fin (2 ^ K + 1) := fun f j =>
    ⟨dyadicIndex (P.map (ψ j)) K (u f j), Nat.lt_succ_of_le (dyadicIndex_le K _)⟩
  refine ⟨_, fun f => e' (idx f), n₀, fun A hA => ?_⟩
  obtain ⟨τ, hτ, hτA⟩ := exists_strictMono_image_range A
  obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := hmain _ _ _ (hX.comp_strictMono hτ) (fun i => hP _) A.card hA
  have hfm : ∀ f : 𝓕, Measurable f.1 := fun f => by
    rw [← hu f]
    refine measurable_one.indicator ?_
    simp only [orthant, ofPred_forall]
    exact .iInter fun j => measurableSet_le (hψ j) measurable_const
  have hint : ∀ (f : 𝓕) i, Integrable (fun ω => f.1 (X (τ i) ω)) μ := fun f i =>
    Integrable.of_bound ((hfm f).comp (hX.measurable _)).aestronglyMeasurable 1 (.of_forall fun ω => by
      simp only [← hu f, indicator]; split_ifs <;> simp)
  refine ⟨fun ω => 2 * Ψ ω, hΨm.const_mul 2, fun f g hfg ω => ?_, ?_⟩
  · have hidx : ∀ j, dyadicIndex (P.map (ψ j)) K (u f j) = dyadicIndex (P.map (ψ j)) K (u g j) := fun j =>
      congrArg Fin.val (congrFun (e'.injective hfg) j)
    have e1 : ∑ i ∈ A, ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ) =
        centeredSum μ (fun i => X (τ i)) A.card f.1 ω - centeredSum μ (fun i => X (τ i)) A.card g.1 ω := by
      rw [← centeredSum_sub (f := f.1) (g := g.1) (hint f) (hint g)]
      conv_lhs => rw [← hτA]
      rw [Finset.sum_image fun i _ j _ h => hτ.injective h, centeredSum]
    have h1 := hΨ (u f) ω
    have h2 := hΨ (u g) ω
    simp only [← hidx] at h2
    rw [hu] at h1 h2
    change _ ≤ 2 * Ψ ω
    rw [e1, two_mul]
    refine (ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)).trans ((ENNReal.ofReal_add_le).trans (add_le_add h1 ?_))
    rw [abs_sub_comm]; exact h2
  · rw [lintegral_const_mul 2 hΨm]
    refine (mul_le_mul_right hΨi 2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure μ] in
/-- **The moving block bootstrap**, with `n / ℓ n` blocks of length `ℓ n` drawn from the blocks that start at the times
`0, 1, …, n - ℓ n`. -/
theorem IsBlockBootstrapConsistent.moving {hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x} {ν : Measure (LInf 𝓕)}
    (h : IsBlockBootstrapConsistent μ X hfF ν) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ (fun n ω => blockBootLawLInf hfF (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
      fun i => X i ω) atTop ν :=
  h (fun n => n - ℓ n + 1) (fun n => n / ℓ n) ℓ (fun _ i => i) 2 (.of_forall fun _ => Nat.succ_pos _)
    (tendsto_div_atTop_of_tendsto_div_zero hℓ hℓn) hℓ (eventually_card_moving_le hℓ hℓn)

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure μ] in
/-- **The nonoverlapping block bootstrap**, with `n / ℓ n` blocks drawn from the `n / ℓ n` consecutive blocks of length
`ℓ n`. -/
theorem IsBlockBootstrapConsistent.nonoverlapping {hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x} {ν : Measure (LInf 𝓕)}
    (h : IsBlockBootstrapConsistent μ X hfF ν) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ (fun n ω => blockBootLawLInf hfF (fun i : Fin (n / ℓ n) => (i : ℕ) * ℓ n) (ℓ n) (n / ℓ n)
      fun i => X i ω) atTop ν :=
  h (fun n => n / ℓ n) (fun n => n / ℓ n) ℓ (fun n i => i * ℓ n) 1
    ((tendsto_div_atTop_of_tendsto_div_zero hℓ hℓn).eventually_gt_atTop 0)
    (tendsto_div_atTop_of_tendsto_div_zero hℓ hℓn) hℓ (eventually_card_nonoverlapping_le hℓ)

/-- **The Donsker theorem of Doukhan, Massart, and Rio with a consistent block bootstrap.** The sequence is strictly
stationary and absolutely regular with summable coefficients, the envelope of the class satisfies the condition for the
central limit theorem, and the class has a finite bracketing integral. The blocks are arbitrary, as in
`tendsto_measure_dBL_blockBootLawLInf`. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_of_betaBracketing (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) (hb : Summable b) (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f) (hF : Measurable F)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hFb : betaNormSq (μ.map (X 0)) b F ≠ ∞) {δ : ℝ} (hδ : 0 < δ)
    (hJ : betaBracketingIntegral (fun _ : ℕ => μ.map (X 0)) b δ 𝓕 ≠ ∞) (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X hfF ν := by
  have : Nonempty 𝓕 := hne.to_subtype
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF _ hne.some_mem x)
  exact exists_weakConv_and_isBlockBootstrapConsistent hX.isStronglyMixing hst hb
    (isUniformEnvelope_of_betaNormSq_ne_top hF hF0 hFb) hfm hfF
    (hasSmallOscillation_of_betaBracketing hX (hst.isPairwiseStationary hX.measurable).map_eq hb.tendsto_atTop_zero hne hfm hF
      hfF hδ hJ) hB

/-- **Empirical distribution functions with a consistent block bootstrap.** For a strictly stationary sequence with strong
mixing coefficients of order `k ^ (-α)`, `α > 1`, and finitely many measurable functions `φ j`, the empirical process over
the indicators of the sets `{y | φ j y ≤ u j for all j}` converges weakly to a tight normal limit, and the block bootstrap is
consistent for that limit. The rate of mixing does not depend on the number of functions, and is not tied to the lengths of
the blocks. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_orthant {ι : Type*} [Fintype ι] {φ : ι → 𝒳 → ℝ}
    (hφ : ∀ j, Measurable (φ j)) (hX : IsStronglyMixing μ 𝒢 ℱ X a) (hst : IsStationary μ X) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕 = range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ)) (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1)
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (ψ : Fin d → 𝓕), ν.map (coordVec ψ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (ψ i) (ψ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X (F := fun _ => 1) hf1 ν := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have : Nonempty 𝓕 := ⟨⟨_, h𝓕 ▸ mem_range_self fun _ => 0⟩⟩
  have ha0 : ∀ k, 0 ≤ a k := fun k => (hX.mixing 0 k).nonneg
  have has : Summable a := by
    refine Summable.of_nonneg_of_le ha0 ha (Summable.mul_left c ?_)
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (neg_lt_neg hα))
    simpa using this
  have hX' : IsStronglyMixing μ 𝒢 ℱ X fun k => 2 * a k / 2 := by
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using hX
  have hfm : ∀ f ∈ 𝓕, Measurable f := fun f hf => by
    obtain ⟨u, rfl⟩ := h𝓕 ▸ hf
    refine measurable_one.indicator ?_
    simp only [orthant, ofPred_forall]
    exact .iInter fun j => measurableSet_le (hφ j) measurable_const
  exact exists_weakConv_and_isBlockBootstrapConsistent hX' hst (has.mul_left 2)
    (isUniformEnvelope_of_bounded measurable_const (fun _ => zero_le_one) (M := 1) (fun _ => le_rfl) zero_le_one
      (fun k => mul_nonneg zero_le_two (ha0 k)) (has.mul_left 2)) hfm hf1
    (hasSmallOscillation_orthant hφ hX (hst.isPairwiseStationary hX.measurable).map_eq hα ha h𝓕) hB

/-- **Multivariate empirical distribution functions with a consistent block bootstrap.** -/
theorem exists_weakConv_and_isBlockBootstrapConsistent_Iic_pi {ι : Type*} [Fintype ι] {X : ℕ → Ω → ι → ℝ}
    (hX : IsStronglyMixing μ 𝒢 ℱ X a) (hst : IsStationary μ X) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) {𝓕 : Set ((ι → ℝ) → ℝ)}
    (h𝓕 : 𝓕 = range fun u : ι → ℝ => (Iic u).indicator (1 : (ι → ℝ) → ℝ)) (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1)
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (ψ : Fin d → 𝓕), ν.map (coordVec ψ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : (ι → ℝ) → ℝ)) (ψ i) (ψ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X (F := fun _ => 1) hf1 ν :=
  exists_weakConv_and_isBlockBootstrapConsistent_orthant (φ := fun j y => y j) (fun j => measurable_pi_apply j) hX hst hα ha
    h𝓕 hf1 hB

end DependentEmpiricalProcess
