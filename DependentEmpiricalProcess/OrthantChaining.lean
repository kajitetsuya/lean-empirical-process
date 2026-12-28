/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.DisjointMaximal
import DependentEmpiricalProcess.DyadicCells

/-!
# Chaining for multivariate distribution functions

The class consists of the indicators of the orthants `{y | φ j y ≤ u j for all j}`, for finitely many measurable
functions `φ j`. Under strong mixing with coefficients of order `k ^ (-α)`, `α > 1`, the empirical process over this
class is asymptotically equicontinuous. The order of mixing does not depend on the number of functions, and the
distributions of the functions may have atoms.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace 𝒳] [IsProbabilityMeasure μ]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {a : ℕ → ℝ} {c α : ℝ} {ι : Type} [Fintype ι] {φ : ι → 𝒳 → ℝ}

/-- The points at which every function `φ j` is at most `u j`. -/
def orthant {ι : Type*} (φ : ι → 𝒳 → ℝ) (u : ι → ℝ) : Set 𝒳 := {y | ∀ j, φ j y ≤ u j}

theorem summable_add_one_pow_mul_geometric {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (d : ℕ) :
    Summable fun l : ℕ => ((l : ℝ) + 1) ^ d * ρ ^ l := by
  have hρ : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0]
  have h1 : Summable fun l : ℕ => (2 : ℝ) ^ d * ((l : ℝ) ^ d * ρ ^ l + 1 * ρ ^ l) :=
    ((summable_pow_mul_geometric_of_norm_lt_one d hρ).add
      ((summable_geometric_of_norm_lt_one hρ).mul_left 1)).mul_left _
  refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_) h1
  have h2 : ((l : ℝ) + 1) ^ d ≤ 2 ^ d * ((l : ℝ) ^ d + 1) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ d := by positivity
      simp only [Nat.cast_zero, zero_add, one_pow]
      nlinarith
    · have h3 : (l : ℝ) + 1 ≤ 2 * l := by
        have : (1 : ℝ) ≤ l := by exact_mod_cast hl
        linarith
      calc ((l : ℝ) + 1) ^ d ≤ (2 * l) ^ d := pow_le_pow_left₀ (by positivity) h3 d
        _ = 2 ^ d * (l : ℝ) ^ d := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith
  calc ((l : ℝ) + 1) ^ d * ρ ^ l ≤ 2 ^ d * ((l : ℝ) ^ d + 1) * ρ ^ l := by gcongr
    _ = _ := by ring

/-- A geometric sum over multi-indices. -/
theorem sum_multiIndex_le [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K N : ℕ) :
    ∑ L ∈ Fintype.piFinset (fun _ : ι => Finset.range (N + 1)) \ Fintype.piFinset (fun _ : ι => Finset.range (K + 1)),
      ρ ^ Finset.univ.sup L ≤ ∑' l : ℕ, (((l + (K + 1) : ℕ) : ℝ) + 1) ^ Fintype.card ι * ρ ^ (l + (K + 1)) := by
  classical
  set t : ℕ → ℝ := fun l => ((l : ℝ) + 1) ^ Fintype.card ι * ρ ^ l with ht
  have hts : Summable t := summable_add_one_pow_mul_geometric hρ0 hρ1 _
  have hmaps : ∀ L ∈ Fintype.piFinset (fun _ : ι => Finset.range (N + 1)) \
      Fintype.piFinset (fun _ : ι => Finset.range (K + 1)), Finset.univ.sup L ∈ Finset.Ico (K + 1) (N + 1) := by
    intro L hL
    rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hL
    obtain ⟨h1, h2⟩ := hL
    push Not at h2
    obtain ⟨j, hj⟩ := h2
    rw [Finset.mem_range, not_lt] at hj
    exact Finset.mem_Ico.2 ⟨hj.trans (Finset.le_sup (f := L) (Finset.mem_univ j)),
      (Finset.sup_lt_iff (Nat.succ_pos N)).2 fun j _ => Finset.mem_range.1 (h1 j)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ l ∈ Finset.Ico (K + 1) (N + 1), t l := Finset.sum_le_sum fun l _ => by
        rw [Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.1 hL).2], Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : (Finset.filter (fun L => Finset.univ.sup L = l) (Fintype.piFinset (fun _ : ι => Finset.range (N + 1)) \
            Fintype.piFinset (fun _ : ι => Finset.range (K + 1)))).card ≤
            (Fintype.piFinset (fun _ : ι => Finset.range (l + 1))).card := Finset.card_le_card fun L hL => by
          refine Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
          exact (Finset.le_sup (f := L) (Finset.mem_univ j)).trans_eq (Finset.mem_filter.1 hL).2
        rw [Fintype.card_piFinset] at h1
        simp only [Finset.card_range, Finset.prod_const, Finset.card_univ] at h1
        exact_mod_cast h1
    _ = ∑ l ∈ Finset.range (N + 1 - (K + 1)), t (l + (K + 1)) := by
        rw [Finset.sum_Ico_eq_sum_range]; simp only [add_comm]
    _ ≤ _ := ((summable_nat_add_iff (K + 1)).2 hts).sum_le_tsum _ fun l _ => by positivity

/-- **The oscillation of the empirical distribution function.** With mixing coefficients of order `k ^ (-α)`, `α > 1`, the
sums over orthants are close to the sums over their approximations at a fixed level `K`, uniformly over the orthants, in
the mean of a measurable majorant. The level and the sample size from which this holds depend only on the distribution `P`
of the variables and on the bound for the mixing coefficients, so they serve for all subsequences. -/
theorem exists_majorant_orthant_sub_below (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (hα : 1 < α) (hc : 0 ≤ c) (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) (hφ : ∀ j, Measurable (φ j)) {η : ℝ}
    (hη : 0 < η) : ∃ K n₀ : ℕ, ∀ (𝒢 ℱ : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → 𝒳), IsStronglyMixing μ 𝒢 ℱ X a →
      (∀ i, μ.map (X i) = P) → ∀ n ≥ n₀, ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧
        (∀ (u : ι → ℝ) ω, ENNReal.ofReal |centeredSum μ X n ((orthant φ u).indicator 1) ω - centeredSum μ X n
          ({y | ∀ j, φ j y ∈ below (P.map (φ j)) K (dyadicIndex (P.map (φ j)) K (u j))}.indicator 1) ω| ≤ Ψ ω) ∧
        ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * √n) := by
  classical
  have hQ : ∀ j, IsProbabilityMeasure (P.map (φ j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hφ j).aemeasurable).2 inferInstance
  set Q : ι → Measure ℝ := fun j => P.map (φ j) with hQdef
  obtain ⟨C, ρ, hC, hρ0, hρ1, hmax⟩ := exists_lintegral_iSup_centeredSum_dyadic_le μ P hα hc ha
  set d := Fintype.card ι with hd
  set τ : ℕ → ℝ := fun K => ∑' l : ℕ, (((l + (K + 1) : ℕ) : ℝ) + 1) ^ d * ρ ^ (l + (K + 1)) with hτ
  have hτ0 : Tendsto τ atTop (𝓝 0) :=
    (tendsto_sum_nat_add fun l : ℕ => ((l : ℝ) + 1) ^ d * ρ ^ l).comp (tendsto_add_atTop_nat 1)
  obtain ⟨K, hK2⟩ : ∃ K, C * τ K < η / 2 :=
    ((tendsto_order.1 (by simpa using hτ0.const_mul C : Tendsto (fun K => C * τ K) atTop (𝓝 0))).2 (η / 2)
      (by positivity)).exists
  -- the last level
  set N : ℕ → ℕ := fun n => Nat.clog 2 n with hN
  have hNt : Tendsto N atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_gt_atTop (2 ^ b)] with n hn
    by_contra h
    exact absurd ((Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos (not_le.1 h).le)) (not_le.2 hn)
  have hρN : Tendsto (fun n => ρ ^ N n) atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp hNt
  have hsq : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop, d * (C * ρ ^ N n) + 2 * d * (√(n : ℝ))⁻¹ < η / 2 := by
    have := ((hρN.const_mul C).const_mul (d : ℝ)).add (hsq.const_mul (2 * (d : ℝ)))
    rw [mul_zero, mul_zero, mul_zero, add_zero] at this
    exact (tendsto_order.1 this).2 _ (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and ((eventually_ge_atTop 1).and (hNt.eventually_ge_atTop K)))
  refine ⟨K, n₀, fun 𝒢 ℱ X hX hP n hn' => ?_⟩
  obtain ⟨h2, hn, hKN⟩ := hn₀ n hn'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hN1 : n ≤ 2 ^ N n := Nat.le_pow_clog one_lt_two n
  have hN2 : 2 ^ N n ≤ 2 * n := by
    rcases Nat.eq_zero_or_pos (N n) with h0 | h0
    · rw [h0]; omega
    · have h3 : ¬ n ≤ 2 ^ (N n - 1) := fun h => by
        have := Nat.clog_le_of_le_pow h
        simp only [hN] at h0 this
        omega
      rw [← Nat.succ_pred_eq_of_pos h0, pow_succ']
      exact Nat.mul_le_mul_left 2 (not_le.1 h3).le
  set 𝓛 := Fintype.piFinset (fun _ : ι => Finset.range (N n + 1)) \ Fintype.piFinset (fun _ : ι => Finset.range (K + 1))
    with h𝓛
  -- the boxes and the strips
  let box : (ι → ℕ) → (ι → ℕ) → Set 𝒳 := fun L k => {y | ∀ j, φ j y ∈ cell (Q j) (L j) (k j)}
  have hboxm : ∀ L k, MeasurableSet (box L k) := fun L k => by
    simp only [box, ofPred_forall]
    exact .iInter fun j => hφ j (measurableSet_cell _ _)
  let slab : ι → ℕ → ℕ → Set 𝒳 := fun j M m => φ j ⁻¹' strip (Q j) M m
  have hslabm : ∀ j M m, MeasurableSet (slab j M m) := fun j M m => hφ j (measurableSet_strip _ _)
  have hslabP : ∀ j M m, P.real (slab j M m) ≤ (2 ^ M)⁻¹ := fun j M m => by
    rw [← map_measureReal_apply (hφ j) (measurableSet_strip _ _)]
    exact measureReal_strip_le M m
  let Ψ₁ : (ι → ℕ) → Ω → ℝ≥0∞ := fun L ω => ⨆ k : (j : ι) → Fin (2 ^ L j + 1),
    ENNReal.ofReal |centeredSum μ X n ((box L fun j => k j).indicator 1) ω|
  let Ψ₂ : ι → Ω → ℝ≥0∞ := fun j ω => ⨆ k : Fin (2 ^ N n + 1),
    ENNReal.ofReal |centeredSum μ X n ((slab j (N n) k).indicator 1) ω|
  have hSm : ∀ {B : Set 𝒳}, MeasurableSet B → Measurable fun ω => ENNReal.ofReal |centeredSum μ X n (B.indicator 1) ω| :=
    fun {B} hB => (continuous_abs.measurable.comp
      (measurable_centeredSum hX.measurable n (measurable_one.indicator hB))).ennreal_ofReal
  have hΨ₁m : ∀ L, Measurable (Ψ₁ L) := fun L => .iSup fun k => hSm (hboxm _ _)
  have hΨ₂m : ∀ j, Measurable (Ψ₂ j) := fun j => .iSup fun k => hSm (hslabm _ _ _)
  have hp₁ : ∀ L ∈ 𝓛, ∫⁻ ω, Ψ₁ L ω ∂μ ≤ ENNReal.ofReal (C * ρ ^ Finset.univ.sup L * √n) := fun L hL => by
    rw [h𝓛, Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hL
    obtain ⟨hL1, hL2⟩ := hL
    push Not at hL2
    obtain ⟨j₀, hj₀⟩ := hL2
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨j₀, Finset.mem_univ _⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hne L
    have hLN : Finset.univ.sup L ≤ N n :=
      Finset.sup_le fun j _ => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hL1 j))
    refine hmax 𝒢 ℱ X hX hP n _ hn ((Nat.pow_le_pow_right two_pos hLN).trans hN2)
      (fun k : (j : ι) → Fin (2 ^ L j + 1) => box L fun j => k j) (fun k => hboxm _ _) (fun k k' hkk' => ?_)
      fun M hM => ?_
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hkk'
      exact disjoint_left.2 fun y hy hy' =>
        disjoint_left.1 (disjoint_cell (Q := Q i) (L i) (fun h => hi (Fin.ext h))) (hy i) (hy' i)
    · rcases Nat.eq_zero_or_pos M with rfl | hM0
      · exact ⟨fun _ => 0, fun _ => univ, by simp, fun _ => .univ, by simp, fun _ => subset_univ _⟩
      · have hML : M < L j := by rw [← hj]; omega
        refine ⟨fun k => (k j : ℕ) / 2 ^ (L j - M), slab j M, fun k => ?_, hslabm j M, hslabP j M,
          fun k y hy => cell_subset_strip hML _ (hy j)⟩
        have h3 : (k j : ℕ) ≤ 2 ^ (L j - M) * 2 ^ M := by
          rw [← pow_add, Nat.sub_add_cancel hML.le]; exact Nat.lt_succ_iff.1 (k j).2
        exact Nat.div_le_of_le_mul h3
  have hp₂ : ∀ j, ∫⁻ ω, Ψ₂ j ω ∂μ ≤ ENNReal.ofReal (C * ρ ^ N n * √n) := fun j => by
    refine hmax 𝒢 ℱ X hX hP n _ hn hN2 (fun k : Fin (2 ^ N n + 1) => slab j (N n) k) (fun k => hslabm _ _ _) (fun k k' hkk' => ?_)
      fun M hM => ?_
    · exact (disjoint_strip (Q := Q j) (N n) (fun h => hkk' (Fin.ext h))).preimage (φ j)
    · refine ⟨fun k => (k : ℕ) / 2 ^ (N n - M), slab j M, fun k => ?_, hslabm j M, hslabP j M,
        fun k => preimage_mono (strip_subset_strip (by omega) _)⟩
      have h3 : (k : ℕ) ≤ 2 ^ (N n - M) * 2 ^ M := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact Nat.lt_succ_iff.1 k.2
      exact Nat.div_le_of_le_mul h3
  have hsumρ : ∑ L ∈ 𝓛, ρ ^ Finset.univ.sup L ≤ τ K := sum_multiIndex_le hρ0.le hρ1 K (N n)
  -- integrability
  have hint : ∀ {B : Set 𝒳}, MeasurableSet B → ∀ i, Integrable (fun ω => B.indicator (1 : 𝒳 → ℝ) (X i ω)) μ :=
    fun {B} hB i => Integrable.of_bound ((measurable_one.indicator hB).comp (hX.measurable i)).aestronglyMeasurable 1
      (.of_forall fun ω => by simp only [indicator]; split_ifs <;> simp)
  have hintP : ∀ {B : Set 𝒳}, MeasurableSet B → ∀ i, ∫ ω, B.indicator (1 : 𝒳 → ℝ) (X i ω) ∂μ = P.real B :=
    fun {B} hB i => by
      rw [← integral_indicator_one hB, ← hP i, integral_map (hX.measurable i).aemeasurable
        (measurable_one.indicator hB).aestronglyMeasurable]
  have hbelm : ∀ M (k : ι → ℕ), MeasurableSet {y | ∀ j, φ j y ∈ below (Q j) M (k j)} := fun M k => by
    simp only [ofPred_forall]
    exact .iInter fun j => hφ j (measurableSet_below _ _)
  have horm : ∀ u, MeasurableSet (orthant φ u) := fun u => by
    simp only [orthant, ofPred_forall]
    exact .iInter fun j => measurableSet_le (hφ j) measurable_const
  refine ⟨fun ω => ∑ L ∈ 𝓛, Ψ₁ L ω + ∑ j, Ψ₂ j ω + ENNReal.ofReal (2 * d), ((Finset.measurable_fun_sum _ fun L _ => hΨ₁m L).add
    (Finset.measurable_fun_sum _ fun j _ => hΨ₂m j)).add_const _, fun u ω => ?_, ?_⟩
  · let bel : ℕ → Set 𝒳 := fun M => {y | ∀ j, φ j y ∈ below (Q j) M (dyadicIndex (Q j) M (u j))}
    -- the chain
    have hprod : ∀ M y, (bel M).indicator (1 : 𝒳 → ℝ) y =
        ∑ L ∈ Fintype.piFinset (fun _ : ι => Finset.range (M + 1)),
          (box L fun j => dyadicIndex (Q j) (L j) (u j)).indicator (1 : 𝒳 → ℝ) y := fun M y => by
      have h3 : ∀ (B : ι → Set ℝ), {y | ∀ j, φ j y ∈ B j}.indicator (1 : 𝒳 → ℝ) y =
          ∏ j, (B j).indicator (1 : ℝ → ℝ) (φ j y) := fun B => by
        by_cases h : ∀ j, φ j y ∈ B j
        · rw [indicator_of_mem (show y ∈ {y | ∀ j, φ j y ∈ B j} from h)]
          simp [h]
        · rw [indicator_of_notMem (show y ∉ {y | ∀ j, φ j y ∈ B j} from h)]
          push Not at h
          obtain ⟨j, hj⟩ := h
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
      rw [h3 fun j => below (Q j) M (dyadicIndex (Q j) M (u j))]
      simp only [← sum_indicator_cell]
      rw [Finset.prod_univ_sum]
      exact Finset.sum_congr rfl fun L _ => (h3 fun j => cell (Q j) (L j) (dyadicIndex (Q j) (L j) (u j))).symm
    have hS : ∀ M, centeredSum μ X n ((bel M).indicator 1) ω =
        ∑ L ∈ Fintype.piFinset (fun _ : ι => Finset.range (M + 1)),
          centeredSum μ X n ((box L fun j => dyadicIndex (Q j) (L j) (u j)).indicator 1) ω := fun M => by
      rw [← centeredSum_sum _ fun L _ i => hint (hboxm _ _) i]
      congr 1
      funext y; exact hprod M y
    have hidx : ∀ M j, dyadicIndex (Q j) M (u j) < 2 ^ M + 1 := fun M j => Nat.lt_succ_of_le (dyadicIndex_le M (u j))
    have hchain : ENNReal.ofReal |centeredSum μ X n ((bel (N n)).indicator 1) ω - centeredSum μ X n ((bel K).indicator 1) ω| ≤
        ∑ L ∈ 𝓛, Ψ₁ L ω := by
      have hsubset : Fintype.piFinset (fun _ : ι => Finset.range (K + 1)) ⊆
          Fintype.piFinset (fun _ : ι => Finset.range (N n + 1)) :=
        Fintype.piFinset_subset _ _ fun _ => Finset.range_subset_range.2 (by omega)
      rw [hS, hS, ← Finset.sum_sdiff hsubset, add_sub_cancel_right]
      refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      exact Finset.sum_le_sum fun L _ => le_iSup (fun k : (j : ι) → Fin (2 ^ L j + 1) =>
        ENNReal.ofReal |centeredSum μ X n ((box L fun j => k j).indicator 1) ω|) fun j => ⟨_, hidx (L j) j⟩
    -- the remainder
    have hrem : ENNReal.ofReal |centeredSum μ X n ((orthant φ u).indicator 1) ω -
        centeredSum μ X n ((bel (N n)).indicator 1) ω| ≤ ∑ j, Ψ₂ j ω + ENNReal.ofReal (2 * d) := by
      set g : 𝒳 → ℝ := fun y => ∑ j, (slab j (N n) (dyadicIndex (Q j) (N n) (u j))).indicator 1 y with hg
      have hgi : ∀ i, Integrable (fun ω => g (X i ω)) μ := fun i =>
        integrable_finsetSum _ fun j _ => hint (hslabm _ _ _) i
      have hle : ∀ y, |(orthant φ u).indicator (1 : 𝒳 → ℝ) y - (bel (N n)).indicator 1 y| ≤ g y := fun y => by
        have hg0 : 0 ≤ g y := Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _
        by_cases hy : y ∈ bel (N n)
        · have hy' : y ∈ orthant φ u := fun j => le_of_mem_below (hy j)
          simpa [hy, hy'] using hg0
        · by_cases hy' : y ∈ orthant φ u
          · obtain ⟨j, hj⟩ := not_forall.1 hy
            have h3 : y ∈ slab j (N n) (dyadicIndex (Q j) (N n) (u j)) := mem_strip_of_notMem_below (hy' j) hj
            have h4 := Finset.single_le_sum (f := fun j => (slab j (N n) (dyadicIndex (Q j) (N n) (u j))).indicator
              (1 : 𝒳 → ℝ) y) (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ j)
            simp only [h3, indicator_of_mem, Pi.one_apply] at h4
            simpa [hy, hy'] using h4
          · simpa [hy, hy'] using hg0
      rw [← centeredSum_sub (hint (horm u)) (hint (hbelm _ _))]
      refine (ENNReal.ofReal_le_ofReal (abs_centeredSum_le_add hgi hle ω)).trans ?_
      have hg0 : 0 ≤ 2 * ∑ i ∈ Finset.range n, ∫ ω, g (X i ω) ∂μ :=
        mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => (abs_nonneg _).trans (hle _))
      rw [ENNReal.ofReal_add (abs_nonneg _) hg0]
      refine add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_)
      · rw [hg, centeredSum_sum _ fun j _ i => hint (hslabm _ _ _) i]
        refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
        exact Finset.sum_le_sum fun j _ => le_iSup (fun k : Fin (2 ^ N n + 1) =>
          ENNReal.ofReal |centeredSum μ X n ((slab j (N n) k).indicator 1) ω|) ⟨_, hidx (N n) j⟩
      · have h3 : ∀ i, ∫ ω, g (X i ω) ∂μ ≤ d * (n : ℝ)⁻¹ := fun i => by
          simp only [hg]
          rw [integral_finsetSum _ fun j _ => hint (hslabm _ _ _) i]
          refine (Finset.sum_le_card_nsmul _ _ (n : ℝ)⁻¹ fun j _ => ?_).trans_eq
            (by rw [Finset.card_univ, nsmul_eq_mul])
          rw [hintP (hslabm _ _ _)]
          refine (hslabP _ _ _).trans (inv_anti₀ hn0 ?_)
          exact_mod_cast hN1
        have h4 : ∑ i ∈ Finset.range n, ∫ ω, g (X i ω) ∂μ ≤ d := by
          refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h3 i).trans_eq ?_
          rw [Finset.card_range, nsmul_eq_mul]; field_simp
        linarith
    have h7 := abs_sub_le (centeredSum μ X n ((orthant φ u).indicator 1) ω)
      (centeredSum μ X n ((bel (N n)).indicator 1) ω) (centeredSum μ X n ((bel K).indicator 1) ω)
    refine (ENNReal.ofReal_le_ofReal h7).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact (add_le_add hrem hchain).trans (le_of_eq (by ring))
  · rw [lintegral_add_right _ measurable_const, lintegral_add_left (Finset.measurable_fun_sum _ fun L _ => hΨ₁m L),
      lintegral_finsetSum _ fun L _ => hΨ₁m L, lintegral_finsetSum _ fun j _ => hΨ₂m j, lintegral_const, measure_univ, mul_one]
    calc _ ≤ ∑ L ∈ 𝓛, ENNReal.ofReal (C * ρ ^ Finset.univ.sup L * √n) + ∑ _j : ι, ENNReal.ofReal (C * ρ ^ N n * √n) +
          ENNReal.ofReal (2 * d) :=
          add_le_add (add_le_add (Finset.sum_le_sum hp₁) (Finset.sum_le_sum fun j _ => hp₂ j)) le_rfl
      _ = ENNReal.ofReal ((C * ∑ L ∈ 𝓛, ρ ^ Finset.univ.sup L) * √n + d * (C * ρ ^ N n * √n) + 2 * d) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            Finset.mul_sum, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (η * √n) := ENNReal.ofReal_le_ofReal (by
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumρ hC.le) hsn.le
          have h4 := mul_lt_mul_of_pos_right h2 hsn
          have h5 := mul_lt_mul_of_pos_right hK2 hsn
          have h6 : (d * (C * ρ ^ N n) + 2 * d * (√(n : ℝ))⁻¹) * √n = d * (C * ρ ^ N n * √n) + 2 * d := by field_simp
          linarith)

/-- Asymptotic equicontinuity over the orthants. -/
theorem exists_eventually_measure_orthant_sub_below_le (hX : IsStronglyMixing μ 𝒢 ℱ X a) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : ∀ i, μ.map (X i) = P) (hα : 1 < α) (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α))
    (hφ : ∀ j, Measurable (φ j)) {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, μ {ω | ∃ u : ι → ℝ, x * √n < |centeredSum μ X n ((orthant φ u).indicator 1) ω -
      centeredSum μ X n ({y | ∀ j, φ j y ∈ below (P.map (φ j)) K (dyadicIndex (P.map (φ j)) K (u j))}.indicator 1) ω|} ≤
        ENNReal.ofReal η := by
  have hc : 0 ≤ c := by simpa using (hX.mixing 0 0).nonneg.trans (ha 0)
  obtain ⟨K, n₀, h⟩ := exists_majorant_orthant_sub_below μ P hα hc ha hφ (show 0 < x * η by positivity)
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
  obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := h 𝒢 ℱ X hX hP n ((le_max_left _ _).trans hn)
  have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (le_max_right _ _).trans hn)
  have hsub : {ω | ∃ u : ι → ℝ, x * √n < |centeredSum μ X n ((orthant φ u).indicator 1) ω -
      centeredSum μ X n ({y | ∀ j, φ j y ∈ below (P.map (φ j)) K (dyadicIndex (P.map (φ j)) K (u j))}.indicator 1) ω|} ⊆
      {ω | ENNReal.ofReal (x * √n) ≤ Ψ ω} := by
    rintro ω ⟨u, hu⟩
    exact (ENNReal.ofReal_le_ofReal hu.le).trans (hΨ u ω)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hΨm.aemeasurable (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right hΨi _).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

end DependentEmpiricalProcess
