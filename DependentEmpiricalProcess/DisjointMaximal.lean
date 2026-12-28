/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BoundedTail

/-!
# Maximal inequalities over disjoint sets

The largest of the sums `|S_n(1_B)|` over disjoint sets `B` is controlled by the sums for the functions `∑ ± 1_B`, which
are bounded by one. So the sets can be merged into few groups, and the union bound is applied to the groups only. This
symmetrization by random signs of the sets, not of the observations, is due to Rio. For mixing coefficients of order
`k ^ (-α)` with `α > 1` it gives a maximal inequality for dyadic partitions with a geometric rate.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace 𝒳] [IsProbabilityMeasure μ]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {a : ℕ → ℝ} {c α : ℝ}

/-- **Random signs of disjoint sets.** If the tail probability of the sum for `∑ⱼ ± 1_{B j}` is at most `T` for every
choice of the signs, then the probability that one of the sums for `1_{B j}` is large is at most `2 T`. -/
theorem measure_exists_le_abs_centeredSum_le_of_signs (hX : ∀ i, Measurable (X i)) {J : Type*} [Fintype J]
    [DecidableEq J] {t : Finset J} {B : J → Set 𝒳} (hB : ∀ j, MeasurableSet (B j)) (n : ℕ) (x : ℝ) {T : ℝ≥0∞}
    (hT : ∀ σ : J → Bool, μ {ω | x ≤ |centeredSum μ X n
      (fun y => ∑ j ∈ t, (if σ j then 1 else -1) * (B j).indicator 1 y) ω|} ≤ T) :
    μ {ω | ∃ j ∈ t, x ≤ |centeredSum μ X n ((B j).indicator 1) ω|} ≤ 2 * T := by
  set e : Bool → ℝ := fun s => if s then 1 else -1 with he
  set S : J → Ω → ℝ := fun j => centeredSum μ X n ((B j).indicator 1) with hS
  have hi : ∀ (s : ℝ) j i, Integrable (fun ω => s * (B j).indicator (1 : 𝒳 → ℝ) (X i ω)) μ := fun s j i =>
    ((Integrable.of_bound ((measurable_one.indicator (hB j)).comp (hX i)).aestronglyMeasurable 1
      (.of_forall fun ω => by
        simp only [Function.comp_apply, indicator]; split_ifs <;> simp)).const_mul s)
  have hsum : ∀ (σ : J → Bool) ω, centeredSum μ X n (fun y => ∑ j ∈ t, e (σ j) * (B j).indicator 1 y) ω =
      ∑ j ∈ t, e (σ j) * S j ω := fun σ ω => by
    rw [centeredSum_sum t fun j _ i => hi _ j i]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hS, centeredSum, Finset.mul_sum, integral_const_mul, mul_sub]
  set E : (J → Bool) → Set Ω := fun σ => {ω | x ≤ |∑ j ∈ t, e (σ j) * S j ω|} with hE
  have hSm : ∀ j, Measurable (S j) := fun j => measurable_centeredSum hX n (measurable_one.indicator (hB j))
  have hEm : ∀ σ, MeasurableSet (E σ) := fun σ => measurableSet_le measurable_const
    (continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun j _ => (hSm j).const_mul _))
  have hET : ∀ σ, μ (E σ) ≤ T := fun σ => by
    refine le_trans (le_of_eq ?_) (hT σ)
    simp only [hE, ← hsum]; rfl
  -- half of the choices of signs do not reduce the sum
  have hhalf : ∀ ω ∈ {ω | ∃ j ∈ t, x ≤ |S j ω|},
      (Fintype.card (J → Bool) : ℝ≥0∞) ≤ 2 * ∑ σ, (E σ).indicator 1 ω := by
    rintro ω ⟨j, hj, hx⟩
    let φ : (J → Bool) → J → Bool := fun σ i => if i = j then σ i else !σ i
    have hφ : Function.Involutive φ := fun σ => by
      funext i; by_cases h : i = j <;> simp [φ, h]
    have h1 : ∀ σ, (1 : ℝ≥0∞) ≤ (E σ).indicator 1 ω + (E (φ σ)).indicator 1 ω := fun σ => by
      set R := ∑ i ∈ t.erase j, e (σ i) * S i ω with hR
      have h2 : ∑ i ∈ t, e (σ i) * S i ω = e (σ j) * S j ω + R := (Finset.add_sum_erase t _ hj).symm
      have h3 : ∑ i ∈ t, e (φ σ i) * S i ω = e (σ j) * S j ω - R := by
        rw [← Finset.add_sum_erase t _ hj, hR, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · simp [φ]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have : i ≠ j := Finset.ne_of_mem_erase hi
          cases h : σ i <;> simp [φ, this, h, he]
      have h4 : |e (σ j) * S j ω| = |S j ω| := by cases h : σ j <;> simp [he]
      have h5 : x ≤ |e (σ j) * S j ω + R| ∨ x ≤ |e (σ j) * S j ω - R| := by
        by_contra hcon
        push Not at hcon
        have h6 := abs_add_le (e (σ j) * S j ω + R) (e (σ j) * S j ω - R)
        have h7 : |(e (σ j) * S j ω + R) + (e (σ j) * S j ω - R)| = 2 * |S j ω| := by
          rw [← h4, show (e (σ j) * S j ω + R) + (e (σ j) * S j ω - R) = 2 * (e (σ j) * S j ω) by ring, abs_mul]
          simp
        change x ≤ |S j ω| at hx
        linarith [hcon.1, hcon.2]
      rcases h5 with h5 | h5
      · rw [indicator_of_mem (show ω ∈ E σ from (h2 ▸ h5 : x ≤ |∑ i ∈ t, e (σ i) * S i ω|))]
        exact le_self_add
      · rw [indicator_of_mem (show ω ∈ E (φ σ) from (h3 ▸ h5 : x ≤ |∑ i ∈ t, e (φ σ i) * S i ω|))]
        exact le_add_self
    calc (Fintype.card (J → Bool) : ℝ≥0∞) = ∑ _σ : J → Bool, 1 := by simp
      _ ≤ ∑ σ, ((E σ).indicator 1 ω + (E (φ σ)).indicator 1 ω) := Finset.sum_le_sum fun σ _ => h1 σ
      _ = 2 * ∑ σ, (E σ).indicator 1 ω := by
          rw [Finset.sum_add_distrib, two_mul]
          congr 1
          exact Equiv.sum_comp hφ.toPerm fun σ => (E σ).indicator (1 : Ω → ℝ≥0∞) ω
  set N : ℝ≥0∞ := (Fintype.card (J → Bool) : ℝ≥0∞) with hN
  have hN0 : N ≠ 0 := by simp [hN]
  have hNt : N ≠ ∞ := ENNReal.natCast_ne_top _
  have hAm : MeasurableSet {ω | ∃ j ∈ t, x ≤ |S j ω|} := by
    have : {ω | ∃ j ∈ t, x ≤ |S j ω|} = ⋃ j ∈ t, {ω | x ≤ |S j ω|} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun j _ =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hSm j))
  have h1 : N * μ {ω | ∃ j ∈ t, x ≤ |S j ω|} ≤ N * (2 * T) := by
    calc N * μ {ω | ∃ j ∈ t, x ≤ |S j ω|} = ∫⁻ _ in {ω | ∃ j ∈ t, x ≤ |S j ω|}, N ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in {ω | ∃ j ∈ t, x ≤ |S j ω|}, 2 * ∑ σ, (E σ).indicator 1 ω ∂μ := setLIntegral_mono' hAm hhalf
      _ ≤ ∫⁻ ω, 2 * ∑ σ, (E σ).indicator 1 ω ∂μ := setLIntegral_le_lintegral _ _
      _ = 2 * ∑ σ, μ (E σ) := by
          have hm : ∀ σ ∈ (Finset.univ : Finset (J → Bool)), Measurable ((E σ).indicator (1 : Ω → ℝ≥0∞)) :=
            fun σ _ => measurable_one.indicator (hEm σ)
          rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ hm), lintegral_finsetSum _ hm]
          simp only [lintegral_indicator_one (hEm _)]
      _ ≤ 2 * (N * T) := by
          gcongr
          refine (Finset.sum_le_card_nsmul _ _ T fun σ _ => hET σ).trans_eq ?_
          rw [nsmul_eq_mul, Finset.card_univ]
      _ = N * (2 * T) := by ring
  exact (ENNReal.mul_le_mul_iff_right hN0 hNt).1 h1

/-- A family of sets that can be divided, for every `M ≤ l / 2`, into at most `2 ^ M + 1` groups with unions contained in
sets of probability at most `2 ^ (-M)`. -/
def HasDyadicGroups (P : Measure 𝒳) (l : ℕ) {J : Type*} (B : J → Set 𝒳) : Prop :=
  ∀ M, 2 * M ≤ l → ∃ (g : J → ℕ) (D : ℕ → Set 𝒳), (∀ j, g j ≤ 2 ^ M) ∧ (∀ m, MeasurableSet (D m)) ∧
    (∀ m, P.real (D m) ≤ (2 ^ M)⁻¹) ∧ ∀ j, B j ⊆ D (g j)

/-- The mean of a variable with a tail of the order of `t ^ (-2)`. -/
theorem lintegral_ofReal_le_of_forall_measure_le {W : Ω → ℝ} (hW0 : ∀ ω, 0 ≤ W ω) (hWm : Measurable W) {q K : ℝ} (hq : 0 < q)
    (hK : 0 ≤ K) (h : ∀ t, q ≤ t → μ {ω | t ≤ W ω} ≤ ENNReal.ofReal (K * t ^ (-2 : ℝ))) :
    ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ ≤ ENNReal.ofReal (q + K / q) := by
  rw [lintegral_eq_lintegral_meas_le μ (.of_forall hW0) hWm.aemeasurable, ← Ioc_union_Ioi_eq_Ioi hq.le]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [ENNReal.ofReal_add hq.le (by positivity)]
  refine add_le_add ?_ ?_
  · refine (lintegral_mono fun _ => prob_le_one).trans (le_of_eq ?_)
    simp
  · refine (setLIntegral_mono' measurableSet_Ioi fun t ht => h t (le_of_lt ht)).trans (le_of_eq ?_)
    have hi : IntegrableOn (fun t : ℝ => K * t ^ (-2 : ℝ)) (Ioi q) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hq).const_mul K
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht =>
      mul_nonneg hK (Real.rpow_nonneg (hq.trans ht).le _))), integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hq]
    congr 1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp

/-- **Maximal inequality for dyadic partitions.** For mixing coefficients of order `k ^ (-α)` with `α > 1`, the mean of the
largest of the normalized sums over disjoint sets at the level `l` of a dyadic partition decreases geometrically in `l`, as
long as the probabilities of the sets are not much smaller than `1 / n`. The constants depend only on the distribution `P`
of the variables and the bound for the mixing coefficients. -/
theorem exists_lintegral_iSup_centeredSum_dyadic_le (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure 𝒳) (hα : 1 < α)
    (hc : 0 ≤ c) (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (𝒢 ℱ : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → 𝒳), IsStronglyMixing μ 𝒢 ℱ X a →
      (∀ i, μ.map (X i) = P) → ∀ n l : ℕ, 1 ≤ n → 2 ^ l ≤ 2 * n → ∀ {J : Type} [Fintype J] (B : J → Set 𝒳),
      (∀ j, MeasurableSet (B j)) → Pairwise (Function.onFun Disjoint B) → HasDyadicGroups P l B →
      ∫⁻ ω, ⨆ j, ENNReal.ofReal |centeredSum μ X n ((B j).indicator 1) ω| ∂μ ≤ ENNReal.ofReal (C * ρ ^ l * √n) := by
  classical
  have hα0 : 0 < α := by linarith
  set κ : ℝ := (α - 1) / (2 * α) with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one (by linarith)]; linarith
  set r : ℝ := 4 / κ with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hκ0]; linarith
  have hκr : κ * (r / 2) = 2 := by rw [hr]; field_simp; norm_num
  obtain ⟨C, hC, htail⟩ := exists_measure_le_abs_centeredSum_le μ P hα hc ha hr1
  set θ : ℝ := min (1 / 2) ((α - 1) / 4) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by linarith)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ2 : 2 * θ ≤ (α - 1) / 2 := by have := min_le_right (1 / 2) ((α - 1) / 4); linarith
  set s : ℝ := max r (1 + α) with hs
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set ρ : ℝ := (2 : ℝ) ^ (-(θ / (s + 1))) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (by positivity))
  set A : ℝ := (2 : ℝ) ^ ((α - 1) / 2) with hA
  refine ⟨1 + 4 * C * (2 + A), ρ, by positivity, hρ0, hρ1, fun 𝒢 ℱ X hX hP n l hn hln J _ B hB hBd hG => ?_⟩
  have : IsProbabilityMeasure P := hP 0 ▸
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set z : ℝ := ρ ^ l with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  set M : ℕ := ⌊θ * l⌋₊ with hM
  have hMl : (M : ℝ) ≤ θ * l := Nat.floor_le (by positivity)
  have hMl' : θ * l < M + 1 := Nat.lt_floor_add_one _
  have hM2 : 2 * M ≤ l := by
    have : (2 * M : ℝ) ≤ l := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
    exact_mod_cast this
  obtain ⟨g, D, hg, hDm, hDP, hBD⟩ := hG M hM2
  set p : ℝ := (2 ^ M)⁻¹ with hp
  have hp0 : 0 < p := by positivity
  -- the tail of the largest sum
  have htail' : ∀ x, z ≤ x → μ {ω | ∃ j, x * √n ≤ |centeredSum μ X n ((B j).indicator 1) ω|} ≤
      ENNReal.ofReal (4 * C * (2 + A) * z ^ 3 * x ^ (-2 : ℝ)) := fun x hzx => by
    have hx0 : 0 < x := hz0.trans_le hzx
    set T : ℝ := C * ((p ^ κ / x ^ 2) ^ (r / 2) + (n : ℝ) ^ ((1 - α) / 2) * x ^ (-(1 + α))) with hT
    have hT0 : 0 ≤ T := by positivity
    have hgroup : ∀ m, μ {ω | ∃ j ∈ Finset.univ.filter (g · = m),
        x * √n ≤ |centeredSum μ X n ((B j).indicator 1) ω|} ≤ 2 * ENNReal.ofReal T := fun m => by
      refine measure_exists_le_abs_centeredSum_le_of_signs hX.measurable hB n (x * √n) fun σ => ?_
      -- the signed sum is bounded by the indicator of the group
      have hle : ∀ y, |∑ j ∈ Finset.univ.filter (g · = m), (if σ j then (1 : ℝ) else -1) * (B j).indicator 1 y| ≤
          (D m).indicator 1 y := fun y => by
        by_cases hy : ∃ j ∈ Finset.univ.filter (g · = m), y ∈ B j
        · obtain ⟨j, hj, hyj⟩ := hy
          have hjm : g j = m := (Finset.mem_filter.1 hj).2
          rw [Finset.sum_eq_single_of_mem j hj fun i _ hij => by
            rw [indicator_of_notMem fun hyi => (disjoint_left.1 (hBd hij)) hyi hyj, mul_zero]]
          rw [indicator_of_mem hyj, indicator_of_mem (hjm ▸ hBD j hyj)]
          split_ifs <;> simp
        · rw [Finset.sum_eq_zero fun j hj => by
            rw [indicator_of_notMem fun hyj => hy ⟨j, hj, hyj⟩, mul_zero], abs_zero]
          exact indicator_nonneg (fun _ _ => zero_le_one) _
      have hm : Measurable fun y => ∑ j ∈ Finset.univ.filter (g · = m), (if σ j then (1 : ℝ) else -1) *
          (B j).indicator 1 y := Finset.measurable_fun_sum _ fun j _ => (measurable_one.indicator (hB j)).const_mul _
      refine htail 𝒢 ℱ X hX hP n hn _ hm (fun y => (hle y).trans (indicator_le_self' (fun _ _ => zero_le_one) y)) p hp0 ?_ x hx0
      refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        ((integrable_const (1 : ℝ)).indicator (hDm m)) (.of_forall hle)) ?_
      have h1 : ∫ y, (D m).indicator (1 : 𝒳 → ℝ) y ∂P = P.real (D m) := integral_indicator_one (hDm m)
      exact h1.trans_le (hDP m)
    have hcov : {ω | ∃ j, x * √n ≤ |centeredSum μ X n ((B j).indicator 1) ω|} ⊆
        ⋃ m ∈ Finset.range (2 ^ M + 1), {ω | ∃ j ∈ Finset.univ.filter (g · = m),
          x * √n ≤ |centeredSum μ X n ((B j).indicator 1) ω|} := fun ω hω => by
      obtain ⟨j, hj⟩ := hω
      exact mem_iUnion₂.2 ⟨g j, Finset.mem_range.2 (Nat.lt_succ_of_le (hg j)), j, by simp, hj⟩
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine ((Finset.sum_le_card_nsmul _ _ _ fun m _ => hgroup m).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_range, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul
        zero_le_two, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])).trans (ENNReal.ofReal_le_ofReal ?_)
    -- the numbers
    have hM0 : (0 : ℝ) < 2 ^ M := by positivity
    have h2M : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ one_le_two
    have e1 : (p ^ κ / x ^ 2) ^ (r / 2) = (2 ^ M)⁻¹ * (2 ^ M)⁻¹ * x ^ (-r) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hp0.le, hκr, ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx0.le, show ((2 : ℕ) : ℝ) * (r / 2) = r by push_cast; ring, Real.rpow_neg hx0.le,
        Real.rpow_two, hp]
      ring
    have e2 : (2 : ℝ) ^ (-(θ * l)) = z ^ (s + 1) := by
      rw [hz, hρ, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
      congr 1; field_simp
    have h3 : (2 ^ M : ℝ)⁻¹ ≤ 2 * z ^ (s + 1) := by
      rw [← e2, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
      calc (2 : ℝ) ^ (-(M : ℝ)) ≤ 2 ^ (1 + -(θ * l)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_one]
    have h4 : (2 : ℝ) ^ M * (n : ℝ) ^ ((1 - α) / 2) ≤ A * z ^ (s + 1) := by
      have h5 : (2 : ℝ) ^ ((l : ℝ) - 1) ≤ n := by
        rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast, div_le_iff₀ two_pos, mul_comm]
        exact_mod_cast hln
      calc (2 : ℝ) ^ M * (n : ℝ) ^ ((1 - α) / 2) ≤ 2 ^ (θ * l) * ((2 : ℝ) ^ ((l : ℝ) - 1)) ^ ((1 - α) / 2) := by
            gcongr ?_ * ?_
            · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hMl
            · exact Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)
        _ = 2 ^ (θ * l + (l - 1) * ((1 - α) / 2)) := by rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        _ ≤ 2 ^ ((α - 1) / 2 + -(θ * l)) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            nlinarith [Nat.cast_nonneg (α := ℝ) l]
        _ = _ := by rw [Real.rpow_add two_pos, e2]
    have h8 : ∀ e : ℝ, 2 ≤ e → e ≤ s → z ^ (s + 1) * x ^ (-e) ≤ z ^ 3 * x ^ (-2 : ℝ) := fun e he hes => by
      have h9 : x ^ (-e) = x ^ (-2 : ℝ) * x ^ (2 - e) := by rw [← Real.rpow_add hx0]; congr 1; ring
      have h10 : x ^ (2 - e) ≤ z ^ (2 - e) := Real.rpow_le_rpow_of_nonpos hz0 hzx (by linarith)
      have h11 : z ^ (s + 1) * z ^ (2 - e) ≤ z ^ 3 := by
        rw [← Real.rpow_add hz0, ← Real.rpow_natCast z 3]
        exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by push_cast; linarith)
      calc z ^ (s + 1) * x ^ (-e) = z ^ (s + 1) * x ^ (2 - e) * x ^ (-2 : ℝ) := by rw [h9]; ring
        _ ≤ z ^ (s + 1) * z ^ (2 - e) * x ^ (-2 : ℝ) := by gcongr
        _ ≤ _ := by gcongr
    have hr2 : 2 ≤ r := by rw [hr, le_div_iff₀ hκ0]; linarith
    have h5 := h8 r hr2 (le_max_left _ _)
    have h6 := h8 (1 + α) (by linarith) (le_max_right _ _)
    push_cast
    calc (2 ^ M + 1 : ℝ) * (2 * T) ≤ (2 * 2 ^ M) * (2 * T) := by gcongr; linarith
      _ = 4 * C * ((2 ^ M)⁻¹ * x ^ (-r) + 2 ^ M * (n : ℝ) ^ ((1 - α) / 2) * x ^ (-(1 + α))) := by
          rw [hT, e1]; field_simp; norm_num
      _ ≤ 4 * C * (2 * z ^ (s + 1) * x ^ (-r) + A * z ^ (s + 1) * x ^ (-(1 + α))) := by gcongr
      _ = 4 * C * (2 * (z ^ (s + 1) * x ^ (-r)) + A * (z ^ (s + 1) * x ^ (-(1 + α)))) := by ring
      _ ≤ 4 * C * (2 * (z ^ 3 * x ^ (-2 : ℝ)) + A * (z ^ 3 * x ^ (-2 : ℝ))) := by gcongr
      _ = 4 * C * (2 + A) * z ^ 3 * x ^ (-2 : ℝ) := by ring
  -- the mean
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hSm : ∀ j, Measurable (centeredSum μ X n ((B j).indicator 1)) := fun j =>
    measurable_centeredSum hX.measurable n (measurable_one.indicator (hB j))
  let W : Ω → ℝ := fun ω => ⨆ j, |centeredSum μ X n ((B j).indicator 1) ω|
  have hbdd : ∀ ω, BddAbove (range fun j => |centeredSum μ X n ((B j).indicator 1) ω|) := fun ω => finite_range _ |>.bddAbove
  have hWm : Measurable W := .iSup fun j => continuous_abs.measurable.comp (hSm j)
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => Real.iSup_nonneg fun _ => abs_nonneg _
  refine (lintegral_mono fun ω => iSup_le fun j => ENNReal.ofReal_le_ofReal (le_ciSup (hbdd ω) j)).trans ?_
  refine (lintegral_ofReal_le_of_forall_measure_le (q := z * √n) (K := 4 * C * (2 + A) * z ^ 3 * n) hW0 hWm (by positivity)
    (by positivity) fun t ht => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hsub : {ω | t ≤ W ω} ⊆ {ω | ∃ j, t / √n * √n ≤ |centeredSum μ X n ((B j).indicator 1) ω|} := fun ω hω => by
      have hω : t ≤ W ω := hω
      rcases isEmpty_or_nonempty J with hJ | hJ
      · have : W ω = 0 := Real.iSup_of_isEmpty _
        linarith
      · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => |centeredSum μ X n ((B j).indicator 1) ω|)
        refine ⟨j, ?_⟩
        rw [div_mul_cancel₀ _ hsn.ne']
        exact hω.trans_eq hj.symm
    refine (measure_mono hsub).trans ((htail' (t / √n) ((le_div_iff₀ hsn).2 ht)).trans (le_of_eq ?_))
    congr 1
    rw [Real.div_rpow ht0.le hsn.le, Real.rpow_neg hsn.le, Real.rpow_two, Real.sq_sqrt hn0.le]
    field_simp
  · have h1 : 4 * C * (2 + A) * z ^ 3 * n / (z * √n) = 4 * C * (2 + A) * z ^ 2 * √n := by
      rw [div_eq_iff (by positivity)]
      nth_rw 1 [← Real.mul_self_sqrt hn0.le]; ring
    rw [h1]
    have h2 : z ^ 2 ≤ z := by nlinarith
    have h3 : 4 * C * (2 + A) * z ^ 2 * √n ≤ 4 * C * (2 + A) * z * √n := by gcongr
    linarith

end DependentEmpiricalProcess
