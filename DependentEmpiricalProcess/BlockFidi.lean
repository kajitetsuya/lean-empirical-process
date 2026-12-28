/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BlockAverages
import DependentEmpiricalProcess.ResampledMean

/-!
# Finite-dimensional limits of the block bootstrap

* `tendsto_measure_dBL_resampledMeanLaw`: given the data, the normalized mean of resampled vectors is close to a normal
  distribution with high probability, when the vectors satisfy a weak law of large numbers.
* `blockVec`: the normalized sum of a vector of functions over a block of times.
* `tendsto_integral_abs_average_blockVec_sub`: a law of large numbers for functions of the blocks.
* `tendsto_measure_dBL_resampledMeanLaw_blockVec`: given the data, the normalized mean of resampled blocks of a strictly
  stationary strongly mixing sequence is close to the normal distribution with the long-run covariances. The lengths and the
  number `k` of the blocks tend to infinity, and no window of the length of a block contains more than a bounded multiple of
  `M / k` of the `M` starting points.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Markov's inequality along a sequence. -/
theorem tendsto_measure_lt_of_tendsto_integral [IsFiniteMeasure μ] {Z : ℕ → Ω → ℝ} (hZ0 : ∀ n ω, 0 ≤ Z n ω)
    (hZi : ∀ n, Integrable (Z n) μ) (h : Tendsto (fun n => ∫ ω, Z n ω ∂μ) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ {ω | δ < Z n ω}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (δ⁻¹ * ∫ ω, Z n ω ∂μ)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (h.const_mul δ⁻¹)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) fun n => ?_
  have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall (hZ0 n)) (hZi n) δ
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_eq_div, le_div_iff₀' hδ]
  have h3 : {ω | δ < Z n ω} ⊆ {ω | δ ≤ Z n ω} := fun ω (hω : δ < Z n ω) => show δ ≤ Z n ω from hω.le
  exact (mul_le_mul_of_nonneg_left (measureReal_mono h3) hδ.le).trans h2

/-- The condition of Lindeberg for laws that converge weakly with their second moments. -/
theorem tendsto_integral_lindeberg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (hP : Tendsto P atTop (𝓝 ν))
    (hP2 : ∀ n, Integrable (fun x => ‖x‖ ^ 2) (P n : Measure E)) (hν2 : Integrable (fun x => ‖x‖ ^ 2) (ν : Measure E))
    (hm : Tendsto (fun n => ∫ x, ‖x‖ ^ 2 ∂(P n : Measure E)) atTop (𝓝 (∫ x, ‖x‖ ^ 2 ∂(ν : Measure E)))) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ∫ x, (if r n < ‖x‖ then ‖x‖ ^ 2 else 0) ∂(P n : Measure E)) atTop (𝓝 0) := by
  have h0 : ∀ n (x : E), 0 ≤ if r n < ‖x‖ then ‖x‖ ^ 2 else 0 := fun n x => by split_ifs <;> positivity
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨T, hT0, -, hTP⟩ := exists_integral_sq_tail_le hP hP2 hν2 hm (show 0 < η / 4 by positivity)
  filter_upwards [hTP, hr.eventually_ge_atTop (2 * T + 1)] with n h4 h5
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (h0 n))]
  have h6 : ∀ x : E, (if r n < ‖x‖ then ‖x‖ ^ 2 else 0) ≤ 2 * max (‖x‖ ^ 2 - T) 0 := fun x => by
    split_ifs with h
    · have : 2 * T ≤ ‖x‖ ^ 2 := by nlinarith
      linarith [le_max_left (‖x‖ ^ 2 - T) 0]
    · exact mul_nonneg zero_le_two (le_max_right _ _)
  have h8 := integral_mono_of_nonneg (.of_forall (h0 n)) ((integrable_max_sq_norm_sub (hP2 n) T).const_mul 2)
    (.of_forall h6)
  rw [integral_const_mul] at h8
  linarith

section Gaussian

variable {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}

theorem memLp_eval_multivariateGaussian (i : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) => x i) 2 (multivariateGaussian 0 Γ) :=
  (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 Γ)).mono (by fun_prop)
    (.of_forall fun x => PiLp.norm_apply_le x i)

theorem integral_eval_multivariateGaussian (i : Fin d) : ∫ x, x i ∂(multivariateGaussian 0 Γ) = 0 := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (μ := multivariateGaussian 0 Γ)
    (φ := fun x : EuclideanSpace ℝ (Fin d) => x) IsGaussian.integrable_id
  rw [integral_id_multivariateGaussian] at h1
  simpa using h1

theorem integral_eval_mul_eval_multivariateGaussian (hΓ : Γ.PosSemidef) (i j : Fin d) :
    ∫ x, x i * x j ∂(multivariateGaussian 0 Γ) = Γ i j := by
  have h1 := covariance_eval_multivariateGaussian (μ := 0) hΓ i j
  rw [covariance_eq_sub (memLp_eval_multivariateGaussian i) (memLp_eval_multivariateGaussian j),
    integral_eval_multivariateGaussian, zero_mul, sub_zero] at h1
  exact h1

theorem integrable_sq_norm_multivariateGaussian :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) (multivariateGaussian 0 Γ) :=
  (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 Γ)).integrable_norm_pow two_ne_zero

theorem integral_sq_norm_multivariateGaussian (hΓ : Γ.PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(multivariateGaussian 0 Γ) = ∑ i, Γ i i := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ => (memLp_eval_multivariateGaussian i).integrable_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_eval_mul_eval_multivariateGaussian hΓ i i]
  simp only [sq]

/-- **The normal limit of the mean of resampled vectors, given the data.** The vectors in row `n` are as in the weak law of
large numbers `tendsto_integral_abs_average_sub`, and the limit of their laws is normal. -/
theorem tendsto_measure_dBL_resampledMeanLaw (hΓ : Γ.PosSemidef) {M k : ℕ → ℕ} [∀ n, NeZero (M n)]
    (hk : Tendsto k atTop atTop) {W : ∀ n, Fin (M n) → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ n i, Measurable (W n i))
    {P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hWP : ∀ n i, μ.map (W n i) = P n)
    (hP : Tendsto P atTop (𝓝 ⟨multivariateGaussian 0 Γ, inferInstance⟩))
    (hP2 : ∀ n, Integrable (fun x => ‖x‖ ^ 2) (P n : Measure (EuclideanSpace ℝ (Fin d))))
    (hm : Tendsto (fun n => ∫ x, ‖x‖ ^ 2 ∂(P n : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 (∑ i, Γ i i)))
    (near : ∀ n, Fin (M n) → Fin (M n) → Prop) [∀ n i j, Decidable (near n i j)] {c D : ℕ → ℝ}
    (hc : ∀ n i, ((Finset.univ.filter (near n i)).card : ℝ) ≤ c n * M n) (hc0 : Tendsto c atTop (𝓝 0))
    (hD0 : ∀ n, 0 ≤ D n) (hDt : Tendsto D atTop (𝓝 0))
    (hD : ∀ n i j, ¬ near n i j → ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      |∫ ω, f (W n i ω) * f (W n j ω) ∂μ - (∫ x, f x ∂(P n : Measure (EuclideanSpace ℝ (Fin d)))) ^ 2| ≤ D n * B ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL (resampledMeanLaw (fun m => W n m ω) (k n)) (multivariateGaussian 0 Γ)}) atTop
      (𝓝 0) := by
  obtain ⟨δ, hδ, key⟩ := exists_forall_dBL_resampledMeanLaw_le hΓ hε
  have hM : ∀ n, 0 < M n := fun n => Nat.pos_of_ne_zero (NeZero.ne _)
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨multivariateGaussian 0 Γ, inferInstance⟩
  have hν2 : Integrable (fun x => ‖x‖ ^ 2) (ν : Measure (EuclideanSpace ℝ (Fin d))) := integrable_sq_norm_multivariateGaussian
  have hm' : Tendsto (fun n => ∫ x, ‖x‖ ^ 2 ∂(P n : Measure (EuclideanSpace ℝ (Fin d)))) atTop
      (𝓝 (∫ x, ‖x‖ ^ 2 ∂(ν : Measure (EuclideanSpace ℝ (Fin d))))) := by
    change Tendsto _ _ (𝓝 (∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 Γ)))
    rw [integral_sq_norm_multivariateGaussian hΓ]; exact hm
  have hcomp : ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable φ → (∀ x, |φ x| ≤ 1 * (1 + ‖x‖ ^ 2)) → ∀ n i,
      Integrable (fun ω => φ (W n i ω)) μ := fun {φ} hφ h n i => by
    have h1 : Integrable φ (μ.map (W n i)) := by
      rw [hWP]
      exact (((integrable_const (1 : ℝ)).add (hP2 n)).const_mul 1).mono' hφ.aestronglyMeasurable (.of_forall h)
    exact h1.comp_measurable (hW n i)
  -- averages of functions of at most quadratic growth
  have hLLN : ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous φ → (∀ x, |φ x| ≤ 1 * (1 + ‖x‖ ^ 2)) →
      Tendsto (fun n => μ {ω | δ < |((M n : ℝ)⁻¹ * ∑ i, φ (W n i ω)) - ∫ x, φ x ∂(multivariateGaussian 0 Γ)|}) atTop (𝓝 0) :=
    fun {φ} hφ h => tendsto_measure_lt_of_tendsto_integral (fun _ _ => abs_nonneg _)
      (fun n => (((integrable_finsetSum _ fun i _ => hcomp hφ.measurable h n i).const_mul _).sub (integrable_const _)).abs)
      (tendsto_integral_abs_average_sub (ν := ν) hM hW hWP hP hP2 hν2 hm' near hc hc0 hD0 hDt hD hφ zero_le_one h) hδ
  have hnorm : ∀ (x : EuclideanSpace ℝ (Fin d)) i, |x i| ≤ ‖x‖ := fun x i => PiLp.norm_apply_le x i
  have h1 : ∀ i : Fin d, Tendsto (fun n => μ {ω | δ < |(M n : ℝ)⁻¹ * ∑ m, W n m ω i|}) atTop (𝓝 0) := fun i => by
    have := hLLN (φ := fun x => x i) (by fun_prop) fun x => by nlinarith [hnorm x i, sq_nonneg (‖x‖ - 1)]
    simpa only [integral_eval_multivariateGaussian, sub_zero] using this
  have h2 : ∀ i j : Fin d, Tendsto (fun n => μ {ω | δ < |(M n : ℝ)⁻¹ * ∑ m, W n m ω i * W n m ω j - Γ i j|}) atTop (𝓝 0) :=
    fun i j => by
      have := hLLN (φ := fun x => x i * x j) (by fun_prop) fun x => by
        rw [abs_mul]; nlinarith [hnorm x i, hnorm x j, abs_nonneg (x i), abs_nonneg (x j), norm_nonneg x]
      simpa only [integral_eval_mul_eval_multivariateGaussian hΓ] using this
  -- the condition of Lindeberg
  let L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x => if δ * √(k n) < ‖x‖ then ‖x‖ ^ 2 else 0
  have hL0 : ∀ n x, 0 ≤ L n x := fun n x => by dsimp only [L]; split_ifs <;> positivity
  have hLm : ∀ n, Measurable (L n) := fun n =>
    Measurable.ite (measurableSet_lt measurable_const measurable_norm) (by fun_prop) measurable_const
  have hLle : ∀ n x, L n x ≤ ‖x‖ ^ 2 := fun n x => by dsimp only [L]; split_ifs <;> [exact le_rfl; positivity]
  have hLi : ∀ n i, Integrable (fun ω => L n (W n i ω)) μ := fun n => hcomp (hLm n) (fun x => by
    rw [abs_of_nonneg (hL0 n x)]; linarith [hLle n x]) n
  have h3 : Tendsto (fun n => μ {ω | δ < (M n : ℝ)⁻¹ * ∑ m, L n (W n m ω)}) atTop (𝓝 0) := by
    refine tendsto_measure_lt_of_tendsto_integral (Z := fun n ω => (M n : ℝ)⁻¹ * ∑ m, L n (W n m ω))
      (fun n ω => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hL0 n _))
      (fun n => (integrable_finsetSum _ fun i _ => hLi n i).const_mul _) ?_ hδ
    have e : ∀ n, ∫ ω, (M n : ℝ)⁻¹ * ∑ m, L n (W n m ω) ∂μ = ∫ x, L n x ∂(P n : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun n => by
        have e1 : ∀ i, ∫ ω, L n (W n i ω) ∂μ = ∫ x, L n x ∂(P n : Measure (EuclideanSpace ℝ (Fin d))) := fun i => by
          rw [← hWP n i, integral_map (hW n i).aemeasurable (hLm n).aestronglyMeasurable]
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hLi n i]
        simp only [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ (by exact_mod_cast (hM n).ne') _
    simp only [e]
    exact tendsto_integral_lindeberg hP hP2 hν2 hm'
      ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)).const_mul_atTop hδ)
  -- the union of the exceptional events
  have hsum : Tendsto (fun n => ∑ i : Fin d, μ {ω | δ < |(M n : ℝ)⁻¹ * ∑ m, W n m ω i|} +
      ∑ i : Fin d, ∑ j : Fin d, μ {ω | δ < |(M n : ℝ)⁻¹ * ∑ m, W n m ω i * W n m ω j - Γ i j|} +
      μ {ω | δ < (M n : ℝ)⁻¹ * ∑ m, L n (W n m ω)}) atTop (𝓝 0) := by
    simpa using ((tendsto_finsetSum Finset.univ fun i _ => h1 i).add
      (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => h2 i j)).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (.of_forall fun _ => bot_le) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hk).eventually_ge_atTop δ⁻¹] with n hn
  refine (measure_mono (t := (⋃ i : Fin d, {ω | δ < |(M n : ℝ)⁻¹ * ∑ m, W n m ω i|}) ∪
    (⋃ i : Fin d, ⋃ j : Fin d, {ω | δ < |(M n : ℝ)⁻¹ * ∑ m, W n m ω i * W n m ω j - Γ i j|}) ∪
      {ω | δ < (M n : ℝ)⁻¹ * ∑ m, L n (W n m ω)}) fun ω hω => ?_).trans ?_
  · by_contra hcon
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt] at hcon
    exact not_le.2 hω (key (M n) (k n) (fun m => W n m ω) hn hcon.1.1 hcon.1.2 hcon.2)
  · refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
    · exact measure_iUnion_fintype_le _ _
    · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _)

end Gaussian

section Blocks

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {F : 𝒳 → ℝ} {d : ℕ}
  {h : Fin d → 𝒳 → ℝ}

/-- The normalized and centered sums of the functions `h j` over the block of `ℓ` times that starts at `u`. -/
noncomputable def blockVec (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (h : Fin d → 𝒳 → ℝ) (ℓ u : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => (√(ℓ : ℝ))⁻¹ * ∑ i ∈ Finset.Ico u (u + ℓ), (h j (X i ω) - ∫ ω, h j (X i ω) ∂μ)

omit [IsProbabilityMeasure μ] in
theorem measurable_blockVec {m : MeasurableSpace Ω} {ℓ u : ℕ} (hX : ∀ i ∈ Finset.Ico u (u + ℓ), Measurable[m] (X i))
    (hh : ∀ j, Measurable (h j)) : Measurable[m] (blockVec μ X h ℓ u) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
    (Finset.measurable_fun_sum _ fun i hi => ((hh j).comp (hX i hi)).sub_const _).const_mul _)

omit [IsProbabilityMeasure μ] in
/-- The law of the sums over a block does not depend on where the block starts. -/
theorem map_blockVec (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) (hh : ∀ j, Measurable (h j)) (ℓ u : ℕ) :
    μ.map (blockVec μ X h ℓ u) = μ.map (blockVec μ X h ℓ 0) := by
  have hmap := (hst.isPairwiseStationary hXm).map_eq
  have hint : ∀ i j, ∫ ω, h j (X i ω) ∂μ = ∫ x, h j x ∂(μ.map (X 0)) := fun i j => by
    rw [← hmap i, integral_map (hXm i).aemeasurable (hh j).aestronglyMeasurable]
  let G : (ℕ → 𝒳) → EuclideanSpace ℝ (Fin d) := fun x =>
    WithLp.toLp 2 fun j => (√(ℓ : ℝ))⁻¹ * ∑ i ∈ Finset.range ℓ, (h j (x i) - ∫ x, h j x ∂(μ.map (X 0)))
  have hG : Measurable G := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
    (Finset.measurable_fun_sum _ fun i _ => ((hh j).comp (measurable_pi_apply i)).sub_const _).const_mul _)
  have e : ∀ u, blockVec μ X h ℓ u = G ∘ fun ω i => X (u + i) ω := fun u => by
    funext ω
    simp only [blockVec, G, Function.comp, hint, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hp : ∀ u, Measurable fun ω i => X (u + i) ω := fun u => measurable_pi_iff.2 fun i => hXm _
  rw [e, e, ← Measure.map_map hG (hp u), ← Measure.map_map hG (hp 0), hst.map_shift hXm u, hst.map_shift hXm 0]

omit [MeasurableSpace 𝒳] [IsProbabilityMeasure μ] in
/-- A block that starts at time zero. -/
theorem blockVec_zero (ℓ : ℕ) (ω : Ω) :
    blockVec μ X h ℓ 0 ω = WithLp.toLp 2 fun j => (√(ℓ : ℝ))⁻¹ * centeredSum μ X ⌊(ℓ : ℝ) * 1⌋₊ (h j) ω := by
  simp only [blockVec, centeredSum, mul_one, Nat.floor_natCast, zero_add, Finset.range_eq_Ico]

theorem memLp_blockVec (hXm : ∀ i, Measurable (X i)) (hst : IsPairwiseStationary μ X) (hF : MemLp F 2 (μ.map (X 0)))
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) (ℓ u : ℕ) (j : Fin d) :
    MemLp (fun ω => blockVec μ X h ℓ u ω j) 2 μ := by
  have h1 : ∀ i, MemLp (fun ω => h j (X i ω)) 2 μ := fun i => by
    have h2 : MemLp (h j) 2 (μ.map (X i)) := by
      rw [hst.map_eq i]; exact hF.mono' (hh j).aestronglyMeasurable (.of_forall (hhF j))
    exact h2.comp_of_map (hXm i).aemeasurable
  have h3 : MemLp (fun ω => (√(ℓ : ℝ))⁻¹ * ∑ i ∈ Finset.Ico u (u + ℓ), (h j (X i ω) - ∫ ω, h j (X i ω) ∂μ)) 2 μ :=
    (memLp_finsetSum _ fun i _ => (h1 i).sub (memLp_const _)).const_mul _
  exact h3

/-- The starting points whose windows are at most two windows away. -/
theorem card_near_le {M k ℓ : ℕ} {s : Fin M → ℕ} {c : ℝ} (hk : 0 < k)
    (hs : ∀ a, k * ((Finset.univ.filter fun i => s i / ℓ = a).card : ℝ) ≤ c * M) (i : Fin M) :
    ((Finset.univ.filter fun j => s i / ℓ < s j / ℓ + 3 ∧ s j / ℓ < s i / ℓ + 3).card : ℝ) ≤ 5 * c / k * M := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (Finset.univ.filter fun j => s i / ℓ < s j / ℓ + 3 ∧ s j / ℓ < s i / ℓ + 3) ⊆
      (Finset.Icc (s i / ℓ - 2) (s i / ℓ + 2)).biUnion fun a => Finset.univ.filter fun j => s j / ℓ = a := fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc] at hj ⊢
    refine ⟨s j / ℓ, ?_, rfl⟩
    generalize s j / ℓ = q at hj ⊢
    generalize s i / ℓ = p at hj ⊢
    omega
  have h2 : ∀ a, ((Finset.univ.filter fun i => s i / ℓ = a).card : ℝ) ≤ c * M / k := fun a => by
    rw [le_div_iff₀' hk0]; exact hs a
  have h3 : ((Finset.Icc (s i / ℓ - 2) (s i / ℓ + 2)).card : ℝ) ≤ 5 := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : s i / ℓ + 2 + 1 - (s i / ℓ - 2) ≤ 5)
  have h4 : 0 ≤ c * M / k := (Nat.cast_nonneg _).trans (h2 0)
  calc _ ≤ (((Finset.Icc (s i / ℓ - 2) (s i / ℓ + 2)).biUnion fun a => Finset.univ.filter fun j => s j / ℓ = a).card : ℝ) := by
        exact_mod_cast Finset.card_le_card h1
    _ ≤ ∑ a ∈ Finset.Icc (s i / ℓ - 2) (s i / ℓ + 2), ((Finset.univ.filter fun j => s j / ℓ = a).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.Icc (s i / ℓ - 2) (s i / ℓ + 2), c * M / k := Finset.sum_le_sum fun a _ => h2 a
    _ ≤ 5 * (c * M / k) := by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right h3 h4
    _ = 5 * c / k * M := by ring

/-- Bounded functions of two blocks that are at least one window apart are nearly uncorrelated. -/
theorem abs_integral_blockVec_mul_sub_le (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hh : ∀ j, Measurable (h j))
    {ℓ u v : ℕ} (huv : u + ℓ + ℓ ≤ v) {f : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    |∫ ω, f (blockVec μ X h ℓ u ω) * f (blockVec μ X h ℓ v ω) ∂μ -
      (∫ ω, f (blockVec μ X h ℓ u ω) ∂μ) * ∫ ω, f (blockVec μ X h ℓ v ω) ∂μ| ≤ 2 * b ℓ * B ^ 2 := by
  have h1 := (hX.mixing (u + ℓ) ℓ).abs_integral_mul_sub_le (hX.past_le _) (hX.future_le _)
    (f := fun ω => f (blockVec μ X h ℓ u ω)) (g := fun ω => f (blockVec μ X h ℓ v ω))
    (hf.comp (measurable_blockVec (fun i hi => (hX.measurable_past i).mono
      (hX.past_mono (Finset.mem_Ico.1 hi).2.le) le_rfl) hh)).stronglyMeasurable
    (hf.comp (measurable_blockVec (fun i hi => (hX.measurable_future i).mono
      (hX.future_anti (huv.trans (Finset.mem_Ico.1 hi).1)) le_rfl) hh)).stronglyMeasurable
    (fun ω => hB _) fun ω => hB _
  exact h1.trans (le_of_eq (by ring))

/-- The blocks satisfy the conditions of the weak law of large numbers `tendsto_integral_abs_average_sub`. Two blocks are near if
their windows are at most two windows apart. -/
private theorem exists_law_blockVec (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F)
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {M k ℓ : ℕ → ℕ} [∀ n, NeZero (M n)]
    (hk : Tendsto k atTop atTop) (hℓ : Tendsto ℓ atTop atTop) {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ n a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) :
    (longRunCovariance (lagCovariance μ X h)).PosSemidef ∧ ∃ P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      (∀ n i, μ.map (blockVec μ X h (ℓ n) (s n i)) = P n) ∧
      Tendsto P atTop (𝓝 ⟨multivariateGaussian 0 (longRunCovariance (lagCovariance μ X h)), inferInstance⟩) ∧
      (∀ n, Integrable (fun x => ‖x‖ ^ 2) (P n : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      Tendsto (fun n => ∫ x, ‖x‖ ^ 2 ∂(P n : Measure (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 (∑ i, longRunCovariance (lagCovariance μ X h) i i)) ∧
      (∀ n i, ((Finset.univ.filter fun j => s n i / ℓ n < s n j / ℓ n + 3 ∧ s n j / ℓ n < s n i / ℓ n + 3).card : ℝ) ≤
        (if k n = 0 then 1 else 5 * c / k n) * M n) ∧
      Tendsto (fun n => if k n = 0 then 1 else 5 * c / k n) atTop (𝓝 0) ∧ (∀ n, 0 ≤ 2 * b (ℓ n)) ∧
      Tendsto (fun n => 2 * b (ℓ n)) atTop (𝓝 0) ∧
      ∀ n i j, ¬ (s n i / ℓ n < s n j / ℓ n + 3 ∧ s n j / ℓ n < s n i / ℓ n + 3) →
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
        |∫ ω, f (blockVec μ X h (ℓ n) (s n i) ω) * f (blockVec μ X h (ℓ n) (s n j) ω) ∂μ -
          (∫ x, f x ∂(P n : Measure (EuclideanSpace ℝ (Fin d)))) ^ 2| ≤ 2 * b (ℓ n) * B ^ 2 := by
  have hXm := hX.measurable
  have hps := hst.isPairwiseStationary hXm
  have hW : ∀ ℓ u, Measurable (blockVec μ X h ℓ u) := fun ℓ u => measurable_blockVec (fun i _ => hXm i) hh
  have h1 : ∀ _ : Fin d, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have e1 : (Matrix.of fun i j : Fin d => min (1 : ℝ) 1 * longRunCovariance (lagCovariance μ X h) i j) =
      longRunCovariance (lagCovariance μ X h) := by ext i j; simp
  have hΓ := posSemidef_min_mul_longRunCovariance (l := atTop) (μ := fun _ => μ) (X := fun _ => X) (𝒢 := fun _ => 𝒢)
    (ℱ := fun _ => ℱ) (Γ := lagCovariance μ X h) hℓ (fun _ => hX) (fun _ => hps) hb hF hh hhF
    (fun k i j => tendsto_const_nhds) h1
  have hlim := tendstoInDistribution_partialSums (l := atTop) (μ := fun _ => μ) (X := fun _ => X) (𝒢 := fun _ => 𝒢)
    (ℱ := fun _ => ℱ) (Γ := lagCovariance μ X h) hℓ (fun _ => hX) (fun _ => hps) hb hF hh hhF
    (fun k i j => tendsto_const_nhds) h1
  have hcov := tendsto_integral_partialSum_mul_partialSum (l := atTop) (μ := fun _ => μ) (X := fun _ => X) (𝒢 := fun _ => 𝒢)
    (ℱ := fun _ => ℱ) (Γ := lagCovariance μ X h) hℓ (fun _ => hX) (fun _ => hps) hb hF hh hhF
    (fun k i j => tendsto_const_nhds) h1
  rw [e1] at hΓ hlim
  let P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n =>
    ⟨μ.map (blockVec μ X h (ℓ n) 0), (Measure.isProbabilityMeasure_map_iff (hW _ _).aemeasurable).2 inferInstance⟩
  have hP : Tendsto P atTop (𝓝 ⟨multivariateGaussian 0 (longRunCovariance (lagCovariance μ X h)), inferInstance⟩) := by
    have h2 := hlim.tendsto
    simp only [Measure.map_id] at h2
    refine h2.congr fun n => Subtype.ext ?_
    exact congrArg (Measure.map · μ) (funext fun ω => (blockVec_zero _ ω).symm)
  have hcoord := fun ℓ => memLp_blockVec (μ := μ) hXm hps (hF.memLp_two 0) hh hhF ℓ 0
  have hnorm : ∀ ℓ, Integrable (fun ω => ‖blockVec μ X h ℓ 0 ω‖ ^ 2) μ := fun ℓ => by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum _ fun j _ => (hcoord ℓ j).integrable_sq
  have hP2 : ∀ n, Integrable (fun x => ‖x‖ ^ 2) (P n : Measure (EuclideanSpace ℝ (Fin d))) := fun n =>
    (integrable_map_measure (by fun_prop) (hW _ _).aemeasurable).2 (hnorm _)
  have hm : Tendsto (fun n => ∫ x, ‖x‖ ^ 2 ∂(P n : Measure (EuclideanSpace ℝ (Fin d)))) atTop
      (𝓝 (∑ i, longRunCovariance (lagCovariance μ X h) i i)) := by
    have h3 := tendsto_finsetSum Finset.univ fun i _ => hcov i i
    simp only [min_self, one_mul] at h3
    refine h3.congr fun n => ?_
    change _ = ∫ x, ‖x‖ ^ 2 ∂(μ.map (blockVec μ X h (ℓ n) 0))
    rw [integral_map (hW _ _).aemeasurable (by fun_prop)]
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ fun j _ => (hcoord _ j).integrable_sq]
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae (.of_forall fun ω => ?_)
    simp only [blockVec_zero, sq]
  have hb0 : ∀ k, 0 ≤ b k := IsStronglyMixing.rate_nonneg (μ := fun _ : ℕ => μ) (𝒢 := fun _ => 𝒢) (ℱ := fun _ => ℱ)
    (X := fun _ => X) (n := 0) hX
  refine ⟨hΓ, P, fun n i => map_blockVec hXm hst hh _ _, hP, hP2, hm, fun n i => ?_, ?_, fun n => mul_nonneg zero_le_two (hb0 _),
    ?_, fun n i j hij f B hf hB => ?_⟩
  · show _ ≤ (if k n = 0 then (1 : ℝ) else 5 * c / k n) * M n
    split_ifs with h0
    · rw [one_mul]
      exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin _).le
    · exact card_near_le (Nat.pos_of_ne_zero h0) (hs n) i
  · have h4 : Tendsto (fun n => 5 * c / (k n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
    refine h4.congr' ?_
    filter_upwards [hk.eventually_ge_atTop 1] with n hn
    rw [ite_eq_right (by omega)]
  · simpa using (hb.tendsto_atTop_zero.comp hℓ).const_mul 2
  · have e2 : ∀ u, ∫ ω, f (blockVec μ X h (ℓ n) u ω) ∂μ = ∫ x, f x ∂(P n : Measure (EuclideanSpace ℝ (Fin d))) := fun u => by
      change _ = ∫ x, f x ∂(μ.map (blockVec μ X h (ℓ n) 0))
      rw [← map_blockVec hXm hst hh (ℓ n) u, integral_map (hW _ _).aemeasurable hf.aestronglyMeasurable]
    have hsep : ∀ {u v : ℕ}, u / ℓ n + 3 ≤ v / ℓ n → u + ℓ n + ℓ n ≤ v := fun {u v} huv => by
      rcases Nat.eq_zero_or_pos (ℓ n) with h0 | h0
      · rw [h0, Nat.div_zero, Nat.div_zero] at huv; omega
      · have h5 := (Nat.le_div_iff_mul_le h0).1 huv
        have h6 := Nat.lt_div_mul_add (a := u) h0
        nlinarith
    have h7 : s n i / ℓ n + 3 ≤ s n j / ℓ n ∨ s n j / ℓ n + 3 ≤ s n i / ℓ n := by omega
    rcases h7 with h7 | h7
    · have := abs_integral_blockVec_mul_sub_le hX hh (hsep h7) hf hB
      rwa [e2, e2, ← sq] at this
    · have := abs_integral_blockVec_mul_sub_le hX hh (hsep h7) hf hB
      rw [e2, e2, ← sq] at this
      simpa only [mul_comm] using this

/-- **A law of large numbers for blocks.** The average of a continuous function of at most quadratic growth over the blocks
converges in mean to its integral with respect to the normal distribution with the long-run covariances. -/
theorem tendsto_integral_abs_average_blockVec_sub (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F)
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {M k ℓ : ℕ → ℕ} [∀ n, NeZero (M n)]
    (hk : Tendsto k atTop atTop) (hℓ : Tendsto ℓ atTop atTop) {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ n a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hφC : ∀ x, |φ x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Tendsto (fun n => ∫ ω, |((M n : ℝ)⁻¹ * ∑ m, φ (blockVec μ X h (ℓ n) (s n m) ω)) -
      ∫ x, φ x ∂(multivariateGaussian 0 (longRunCovariance (lagCovariance μ X h)))| ∂μ) atTop (𝓝 0) := by
  obtain ⟨hΓ, P, hWP, hP, hP2, hm, hc, hc0, hD0, hDt, hD⟩ := exists_law_blockVec hX hst hb hF hh hhF hk hℓ hs
  refine tendsto_integral_abs_average_sub (ν := ⟨multivariateGaussian 0 (longRunCovariance (lagCovariance μ X h)), inferInstance⟩)
    (fun n => Nat.pos_of_ne_zero (NeZero.ne _)) (fun n i => measurable_blockVec (fun i _ => hX.measurable i) hh) hWP hP hP2
    integrable_sq_norm_multivariateGaussian ?_ (fun n i j => s n i / ℓ n < s n j / ℓ n + 3 ∧ s n j / ℓ n < s n i / ℓ n + 3)
    hc hc0 hD0 hDt hD hφ hC hφC
  change Tendsto _ _ (𝓝 (∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 _)))
  rw [integral_sq_norm_multivariateGaussian hΓ]; exact hm

/-- The law of large numbers for blocks, `tendsto_integral_abs_average_blockVec_sub`, in probability. -/
theorem tendsto_measure_lt_average_blockVec_sub (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F)
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {M k ℓ : ℕ → ℕ} [∀ n, NeZero (M n)]
    (hk : Tendsto k atTop atTop) (hℓ : Tendsto ℓ atTop atTop) {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ n a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hφC : ∀ x, |φ x| ≤ C * (1 + ‖x‖ ^ 2))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ {ω | δ < |((M n : ℝ)⁻¹ * ∑ m, φ (blockVec μ X h (ℓ n) (s n m) ω)) -
      ∫ x, φ x ∂(multivariateGaussian 0 (longRunCovariance (lagCovariance μ X h)))|}) atTop (𝓝 0) := by
  obtain ⟨-, P, hWP, -, hP2, -⟩ := exists_law_blockVec hX hst hb hF hh hhF hk hℓ hs
  have hi : ∀ n m, Integrable (fun ω => φ (blockVec μ X h (ℓ n) (s n m) ω)) μ := fun n m => by
    have hm : Measurable (blockVec μ X h (ℓ n) (s n m)) := measurable_blockVec (fun i _ => hX.measurable i) hh
    have h1 : Integrable φ (μ.map (blockVec μ X h (ℓ n) (s n m))) := by
      rw [hWP n m]
      exact (((integrable_const (1 : ℝ)).add (hP2 n)).const_mul C).mono' hφ.aestronglyMeasurable
        (.of_forall fun x => hφC x)
    exact h1.comp_measurable hm
  exact tendsto_measure_lt_of_tendsto_integral (fun _ _ => abs_nonneg _)
    (fun n => (((integrable_finsetSum _ fun m _ => hi n m).const_mul _).sub (integrable_const _)).abs)
    (tendsto_integral_abs_average_blockVec_sub hX hst hb hF hh hhF hk hℓ hs hφ hC hφC) hδ

/-- **Finite-dimensional limits of the block bootstrap.** From a strictly stationary strongly mixing sequence, `k n` blocks
of length `ℓ n` are drawn with replacement from the blocks that start at the times `s n m`. Given the data, the normalized
mean of the drawn blocks is close in the bounded Lipschitz distance to the normal distribution with the long-run
covariances, with probability tending to one. -/
theorem tendsto_measure_dBL_resampledMeanLaw_blockVec (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F)
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {M k ℓ : ℕ → ℕ} [∀ n, NeZero (M n)]
    (hk : Tendsto k atTop atTop) (hℓ : Tendsto ℓ atTop atTop) {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ n a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL (resampledMeanLaw (fun m => blockVec μ X h (ℓ n) (s n m) ω) (k n))
      (multivariateGaussian 0 (longRunCovariance (lagCovariance μ X h)))}) atTop (𝓝 0) := by
  obtain ⟨hΓ, P, hWP, hP, hP2, hm, hc, hc0, hD0, hDt, hD⟩ := exists_law_blockVec hX hst hb hF hh hhF hk hℓ hs
  exact tendsto_measure_dBL_resampledMeanLaw hΓ hk (W := fun n m => blockVec μ X h (ℓ n) (s n m))
    (fun n i => measurable_blockVec (fun i _ => hX.measurable i) hh) hWP hP hP2 hm
    (fun n i j => s n i / ℓ n < s n j / ℓ n + 3 ∧ s n j / ℓ n < s n i / ℓ n + 3) hc hc0 hD0 hDt hD hε

end Blocks

end DependentEmpiricalProcess
