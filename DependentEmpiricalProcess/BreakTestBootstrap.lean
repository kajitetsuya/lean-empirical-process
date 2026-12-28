/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BootstrapBands
import DependentEmpiricalProcess.MixingSmallOscillation
import DependentEmpiricalProcess.SequentialBlockBootstrap

/-!
# Bootstrap critical values for tests of structural breaks

The test statistic is the largest value over `m ≤ n` and `f ∈ 𝓕` of
`n^(-1/2) |∑ i < m, f (X i) - (m / n) ∑ i < n, f (X i)|`, the norm of `cusumLInf n` of the sequential empirical process. It
compares the averages before and after every possible time of a break. Its limit depends on the long-run covariances, so that
its critical values cannot be tabulated. The block bootstrap gives them.

* `blockBootCusumLaw`: the law of the statistic of the resampled blocks, given the data. The statistic compares the first `j`
  blocks with all of them, for `j ≤ k`.
* `CondWeakConvOuterProb.map_cusumLInf`: a bootstrap that is consistent for the sequential empirical process is consistent
  for the process of the statistic.
* `tendsto_measure_upperQuantile_lt_cusum_of_blocks`: without a break, the test that rejects when the statistic is larger than
  the upper `α`-quantile of the bootstrap law has the asymptotic level `α`, for arbitrary blocks as in
  `IsBlockBootstrapConsistent`.
* `tendsto_measure_upperQuantile_lt_cusum_of_hasSmallOscillation`, `tendsto_measure_upperQuantile_lt_cusum_nonoverlapping`: moving
  blocks, and nonoverlapping blocks.
* `tendsto_measure_upperQuantile_lt_cusum_of_isVCSubgraph`, `tendsto_measure_upperQuantile_lt_cusum_of_isVCClass`: bounded VC
  subgraph classes, and VC classes of sets, under absolute regularity.
* `tendsto_measure_upperQuantile_lt_cusum_orthant`, `tendsto_measure_upperQuantile_lt_cusum_Iic`: the test for a break in the
  distribution, which uses the empirical distribution functions, under strong mixing.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing
open scoped ENNReal NNReal

namespace DependentEmpiricalProcess

section Map

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem lipschitzWith_cusumLInf (N : ℕ) : LipschitzWith 2 (cusumLInf (T := T) N) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun p => ?_
  have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) p
  have h2 := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) (1, p.2)
  have h3 : (cusumLInf N z - cusumLInf N w) p = (z - w) p - (⌊(N : ℝ) * p.1⌋₊ : ℝ) / N * (z - w) (1, p.2) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, cusumLInf_apply]; ring
  have h4 := abs_floor_div_le_one N p.1
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_eq_abs (_ / _), NNReal.coe_ofNat]
  nlinarith [norm_nonneg ((z - w) (1, p.2)), abs_nonneg ((⌊(N : ℝ) * p.1⌋₊ : ℝ) / N)]

/-- The images of a law under two continuous maps are close if the maps are close on average. -/
theorem dBL_map_map_le_integral {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] {κ : Measure E}
    [IsProbabilityMeasure κ] {g h : E → LInf T} (hg : Continuous g) (hh : Continuous h) :
    dBL (κ.map g) (κ.map h) ≤ ∫ z, min 2 ‖g z - h z‖ ∂κ := by
  have hmi : Integrable (fun z => min 2 ‖g z - h z‖) κ :=
    (integrable_const (2 : ℝ)).mono' (continuous_const.min (hg.sub hh).norm).measurable.aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_two (norm_nonneg _))]; exact min_le_left _ _)
  refine Real.iSup_le (fun f => ?_) (integral_nonneg fun z => le_min zero_le_two (norm_nonneg _))
  have hfc : Continuous f.1 := f.2.2.continuous
  have hfi : ∀ {u : E → LInf T}, Continuous u → Integrable (fun z => f.1 (u z)) κ := fun hu =>
    (integrable_const (1 : ℝ)).mono' (hfc.comp hu).measurable.aestronglyMeasurable (.of_forall fun z => f.2.1 _)
  rw [integral_map hg.measurable.aemeasurable hfc.measurable.aestronglyMeasurable,
    integral_map hh.measurable.aemeasurable hfc.measurable.aestronglyMeasurable, ← integral_sub (hfi hg) (hfi hh)]
  exact abs_integral_le_integral_abs.trans (integral_mono ((hfi hg).sub (hfi hh)).abs hmi fun z => abs_sub_BL1_le_min f.2 _ _)

/-- **Consistency for the process of the break statistic.** If the laws `κ n ω` converge to `ν` conditionally in outer
probability, their images under `cusumLInf (N n)` converge to the image of `ν` under `z ↦ z(s, f) - s z(1, f)`. -/
theorem _root_.EmpiricalProcess.CondWeakConvOuterProb.map_cusumLInf {κ : ℕ → Ω → Measure (LInf (Icc (0 : ℝ) 1 × T))}
    [∀ n ω, IsProbabilityMeasure (κ n ω)] {ν : Measure (LInf (Icc (0 : ℝ) 1 × T))} [IsProbabilityMeasure ν]
    (h : CondWeakConvOuterProb μ κ atTop ν) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    CondWeakConvOuterProb μ (fun n ω => (κ n ω).map (cusumLInf (N n))) atTop (ν.map bridgeLInf) := by
  rw [condWeakConvOuterProb_iff] at h ⊢
  intro ε hε
  have hb := (lipschitzWith_bridgeLInf (T := T)).continuous
  have hc := fun n => (lipschitzWith_cusumLInf (T := T) n).continuous
  have hpb : ∀ (ρ : Measure (LInf (Icc (0 : ℝ) 1 × T))) [IsProbabilityMeasure ρ], IsProbabilityMeasure (ρ.map bridgeLInf) :=
    fun ρ _ => (Measure.isProbabilityMeasure_map_iff hb.measurable.aemeasurable).2 inferInstance
  have hpc : ∀ n (ρ : Measure (LInf (Icc (0 : ℝ) 1 × T))) [IsProbabilityMeasure ρ],
      IsProbabilityMeasure (ρ.map (cusumLInf n)) :=
    fun n ρ _ => (Measure.isProbabilityMeasure_map_iff (hc n).measurable.aemeasurable).2 inferInstance
  -- the error of the floor function
  let g : ℕ → LInf (Icc (0 : ℝ) 1 × T) → ℝ := fun r z => min 1 ((r : ℝ)⁻¹ * ‖z‖)
  have hg0 : ∀ r z, 0 ≤ g r z := fun r z => le_min zero_le_one (by positivity)
  have hg : ∀ r, 1 ≤ r → g r ∈ BL1 (LInf (Icc (0 : ℝ) 1 × T)) := fun r hr => by
    refine ⟨fun z => by rw [abs_of_nonneg (hg0 r z)]; exact min_le_left _ _, ?_⟩
    refine LipschitzWith.const_min (LipschitzWith.of_dist_le_mul fun z w => ?_) 1
    have h1 : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹), NNReal.coe_one, dist_eq_norm]
    exact mul_le_mul h1 (abs_norm_sub_norm_le z w) (abs_nonneg _) zero_le_one
  have hgc : ∀ r, Continuous (g r) := fun r => continuous_const.min (continuous_const.mul continuous_norm)
  have hgi : ∀ r (ρ : Measure (LInf (Icc (0 : ℝ) 1 × T))) [IsProbabilityMeasure ρ], Integrable (g r) ρ := fun r ρ _ =>
    (integrable_const (1 : ℝ)).mono' (hgc r).measurable.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 r z)]; exact min_le_left _ _)
  have hlim : Tendsto (fun n => ∫ z, g (N n) z ∂ν) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫ z, g (N n) z ∂ν) atTop (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hgi (N n) ν).aestronglyMeasurable)
        (integrable_const _) (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _ z)]; exact min_le_left _ _
      · have h2 : Tendsto (fun n => ((N n : ℕ) : ℝ)⁻¹ * ‖z‖) atTop (𝓝 (0 * ‖z‖)) :=
          ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp hN).mul_const _
        have h3 := (tendsto_const_nhds (x := (1 : ℝ))).min h2
        simpa using h3
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h (ε / 8) (by positivity)) (.of_forall fun _ => zero_le) ?_
  filter_upwards [hN.eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with n hn hsmall
  refine measure_mono fun ω hω => ?_
  by_contra hcon
  simp only [mem_ofPred_eq, not_lt] at hω hcon
  have h1 := dBL_triangle ((κ n ω).map (cusumLInf (N n))) ((κ n ω).map bridgeLInf) (ν.map bridgeLInf)
  have h2 : dBL ((κ n ω).map bridgeLInf) (ν.map bridgeLInf) ≤ 2 * dBL (κ n ω) ν := by
    simpa using dBL_map_le_of_lipschitzWith (μ := κ n ω) (ν := ν) lipschitzWith_bridgeLInf hb.measurable
  have h3 : dBL ((κ n ω).map (cusumLInf (N n))) ((κ n ω).map bridgeLInf) ≤ 2 * ∫ z, g (N n) z ∂(κ n ω) := by
    refine (dBL_map_map_le_integral (hc _) hb).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => le_min zero_le_two (norm_nonneg _)) ((hgi _ _).const_mul 2)
      (.of_forall fun z => ?_)
    have h4 := dist_bridgeLInf_cusumLInf_le (N n) z hn
    rw [dist_comm, dist_eq_norm] at h4
    have h5 : 0 ≤ ((N n : ℕ) : ℝ)⁻¹ * ‖z‖ := by positivity
    change min 2 _ ≤ 2 * min 1 _
    rw [mul_min_of_nonneg _ _ zero_le_two, mul_one]
    exact min_le_min le_rfl (by linarith)
  have h6 := (abs_le.1 (abs_integral_sub_le_dBL (μ := κ n ω) (ν := ν) (hg (N n) hn))).2
  linarith

end Map

section Statistic

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {M k : ℕ}

/-- **The break statistic of the data.** -/
theorem lt_norm_cusumLInf_seqEmpProcLInfOf_iff [MeasurableSpace 𝒳] [Nonempty 𝓕] {P : Measure 𝒳}
    (hB : IsPointwiseCenteredBounded P 𝓕) {n : ℕ} (hn : 0 < n) (x : ℕ → 𝒳) (q : ℝ) :
    q < ‖cusumLInf n (seqEmpProcLInfOf P hB n x)‖ ↔ ∃ m ≤ n, ∃ f ∈ 𝓕,
      q < (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, f (x i) - (m : ℝ) / n * ∑ i ∈ Finset.range n, f (x i)| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lp.norm_eq_ciSup, lt_ciSup_iff (lp.memℓp _).bddAbove]
  simp only [Real.norm_eq_abs, cusumLInf_seqEmpProcLInfOf_apply hB hn, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg (n : ℝ)))]
  constructor
  · rintro ⟨⟨t, f⟩, h⟩
    exact ⟨_, natFloor_mul_le_self t.2.2, f.1, f.2, h⟩
  · rintro ⟨m, hm, f, hf, h⟩
    refine ⟨(⟨(m : ℝ) / n, by positivity, div_le_one_of_le₀ (by exact_mod_cast hm) hn'.le⟩, ⟨f, hf⟩), ?_⟩
    have e : ⌊(n : ℝ) * ((m : ℝ) / n)⌋₊ = m := by rw [mul_div_cancel₀ _ hn'.ne', Nat.floor_natCast]
    simpa only [e] using h

/-- **The process of the break statistic of the resampled blocks** compares the first `⌊k * t⌋` blocks with all of them. The
centering of the bootstrap process cancels. -/
theorem cusumLInf_seqBlockBootProcLInf_apply (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ : ℕ) (x : ℕ → 𝒳)
    (hk : 0 < k) (I : Fin k → Fin M) (p : Icc (0 : ℝ) 1 × 𝓕) : cusumLInf k (seqBlockBootProcLInf hfF s ℓ x I) p =
      (√((k : ℝ) * ℓ))⁻¹ * (∑ j ∈ Finset.univ.filter fun j : Fin k => (j : ℕ) < ⌊(k : ℝ) * p.1⌋₊,
        ∑ i ∈ Finset.Ico (s (I j)) (s (I j) + ℓ), p.2.1 (x i) -
          (⌊(k : ℝ) * p.1⌋₊ : ℝ) / k * ∑ j, ∑ i ∈ Finset.Ico (s (I j)) (s (I j) + ℓ), p.2.1 (x i)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hle : ⌊(k : ℝ) * p.1⌋₊ ≤ k := natFloor_mul_le_self p.1.2.2
  have h1 : ⌊(k : ℝ) * ((1 : Icc (0 : ℝ) 1) : ℝ)⌋₊ = k := by simp
  have h2 : (Finset.univ.filter fun j : Fin k => (j : ℕ) < k) = Finset.univ := by
    ext j; simp
  have h3 : (Finset.univ.filter fun j : Fin k => (j : ℕ) < ⌊(k : ℝ) * p.1⌋₊).card = ⌊(k : ℝ) * p.1⌋₊ := by
    rw [Fin.card_filter_val_lt, min_eq_right hle]
  rw [cusumLInf_apply, seqBlockBootProcLInf_apply, seqBlockBootProcLInf_apply, h1, h2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, h3, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul]
  field_simp
  ring

/-- **The law of the break statistic of the resampled blocks given the data** `x`: `k` blocks of length `ℓ` are drawn with
replacement from the blocks that start at the times `s m`, and the first `j` drawn blocks are compared with all of them, for
`j ≤ k`. -/
noncomputable def blockBootCusumLaw (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ k : ℕ) (x : ℕ → 𝒳) : Measure ℝ :=
  unifLaw fun I : Fin k → Fin M => ‖cusumLInf k (seqBlockBootProcLInf hfF s ℓ x I)‖

theorem map_norm_map_cusumLInf_seqBlockBootLawLInf (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ k : ℕ) (x : ℕ → 𝒳) :
    ((seqBlockBootLawLInf hfF s ℓ k x).map (cusumLInf k)).map (‖·‖) = blockBootCusumLaw hfF s ℓ k x := by
  rw [seqBlockBootLawLInf, map_unifLaw _ (lipschitzWith_cusumLInf k).continuous.measurable,
    map_unifLaw _ continuous_norm.measurable]
  rfl

end Statistic

section Level

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {F : 𝒳 → ℝ} {𝓕 : Set (𝒳 → ℝ)}

omit [MeasurableSpace 𝒳] in
/-- **The moving block bootstrap of the sequential process**, with `n / ℓ n` blocks of length `ℓ n` drawn from the blocks that
start at the times `0, 1, …, n - ℓ n`. -/
theorem IsSequentialBlockBootstrapConsistent.moving {hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x}
    {ν : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕))} (h : IsSequentialBlockBootstrapConsistent μ X hfF ν) {ℓ : ℕ → ℕ}
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ (fun n ω => seqBlockBootLawLInf hfF (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
      fun i => X i ω) atTop ν :=
  h (fun n => n - ℓ n + 1) (fun n => n / ℓ n) ℓ (fun _ i => i) 2 (.of_forall fun _ => Nat.succ_pos _)
    (tendsto_div_atTop_of_tendsto_div_zero hℓ hℓn) hℓ (eventually_card_moving_le hℓ hℓn)

omit [MeasurableSpace 𝒳] in
/-- **The nonoverlapping block bootstrap of the sequential process**, with `n / ℓ n` blocks drawn from the `n / ℓ n`
consecutive blocks of length `ℓ n`. -/
theorem IsSequentialBlockBootstrapConsistent.nonoverlapping {hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x}
    {ν : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕))} (h : IsSequentialBlockBootstrapConsistent μ X hfF ν) {ℓ : ℕ → ℕ}
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ (fun n ω => seqBlockBootLawLInf hfF (fun i : Fin (n / ℓ n) => (i : ℕ) * ℓ n) (ℓ n) (n / ℓ n)
      fun i => X i ω) atTop ν :=
  h (fun n => n / ℓ n) (fun n => n / ℓ n) ℓ (fun n i => i * ℓ n) 1
    ((tendsto_div_atTop_of_tendsto_div_zero hℓ hℓn).eventually_gt_atTop 0)
    (tendsto_div_atTop_of_tendsto_div_zero hℓ hℓn) hℓ (eventually_card_nonoverlapping_le hℓ)

private theorem tendsto_measure_upperQuantile_lt_cusum_of_blocks_aux [IsProbabilityMeasure μ]
    (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hst : IsStationary μ X) (hb : Summable b)
    (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F) (h𝓕 : IsPointwiseMeasurable 𝓕)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {M k ℓ : ℕ → ℕ} (hM : ∀ n, 0 < M n) (hk : Tendsto k atTop atTop)
    (hℓ : Tendsto ℓ atTop atTop) {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ᶠ n in atTop, ∀ a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ f ∈ 𝓕,
      upperQuantile (blockBootCusumLaw hfF (s n) (ℓ n) (k n) fun i => X i ω) α <
        (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, f (X i ω) - (m : ℝ) / n * ∑ i ∈ Finset.range n, f (X i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) := by
  have : Nonempty 𝓕 := ⟨h0.choose⟩
  have : ∀ n, NeZero (M n) := fun n => ⟨(hM n).ne'⟩
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕 :=
    isPointwiseCenteredBounded_of_envelope ((hF.memLp_two 0).integrable one_le_two) hfF
  obtain ⟨ν, hν1, hν, hνm, hw, hboot⟩ :=
    exists_weakConv_and_isSequentialBlockBootstrapConsistent hX hst hb hF h𝓕 hfF hosc hB
  have hbr := (lipschitzWith_bridgeLInf (T := 𝓕)).continuous
  have : IsProbabilityMeasure (ν.map bridgeLInf) :=
    (Measure.isProbabilityMeasure_map_iff hbr.measurable.aemeasurable).2 inferInstance
  have hprob : ∀ n ω, IsProbabilityMeasure ((seqBlockBootLawLInf hfF (s n) (ℓ n) (k n)
      fun i => X i ω).map (cusumLInf (k n))) := fun n ω =>
    (Measure.isProbabilityMeasure_map_iff (lipschitzWith_cusumLInf _).continuous.measurable.aemeasurable).2 inferInstance
  have hbm := map_coordVec_map_bridgeLInf (ν := ν)
    (K := longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ))) (fun k φ =>
      posSemidef_min_mul_longRunCovariance (l := atTop) (N := fun n : ℕ => n) (μ := fun _ => μ) (𝒢 := fun _ => 𝒢)
        (ℱ := fun _ => ℱ) (X := fun _ => X) (h := fun j => ((φ j).2 : 𝒳 → ℝ))
        (Γ := fun r => Matrix.of fun i j => lagCovariance μ X (fun f : 𝓕 => (f : 𝒳 → ℝ)) r (φ i).2 (φ j).2)
        tendsto_id (fun _ => hX) (fun _ => hst.isPairwiseStationary hX.measurable) hb hF (fun j => h𝓕.1 _ (φ j).2.2)
        (fun j => hfF _ (φ j).2.2) (fun r i j => tendsto_const_nhds) fun j => (φ j).1.2) hνm
  obtain ⟨f, hf⟩ := h0
  have hne : ν.map bridgeLInf ≠ Measure.dirac 0 := by
    refine ne_dirac_zero_of_map_coordVec (t := ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), f)) ?_ (hbm 1 fun _ => _)
    simp only [Matrix.of_apply, min_self]
    exact mul_pos (by norm_num) hf
  have key := tendsto_measure_upperQuantile_norm_lt (exists_isCompact_map hbr hν) (fun d φ => ⟨_, hbm d φ⟩) hne hα0 hα1
    ((hboot M k ℓ s c (.of_forall hM) hk hℓ hs).map_cusumLInf hk) (weakConv_cusumLInf hw tendsto_id)
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  simp only [mem_ofPred_eq, map_norm_map_cusumLInf_seqBlockBootLawLInf]
  exact lt_norm_cusumLInf_seqEmpProcLInfOf_iff hB hn _ _

/-- **The level of the bootstrap test for a structural break.** Let `X` be strictly stationary and strongly mixing, so that
there is no break. Let the class be pointwise measurable, with an envelope that satisfies the condition for the central limit
theorem, and with small oscillation over finite sets of times. If some function of the class has a positive long-run variance,
the break statistic is larger than the upper `α`-quantile of its block bootstrap law with probability tending to `α`. The
blocks are arbitrary, as in `IsBlockBootstrapConsistent`. -/
theorem tendsto_measure_upperQuantile_lt_cusum_of_blocks [IsProbabilityMeasure μ]
    (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hst : IsStationary μ X) (hb : Summable b)
    (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F) (h𝓕 : IsPointwiseMeasurable 𝓕)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {M k ℓ : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 0 < M n) (hk : Tendsto k atTop atTop)
    (hℓ : Tendsto ℓ atTop atTop) {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ᶠ n in atTop, ∀ a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ f ∈ 𝓕,
      upperQuantile (blockBootCusumLaw hfF (s n) (ℓ n) (k n) fun i => X i ω) α <
        (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, f (X i ω) - (m : ℝ) / n * ∑ i ∈ Finset.range n, f (X i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) := by
  classical
  -- replace the blocks in the finitely many rows without starting points
  let t : ℕ → (N : ℕ) × (Fin N → ℕ) := fun n => if 0 < M n then ⟨M n, s n⟩ else ⟨1, fun _ => 0⟩
  have ht : ∀ᶠ n in atTop, t n = ⟨M n, s n⟩ := hM.mono fun n hn => ite_eq_left hn
  have hpos : ∀ n, 0 < (t n).1 := fun n => by
    by_cases h : 0 < M n
    · simp only [t, ite_eq_left h]; exact h
    · simp only [t, ite_eq_right h]; exact one_pos
  have key := tendsto_measure_upperQuantile_lt_cusum_of_blocks_aux hX hst hb hF h𝓕 hfF hosc h0 hα0 hα1
    (M := fun n => (t n).1) (s := fun n => (t n).2) hpos hk hℓ (c := c) (by
      filter_upwards [ht, hs] with n hn h; rw [hn]; exact h)
  exact key.congr' (ht.mono fun n hn => by rw [hn])

/-- The level of the test with **moving blocks**: `n / ℓ n` blocks of length `ℓ n` are drawn from the blocks that start at the times
`0, 1, …, n - ℓ n`. -/
theorem tendsto_measure_upperQuantile_lt_cusum_of_hasSmallOscillation [IsProbabilityMeasure μ]
    (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hst : IsStationary μ X) (hb : Summable b)
    (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F) (h𝓕 : IsPointwiseMeasurable 𝓕)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ f ∈ 𝓕,
      upperQuantile (blockBootCusumLaw hfF (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n) fun i => X i ω) α <
        (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, f (X i ω) - (m : ℝ) / n * ∑ i ∈ Finset.range n, f (X i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) :=
  tendsto_measure_upperQuantile_lt_cusum_of_blocks hX hst hb hF h𝓕 hfF hosc h0 hα0 hα1 (M := fun n => n - ℓ n + 1)
    (s := fun _ i => i) (.of_forall fun _ => Nat.succ_pos _) (tendsto_div_atTop_of_tendsto_div_zero hℓ hℓn) hℓ
    (eventually_card_moving_le hℓ hℓn)

/-- The level of the test with **nonoverlapping blocks**: `n / ℓ n` blocks are drawn from the `n / ℓ n` consecutive blocks of
length `ℓ n`. -/
theorem tendsto_measure_upperQuantile_lt_cusum_nonoverlapping [IsProbabilityMeasure μ]
    (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hst : IsStationary μ X) (hb : Summable b)
    (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F) (h𝓕 : IsPointwiseMeasurable 𝓕)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ f ∈ 𝓕,
      upperQuantile (blockBootCusumLaw hfF (fun i : Fin (n / ℓ n) => (i : ℕ) * ℓ n) (ℓ n) (n / ℓ n) fun i => X i ω) α <
        (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, f (X i ω) - (m : ℝ) / n * ∑ i ∈ Finset.range n, f (X i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) :=
  tendsto_measure_upperQuantile_lt_cusum_of_blocks hX hst hb hF h𝓕 hfF hosc h0 hα0 hα1 (M := fun n => n / ℓ n)
    (s := fun n i => i * ℓ n) ((tendsto_div_atTop_of_tendsto_div_zero hℓ hℓn).eventually_gt_atTop 0)
    (tendsto_div_atTop_of_tendsto_div_zero hℓ hℓn) hℓ (eventually_card_nonoverlapping_le hℓ)

/-- **The bootstrap test for a structural break with a bounded VC subgraph class**, for a strictly stationary and absolutely
regular sequence with summable coefficients. -/
theorem tendsto_measure_upperQuantile_lt_cusum_of_isVCSubgraph [StandardBorelSpace 𝒳] [IsProbabilityMeasure μ]
    (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) (hb : Summable b) (h𝓕 : IsPointwiseMeasurable 𝓕)
    (hV : IsVCSubgraph 𝓕) {C : ℝ} (hfC : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ C)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ f ∈ 𝓕,
      upperQuantile (blockBootCusumLaw (F := fun _ => C) hfC (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
        fun i => X i ω) α <
        (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, f (X i ω) - (m : ℝ) / n * ∑ i ∈ Finset.range n, f (X i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) := by
  have hne : 𝓕.Nonempty := ⟨_, h0.choose.2⟩
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hC : 0 ≤ C := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hfC _ hne.some_mem (X 0 ω))
  exact tendsto_measure_upperQuantile_lt_cusum_of_hasSmallOscillation hX.isStronglyMixing hst hb
    (isUniformEnvelope_of_bounded measurable_const (fun _ => hC) (M := C) (fun _ => le_rfl) hC hX.rate_nonneg hb)
    h𝓕 hfC (hasSmallOscillation_of_isVCSubgraph_of_bounded hX hst hb h𝓕 hV hfC) h0 hα0 hα1 hℓ hℓn

/-- **The bootstrap test for a break in the probabilities of the sets of a VC class**, for a strictly stationary and absolutely
regular sequence with summable coefficients. -/
theorem tendsto_measure_upperQuantile_lt_cusum_of_isVCClass [StandardBorelSpace 𝒳] [IsProbabilityMeasure μ]
    (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) (hb : Summable b) {𝒞 : Set (Set 𝒳)} (hV : IsVCClass 𝒞)
    (h𝓕 : IsPointwiseMeasurable (indicatorClass 𝒞)) (hf1 : ∀ f ∈ indicatorClass 𝒞, ∀ x, |f x| ≤ 1)
    (h0 : ∃ f : indicatorClass 𝒞, 0 < longRunCovariance (lagCovariance μ X fun f : indicatorClass 𝒞 => (f : 𝒳 → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ f ∈ indicatorClass 𝒞,
      upperQuantile (blockBootCusumLaw (F := fun _ => 1) hf1 (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
        fun i => X i ω) α <
        (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, f (X i ω) - (m : ℝ) / n * ∑ i ∈ Finset.range n, f (X i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  exact tendsto_measure_upperQuantile_lt_cusum_of_hasSmallOscillation hX.isStronglyMixing hst hb
    (isUniformEnvelope_of_bounded measurable_const (fun _ => zero_le_one) (M := 1) (fun _ => le_rfl) zero_le_one hX.rate_nonneg
      hb) h𝓕 hf1 (hasSmallOscillation_of_isVCClass hX hst hb hV h𝓕) h0 hα0 hα1 hℓ hℓn

/-- The indicators of the sets `{φ j ≤ u j for all j}` form a pointwise measurable class: rational `u` suffice. -/
theorem isPointwiseMeasurable_orthant {ι : Type*} [Finite ι] {φ : ι → 𝒳 → ℝ} (hφ : ∀ j, Measurable (φ j)) :
    IsPointwiseMeasurable (range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ)) := by
  have := Fintype.ofFinite ι
  refine ⟨?_, range fun q : ι → ℚ => (orthant φ fun j => (q j : ℝ)).indicator (1 : 𝒳 → ℝ), ?_, countable_range _, ?_⟩
  · rintro _ ⟨u, rfl⟩
    refine measurable_one.indicator ?_
    simp only [orthant, ofPred_forall]
    exact .iInter fun j => measurableSet_le (hφ j) measurable_const
  · rintro _ ⟨q, rfl⟩; exact ⟨fun j => q j, rfl⟩
  · rintro _ ⟨u, rfl⟩
    have hq : ∀ (m : ℕ) j, ∃ q : ℚ, u j < q ∧ (q : ℝ) < u j + 1 / ((m : ℝ) + 1) := fun m j =>
      exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
    choose q hq1 hq2 using hq
    refine ⟨fun m => (orthant φ fun j => (q m j : ℝ)).indicator 1, fun m => ⟨q m, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ orthant φ u
    · refine tendsto_const_nhds.congr fun m => ?_
      beta_reduce
      rw [indicator_of_mem hx, indicator_of_mem fun j => (hx j).trans (hq1 m j).le]
    · obtain ⟨j, hj⟩ : ∃ j, u j < φ j x := by simpa [orthant] using hx
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (sub_pos.2 hj))
      refine tendsto_const_nhds.congr' (h1.mono fun m hm => ?_)
      beta_reduce
      rw [indicator_of_notMem hx, indicator_of_notMem fun h => ?_]
      have h2 : φ j x ≤ q m j := h j
      linarith [hq2 m j]

/-- **The bootstrap test for a break in the distribution.** Let `X` be strictly stationary with strong mixing coefficients of
order `k ^ (-a)`, `a > 1`, and let `φ j` be finitely many measurable functions. The test compares the empirical distribution
functions of `(φ j)` before and after every time, and takes its critical value from the moving block bootstrap. Atoms of the
distribution are allowed. -/
theorem tendsto_measure_upperQuantile_lt_cusum_orthant [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {φ : ι → 𝒳 → ℝ}
    (hφ : ∀ j, Measurable (φ j)) {r : ℕ → ℝ} {a c : ℝ} (hX : IsStronglyMixing μ 𝒢 ℱ X r) (hst : IsStationary μ X) (ha : 1 < a)
    (hr : ∀ k : ℕ, r k ≤ c * ((k : ℝ) + 1) ^ (-a)) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕 = range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ)) (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ u : ι → ℝ,
      upperQuantile (blockBootCusumLaw (F := fun _ => 1) hf1 (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
        fun i => X i ω) α < (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, (orthant φ u).indicator (1 : 𝒳 → ℝ) (X i ω) -
          (m : ℝ) / n * ∑ i ∈ Finset.range n, (orthant φ u).indicator (1 : 𝒳 → ℝ) (X i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hr0 : ∀ k, 0 ≤ r k := fun k => (hX.mixing 0 k).nonneg
  have hrs : Summable r := by
    refine Summable.of_nonneg_of_le hr0 hr (Summable.mul_left c ?_)
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (neg_lt_neg ha))
    simpa using this
  have hX' : IsStronglyMixing μ 𝒢 ℱ X fun k => 2 * r k / 2 := by
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using hX
  have key := tendsto_measure_upperQuantile_lt_cusum_of_hasSmallOscillation hX' hst (hrs.mul_left 2)
    (isUniformEnvelope_of_bounded measurable_const (fun _ => zero_le_one) (M := 1) (fun _ => le_rfl) zero_le_one
      (fun k => mul_nonneg zero_le_two (hr0 k)) (hrs.mul_left 2)) (h𝓕 ▸ isPointwiseMeasurable_orthant hφ) hf1
    (hasSmallOscillation_orthant hφ hX (hst.isPairwiseStationary hX.measurable).map_eq ha hr h𝓕) h0 hα0 hα1 hℓ hℓn
  refine key.congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  generalize upperQuantile _ α = q
  subst h𝓕
  simp only [exists_range_iff]

/-- **The bootstrap test for a break in the distribution of a real sequence**, which compares the empirical distribution
functions before and after every time, for a strictly stationary sequence with strong mixing coefficients of order
`k ^ (-a)`, `a > 1`. -/
theorem tendsto_measure_upperQuantile_lt_cusum_Iic [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} {a c : ℝ}
    (hX : IsStronglyMixing μ 𝒢 ℱ X r) (hst : IsStationary μ X) (ha : 1 < a)
    (hr : ∀ k : ℕ, r k ≤ c * ((k : ℝ) + 1) ^ (-a)) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ)) (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : ℝ → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ u : ℝ,
      upperQuantile (blockBootCusumLaw (F := fun _ => 1) hf1 (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
        fun i => X i ω) α < (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, (Iic u).indicator (1 : ℝ → ℝ) (X i ω) -
          (m : ℝ) / n * ∑ i ∈ Finset.range n, (Iic u).indicator (1 : ℝ → ℝ) (X i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) := by
  have h : ∀ u : Unit → ℝ, orthant (fun (_ : Unit) (y : ℝ) => y) u = Iic (u ()) := fun u => by
    ext y; exact ⟨fun h => h (), fun h _ => h⟩
  have h𝓕' : 𝓕 = range fun u : Unit → ℝ => (orthant (fun (_ : Unit) (y : ℝ) => y) u).indicator (1 : ℝ → ℝ) := by
    simp only [h, h𝓕]
    ext f
    exact ⟨fun ⟨u, hu⟩ => ⟨fun _ => u, hu⟩, fun ⟨u, hu⟩ => ⟨u (), hu⟩⟩
  refine (tendsto_measure_upperQuantile_lt_cusum_orthant (φ := fun (_ : Unit) (y : ℝ) => y) (fun _ => measurable_id) hX hst ha
    hr h𝓕' hf1 h0 hα0 hα1 hℓ hℓn).congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, h]
  exact ⟨fun ⟨m, hm, u, hu⟩ => ⟨m, hm, u (), hu⟩, fun ⟨m, hm, u, hu⟩ => ⟨m, hm, fun _ => u, hu⟩⟩

end Level

end DependentEmpiricalProcess
