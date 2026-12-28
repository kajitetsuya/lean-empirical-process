/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSamplePairPermutation
import EmpiricalProcess.Statistics.TwoSampleAlternatives

/-!
# The `k`-sample tests under fixed alternatives

van der Vaart and Wellner (2023), §3.8 (pp. 506–511) and Problems 3.8.2–3.8.3 (p. 512). The
book's criterion for the two-sample tests (p. 507): the test rejecting for `D_{m,n} > c̃_{m,n}`
"is consistent against any alternative `(P, Q)` for which `c̃_{m,n}` is bounded in probability
and `‖P − Q‖_𝓕 > 0`". This file applies it to the `k`-sample statistic `‖K‖_𝓕` of
Problem 3.8.2 and to the pairwise statistics of Problem 3.8.3, with the bootstrap and the
permutation critical values of `EmpiricalProcess.Statistics.KSampleBootstrap`,
`EmpiricalProcess.Statistics.KSamplePermutation`,
`EmpiricalProcess.Statistics.KSamplePairBootstrap` and
`EmpiricalProcess.Statistics.KSamplePairPermutation`.

Samples `X_{j1}, …, X_{j,nⱼ}` with arbitrary laws `Pⱼ` live on `((𝒳^∞)^k, ⊗ⱼ Pⱼ^∞)`; the
alternative is a function `f₀ ∈ 𝓕` with `Pₐ f₀ ≠ P_b f₀` (so `‖Pₐ − P_b‖_𝓕 > 0`).

## Main results

* `tendsto_measure_norm_kSampleProc_le`: **`‖K‖_𝓕` diverges in outer probability** under a
  fixed alternative, as soon as `nₐ, n_b → ∞` (law of large numbers at `f₀` only).
* `tendsto_measure_kSamplePairProc_le`: **the pairwise statistics diverge** when
  `nₐ n_b / N → ∞` (`tendsto_mul_div_sum_atTop`: e.g. `nⱼ/N → rⱼ` with `rₐ, r_b > 0`), for every
  statistic `S` dominating the off-diagonal entries: `sup_{i≠j}` (the norm) and `∑_{i≠j}`
  (`abs_apply_le_kSamplePairSumNorm`).
* `exists_eventually_measure_lt_kSampleBootCritVal_le`,
  `exists_eventually_measure_lt_kSamplePermCritVal_le` and the pairwise versions
  `exists_eventually_measure_lt_kSamplePairBootCritVal_le`,
  `exists_eventually_measure_lt_kSamplePairPermCritVal_le`: **the critical values are bounded in
  outer probability** for arbitrary pooled data, whenever the conditional laws of the
  one-sample bootstrap processes `√nⱼ(ℙ̂ⱼ − ℍ_N)`, resp. of the permutation blocks
  `√nⱼ(ℙ̃ⱼ − ℍ_N)`, converge in outer probability to some probability laws on `ℓ^∞(𝓕)`. No
  tightness, Gaussianity or strict crossing of the limit is used: the general step is
  `exists_eventually_measure_lt_upperQuantile_le` with the tail bounds
  `kSampleBootLaw_Ioi_le`, `kSamplePermLaw_Ioi_le`, `kSamplePairBootLaw_Ioi_le`,
  `kSamplePairPermLaw_Ioi_le` (from `norm_kSampleChiSqMap_le`, `norm_kSamplePairMap_le`).
* `tendsto_measure_le_of_tendsto_measure_le_of_bounded`: the book's criterion (p. 507) in
  outer probability.
* `tendsto_measure_norm_kSampleProc_le_kSampleBootCritVal`,
  `tendsto_measure_norm_kSampleProc_le_kSamplePermCritVal`,
  `tendsto_measure_kSamplePairProc_le_kSamplePairBootCritVal`,
  `tendsto_measure_kSamplePairProc_le_kSamplePairPermCritVal`: **consistency** of the four
  tests, `P*(T ≤ ĉ_α) → 0` for every `α > 0`, given the resampling hypotheses above.
* `tendsto_measure_norm_kSampleProc_le_critVal_two`,
  `tendsto_measure_kSamplePairProc_le_critVal_two`: **for two samples every hypothesis is
  discharged** from the Donsker properties under `P₀` and `P₁` (`IsDonskerL2`), pointwise
  measurability and an envelope in `L₂(P₀) ∩ L₂(P₁)`, with `n₀/N → r ∈ (0, 1)`: the resampling
  limits under alternatives are the library's Theorems 3.8.6 and 3.8.1 for arbitrary `P`, `Q`
  (`exists_poolBootLawLInf_limit_of_donsker_mix`, `exists_permLawLInf_limit_of_donsker_mix`),
  transferred to the pooled sample by `kSamplePool_two`.
* Non-vacuity, with genuine alternatives (`shiftedTwoPointLaw`: `Pⱼ = ½(δⱼ + δ_{j+1})`, the
  Kolmogorov–Smirnov class of rational half-line indicators, `f₀ = 1{x ≥ 2}`,
  `integral_indicator_Ici_two_shiftedTwoPointLaw_ne`):
  `tendsto_measure_kSample_le_critVal_shiftedTwoPoint` (two samples, all six tests consistent)
  and `tendsto_measure_kSampleStat_le_shiftedTwoPoint` (three samples, divergence of the three
  statistics).

## Relation to the book

* Problems 3.8.2–3.8.3 state no result under alternatives; the consistency of the `k`-sample
  tests is this formalization's extension of the two-sample discussion (pp. 507, 509, 511).
* The divergence needs much less than the book's two-sample setting (p. 507, `𝓕` Donsker
  under both laws): one integrable `f₀` with `Pₐ f₀ ≠ P_b f₀`; for `‖K‖_𝓕` no condition on the
  other samples or on the ratios `nⱼ/N`. For the pairwise statistics `nₐ n_b / N → ∞` is
  assumed for the separated pair: with `nₐ = n_b = i` and a third sample of size `i³` the
  weight `√(nₐn_b/N)` of that pair tends to `0`.
* Only `α > 0` is used. Convergence of the critical values to the quantile `c_H` of the limit
  under the pooled law `H = ∑ⱼ rⱼ Pⱼ` (pp. 509, 511) is not needed for consistency; given the
  resampling limits, a strict crossing of the limit law at `c_H` and the further conditions
  stated there, it follows from the library's theorems for arbitrary pooled data
  (`tendstoOuterProb_kSampleBootCritVal`,
  `condWeakConvOuterProb_kSamplePermLaw`, `tendstoOuterProb_kSamplePairBootCritVal`,
  `tendstoOuterProb_kSamplePairPermCritVal`).
* The statistic `kSampleProc` is formed with a pointwise bound under an auxiliary law `R`; its
  values do not depend on `R` (`kSampleProc_apply`, `kSamplePairProc_apply`).
* Probabilities of events in the data are outer probabilities; no measurability of the
  statistics or the critical values is assumed.

## Related files

* For `k ≥ 3` samples the resampling hypotheses of the consistency theorems are discharged in
  `EmpiricalProcess.Statistics.KSampleAlternativesResampling`
  (`tendsto_measure_norm_kSampleProc_le_critVal_of_donsker`,
  `tendsto_measure_kSamplePairProc_le_critVal_of_donsker`, with `nⱼ/N → rⱼ > 0`).

## Not formalized

* Almost sure versions, power under contiguous alternatives.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace EmpiricalProcess

attribute [local instance] isProbabilityMeasure_unifLaw

/-! ### Critical values bounded in outer probability -/

section Generic

/-- The tail `L(t, ∞)` of a finite measure on `ℝ` tends to `0` as `t → ∞`. -/
private theorem tendsto_measure_Ioi_atTop_zero (L : Measure ℝ) [IsFiniteMeasure L] :
    Tendsto (fun t : ℝ => L (Ioi t)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := L) (s := fun t : ℝ => Ioi t)
    (fun t => measurableSet_Ioi.nullMeasurableSet) (fun a b hab => Ioi_subset_Ioi hab)
    ⟨0, measure_ne_top _ _⟩
  have he : (⋂ t : ℝ, Ioi t) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨x, le_rfl⟩
  rwa [he, measure_empty] at h

/-- If `ν(t, ∞) ≤ α`, the upper `α`-quantile of `ν` is at most `max t 0` (the junk value of
`upperQuantile` is `0`). -/
theorem upperQuantile_le_max_of_measure_Ioi_le {ν : Measure ℝ} {α t : ℝ}
    (h : ν (Ioi t) ≤ ENNReal.ofReal α) : upperQuantile ν α ≤ max t 0 := by
  by_cases hb : BddBelow {s : ℝ | ν (Ioi s) ≤ ENNReal.ofReal α}
  · exact (csInf_le hb h).trans (le_max_left _ _)
  · rw [upperQuantile, Real.sInf_of_not_bddBelow hb]
    exact le_max_right _ _

/-- **Critical values of tail-dominated conditional laws are bounded in outer probability.**
Let `Λ_α(ω)` be laws on `ℝ` (conditional laws of a statistic) and `L_{j,α}(ω)` (`j ∈ κ`,
finite) laws on `ℓ^∞(T)` (conditional laws of components) with
`Λ_α(ω)(Φ(s), ∞) ≤ ∑ⱼ L_{j,α}(ω){‖x‖ > s}` for all `s`. If every `L_{j,α}` converges
conditionally in outer probability to some probability law `νⱼ` (no tightness or Gaussianity
is needed), then for `α > 0` the upper `α`-quantiles of `Λ_α` are bounded in outer
probability: for every `η > 0` there is `M` with `P*(upperQuantile Λ_α α > M) ≤ η`
eventually. -/
theorem exists_eventually_measure_lt_upperQuantile_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {κ : Type*} [Fintype κ] {T : Type*}
    {Λ : ι → Ω → Measure ℝ} {L : κ → ι → Ω → Measure (LInf T)}
    {ν : κ → Measure (LInf T)} [∀ j, IsProbabilityMeasure (ν j)]
    (hLp : ∀ᶠ i in l, ∀ ω j, IsProbabilityMeasure (L j i ω))
    (hL : ∀ j, CondWeakConvOuterProb μ (L j) l (ν j)) {Φ : ℝ → ℝ}
    (hΦ : ∀ᶠ i in l, ∀ ω s, Λ i ω (Ioi (Φ s)) ≤ ∑ j, L j i ω {x | s < ‖x‖})
    {α : ℝ} (hα : 0 < α) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, ∀ᶠ i in l, μ {ω | M < upperQuantile (Λ i ω) α} ≤ η := by
  classical
  set c : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set δ : ℝ := α / (2 * (c + 1)) with hδ
  have hδ0 : 0 < δ := div_pos hα (by positivity)
  have htail : ∀ᶠ t in atTop, ∀ j, (ν j).map (‖·‖) (Ioi t) < ENNReal.ofReal δ := by
    refine eventually_all.2 fun j => ?_
    have : IsProbabilityMeasure ((ν j).map (‖·‖)) :=
      (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
        inferInstance
    exact (tendsto_measure_Ioi_atTop_zero _).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ0))
  obtain ⟨s₀, hs₀⟩ := htail.exists
  refine ⟨max (Φ (s₀ + 1)) 0, ?_⟩
  have hsum : Tendsto (fun i => ∑ j, μ {ω | δ < dBL (L j i ω) (ν j)}) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset κ) fun j _ =>
      (condWeakConvOuterProb_iff.1 (hL j)) δ hδ0
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum) η hη, hLp, hΦ] with i hi hpi hΦi
  refine (measure_mono fun ω hω => ?_).trans ((measure_iUnion_fintype_le μ _).trans hi)
  simp only [mem_iUnion, mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  refine absurd hω (not_lt.2 (upperQuantile_le_max_of_measure_Ioi_le ?_))
  refine (hΦi ω (s₀ + 1)).trans ?_
  have hterm : ∀ j, L j i ω {x | s₀ + 1 < ‖x‖} ≤ ENNReal.ofReal (2 * δ) := by
    intro j
    have := hpi ω j
    have : IsProbabilityMeasure ((L j i ω).map (‖·‖)) :=
      (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
        inferInstance
    have : IsProbabilityMeasure ((ν j).map (‖·‖)) :=
      (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
        inferInstance
    have h1 : L j i ω {x | s₀ + 1 < ‖x‖} = (L j i ω).map (‖·‖) (Ioi (s₀ + 1)) := by
      rw [Measure.map_apply continuous_norm.measurable measurableSet_Ioi]
      rfl
    have h2 := measureReal_Ici_le_add_dBL (μ₁ := (L j i ω).map (‖·‖))
      (μ₂ := (ν j).map (‖·‖)) (lt_add_one s₀)
    rw [add_sub_cancel_left, div_one, max_self, one_mul] at h2
    have h3 := dBL_map_le_of_lipschitzWith (μ := L j i ω) (ν := ν j) lipschitzWith_one_norm
      continuous_norm.measurable
    rw [NNReal.coe_one, max_self, one_mul] at h3
    have h4 : ((ν j).map (‖·‖)).real (Ioi s₀) ≤ δ :=
      ENNReal.toReal_le_of_le_ofReal hδ0.le (hs₀ j).le
    rw [h1]
    calc (L j i ω).map (‖·‖) (Ioi (s₀ + 1)) ≤ (L j i ω).map (‖·‖) (Ici (s₀ + 1)) :=
          measure_mono Ioi_subset_Ici_self
      _ = ENNReal.ofReal (((L j i ω).map (‖·‖)).real (Ici (s₀ + 1))) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 * δ) := ENNReal.ofReal_le_ofReal (by linarith [hcon j])
  have hcδ : c * (2 * δ) ≤ α := by
    have e : c * (2 * δ) = α * (c / (c + 1)) := by
      rw [hδ]
      field_simp
    rw [e]
    exact mul_le_of_le_one_right hα.le ((div_le_one (by positivity)).2 (by linarith))
  calc ∑ j, L j i ω {x | s₀ + 1 < ‖x‖} ≤ ∑ _j : κ, ENNReal.ofReal (2 * δ) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ENNReal.ofReal (c * (2 * δ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hc0, hc,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal hcδ

/-- **Consistency from divergence and bounded critical values.** If a statistic `S_α`
diverges in outer probability (`P*(S_α ≤ M) → 0` for every `M`) and the critical values
`C_α` are bounded in outer probability, then `P*(S_α ≤ C_α) → 0`: the test rejecting for
`S_α > C_α` has power tending to one. -/
theorem tendsto_measure_le_of_tendsto_measure_le_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} {l : Filter ι} {S C : ι → Ω → ℝ}
    (hS : ∀ M : ℝ, Tendsto (fun i => μ {ω | S i ω ≤ M}) l (𝓝 0))
    (hC : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, ∀ᶠ i in l, μ {ω | M < C i ω} ≤ η) :
    Tendsto (fun i => μ {ω | S i ω ≤ C i ω}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨M, hM⟩ := hC (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [hM, (ENNReal.tendsto_nhds_zero.1 (hS M)) (ε / 2) (ENNReal.half_pos hε.ne')]
    with i h1 h2
  calc μ {ω | S i ω ≤ C i ω} ≤ μ ({ω | S i ω ≤ M} ∪ {ω | M < C i ω}) :=
        measure_mono fun ω (hω : S i ω ≤ C i ω) => by
          by_cases h : S i ω ≤ M
          · exact Or.inl h
          · exact Or.inr (lt_of_lt_of_le (not_le.1 h) hω)
    _ ≤ μ {ω | S i ω ≤ M} + μ {ω | M < C i ω} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h2 h1
    _ = ε := ENNReal.add_halves ε

/-- A union bound for uniform laws: if `F(w) > t` forces `‖gⱼ(w)‖ > s` for some `j`, then
`unifLaw F (t, ∞) ≤ ∑ⱼ unifLaw gⱼ {‖x‖ > s}`. -/
private theorem unifLaw_Ioi_le_sum {W : Type*} [Fintype W] {κ : Type*} [Fintype κ]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (F : W → ℝ) (g : κ → W → E) {t s : ℝ} (h : ∀ w, t < F w → ∃ j, s < ‖g j w‖) :
    unifLaw F (Ioi t) ≤ ∑ j, unifLaw (g j) {x | s < ‖x‖} := by
  have hs : MeasurableSet {x : E | s < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  rw [unifLaw_apply_eq_sum _ measurableSet_Ioi]
  simp only [unifLaw_apply_eq_sum _ hs]
  rw [← Finset.mul_sum, Finset.sum_comm]
  gcongr with w
  by_cases hw : t < F w
  · obtain ⟨j, hj⟩ := h w hw
    rw [indicator_of_mem (show F w ∈ Ioi t from hw)]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun j => {x : E | s < ‖x‖}.indicator 1 (g j w)) (fun _ _ => zero_le)
      (Finset.mem_univ j))
    rw [indicator_of_mem (show g j w ∈ {x : E | s < ‖x‖} from hj)]
    rfl
  · rw [indicator_of_notMem (show F w ∉ Ioi t from hw)]
    exact zero_le

/-- The uniform law of one coordinate of a uniform index on a finite product. -/
private theorem unifLaw_comp_eval {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → Type*}
    [∀ j, Fintype (T j)] [∀ j, Nonempty (T j)] {B : Type*} [MeasurableSpace B]
    (a : ∀ j, T j → B) (j : κ) :
    unifLaw (fun t : (∀ q, T q) => a j (t j)) = unifLaw (a j) := by
  have h := congrArg (Measure.map (Function.eval j)) (pi_unifLaw (E := fun _ => B) a)
  rw [map_unifLaw _ (measurable_pi_apply j),
    (measurePreserving_eval (fun q => unifLaw (a q)) j).map_eq] at h
  exact h.symm

end Generic

/-! ### Norm bounds for the statistics -/

section Bounds

/-- `|uⱼ| ≤ 1` for the weights `uⱼ = √(nⱼ/N)`. -/
theorem abs_kSampleWeight_le_one {k : ℕ} (n : Fin k → ℕ) (j : Fin k) :
    |kSampleWeight n j| ≤ 1 := by
  rw [abs_of_nonneg (kSampleWeight_mem_Icc n j).1]
  exact (kSampleWeight_mem_Icc n j).2

/-- `‖∑ⱼ (gⱼ − uⱼ ∑ₗ uₗ gₗ)²‖ ≤ k (2 ∑ⱼ ‖gⱼ‖)²` for weights `|uⱼ| ≤ 1`. -/
theorem norm_kSampleChiSqMap_le {k : ℕ} {T : Type*} {u : Fin k → ℝ} (hu : ∀ j, |u j| ≤ 1)
    (g : Fin k → LInf T) : ‖kSampleChiSqMap u g‖ ≤ k * (2 * ∑ j, ‖g j‖) ^ 2 := by
  unfold kSampleChiSqMap
  have h1 : ‖∑ q, u q • g q‖ ≤ ∑ q, ‖g q‖ := (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun q _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu q))
  have hS : ∀ j, ‖g j - u j • ∑ q, u q • g q‖ ≤ 2 * ∑ q, ‖g q‖ := by
    intro j
    have h2 : ‖g j‖ ≤ ∑ q, ‖g q‖ :=
      Finset.single_le_sum (fun q _ => norm_nonneg (g q)) (Finset.mem_univ j)
    have h3 : ‖u j • ∑ q, u q • g q‖ ≤ ∑ q, ‖g q‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu j)).trans h1
    calc ‖g j - u j • ∑ q, u q • g q‖ ≤ ‖g j‖ + ‖u j • ∑ q, u q • g q‖ := norm_sub_le _ _
      _ ≤ 2 * ∑ q, ‖g q‖ := by linarith
  calc ‖∑ j, (g j - u j • ∑ q, u q • g q) * (g j - u j • ∑ q, u q • g q)‖
      ≤ ∑ j, ‖(g j - u j • ∑ q, u q • g q) * (g j - u j • ∑ q, u q • g q)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin k, (2 * ∑ q, ‖g q‖) ^ 2 := Finset.sum_le_sum fun j _ => by
        have h0 : 0 ≤ 2 * ∑ q, ‖g q‖ := by positivity
        refine (norm_mul_le _ _).trans ?_
        rw [sq]
        exact mul_le_mul (hS j) (hS j) (norm_nonneg _) h0
    _ = k * (2 * ∑ q, ‖g q‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `‖(uⱼ gᵢ − uᵢ gⱼ)_{i,j}‖ ≤ 2 ∑ⱼ ‖gⱼ‖` for weights `|uⱼ| ≤ 1`. -/
theorem norm_kSamplePairMap_le {k : ℕ} {T : Type*} {u : Fin k → ℝ} (hu : ∀ j, |u j| ≤ 1)
    (g : Fin k → LInf T) : ‖kSamplePairMap u g‖ ≤ 2 * ∑ j, ‖g j‖ := by
  refine lp.norm_le_of_forall_le (by positivity) fun p => ?_
  rw [Real.norm_eq_abs, kSamplePairMap_apply]
  have h1 := abs_apply_le_norm (g p.1) p.2.2
  have h2 := abs_apply_le_norm (g p.2.1) p.2.2
  have s1 : ‖g p.1‖ ≤ ∑ j, ‖g j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (g j)) (Finset.mem_univ _)
  have s2 : ‖g p.2.1‖ ≤ ∑ j, ‖g j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (g j)) (Finset.mem_univ _)
  calc |u p.2.1 * g p.1 p.2.2 - u p.1 * g p.2.1 p.2.2|
      ≤ |u p.2.1 * g p.1 p.2.2| + |u p.1 * g p.2.1 p.2.2| := abs_sub _ _
    _ = |u p.2.1| * |g p.1 p.2.2| + |u p.1| * |g p.2.1 p.2.2| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * ‖g p.1‖ + 1 * ‖g p.2.1‖ :=
        add_le_add (mul_le_mul (hu _) h1 (abs_nonneg _) zero_le_one)
          (mul_le_mul (hu _) h2 (abs_nonneg _) zero_le_one)
    _ ≤ 2 * ∑ j, ‖g j‖ := by linarith

/-- An off-diagonal entry is dominated by the sum statistic `∑_{i≠j} ‖z(i, j, ·)‖`. -/
theorem abs_apply_le_kSamplePairSumNorm {k : ℕ} {T : Type*} (z : LInf (Fin k × Fin k × T))
    {p : Fin k × Fin k × T} (hp : p.1 ≠ p.2.1) : |z p| ≤ kSamplePairSumNorm z := by
  unfold kSamplePairSumNorm
  have hmem : (p.1, p.2.1) ∈ (Finset.univ : Finset (Fin k)).offDiag :=
    Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hp⟩
  calc |z p| = |lInfPrecomp (fun t => (p.1, p.2.1, t)) z p.2.2| := by rw [lInfPrecomp_apply]
    _ ≤ ‖lInfPrecomp (fun t => (p.1, p.2.1, t)) z‖ := abs_apply_le_norm _ _
    _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag, ‖lInfPrecomp (fun t => (q.1, q.2, t)) z‖ :=
        Finset.single_le_sum (a := (p.1, p.2.1))
          (f := fun q : Fin k × Fin k => ‖lInfPrecomp (fun t => (q.1, q.2, t)) z‖)
          (fun _ _ => norm_nonneg _) hmem

/-- The sum statistic is at most `k² ‖z‖`. -/
theorem kSamplePairSumNorm_le {k : ℕ} {T : Type*} (z : LInf (Fin k × Fin k × T)) :
    kSamplePairSumNorm z ≤ (k : ℝ) ^ 2 * ‖z‖ := by
  unfold kSamplePairSumNorm
  have hpre : ∀ q : Fin k × Fin k, ‖lInfPrecomp (fun t => (q.1, q.2, t)) z‖ ≤ ‖z‖ := fun q =>
    lp.norm_le_of_forall_le (norm_nonneg z) fun t => by
      rw [lInfPrecomp_apply]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _
  have hcard : (((Finset.univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
    exact_mod_cast Nat.sub_le _ _
  calc ∑ q ∈ (Finset.univ : Finset (Fin k)).offDiag, ‖lInfPrecomp (fun t => (q.1, q.2, t)) z‖
      ≤ ∑ _q ∈ (Finset.univ : Finset (Fin k)).offDiag, ‖z‖ := Finset.sum_le_sum fun q _ => hpre q
    _ = ((Finset.univ : Finset (Fin k)).offDiag.card : ℝ) * ‖z‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ 2 * ‖z‖ := mul_le_mul_of_nonneg_right hcard (norm_nonneg z)

end Bounds

/-! ### Tail bounds for the resampling laws -/

section Tails

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- If `k ‖·‖`-weighted sums exceed the threshold, one component is large. -/
private theorem exists_lt_norm_of_lt_chiSq {k : ℕ} {T : Type*} {u : Fin k → ℝ}
    (hu : ∀ j, |u j| ≤ 1) (g : Fin k → LInf T) {s : ℝ}
    (h : k * (2 * (k * s)) ^ 2 < ‖kSampleChiSqMap u g‖) : ∃ j, s < ‖g j‖ := by
  by_contra hcon
  push Not at hcon
  have hb := norm_kSampleChiSqMap_le hu g
  have hS : ∑ j, ‖g j‖ ≤ k * s := by
    calc ∑ j, ‖g j‖ ≤ ∑ _j : Fin k, s := Finset.sum_le_sum fun j _ => hcon j
      _ = k * s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : 0 ≤ 2 * ∑ j, ‖g j‖ := by positivity
  have hsq : (2 * ∑ j, ‖g j‖) ^ 2 ≤ (2 * (k * s)) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have : (k : ℝ) * (2 * ∑ j, ‖g j‖) ^ 2 ≤ k * (2 * (k * s)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k)
  linarith

/-- If a statistic `T ≤ C ‖·‖` of the pairwise array exceeds the threshold, one component is
large. -/
private theorem exists_lt_norm_of_lt_pair {k : ℕ} {I : Type*} {u : Fin k → ℝ}
    (hu : ∀ j, |u j| ≤ 1) (g : Fin k → LInf I) {S : LInf (Fin k × Fin k × I) → ℝ} {C : ℝ}
    (hC : 0 < C) (hS : ∀ x, S x ≤ C * ‖x‖) {s : ℝ}
    (h : C * (2 * (k * s)) < S (kSamplePairMap u g)) : ∃ j, s < ‖g j‖ := by
  by_contra hcon
  push Not at hcon
  have hb := norm_kSamplePairMap_le hu g
  have hsum : ∑ j, ‖g j‖ ≤ k * s := by
    calc ∑ j, ‖g j‖ ≤ ∑ _j : Fin k, s := Finset.sum_le_sum fun j _ => hcon j
      _ = k * s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := (hS (kSamplePairMap u g)).trans (mul_le_mul_of_nonneg_left hb hC.le)
  have h2 : C * (2 * ∑ j, ‖g j‖) ≤ C * (2 * (k * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  linarith

/-- **Tail bound for the bootstrap law of `‖K̂‖_𝓕`**: for `N > 0` and every `s`,
`P_Ẑ(‖K̂‖_𝓕 > k (2ks)²) ≤ ∑ⱼ P_Ẑ(‖√nⱼ(ℙ̂ⱼ − ℍ_N)‖_𝓕 > s)`. -/
theorem kSampleBootLaw_Ioi_le (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ} (hN : 0 < N)
    (z : Fin N → 𝒳) (n : Fin k → ℕ) (s : ℝ) :
    kSampleBootLaw hG z n (Ioi (k * (2 * (k * s)) ^ 2)) ≤
      ∑ j, poolBootLawLInf hG z (n j) {x | s < ‖x‖} := by
  classical
  have : ∀ j, Nonempty (Fin (n j) → Fin N) := fun _ => ⟨fun _ => ⟨0, hN⟩⟩
  refine (unifLaw_Ioi_le_sum (fun J : (∀ j, Fin (n j) → Fin N) => ‖kSampleBootProc hG z n J‖)
    (fun j J => resampleProcLInf hG z (J j)) fun J hJ =>
      exists_lt_norm_of_lt_chiSq (abs_kSampleWeight_le_one n) _ hJ).trans
    (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [unifLaw_comp_eval (fun q (J : Fin (n q) → Fin N) => resampleProcLInf hG z J) j]
  rfl

/-- **Tail bound for the bootstrap law of a statistic of the pairwise array**: for `S ≤ C ‖·‖`
with `C > 0`, `P_Ẑ(S > 2Cks) ≤ ∑ⱼ P_Ẑ(‖√nⱼ(ℙ̂ⱼ − ℍ_N)‖_𝓕 > s)`. -/
theorem kSamplePairBootLaw_Ioi_le (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N k : ℕ} (hN : 0 < N)
    (z : Fin N → 𝒳) (n : Fin k → ℕ) {S : LInf (Fin k × Fin k × 𝓕) → ℝ} {C : ℝ}
    (hC : 0 < C) (hS : ∀ x, S x ≤ C * ‖x‖) (s : ℝ) :
    kSamplePairBootLaw hG z n S (Ioi (C * (2 * (k * s)))) ≤
      ∑ j, poolBootLawLInf hG z (n j) {x | s < ‖x‖} := by
  classical
  have : ∀ j, Nonempty (Fin (n j) → Fin N) := fun _ => ⟨fun _ => ⟨0, hN⟩⟩
  refine (unifLaw_Ioi_le_sum (fun J : (∀ j, Fin (n j) → Fin N) => S (kSamplePairBootProc hG z n J))
    (fun j J => resampleProcLInf hG z (J j)) fun J hJ =>
      exists_lt_norm_of_lt_pair (abs_kSampleWeight_le_one n) _ hC hS hJ).trans
    (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [unifLaw_comp_eval (fun q (J : Fin (n q) → Fin N) => resampleProcLInf hG z J) j]
  rfl

/-- **Tail bound for the permutation law of `‖K̃‖_𝓕`** by the laws of the permutation blocks
`G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)`. -/
theorem kSamplePermLaw_Ioi_le (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ q, n q) → 𝒳) (s : ℝ) :
    kSamplePermLaw hG n z (Ioi (k * (2 * (k * s)) ^ 2)) ≤
      ∑ j, kSampleBlockLaw hG n z j {x | s < ‖x‖} :=
  unifLaw_Ioi_le_sum (fun σ : Equiv.Perm (Fin (∑ q, n q)) => ‖kSamplePermProc hG n z σ‖)
    (fun j σ => resampleProcLInf hG z fun t => σ (kSampleBlock n j t)) fun _ hσ =>
      exists_lt_norm_of_lt_chiSq (abs_kSampleWeight_le_one n) _ hσ

/-- **Tail bound for the permutation law of a statistic of the pairwise array**. -/
theorem kSamplePairPermLaw_Ioi_le (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ} (n : Fin k → ℕ)
    (z : Fin (∑ q, n q) → 𝒳) {S : LInf (Fin k × Fin k × 𝓕) → ℝ} {C : ℝ} (hC : 0 < C)
    (hS : ∀ x, S x ≤ C * ‖x‖) (s : ℝ) :
    kSamplePairPermLaw hG n z S (Ioi (C * (2 * (k * s)))) ≤
      ∑ j, kSampleBlockLaw hG n z j {x | s < ‖x‖} :=
  unifLaw_Ioi_le_sum (fun σ : Equiv.Perm (Fin (∑ q, n q)) => S (kSamplePairPermProc hG n z σ))
    (fun j σ => resampleProcLInf hG z fun t => σ (kSampleBlock n j t)) fun _ hσ =>
      exists_lt_norm_of_lt_pair (abs_kSampleWeight_le_one n) _ hC hS hσ

end Tails

/-! ### Bounded critical values -/

section CriticalValues

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {ι : Type*} {l : Filter ι} {k : ℕ} {ν : Fin k → Measure (LInf 𝓕)}
  [∀ j, IsProbabilityMeasure (ν j)]

/-- **The bootstrap critical values of `‖K‖_𝓕` are bounded in outer probability** for
arbitrary pooled data, as soon as each one-sample bootstrap process `√nⱼ(ℙ̂ⱼ − ℍ_N)` converges
conditionally in outer probability to some probability law `νⱼ` on `ℓ^∞(𝓕)` (under fixed
alternatives, the law of the Brownian bridge of the pooled law `H`; no tightness or Gaussianity
is used here). -/
theorem exists_eventually_measure_lt_kSampleBootCritVal_le
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin k → ℕ} (hN : ∀ᶠ i in l, 0 < N i)
    (hboot : ∀ j, CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG (z i ω) (n i j)) l
      (ν j)) {α : ℝ} (hα : 0 < α) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, ∀ᶠ i in l, μ {ω | M < kSampleBootCritVal hG (z i ω) (n i) α} ≤ η :=
  exists_eventually_measure_lt_upperQuantile_le
    (Λ := fun i ω => kSampleBootLaw hG (z i ω) (n i))
    (L := fun j i ω => poolBootLawLInf hG (z i ω) (n i j))
    (hN.mono fun i hi _ j =>
      have : Nonempty (Fin (n i j) → Fin (N i)) := ⟨fun _ => ⟨0, hi⟩⟩
      inferInstance)
    hboot (Φ := fun s => k * (2 * (k * s)) ^ 2)
    (hN.mono fun i hi ω s => kSampleBootLaw_Ioi_le hG hi (z i ω) (n i) s) hα hη

/-- **The bootstrap critical values of a statistic `S ≤ C ‖·‖` of the pairwise array are
bounded in outer probability**, under the hypotheses of
`exists_eventually_measure_lt_kSampleBootCritVal_le`. -/
theorem exists_eventually_measure_lt_kSamplePairBootCritVal_le
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N : ι → ℕ} {z : ∀ i, Ω → Fin (N i) → 𝒳}
    {n : ι → Fin k → ℕ} (hN : ∀ᶠ i in l, 0 < N i)
    (hboot : ∀ j, CondWeakConvOuterProb μ (fun i ω => poolBootLawLInf hG (z i ω) (n i j)) l
      (ν j)) {S : LInf (Fin k × Fin k × 𝓕) → ℝ} {C : ℝ} (hC : 0 < C)
    (hS : ∀ x, S x ≤ C * ‖x‖) {α : ℝ} (hα : 0 < α) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, ∀ᶠ i in l, μ {ω | M < kSamplePairBootCritVal hG (z i ω) (n i) S α} ≤ η :=
  exists_eventually_measure_lt_upperQuantile_le
    (Λ := fun i ω => kSamplePairBootLaw hG (z i ω) (n i) S)
    (L := fun j i ω => poolBootLawLInf hG (z i ω) (n i j))
    (hN.mono fun i hi _ j =>
      have : Nonempty (Fin (n i j) → Fin (N i)) := ⟨fun _ => ⟨0, hi⟩⟩
      inferInstance)
    hboot (Φ := fun s => C * (2 * (k * s)))
    (hN.mono fun i hi ω s => kSamplePairBootLaw_Ioi_le hG hi (z i ω) (n i) hC hS s) hα hη

/-- **The permutation critical values of `‖K‖_𝓕` are bounded in outer probability** for
arbitrary pooled data, as soon as the law of each permutation block `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)`
converges conditionally in outer probability to some probability law `νⱼ`. -/
theorem exists_eventually_measure_lt_kSamplePermCritVal_le
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ι → Fin k → ℕ}
    {z : ∀ i, Ω → Fin (∑ q, n i q) → 𝒳}
    (hblock : ∀ j, CondWeakConvOuterProb μ (fun i ω => kSampleBlockLaw hG (n i) (z i ω) j) l
      (ν j)) {α : ℝ} (hα : 0 < α) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, ∀ᶠ i in l, μ {ω | M < kSamplePermCritVal hG (n i) (z i ω) α} ≤ η :=
  exists_eventually_measure_lt_upperQuantile_le
    (Λ := fun i ω => kSamplePermLaw hG (n i) (z i ω))
    (L := fun j i ω => kSampleBlockLaw hG (n i) (z i ω) j)
    (Eventually.of_forall fun _ _ _ => isProbabilityMeasure_unifLaw _)
    hblock (Φ := fun s => k * (2 * (k * s)) ^ 2)
    (Eventually.of_forall fun i ω s => kSamplePermLaw_Ioi_le hG (n i) (z i ω) s) hα hη

/-- **The permutation critical values of a statistic `S ≤ C ‖·‖` of the pairwise array are
bounded in outer probability**, under the hypotheses of
`exists_eventually_measure_lt_kSamplePermCritVal_le`. -/
theorem exists_eventually_measure_lt_kSamplePairPermCritVal_le
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ι → Fin k → ℕ}
    {z : ∀ i, Ω → Fin (∑ q, n i q) → 𝒳}
    (hblock : ∀ j, CondWeakConvOuterProb μ (fun i ω => kSampleBlockLaw hG (n i) (z i ω) j) l
      (ν j)) {S : LInf (Fin k × Fin k × 𝓕) → ℝ} {C : ℝ} (hC : 0 < C)
    (hS : ∀ x, S x ≤ C * ‖x‖) {α : ℝ} (hα : 0 < α) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, ∀ᶠ i in l, μ {ω | M < kSamplePairPermCritVal hG (n i) (z i ω) S α} ≤ η :=
  exists_eventually_measure_lt_upperQuantile_le
    (Λ := fun i ω => kSamplePairPermLaw hG (n i) (z i ω) S)
    (L := fun j i ω => kSampleBlockLaw hG (n i) (z i ω) j)
    (Eventually.of_forall fun _ _ _ => isProbabilityMeasure_unifLaw _)
    hblock (Φ := fun s => C * (2 * (k * s)))
    (Eventually.of_forall fun i ω s => kSamplePairPermLaw_Ioi_le hG (n i) (z i ω) hC hS s) hα hη

end CriticalValues

/-! ### Divergence of the statistics under fixed alternatives -/

section Divergence

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)}

/-- The weak law of large numbers for the `j`th sample on `((𝒳^∞)^k, ⊗ⱼ Pⱼ^∞)`, along sizes
`m_α → ∞` on any filter. -/
private theorem tendsto_measure_lt_abs_mean_sub_pi {k : ℕ} (P : Fin k → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin k) {f : 𝒳 → ℝ} (hf : Measurable f)
    (hfi : Integrable f (P j)) {ε : ℝ} (hε : 0 < ε) {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m l atTop) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | ε < |(m i : ℝ)⁻¹ * ∑ t : Fin (m i), f (ω j t) - ∫ x, f x ∂P j|}) l (𝓝 0) := by
  set μ := Measure.pi fun q => canonLaw (P q) with hμ
  have hint : Integrable (fun x : ℕ → 𝒳 => f (canonSample 0 x)) (canonLaw (P j)) :=
    (integrable_map_measure hf.aestronglyMeasurable
      (measurable_canonSample 0).aemeasurable).1 (by rw [map_canonSample]; exact hfi)
  have hs := strong_law_ae_real (fun i x => f (canonSample i x)) hint
    (fun a b hab => ((iIndepFun_canonSample (P j)).indepFun hab).comp hf hf)
    (fun i => (identDistrib_canonSample (P j) i).comp hf)
  have hE : ∫ x, f (canonSample 0 x) ∂canonLaw (P j) = ∫ x, f x ∂P j := by
    rw [← integral_map (measurable_canonSample 0).aemeasurable hf.aestronglyMeasurable,
      map_canonSample]
  have h' : ∀ᵐ x ∂canonLaw (P j), Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ t : Fin m, f (x t))
      atTop (𝓝 (∫ x, f x ∂P j)) := by
    filter_upwards [hs] with x hx
    rw [← hE]
    refine hx.congr fun m => ?_
    rw [Fin.sum_univ_eq_sum_range (fun t => f (x t)) m, div_eq_inv_mul]
    rfl
  have hev : Measurable (fun ω : Fin k → ℕ → 𝒳 => ω j) := measurable_pi_apply j
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ t : Fin m, f (ω j t)) atTop
      (𝓝 (∫ x, f x ∂P j)) := by
    refine ae_of_ae_map (p := fun y : ℕ → 𝒳 => Tendsto (fun m : ℕ => (m : ℝ)⁻¹ *
      ∑ t : Fin m, f (y t)) atTop (𝓝 (∫ x, f x ∂P j))) hev.aemeasurable ?_
    rw [(measurePreserving_eval (fun q => canonLaw (P q)) j).map_eq]
    exact h'
  have hmeas : ∀ m : ℕ, Measurable fun ω : Fin k → ℕ → 𝒳 =>
      (m : ℝ)⁻¹ * ∑ t : Fin m, f (ω j t) := fun m => by
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun t _ => ?_
    exact hf.comp ((measurable_pi_apply (t : ℕ)).comp hev)
  have h1 := tendstoInMeasure_of_tendsto_ae (g := fun _ => ∫ x, f x ∂P j)
    (fun m => (hmeas m).aestronglyMeasurable) hae
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((h1 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)).comp hm) (fun _ => zero_le)
    (fun i => measure_mono fun ω (hω : ε < _) => ?_)
  show ENNReal.ofReal ε ≤ edist _ _
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal hω.le

/-- Two sample means close to different population means are apart. -/
private theorem half_le_abs_sub_of_close {x y px py : ℝ}
    (hx : |x - px| ≤ |px - py| / 4) (hy : |y - py| ≤ |px - py| / 4) :
    |px - py| / 2 ≤ |x - y| := by
  have h1 := abs_sub_le px x py
  have h2 := abs_sub_le x y py
  rw [abs_sub_comm px x] at h1
  linarith

/-- `nₐ n_b / N ≤ nₐ`. -/
private theorem mul_div_sum_le_left {k : ℕ} (n : Fin k → ℕ) (a b : Fin k) :
    (n a : ℝ) * n b / ∑ q, (n q : ℝ) ≤ n a := by
  rw [mul_div_assoc]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) (div_le_one_of_le₀ ?_
    (Finset.sum_nonneg fun q _ => Nat.cast_nonneg _))
  exact Finset.single_le_sum (f := fun q => (n q : ℝ)) (fun q _ => Nat.cast_nonneg _)
    (Finset.mem_univ b)

/-- **Divergence of the `k`-sample statistic under fixed alternatives.** On the product
`((𝒳^∞)^k, ⊗ⱼ Pⱼ^∞)` of canonical spaces with arbitrary laws `Pⱼ`, let `f₀ ∈ 𝓕` be measurable
and integrable under `Pₐ` and `P_b` with `Pₐ f₀ ≠ P_b f₀` (so `‖Pₐ − P_b‖_𝓕 > 0`). If
`nₐ, n_b → ∞` along any filter, then `‖K‖_𝓕 = sup_f ∑ⱼ nⱼ (ℙ_{j,nⱼ} f − ℍ_N f)²` diverges in
outer probability: `P*(‖K‖_𝓕 ≤ M) → 0` for every `M`. No condition on the other samples or on
the ratios `nⱼ/N` is needed. (`kSampleProc` is evaluated with a pointwise bound under any
auxiliary law `R`; its values do not depend on `R`, `kSampleProc_apply`.) -/
theorem tendsto_measure_norm_kSampleProc_le {k : ℕ} {P : Fin k → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {R : Measure 𝒳} (hB : IsPointwiseCenteredBounded R 𝓕)
    {f₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) (hf₀m : Measurable f₀) {a b : Fin k}
    (ha : Integrable f₀ (P a)) (hb : Integrable f₀ (P b))
    (hab : ∫ x, f₀ x ∂P a ≠ ∫ x, f₀ x ∂P b) {ι : Type*} {l : Filter ι} {n : ι → Fin k → ℕ}
    (hna : Tendsto (fun i => n i a) l atTop) (hnb : Tendsto (fun i => n i b) l atTop)
    (M : ℝ) :
    Tendsto (fun i => (Measure.pi fun j => canonLaw (P j))
      {ω | ‖kSampleProc hB (n i) ω‖ ≤ M}) l (𝓝 0) := by
  obtain ⟨f, rfl⟩ : ∃ f : 𝓕, (f : 𝒳 → ℝ) = f₀ := ⟨⟨f₀, hf₀⟩, rfl⟩
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  set Δ := |∫ x, (f : 𝒳 → ℝ) x ∂P a - ∫ x, (f : 𝒳 → ℝ) x ∂P b| with hΔ
  have hΔ0 : 0 < Δ := abs_pos.2 (sub_ne_zero.2 hab)
  set C : ℝ := 8 * (|M| + 1) / Δ ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hEa := tendsto_measure_lt_abs_mean_sub_pi P a hf₀m ha (div_pos hΔ0 four_pos) hna
  have hEb := tendsto_measure_lt_abs_mean_sub_pi P b hf₀m hb (div_pos hΔ0 four_pos) hnb
  have hCa : ∀ᶠ i in l, C ≤ (n i a : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hna).eventually_ge_atTop C
  have hCb : ∀ᶠ i in l, C ≤ (n i b : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hnb).eventually_ge_atTop C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hEa.add hEb) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hCa, hCb] with i hia hib
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hgap := half_le_abs_sub_of_close h1 h2
  rw [← hΔ] at hgap
  have hK := kSampleProc_apply hB (n i) ω f
  set x := (n i a : ℝ)⁻¹ * ∑ t : Fin (n i a), (f : 𝒳 → ℝ) (ω a t)
  set y := (n i b : ℝ)⁻¹ * ∑ t : Fin (n i b), (f : 𝒳 → ℝ) (ω b t)
  set H := (∑ q, (n i q : ℝ))⁻¹ * ∑ q, ∑ t : Fin (n i q), (f : 𝒳 → ℝ) (ω q t)
  have hpair : (n i a : ℝ) * (x - H) ^ 2 + (n i b : ℝ) * (y - H) ^ 2 ≤
      kSampleProc hB (n i) ω f := by
    rw [hK]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
      (f := fun q => (n i q : ℝ) * ((n i q : ℝ)⁻¹ * ∑ t : Fin (n i q), (f : 𝒳 → ℝ) (ω q t) -
        H) ^ 2) fun q _ _ => by positivity
    rw [Finset.sum_pair hne] at hsub
    exact hsub
  have hsq : (Δ / 2) ^ 2 ≤ (x - y) ^ 2 := by
    rw [← sq_abs (x - y)]
    exact pow_le_pow_left₀ (by positivity) hgap 2
  have hxy : (x - y) ^ 2 ≤ 2 * ((x - H) ^ 2 + (y - H) ^ 2) := by
    nlinarith [sq_nonneg (x + y - 2 * H)]
  have hCΔ : C * (Δ ^ 2 / 8) = |M| + 1 := by
    rw [hC]
    field_simp
  have hlow : |M| + 1 ≤ kSampleProc hB (n i) ω f := by
    calc |M| + 1 = C * (Δ ^ 2 / 8) := hCΔ.symm
      _ ≤ C * ((x - H) ^ 2 + (y - H) ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hC0
      _ ≤ (n i a : ℝ) * (x - H) ^ 2 + (n i b : ℝ) * (y - H) ^ 2 := by
          nlinarith [sq_nonneg (x - H), sq_nonneg (y - H)]
      _ ≤ _ := hpair
  have hnorm := abs_apply_le_norm (kSampleProc hB (n i) ω) f
  linarith [le_abs_self M, le_abs_self (kSampleProc hB (n i) ω f)]

/-- **Divergence of the pairwise statistics under fixed alternatives** (Problem 3.8.3). Under
the hypotheses of `tendsto_measure_norm_kSampleProc_le`, let `nₐ n_b / N → ∞` (e.g. when
`nⱼ/N → rⱼ` with `rₐ, r_b > 0` and `N → ∞`, `tendsto_mul_div_sum_atTop`). Then every
statistic `S` of the array `√(nᵢnⱼ/N)(ℙ_{i,nᵢ} − ℙ_{j,nⱼ})` that dominates its off-diagonal
entries diverges in outer probability; this covers `sup_{i≠j}` (the norm) and `∑_{i≠j}`
(`abs_apply_le_kSamplePairSumNorm`). -/
theorem tendsto_measure_kSamplePairProc_le {k : ℕ} {P : Fin k → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {R : Measure 𝒳} (hB : IsPointwiseCenteredBounded R 𝓕)
    {f₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) (hf₀m : Measurable f₀) {a b : Fin k}
    (ha : Integrable f₀ (P a)) (hb : Integrable f₀ (P b))
    (hab : ∫ x, f₀ x ∂P a ≠ ∫ x, f₀ x ∂P b) {ι : Type*} {l : Filter ι} {n : ι → Fin k → ℕ}
    (hnab : Tendsto (fun i => (n i a : ℝ) * n i b / ∑ q, (n i q : ℝ)) l atTop)
    {S : LInf (Fin k × Fin k × 𝓕) → ℝ}
    (hS : ∀ x (p : Fin k × Fin k × 𝓕), p.1 ≠ p.2.1 → |x p| ≤ S x) (M : ℝ) :
    Tendsto (fun i => (Measure.pi fun j => canonLaw (P j))
      {ω | S (kSamplePairProc hB (n i) ω) ≤ M}) l (𝓝 0) := by
  obtain ⟨f, rfl⟩ : ∃ f : 𝓕, (f : 𝒳 → ℝ) = f₀ := ⟨⟨f₀, hf₀⟩, rfl⟩
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  have hna : Tendsto (fun i => n i a) l atTop := tendsto_natCast_atTop_iff.1
    (tendsto_atTop_mono (fun i => mul_div_sum_le_left (n i) a b) hnab)
  have hnb : Tendsto (fun i => n i b) l atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun i => ?_) hnab)
    rw [mul_comm]
    exact mul_div_sum_le_left (n i) b a
  set Δ := |∫ x, (f : 𝒳 → ℝ) x ∂P a - ∫ x, (f : 𝒳 → ℝ) x ∂P b| with hΔ
  have hΔ0 : 0 < Δ := abs_pos.2 (sub_ne_zero.2 hab)
  set D : ℝ := 2 * (|M| + 1) / Δ with hD
  have hD0 : 0 ≤ D := by positivity
  have hEa := tendsto_measure_lt_abs_mean_sub_pi P a hf₀m ha (div_pos hΔ0 four_pos) hna
  have hEb := tendsto_measure_lt_abs_mean_sub_pi P b hf₀m hb (div_pos hΔ0 four_pos) hnb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hEa.add hEb) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hnab.eventually_ge_atTop (D ^ 2)] with i hi
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hgap := half_le_abs_sub_of_close h1 h2
  rw [← hΔ] at hgap
  have hsq : D ≤ Real.sqrt ((n i a : ℝ) * n i b / ∑ q, (n i q : ℝ)) := by
    rw [← Real.sqrt_sq hD0]
    exact Real.sqrt_le_sqrt hi
  have hent := kSamplePairProc_apply hB (n i) ω a b f
  have hle := hS (kSamplePairProc hB (n i) ω) (a, b, f) hne
  rw [hent, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  have hDΔ : D * (Δ / 2) = |M| + 1 := by
    rw [hD]
    field_simp
  have : |M| + 1 ≤ S (kSamplePairProc hB (n i) ω) := by
    calc |M| + 1 = D * (Δ / 2) := hDΔ.symm
      _ ≤ Real.sqrt ((n i a : ℝ) * n i b / ∑ q, (n i q : ℝ)) * |(n i a : ℝ)⁻¹ *
          ∑ t : Fin (n i a), (f : 𝒳 → ℝ) (ω a t) - (n i b : ℝ)⁻¹ *
            ∑ t : Fin (n i b), (f : 𝒳 → ℝ) (ω b t)| :=
          mul_le_mul hsq hgap (by positivity) (Real.sqrt_nonneg _)
      _ ≤ _ := hle
  linarith [le_abs_self M]

/-- `nₐ n_b / N → ∞` when `N → ∞` and `nₐ/N → rₐ > 0`, `n_b/N → r_b > 0`. -/
theorem tendsto_mul_div_sum_atTop {k : ℕ} {ι : Type*} {l : Filter ι} {n : ι → Fin k → ℕ}
    (hN : Tendsto (fun i => ∑ q, n i q) l atTop) {r : Fin k → ℝ}
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) {a b : Fin k}
    (ha : 0 < r a) (hb : 0 < r b) :
    Tendsto (fun i => (n i a : ℝ) * n i b / ∑ q, (n i q : ℝ)) l atTop := by
  have hN' : Tendsto (fun i => ∑ q, (n i q : ℝ)) l atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN).congr fun i => by simp
  refine (hN'.atTop_mul_pos (mul_pos ha hb) ((hr a).mul (hr b))).congr' ?_
  filter_upwards [hN'.eventually_gt_atTop 0] with i hi
  field_simp

end Divergence

/-! ### Consistency of the tests -/

section Consistency

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {k : ℕ}
  {P : Fin k → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)] {R : Measure 𝒳}
  {ν : Fin k → Measure (LInf 𝓕)} [∀ j, IsProbabilityMeasure (ν j)]

/-- The pooled sample is nonempty eventually. -/
private theorem eventually_sum_pos {ι : Type*} {l : Filter ι} {n : ι → Fin k → ℕ} {a : Fin k}
    (hna : Tendsto (fun i => n i a) l atTop) : ∀ᶠ i in l, 0 < ∑ q, n i q := by
  filter_upwards [hna.eventually_gt_atTop 0] with i hi
  exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
    (Finset.mem_univ a))

/-- **Consistency of the bootstrap `k`-sample test against fixed alternatives.** On
`((𝒳^∞)^k, ⊗ⱼ Pⱼ^∞)`, let `f₀ ∈ 𝓕` be measurable and integrable under `Pₐ`, `P_b` with
`Pₐ f₀ ≠ P_b f₀`, let `nₐ, n_b → ∞`, and suppose that each one-sample bootstrap process
`√nⱼ(ℙ̂ⱼ − ℍ_N)` of the pooled sample converges conditionally in outer probability to some
probability law `νⱼ` on `ℓ^∞(𝓕)`. Then for every `α > 0`, `P*(‖K‖_𝓕 ≤ ĉ_α) → 0`. -/
theorem tendsto_measure_norm_kSampleProc_le_kSampleBootCritVal
    (hB : IsPointwiseCenteredBounded R 𝓕) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {f₀ : 𝒳 → ℝ}
    (hf₀ : f₀ ∈ 𝓕) (hf₀m : Measurable f₀) {a b : Fin k} (ha : Integrable f₀ (P a))
    (hb : Integrable f₀ (P b)) (hab : ∫ x, f₀ x ∂P a ≠ ∫ x, f₀ x ∂P b) {ι : Type*}
    {l : Filter ι} {n : ι → Fin k → ℕ} (hna : Tendsto (fun i => n i a) l atTop)
    (hnb : Tendsto (fun i => n i b) l atTop)
    (hboot : ∀ j, CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
      (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l (ν j))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | ‖kSampleProc hB (n i) ω‖ ≤ kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α}) l
      (𝓝 0) :=
  tendsto_measure_le_of_tendsto_measure_le_of_bounded
    (tendsto_measure_norm_kSampleProc_le hB hf₀ hf₀m ha hb hab hna hnb)
    fun _ hη => exists_eventually_measure_lt_kSampleBootCritVal_le hG
      (N := fun i => ∑ q, n i q) (eventually_sum_pos hna) hboot hα hη

/-- **Consistency of the permutation `k`-sample test against fixed alternatives**: as
`tendsto_measure_norm_kSampleProc_le_kSampleBootCritVal`, with the hypothesis that the law of
each permutation block `G̃ⱼ = √nⱼ(ℙ̃ⱼ − ℍ_N)` converges conditionally in outer probability to
some probability law `νⱼ`. -/
theorem tendsto_measure_norm_kSampleProc_le_kSamplePermCritVal
    (hB : IsPointwiseCenteredBounded R 𝓕) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {f₀ : 𝒳 → ℝ}
    (hf₀ : f₀ ∈ 𝓕) (hf₀m : Measurable f₀) {a b : Fin k} (ha : Integrable f₀ (P a))
    (hb : Integrable f₀ (P b)) (hab : ∫ x, f₀ x ∂P a ≠ ∫ x, f₀ x ∂P b) {ι : Type*}
    {l : Filter ι} {n : ι → Fin k → ℕ} (hna : Tendsto (fun i => n i a) l atTop)
    (hnb : Tendsto (fun i => n i b) l atTop)
    (hblock : ∀ j, CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
      (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) l (ν j))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | ‖kSampleProc hB (n i) ω‖ ≤ kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α}) l
      (𝓝 0) :=
  tendsto_measure_le_of_tendsto_measure_le_of_bounded
    (tendsto_measure_norm_kSampleProc_le hB hf₀ hf₀m ha hb hab hna hnb)
    fun _ hη => exists_eventually_measure_lt_kSamplePermCritVal_le hG hblock hα hη

/-- **Consistency of the bootstrap pairwise tests against fixed alternatives**
(Problem 3.8.3). For a statistic `S` of the array with `|x(i, j, f)| ≤ S x` for `i ≠ j` and
`S x ≤ C ‖x‖` (`C > 0`): both the supremum `‖·‖` and the sum `kSamplePairSumNorm`
(`abs_apply_le_kSamplePairSumNorm`, `kSamplePairSumNorm_le`). Under the hypotheses of
`tendsto_measure_norm_kSampleProc_le_kSampleBootCritVal` with `nₐ n_b / N → ∞` in place of
`nₐ, n_b → ∞`, `P*(S ≤ ĉ_α) → 0`. -/
theorem tendsto_measure_kSamplePairProc_le_kSamplePairBootCritVal
    (hB : IsPointwiseCenteredBounded R 𝓕) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {f₀ : 𝒳 → ℝ}
    (hf₀ : f₀ ∈ 𝓕) (hf₀m : Measurable f₀) {a b : Fin k} (ha : Integrable f₀ (P a))
    (hb : Integrable f₀ (P b)) (hab : ∫ x, f₀ x ∂P a ≠ ∫ x, f₀ x ∂P b) {ι : Type*}
    {l : Filter ι} {n : ι → Fin k → ℕ}
    (hnab : Tendsto (fun i => (n i a : ℝ) * n i b / ∑ q, (n i q : ℝ)) l atTop)
    (hboot : ∀ j, CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
      (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l (ν j))
    {S : LInf (Fin k × Fin k × 𝓕) → ℝ}
    (hSlow : ∀ x (p : Fin k × Fin k × 𝓕), p.1 ≠ p.2.1 → |x p| ≤ S x) {C : ℝ} (hC : 0 < C)
    (hSup : ∀ x, S x ≤ C * ‖x‖) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | S (kSamplePairProc hB (n i) ω) ≤
        kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) S α}) l (𝓝 0) := by
  have hna : Tendsto (fun i => n i a) l atTop := tendsto_natCast_atTop_iff.1
    (tendsto_atTop_mono (fun i => mul_div_sum_le_left (n i) a b) hnab)
  exact tendsto_measure_le_of_tendsto_measure_le_of_bounded
    (tendsto_measure_kSamplePairProc_le hB hf₀ hf₀m ha hb hab hnab hSlow)
    fun _ hη => exists_eventually_measure_lt_kSamplePairBootCritVal_le hG
      (N := fun i => ∑ q, n i q) (eventually_sum_pos hna) hboot hC hSup hα hη

/-- **Consistency of the permutation pairwise tests against fixed alternatives**
(Problem 3.8.3): as `tendsto_measure_kSamplePairProc_le_kSamplePairBootCritVal`, with the
hypothesis on the permutation blocks of
`tendsto_measure_norm_kSampleProc_le_kSamplePermCritVal`. -/
theorem tendsto_measure_kSamplePairProc_le_kSamplePairPermCritVal
    (hB : IsPointwiseCenteredBounded R 𝓕) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {f₀ : 𝒳 → ℝ}
    (hf₀ : f₀ ∈ 𝓕) (hf₀m : Measurable f₀) {a b : Fin k} (ha : Integrable f₀ (P a))
    (hb : Integrable f₀ (P b)) (hab : ∫ x, f₀ x ∂P a ≠ ∫ x, f₀ x ∂P b) {ι : Type*}
    {l : Filter ι} {n : ι → Fin k → ℕ}
    (hnab : Tendsto (fun i => (n i a : ℝ) * n i b / ∑ q, (n i q : ℝ)) l atTop)
    (hblock : ∀ j, CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
      (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) l (ν j))
    {S : LInf (Fin k × Fin k × 𝓕) → ℝ}
    (hSlow : ∀ x (p : Fin k × Fin k × 𝓕), p.1 ≠ p.2.1 → |x p| ≤ S x) {C : ℝ} (hC : 0 < C)
    (hSup : ∀ x, S x ≤ C * ‖x‖) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | S (kSamplePairProc hB (n i) ω) ≤
        kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) S α}) l (𝓝 0) :=
  tendsto_measure_le_of_tendsto_measure_le_of_bounded
    (tendsto_measure_kSamplePairProc_le hB hf₀ hf₀m ha hb hab hnab hSlow)
    fun _ hη => exists_eventually_measure_lt_kSamplePairPermCritVal_le hG hblock hC hSup hα hη

end Consistency

/-! ### Two samples: every hypothesis discharged -/

section TwoSamples

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] in
/-- For two samples the pooled sample is the concatenation of the two samples. -/
theorem kSamplePool_two (n : Fin 2 → ℕ) (ω : Fin 2 → ℕ → 𝒳) :
    kSamplePool n ω = Fin.append (fun t : Fin (n 0) => ω 0 t) (fun t : Fin (n 1) => ω 1 t) ∘
      finCongr (Fin.sum_univ_two n) := by
  funext u
  obtain ⟨⟨j, t⟩, rfl⟩ := finSigmaFinEquiv.surjective u
  rw [kSamplePool_finSigmaFinEquiv, Function.comp_apply]
  revert t
  fin_cases j
  · intro t
    have h : finCongr (Fin.sum_univ_two n) (finSigmaFinEquiv ⟨_, t⟩) =
        Fin.castAdd (n 1) t := by
      ext
      simp [finSigmaFinEquiv_apply]
    rw [h, Fin.append_left]
    rfl
  · intro t
    have h : finCongr (Fin.sum_univ_two n) (finSigmaFinEquiv ⟨_, t⟩) =
        Fin.natAdd (n 0) t := by
      ext
      simp [finSigmaFinEquiv_apply]
    rw [h, Fin.append_right]
    rfl

omit [MeasurableSpace 𝒳] in
/-- The one-sample bootstrap law of the pooled sample of two samples. -/
theorem poolBootLawLInf_kSamplePool_two (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : Fin 2 → ℕ)
    (ω : Fin 2 → ℕ → 𝒳) (m : ℕ) :
    poolBootLawLInf hG (kSamplePool n ω) m = poolBootLawLInf hG
      (Fin.append (fun t : Fin (n 0) => ω 0 t) (fun t : Fin (n 1) => ω 1 t)) m := by
  rw [kSamplePool_two]
  exact poolBootLawLInf_comp_finCongr hG _ _ m

omit [MeasurableSpace 𝒳] in
/-- The law of a permutation block of the pooled sample of two samples. -/
theorem kSampleBlockLaw_kSamplePool_two (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : Fin 2 → ℕ)
    (ω : Fin 2 → ℕ → 𝒳) (j : Fin 2) (hj : n j ≤ n 0 + n 1) :
    kSampleBlockLaw hG n (kSamplePool n ω) j = permLawLInf hG
      (Fin.append (fun t : Fin (n 0) => ω 0 t) (fun t : Fin (n 1) => ω 1 t)) hj := by
  have hj' : n j ≤ ∑ q, n q := by rw [Fin.sum_univ_two]; exact hj
  rw [kSampleBlockLaw_eq_permLawLInf hG n _ j hj', kSamplePool_two]
  exact permLawLInf_comp_finCongr hG _ _ hj' hj

/-- The `j`th sample of `((𝒳^∞)^k, ⊗ⱼ Pⱼ^∞)` is an i.i.d. sequence. -/
private theorem iIndepFun_eval_pi_canonLaw {k : ℕ} (P : Fin k → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin k) :
    iIndepFun (fun t (ω : Fin k → ℕ → 𝒳) => ω j t) (Measure.pi fun q => canonLaw (P q)) := by
  have hmp := measurePreserving_eval (fun q => canonLaw (P q)) j
  have e : ∀ A : Set (ℕ → 𝒳), MeasurableSet A →
      (Measure.pi fun q => canonLaw (P q)) (Function.eval j ⁻¹' A) = canonLaw (P j) A :=
    fun A hA => hmp.measure_preimage hA.nullMeasurableSet
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have h := (iIndepFun_canonSample (P j)).measure_inter_preimage_eq_mul S hs
  have hI : MeasurableSet (⋂ t ∈ S, canonSample t ⁻¹' sets t) :=
    Finset.measurableSet_biInter S fun t ht => measurable_canonSample t (hs t ht)
  rw [show (⋂ t ∈ S, (fun ω : Fin k → ℕ → 𝒳 => ω j t) ⁻¹' sets t) =
      Function.eval j ⁻¹' (⋂ t ∈ S, canonSample t ⁻¹' sets t) by ext; simp [canonSample],
    e _ hI, h]
  exact Finset.prod_congr rfl fun t ht => (e _ (measurable_canonSample t (hs t ht))).symm

/-- The coordinates of the `j`th sample have law `Pⱼ`. -/
private theorem map_eval_pi_canonLaw {k : ℕ} (P : Fin k → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin k) (t : ℕ) :
    (Measure.pi fun q => canonLaw (P q)).map (fun ω : Fin k → ℕ → 𝒳 => ω j t) = P j := by
  rw [show (fun ω : Fin k → ℕ → 𝒳 => ω j t) = canonSample t ∘ Function.eval j from rfl,
    ← Measure.map_map (measurable_canonSample t) (measurable_pi_apply j),
    (measurePreserving_eval (fun q => canonLaw (P q)) j).map_eq, map_canonSample]

/-- Events in the `j`th sample: outer probabilities are at most those under `Pⱼ^∞`. -/
private theorem measure_eval_preimage_le {k : ℕ} (P : Fin k → Measure 𝒳)
    [∀ j, IsProbabilityMeasure (P j)] (j : Fin k) (A : Set (ℕ → 𝒳)) :
    (Measure.pi fun q => canonLaw (P q)) ((fun ω : Fin k → ℕ → 𝒳 => ω j) ⁻¹' A) ≤
      canonLaw (P j) A := by
  have hmp := measurePreserving_eval (fun q => canonLaw (P q)) j
  calc (Measure.pi fun q => canonLaw (P q)) ((fun ω : Fin k → ℕ → 𝒳 => ω j) ⁻¹' A)
      ≤ (Measure.pi fun q => canonLaw (P q))
          (Function.eval j ⁻¹' toMeasurable (canonLaw (P j)) A) :=
        measure_mono fun ω hω => subset_toMeasurable _ _ hω
    _ = canonLaw (P j) (toMeasurable (canonLaw (P j)) A) :=
        hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = canonLaw (P j) A := measure_toMeasurable A

/-- `n₁/(n₀ + n₁) → 1 − r` when `n₀/(n₀ + n₁) → r` and `n₀ → ∞`. -/
private theorem tendsto_second_ratio {ι : Type*} {l : Filter ι} {n : ι → Fin 2 → ℕ}
    (hn0 : Tendsto (fun i => n i 0) l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (n i 0 : ℝ) / (n i 0 + n i 1)) l (𝓝 r)) :
    Tendsto (fun i => (n i 1 : ℝ) / (n i 0 + n i 1)) l (𝓝 (1 - r)) := by
  refine (tendsto_const_nhds.sub hr).congr' ?_
  filter_upwards [hn0.eventually_gt_atTop 0] with i hi
  have hS : ((n i 0 : ℝ) + n i 1) ≠ 0 := by
    have : (0 : ℝ) < n i 0 := by exact_mod_cast hi
    positivity
  rw [one_sub_div hS]
  congr 1
  ring

/-- **The resampling hypotheses for two samples under arbitrary laws**, from the Donsker
properties under `P₀` and `P₁` (Theorems 3.8.6 and 3.8.1 under alternatives): the one-sample
bootstrap processes and the permutation blocks of the pooled sample converge conditionally in
outer probability. -/
private theorem condWeakConv_two_of_donsker [Nonempty 𝓕] {P : Fin 2 → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] (hD : ∀ j, IsDonskerL2 (P j) 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : ∀ j, MemLp G 2 (P j))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin 2 → ℕ} (hn : ∀ j, Tendsto (fun i => n i j) l atTop)
    {r : ℝ} (hr : Tendsto (fun i => (n i 0 : ℝ) / (n i 0 + n i 1)) l (𝓝 r)) (hr0 : 0 < r)
    (hr1 : r < 1) :
    (∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧ ∀ j,
      CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l ν) ∧
    ∃ ν : Fin 2 → Measure (LInf 𝓕), (∀ j, IsProbabilityMeasure (ν j)) ∧ ∀ j,
      CondWeakConvOuterProb (Measure.pi fun q => canonLaw (P q))
        (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) l (ν j) := by
  set μ := Measure.pi fun q => canonLaw (P q) with hμ
  let X : ℕ → (Fin 2 → ℕ → 𝒳) → 𝒳 := fun t ω => ω 0 t
  let Y : ℕ → (Fin 2 → ℕ → 𝒳) → 𝒳 := fun t ω => ω 1 t
  have hX : ∀ t, Measurable (X t) := fun t =>
    (measurable_pi_apply t).comp (measurable_pi_apply (0 : Fin 2))
  have hY : ∀ t, Measurable (Y t) := fun t =>
    (measurable_pi_apply t).comp (measurable_pi_apply (1 : Fin 2))
  have hXind : iIndepFun X μ := iIndepFun_eval_pi_canonLaw P 0
  have hYind : iIndepFun Y μ := iIndepFun_eval_pi_canonLaw P 1
  have hPX : ∀ t, μ.map (X t) = P 0 := fun t => map_eval_pi_canonLaw P 0 t
  have hPY : ∀ t, μ.map (Y t) = P 1 := fun t => map_eval_pi_canonLaw P 1 t
  have hXid : ∀ t, IdentDistrib (X t) (X 0) μ μ := fun t =>
    ⟨(hX t).aemeasurable, (hX 0).aemeasurable, by rw [hPX, hPX]⟩
  have hYid : ∀ t, IdentDistrib (Y t) (Y 0) μ μ := fun t =>
    ⟨(hY t).aemeasurable, (hY 0).aemeasurable, by rw [hPY, hPY]⟩
  have hGP' : MemLp G 2 (μ.map (X 0)) := by rw [hPX]; exact hGP 0
  have hGQ' : MemLp G 2 (μ.map (Y 0)) := by rw [hPY]; exact hGP 1
  have hnetP : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε := by
    rw [hPX]; exact (hD 0).2.1
  have hnetQ : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal ε := by
    rw [hPY]; exact (hD 1).2.1
  have haec : ∀ j : Fin 2, ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m in atTop, μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (P j) < ENNReal.ofReal δ ∧
        x < |empProc (P j) (f - g) (fun t : Fin m => ω j t)|} ≤ η := by
    intro j x hx η hη
    obtain ⟨δ, hδ, h⟩ := (hD j).2.2 x hx η hη
    exact ⟨δ, hδ, h.mono fun m hm => (measure_eval_preimage_le P j {y | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
      eLpNorm (f - g) 2 (P j) < ENNReal.ofReal δ ∧
        x < |empProc (P j) (f - g) (fun t : Fin m => canonSample t y)|}).trans hm⟩
  have haecP : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun t : Fin m => X t ω)|} ≤ η := by
    rw [hPX]; exact haec 0
  have haecQ : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (Y 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (Y 0)) (f - g) (fun t : Fin m => Y t ω)|} ≤ η := by
    rw [hPY]; exact haec 1
  have hc : ∀ j : Fin 2, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * ((n i 0 : ℝ) + n i 1) ≤ n i j := by
    intro j
    fin_cases j
    · exact ⟨r / 2, by positivity, eventually_half_mul_add_le_left (hn 0) hr hr0⟩
    · exact ⟨(1 - r) / 2, by linarith, eventually_half_mul_add_le_right (hn 0) hr hr1⟩
  have hk : ∀ j : Fin 2, ∀ i, n i j ≤ n i 0 + n i 1 := by
    intro j i
    fin_cases j
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  have hκ : ∀ j : Fin 2, ∃ κ : ℝ, Tendsto (fun i => (n i j : ℝ) / (n i 0 + n i 1)) l (𝓝 κ) := by
    intro j
    fin_cases j
    · exact ⟨r, hr⟩
    · exact ⟨1 - r, tendsto_second_ratio (hn 0) hr⟩
  obtain ⟨ν, hνp, -, -, hconv⟩ := exists_poolBootLawLInf_limit_of_donsker_mix hX hXind hXid hY
    hYind hYid hpm hGP' hGQ' hG hnetP hnetQ haecP haecQ (hn 0) (hn 1) hr
  refine ⟨⟨ν, hνp, fun j => ?_⟩, ?_⟩
  · obtain ⟨c, hc0, hkc⟩ := hc j
    have e : (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) =
        fun i ω => poolBootLawLInf hG (Fin.append (fun t : Fin (n i 0) => X t ω)
          (fun t : Fin (n i 1) => Y t ω)) (n i j) := by
      funext i ω
      exact poolBootLawLInf_kSamplePool_two hG (n i) ω _
    rw [e]
    exact (hconv (fun i => n i j) c hc0 hkc).1
  · have hblock : ∀ j : Fin 2, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        CondWeakConvOuterProb μ
          (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) l ν := by
      intro j
      obtain ⟨c, hc0, hkc⟩ := hc j
      obtain ⟨κ, hκj⟩ := hκ j
      obtain ⟨ν, hνp, -, -, h, -⟩ := exists_permLawLInf_limit_of_donsker_mix hX hXind hXid
        hY hYind hYid hpm hGP' hGQ' hG hnetP hnetQ haecP haecQ (hn 0) (hn 1)
        (k := fun i => n i j) (hk j) hc0 hkc hr hκj
      refine ⟨ν, hνp, ?_⟩
      have e : (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) =
          fun i ω => permLawLInf hG (Fin.append (fun t : Fin (n i 0) => X t ω)
            (fun t : Fin (n i 1) => Y t ω)) (hk j i) := by
        funext i ω
        exact kSampleBlockLaw_kSamplePool_two hG (n i) ω j (hk j i)
      rw [e]
      exact h
    choose ν hνp hν using hblock
    exact ⟨ν, hνp, hν⟩

/-- `n₀ n₁ / N → ∞` for two samples with `n₀/N → r ∈ (0, 1)`. -/
private theorem tendsto_mul_div_sum_two {ι : Type*} {l : Filter ι} {n : ι → Fin 2 → ℕ}
    (hn0 : Tendsto (fun i => n i 0) l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (n i 0 : ℝ) / (n i 0 + n i 1)) l (𝓝 r)) (hr0 : 0 < r)
    (hr1 : r < 1) :
    Tendsto (fun i => (n i 0 : ℝ) * n i 1 / ∑ q, (n i q : ℝ)) l atTop := by
  have hS : Tendsto (fun i => (n i 0 : ℝ) + n i 1) l atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (Nat.cast_nonneg _))
      (tendsto_natCast_atTop_atTop.comp hn0)
  refine (hS.atTop_mul_pos (mul_pos hr0 (sub_pos.2 hr1))
    (hr.mul (tendsto_second_ratio hn0 hr))).congr' ?_
  filter_upwards [hS.eventually_gt_atTop 0] with i hi
  rw [Fin.sum_univ_two]
  field_simp

/-- **Consistency of the bootstrap and permutation two-sample tests based on `‖K‖_𝓕`, with
every hypothesis discharged** (Problem 3.8.2 for two samples, with §§3.8.1–3.8.2 under
alternatives). On `((𝒳^∞)², P₀^∞ ⊗ P₁^∞)`, let `𝓕` be nonempty, pointwise measurable, `P₀`-
and `P₁`-Donsker (`IsDonskerL2`), with an envelope `G ∈ L₂(P₀) ∩ L₂(P₁)`, and let
`P₀ f₀ ≠ P₁ f₀` for some `f₀ ∈ 𝓕`. If `n₀, n₁ → ∞` with `n₀/N → r ∈ (0, 1)` along a countably
generated filter and `α > 0`, then `P*(‖K‖_𝓕 ≤ ĉ_α) → 0` and `P*(‖K‖_𝓕 ≤ c̃_α) → 0` for the
bootstrap and the permutation critical values. -/
theorem tendsto_measure_norm_kSampleProc_le_critVal_two [Nonempty 𝓕] {P : Fin 2 → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] (hD : ∀ j, IsDonskerL2 (P j) 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : ∀ j, MemLp G 2 (P j))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {R : Measure 𝒳} (hB : IsPointwiseCenteredBounded R 𝓕)
    {f₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) (hab : ∫ x, f₀ x ∂P 0 ≠ ∫ x, f₀ x ∂P 1) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin 2 → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (n i 0 : ℝ) / (n i 0 + n i 1)) l (𝓝 r)) (hr0 : 0 < r)
    (hr1 : r < 1) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | ‖kSampleProc hB (n i) ω‖ ≤ kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α}) l
      (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | ‖kSampleProc hB (n i) ω‖ ≤ kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α}) l
      (𝓝 0) := by
  obtain ⟨⟨ν, hνp, hboot⟩, ν', hν'p, hblock⟩ :=
    condWeakConv_two_of_donsker hD hpm hGP hG hn hr hr0 hr1
  have hint : ∀ j, Integrable f₀ (P j) := fun j =>
    (memLp_two_of_envelope hpm (hGP j) hG hf₀).integrable one_le_two
  exact ⟨tendsto_measure_norm_kSampleProc_le_kSampleBootCritVal (ν := fun _ => ν) hB hG hf₀
      (hpm.1 f₀ hf₀) (hint 0) (hint 1) hab (hn 0) (hn 1) hboot hα,
    tendsto_measure_norm_kSampleProc_le_kSamplePermCritVal (ν := ν') hB hG hf₀
      (hpm.1 f₀ hf₀) (hint 0) (hint 1) hab (hn 0) (hn 1) hblock hα⟩

/-- **Consistency of the bootstrap and permutation pairwise two-sample tests, with every
hypothesis discharged**: under the hypotheses of
`tendsto_measure_norm_kSampleProc_le_critVal_two`, for every statistic `S` of the pairwise
array with `|x(i, j, f)| ≤ S x` for `i ≠ j` and `S ≤ C ‖·‖` (`C > 0`), e.g. `‖·‖` and
`kSamplePairSumNorm`, `P*(S ≤ ĉ_α) → 0` and `P*(S ≤ c̃_α) → 0`. -/
theorem tendsto_measure_kSamplePairProc_le_critVal_two [Nonempty 𝓕] {P : Fin 2 → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] (hD : ∀ j, IsDonskerL2 (P j) 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : ∀ j, MemLp G 2 (P j))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {R : Measure 𝒳} (hB : IsPointwiseCenteredBounded R 𝓕)
    {f₀ : 𝒳 → ℝ} (hf₀ : f₀ ∈ 𝓕) (hab : ∫ x, f₀ x ∂P 0 ≠ ∫ x, f₀ x ∂P 1) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin 2 → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : ℝ}
    (hr : Tendsto (fun i => (n i 0 : ℝ) / (n i 0 + n i 1)) l (𝓝 r)) (hr0 : 0 < r)
    (hr1 : r < 1) {S : LInf (Fin 2 × Fin 2 × 𝓕) → ℝ}
    (hSlow : ∀ x (p : Fin 2 × Fin 2 × 𝓕), p.1 ≠ p.2.1 → |x p| ≤ S x) {C : ℝ} (hC : 0 < C)
    (hSup : ∀ x, S x ≤ C * ‖x‖) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | S (kSamplePairProc hB (n i) ω) ≤
        kSamplePairBootCritVal hG (kSamplePool (n i) ω) (n i) S α}) l (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q => canonLaw (P q))
      {ω | S (kSamplePairProc hB (n i) ω) ≤
        kSamplePairPermCritVal hG (n i) (kSamplePool (n i) ω) S α}) l (𝓝 0) := by
  obtain ⟨⟨ν, hνp, hboot⟩, ν', hν'p, hblock⟩ :=
    condWeakConv_two_of_donsker hD hpm hGP hG hn hr hr0 hr1
  have hint : ∀ j, Integrable f₀ (P j) := fun j =>
    (memLp_two_of_envelope hpm (hGP j) hG hf₀).integrable one_le_two
  have hnab := tendsto_mul_div_sum_two (hn 0) hr hr0 hr1
  exact ⟨tendsto_measure_kSamplePairProc_le_kSamplePairBootCritVal (ν := fun _ => ν) hB hG
      hf₀ (hpm.1 f₀ hf₀) (hint 0) (hint 1) hab hnab hboot hSlow hC hSup hα,
    tendsto_measure_kSamplePairProc_le_kSamplePairPermCritVal (ν := ν') hB hG hf₀
      (hpm.1 f₀ hf₀) (hint 0) (hint 1) hab hnab hblock hSlow hC hSup hα⟩

end TwoSamples

/-! ### Non-vacuity -/

section Examples

/-- The shifted two-point laws `Pⱼ = ½(δⱼ + δ_{j+1})` on `ℝ`, `j = 0, …, m − 1`; different
`j` give different laws. -/
noncomputable def shiftedTwoPointLaw {m : ℕ} (j : Fin m) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac ((j : ℕ) : ℝ) + Measure.dirac (((j : ℕ) : ℝ) + 1))

instance isProbabilityMeasure_shiftedTwoPointLaw {m : ℕ} (j : Fin m) :
    IsProbabilityMeasure (shiftedTwoPointLaw j) := by
  constructor
  simp only [shiftedTwoPointLaw, _root_.smul_apply, _root_.add_apply, measure_univ,
    smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- `Pⱼ[c, ∞) = ½(1{j ≥ c} + 1{j + 1 ≥ c})`. -/
theorem integral_indicator_Ici_shiftedTwoPointLaw {m : ℕ} (j : Fin m) (c : ℝ) :
    ∫ x, (Ici c).indicator (fun _ => (1 : ℝ)) x ∂shiftedTwoPointLaw j =
      2⁻¹ * ((Ici c).indicator (fun _ => (1 : ℝ)) ((j : ℕ) : ℝ) +
        (Ici c).indicator (fun _ => (1 : ℝ)) (((j : ℕ) : ℝ) + 1)) := by
  rw [shiftedTwoPointLaw, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

/-- The half-line indicator `1{x ≥ 2}` separates `P₀ = ½(δ₀ + δ₁)` from `P₁ = ½(δ₁ + δ₂)`:
`P₀[2, ∞) = 0 ≠ ½ = P₁[2, ∞)`. -/
theorem integral_indicator_Ici_two_shiftedTwoPointLaw_ne {m : ℕ} (a b : Fin m)
    (ha : (a : ℕ) = 0) (hb : (b : ℕ) = 1) :
    ∫ x, (Ici ((2 : ℚ) : ℝ)).indicator (fun _ => (1 : ℝ)) x ∂shiftedTwoPointLaw a ≠
      ∫ x, (Ici ((2 : ℚ) : ℝ)).indicator (fun _ => (1 : ℝ)) x ∂shiftedTwoPointLaw b := by
  rw [integral_indicator_Ici_shiftedTwoPointLaw, integral_indicator_Ici_shiftedTwoPointLaw, ha,
    hb]
  norm_num [indicator]

/-- The facts about the class of rational half-line indicators used below. -/
private theorem ratHalfLineClass_facts_alt :
    Nonempty ratHalfLineClass ∧ IsPointwiseMeasurable ratHalfLineClass ∧
      (∀ (R : Measure ℝ) [IsProbabilityMeasure R], IsDonskerL2 R ratHalfLineClass) ∧
      ((Ici ((2 : ℚ) : ℝ)).indicator fun _ => (1 : ℝ)) ∈ ratHalfLineClass := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  refine ⟨⟨⟨_, mem_range_self (0 : ℚ)⟩⟩, ⟨hmeas, ratHalfLineClass, subset_rfl,
    countable_range _, fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    fun R _ => isDonskerL2_of_l2Bracketing hmeas (ne_top_of_le_ne_top
      l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)), mem_range_self 2⟩

/-- **Non-vacuity of the two-sample theorems, with a genuine alternative.** Two samples of equal
sizes `i` from the different two-point laws `P₀ = ½(δ₀ + δ₁)` and `P₁ = ½(δ₁ + δ₂)`, the
Kolmogorov–Smirnov class of rational half-line indicators (envelope `1`) and `α > 0`: the
bootstrap and the permutation tests based on `‖K‖_𝓕`, on the pairwise supremum and on the
pairwise sum all have power tending to one. Every hypothesis of
`tendsto_measure_norm_kSampleProc_le_critVal_two` and
`tendsto_measure_kSamplePairProc_le_critVal_two` is discharged. -/
theorem tendsto_measure_kSample_le_critVal_shiftedTwoPoint {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => (Measure.pi fun q : Fin 2 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSampleProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 2)))
          (fun _ : Fin 2 => i) ω‖ ≤
        kSampleBootCritVal ratHalfLineClass_le_one (kSamplePool (fun _ : Fin 2 => i) ω)
          (fun _ : Fin 2 => i) α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 2 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSampleProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 2)))
          (fun _ : Fin 2 => i) ω‖ ≤
        kSamplePermCritVal ratHalfLineClass_le_one (fun _ : Fin 2 => i)
          (kSamplePool (fun _ : Fin 2 => i) ω) α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 2 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 2))) (fun _ : Fin 2 => i) ω‖ ≤
        kSamplePairBootCritVal ratHalfLineClass_le_one (kSamplePool (fun _ : Fin 2 => i) ω)
          (fun _ : Fin 2 => i) (‖·‖) α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 2 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 2))) (fun _ : Fin 2 => i) ω‖ ≤
        kSamplePairPermCritVal ratHalfLineClass_le_one (fun _ : Fin 2 => i)
          (kSamplePool (fun _ : Fin 2 => i) ω) (‖·‖) α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 2 => canonLaw (shiftedTwoPointLaw q))
      {ω | kSamplePairSumNorm (kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 2))) (fun _ : Fin 2 => i) ω) ≤
        kSamplePairBootCritVal ratHalfLineClass_le_one (kSamplePool (fun _ : Fin 2 => i) ω)
          (fun _ : Fin 2 => i) kSamplePairSumNorm α}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 2 => canonLaw (shiftedTwoPointLaw q))
      {ω | kSamplePairSumNorm (kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 2))) (fun _ : Fin 2 => i) ω) ≤
        kSamplePairPermCritVal ratHalfLineClass_le_one (fun _ : Fin 2 => i)
          (kSamplePool (fun _ : Fin 2 => i) ω) kSamplePairSumNorm α}) atTop (𝓝 0) := by
  obtain ⟨hne, hpm, hD, hf₀⟩ := ratHalfLineClass_facts_alt
  have hab := integral_indicator_Ici_two_shiftedTwoPointLaw_ne (0 : Fin 2) 1 rfl rfl
  have hn : ∀ j : Fin 2, Tendsto (fun i : ℕ => (fun _ : Fin 2 => i) j) atTop atTop :=
    fun _ => tendsto_id
  have hr : Tendsto (fun i : ℕ => (((fun _ : Fin 2 => i) 0 : ℕ) : ℝ) /
      (((fun _ : Fin 2 => i) 0 : ℕ) + ((fun _ : Fin 2 => i) 1 : ℕ))) atTop (𝓝 (1 / 2)) :=
    tendsto_natCast_div_add_self
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hGP : ∀ j : Fin 2, MemLp (fun _ : ℝ => (1 : ℝ)) 2 (shiftedTwoPointLaw j) :=
    fun _ => memLp_const 1
  have hB := isPointwiseCenteredBounded_ratHalfLineClass (shiftedTwoPointLaw (0 : Fin 2))
  have hK := tendsto_measure_norm_kSampleProc_le_critVal_two (fun j => hD _) hpm hGP
    ratHalfLineClass_le_one hB
    hf₀ hab hn hr hr0 hr1 hα
  have hsup := tendsto_measure_kSamplePairProc_le_critVal_two (fun j => hD _) hpm hGP
    ratHalfLineClass_le_one hB
    hf₀ hab hn hr hr0 hr1 (S := (‖·‖)) (fun x p _ => abs_apply_le_norm x p) one_pos
    (fun x => (one_mul ‖x‖).symm.le) hα
  have hsum := tendsto_measure_kSamplePairProc_le_critVal_two (fun j => hD _) hpm hGP
    ratHalfLineClass_le_one hB
    hf₀ hab hn hr hr0 hr1 (S := kSamplePairSumNorm)
    (fun x p hp => abs_apply_le_kSamplePairSumNorm x hp) (C := ((2 : ℕ) : ℝ) ^ 2 + 1)
    (by positivity) (fun x => (kSamplePairSumNorm_le x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))) hα
  exact ⟨hK.1, hK.2, hsup.1, hsup.2, hsum.1, hsum.2⟩

/-- **Non-vacuity of the divergence theorems for three samples**: samples of equal sizes `i`
from `P₀ = ½(δ₀ + δ₁)`, `P₁ = ½(δ₁ + δ₂)`, `P₂ = ½(δ₂ + δ₃)` and the class of rational half-line
indicators: `‖K‖_𝓕`, the pairwise supremum and the pairwise sum diverge in probability. -/
theorem tendsto_measure_kSampleStat_le_shiftedTwoPoint (M : ℝ) :
    Tendsto (fun i => (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSampleProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 3)))
          (fun _ : Fin 3 => i) ω‖ ≤ M}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
      {ω | ‖kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 3))) (fun _ : Fin 3 => i) ω‖ ≤ M}) atTop (𝓝 0) ∧
    Tendsto (fun i => (Measure.pi fun q : Fin 3 => canonLaw (shiftedTwoPointLaw q))
      {ω | kSamplePairSumNorm (kSamplePairProc (isPointwiseCenteredBounded_ratHalfLineClass
          (shiftedTwoPointLaw (0 : Fin 3))) (fun _ : Fin 3 => i) ω) ≤ M}) atTop (𝓝 0) := by
  obtain ⟨-, -, -, hf₀⟩ := ratHalfLineClass_facts_alt
  have hab := integral_indicator_Ici_two_shiftedTwoPointLaw_ne (0 : Fin 3) 1 rfl rfl
  have hm : Measurable ((Ici ((2 : ℚ) : ℝ)).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Ici
  have hi : ∀ j : Fin 3, Integrable ((Ici ((2 : ℚ) : ℝ)).indicator fun _ => (1 : ℝ))
      (shiftedTwoPointLaw j) := fun _ => (integrable_const 1).indicator measurableSet_Ici
  have hnab : Tendsto (fun i : ℕ => (((fun _ : Fin 3 => i) 0 : ℕ) : ℝ) *
      ((fun _ : Fin 3 => i) 1 : ℕ) / ∑ q : Fin 3, (((fun _ : Fin 3 => i) q : ℕ) : ℝ))
      atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 3)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have : (0 : ℝ) < i := by exact_mod_cast hi
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  have hB := isPointwiseCenteredBounded_ratHalfLineClass (shiftedTwoPointLaw (0 : Fin 3))
  exact ⟨tendsto_measure_norm_kSampleProc_le (P := shiftedTwoPointLaw) hB hf₀ hm (hi 0) (hi 1)
      hab (n := fun i (_ : Fin 3) => i) tendsto_id tendsto_id M,
    tendsto_measure_kSamplePairProc_le (P := shiftedTwoPointLaw) hB hf₀ hm (hi 0) (hi 1) hab
      (n := fun i (_ : Fin 3) => i) hnab (fun x p _ => abs_apply_le_norm x p) M,
    tendsto_measure_kSamplePairProc_le (P := shiftedTwoPointLaw) hB hf₀ hm (hi 0) (hi 1) hab
      (n := fun i (_ : Fin 3) => i) hnab (fun x p hp => abs_apply_le_kSamplePairSumNorm x hp) M⟩

end Examples

end EmpiricalProcess
