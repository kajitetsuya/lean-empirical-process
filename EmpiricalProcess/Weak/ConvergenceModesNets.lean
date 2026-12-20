/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConvergenceCounterexamples

/-!
# Problems 1.10.3 (ii)-(iii) and 1.10.4: modes of convergence for nets

van der Vaart and Wellner (2023), Problems 1.10.3 and 1.10.4 (pp. 63–64). All maps live on one
probability space; the examples use `ℝ` with Lebesgue measure restricted to `[0, 1]`.

## Main declarations

* `TendstoAlmostUniformly.tendstoOuterAS_net`: **Problem 1.10.4**, the implication
  (i) ⇒ (iii): for a net indexed by an arbitrary filter, `Xα →au X` implies `Xα →as* X`
  (suitable versions of the covers `d(Xα, X)*` converge to zero almost surely).
  `TendstoAlmostUniformly.tendstoOuterAS` (`Weak.OuterConvergence`) needs a countable index set.
* `TendstoAlmostUniformly.tendstoOuterAS_and_tendstoOuterProb`: all implications of the
  diagram of Problem 1.10.4 that start from (i); (i) ⇔ (ii) is `tendstoAlmostUniformly_iff_sup`
  (Lemma 1.9.3 (i), `Weak.OuterConvergence`).
* `typewriterInterval`, `typewriter`, `typewriter_tendstoOuterProb_and_not_tendstoOuterAS`: the
  "typewriter" sequence `1_{Iₙ}` (with `Iₙ` running through `[0, 1)`, `[0, 1/2)`, `[1/2, 1)`,
  `[0, 1/4)`, …) of measurable maps converges to zero in probability, but not almost surely,
  not outer almost surely and not almost uniformly.
* The counterexamples of Problem 1.10.4 ("a counterexample to every implication that is not
  indicated"): `exists_tendstoOuterAS_and_not_tendstoOuterProb` ((iii) ⇏ (iv), hence
  (iii) ⇏ (i), (ii)) and `exists_tendstoOuterProb_and_not_tendstoOuterAS` ((iv) ⇏ (iii), hence
  (iv) ⇏ (i), (ii)). Every implication not drawn in the diagram starts from (iii) or (iv).
* `exists_tendstoOuterAS_and_not_asymptoticallyMeasurable`: **Problem 1.10.3 (ii)** (p. 63).
* `exists_tendsto_asymptoticallyMeasurable_and_not_tendstoOuterAS`: **Problem 1.10.3 (iii)**
  (p. 63).

## Deviations

* **Book slip (Problem 1.10.3 (iii)).** The conclusion reads `Xₙ →as* X`; the limit is `0`.
* Problem 1.10.3 (ii) uses a non-measurable `B ⊆ [0, 1]` with `λ*(B) = 1` and
  `λ*([0, 1] − B) > 0` (built from the subgroups of Counterexample 1.9.4) in place of the
  book's set with `P_*(B) < P*(B)`. Problem 1.10.3 (iii) uses the sets `Bₙ` of
  Counterexample 1.9.4, as the book does.
* In Problem 1.10.3 (ii) the net is indexed by the finite subsets of `ℝ` (the book: of `[0, 1]`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Problem 1.10.4: almost uniform implies outer almost sure, for every net -/

section AlmostUniform

variable {Ω : Type*} [MeasurableSpace Ω] {D : Type*} [PseudoMetricSpace D] {ι : Type*}
  {μ : Measure Ω} {X : ι → Ω → D} {l : Filter ι} {X₀ : Ω → D}

/-- **Problem 1.10.4** (p. 64), the implication (i) ⇒ (iii), for a net indexed by an arbitrary
filter: `Xα →au X` implies `Xα →as* X`. The versions are `V_α = d(Xα, X)* ∧ inf_{m : ω ∈ A_m}
sup_{A_m} d(Xα, X)`, where `A_m` are the sets of almost uniform convergence with
`P(Ω − A_m) ≤ 1/(m + 1)`; for each `α` only countably many null sets are discarded. No
countability of the index set and no measurability of `X` are needed. -/
theorem TendstoAlmostUniformly.tendstoOuterAS_net [IsFiniteMeasure μ]
    (h : TendstoAlmostUniformly μ X l X₀) : TendstoOuterAS μ X l X₀ := by
  classical
  have hA : ∀ m : ℕ, ∃ A : Set Ω, MeasurableSet A ∧ μ Aᶜ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) ∧
      TendstoUniformlyOn X X₀ l A := fun m => h _ (by positivity)
  choose A hAm hAμ hAu using hA
  set c : ι → Ω → ℝ≥0∞ := fun i => measurableCover μ (fun ω => edist (X i ω) (X₀ ω)) with hc
  set s : ℕ → ι → ℝ≥0∞ := fun m i => ⨆ ω ∈ A m, edist (X i ω) (X₀ ω) with hs
  set W : ι → Ω → ℝ≥0∞ := fun i ω => ⨅ m, (A m).piecewise (fun _ => s m i) (fun _ => ⊤) ω
    with hW
  have hWm : ∀ i, Measurable (W i) := fun i =>
    Measurable.iInf fun m => Measurable.piecewise (hAm m) measurable_const measurable_const
  refine ⟨fun i ω => min (c i ω) (W i ω), fun i => ⟨(measurable_measurableCover _ _).min
    (hWm i), ?_⟩, ?_⟩
  · -- `c i ≤ W i` almost surely
    have hle : ∀ m, ∀ᵐ ω ∂μ, c i ω ≤ (A m).piecewise (fun _ => s m i) (fun _ => ⊤) ω := by
      intro m
      refine measurableCover_ae_le (Measurable.piecewise (hAm m) measurable_const
        measurable_const) (Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ A m
      · rw [piecewise_eq_of_mem _ _ _ hω]
        exact le_iSup₂ (f := fun ω (_ : ω ∈ A m) => edist (X i ω) (X₀ ω)) ω hω
      · rw [piecewise_eq_of_notMem _ _ _ hω]; exact le_top
    filter_upwards [ae_all_iff.2 hle] with ω hω
    exact min_eq_left (le_iInf hω)
  · have hcov : ∀ᵐ ω ∂μ, ∃ m, ω ∈ A m := by
      rw [ae_iff]
      have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      refine nonpos_iff_eq_zero.1 (ge_of_tendsto' ht fun m => (measure_mono fun ω hω => ?_).trans
        (hAμ m))
      exact fun hωm => hω ⟨m, hωm⟩
    filter_upwards [hcov] with ω ⟨m, hm⟩
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨j, hj⟩ := exists_inv_natSucc_lt hη
    filter_upwards [EMetric.tendstoUniformlyOn_iff.1 (hAu m) _ (inv_natSucc_pos j)] with i hi
    refine (min_le_right _ _).trans ((iInf_le _ m).trans ?_)
    rw [piecewise_eq_of_mem _ _ _ hm]
    refine (iSup₂_le fun ω' hω' => ?_).trans hj.le
    exact (edist_comm _ _).trans_le (hi ω' hω').le

/-- The implications of the diagram of **Problem 1.10.4** (p. 64) that start from (i), for an
arbitrary filter: `Xα →au X` implies `Xα →as* X` ((i) ⇒ (iii)) and `Xα →P* X` ((ii) ⇒ (iv),
through (i) ⇔ (ii), which is `tendstoAlmostUniformly_iff_sup` for directed sets). -/
theorem TendstoAlmostUniformly.tendstoOuterAS_and_tendstoOuterProb [IsFiniteMeasure μ]
    (h : TendstoAlmostUniformly μ X l X₀) :
    TendstoOuterAS μ X l X₀ ∧ TendstoOuterProb μ X l X₀ :=
  ⟨h.tendstoOuterAS_net, h.tendstoOuterProb⟩

/-- Non-vacuity of `TendstoAlmostUniformly.tendstoOuterAS_net`: a net that is eventually equal
to its limit converges almost uniformly, along any filter. -/
example [IsFiniteMeasure μ] : TendstoOuterAS μ (fun _ : ι => X₀) l X₀ :=
  TendstoAlmostUniformly.tendstoOuterAS_net fun _ _ => ⟨univ, MeasurableSet.univ, by simp,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ _ _ => by
      simpa using hε⟩

end AlmostUniform

/-! ### The typewriter sequence -/

section Typewriter

/-- The level `k = ⌊log₂ (n + 1)⌋` of the `n`-th dyadic interval. -/
noncomputable def typewriterLevel (n : ℕ) : ℕ := Nat.log 2 (n + 1)

/-- The `n`-th dyadic interval `[j/2^k, (j + 1)/2^k)` with `k = typewriterLevel n` and
`j = n + 1 − 2^k`: the intervals run through `[0, 1)`, `[0, 1/2)`, `[1/2, 1)`, `[0, 1/4)`, …
(Problem 1.10.3 (iii), p. 63, with half-open intervals). -/
noncomputable def typewriterInterval (n : ℕ) : Set ℝ :=
  Ico (((n + 1 - 2 ^ typewriterLevel n : ℕ) : ℝ) / 2 ^ typewriterLevel n)
    (((n + 1 - 2 ^ typewriterLevel n : ℕ) + 1 : ℝ) / 2 ^ typewriterLevel n)

/-- The typewriter sequence `1_{Iₙ}` of indicators of the dyadic intervals. -/
noncomputable def typewriter (n : ℕ) : ℝ → ℝ := (typewriterInterval n).indicator fun _ => 1

theorem pow_typewriterLevel_le (n : ℕ) : 2 ^ typewriterLevel n ≤ n + 1 :=
  Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)

theorem lt_pow_typewriterLevel_succ (n : ℕ) : n + 1 < 2 ^ (typewriterLevel n + 1) :=
  Nat.lt_pow_succ_log_self Nat.one_lt_two _

theorem measurableSet_typewriterInterval (n : ℕ) : MeasurableSet (typewriterInterval n) :=
  measurableSet_Ico

theorem typewriterInterval_subset (n : ℕ) : typewriterInterval n ⊆ Ico 0 1 := by
  intro x hx
  have hk : (0 : ℝ) < 2 ^ typewriterLevel n := by positivity
  have hj : n + 1 - 2 ^ typewriterLevel n + 1 ≤ 2 ^ typewriterLevel n := by
    have := lt_pow_typewriterLevel_succ n
    rw [pow_succ] at this
    omega
  have hj' : ((n + 1 - 2 ^ typewriterLevel n : ℕ) + 1 : ℝ) ≤ 2 ^ typewriterLevel n := by
    exact_mod_cast hj
  obtain ⟨h1, h2⟩ := hx
  refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
  rw [div_le_one hk]
  exact hj'

theorem volume_typewriterInterval (n : ℕ) :
    volume (typewriterInterval n) = ENNReal.ofReal (1 / 2 ^ typewriterLevel n) := by
  rw [typewriterInterval, Real.volume_Ico]
  congr 1
  ring

theorem volume_typewriterInterval_le (n : ℕ) :
    volume (typewriterInterval n) ≤ ENNReal.ofReal (2 / ((n : ℝ) + 1)) := by
  rw [volume_typewriterInterval]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := lt_pow_typewriterLevel_succ n
  have h' : ((n : ℝ) + 1) < 2 ^ (typewriterLevel n + 1) := by exact_mod_cast h
  rw [pow_succ] at h'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Every point of `[0, 1)` lies in a dyadic interval of every level. -/
theorem exists_typewriterLevel_eq_mem {ω : ℝ} (hω : ω ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    ∃ n, typewriterLevel n = k ∧ ω ∈ typewriterInterval n := by
  set j := ⌊ω * 2 ^ k⌋₊ with hjdef
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hj : j < 2 ^ k := by
    rw [hjdef, Nat.floor_lt (mul_nonneg hω.1 hk.le)]
    push_cast
    nlinarith [hω.2]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨2 ^ k + j - 1, ?_, ?_⟩
  · have he : 2 ^ k + j - 1 + 1 = 2 ^ k + j := by omega
    rw [typewriterLevel, he, Nat.log_eq_iff (Or.inr ⟨Nat.one_lt_two, by omega⟩), pow_succ]
    omega
  · have hlev : typewriterLevel (2 ^ k + j - 1) = k := by
      have he : 2 ^ k + j - 1 + 1 = 2 ^ k + j := by omega
      rw [typewriterLevel, he, Nat.log_eq_iff (Or.inr ⟨Nat.one_lt_two, by omega⟩), pow_succ]
      omega
    have hsub : 2 ^ k + j - 1 + 1 - 2 ^ k = j := by omega
    simp only [typewriterInterval, hlev, hsub]
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hk]
      exact Nat.floor_le (mul_nonneg hω.1 hk.le)
    · rw [lt_div_iff₀ hk]
      exact Nat.lt_floor_add_one _

/-- Every point of `[0, 1)` lies in infinitely many dyadic intervals. -/
theorem frequently_mem_typewriterInterval {ω : ℝ} (hω : ω ∈ Ico (0 : ℝ) 1) :
    ∃ᶠ n in atTop, ω ∈ typewriterInterval n := by
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hmem⟩ := exists_typewriterLevel_eq_mem hω N
  refine ⟨n, ?_, hmem⟩
  have h1 := pow_typewriterLevel_le n
  rw [hn] at h1
  have h2 : N < 2 ^ N := Nat.lt_two_pow_self
  omega

/-- The measure of the dyadic intervals tends to zero. -/
theorem tendsto_volume_typewriterInterval :
    Tendsto (fun n => volume (typewriterInterval n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    rw [mul_zero] at this
    have h2 := ENNReal.tendsto_ofReal this
    rw [ENNReal.ofReal_zero] at h2
    exact h2.congr fun n => by rw [mul_one_div]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    volume_typewriterInterval_le

/-- Lebesgue measure on `[0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_lebesgue_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-- A set of positive measure on which the typewriter indicators of a sequence of subsets of
the dyadic intervals are frequently one is not a set of almost sure convergence. -/
theorem not_ae_tendsto_indicator_typewriterInterval :
    ¬ ∀ᵐ ω ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun n => (typewriterInterval n).indicator (fun _ => (1 : ℝ≥0∞)) ω) atTop (𝓝 0) := by
  intro h
  rw [ae_iff] at h
  have hsub : Ico (0 : ℝ) 1 ⊆ {ω | ¬ Tendsto (fun n => (typewriterInterval n).indicator
      (fun _ => (1 : ℝ≥0∞)) ω) atTop (𝓝 0)} := by
    intro ω hω ht
    have hev := (ENNReal.tendsto_nhds_zero.1 ht) (1 / 2) (by norm_num)
    obtain ⟨n, hn1, hn2⟩ := ((frequently_mem_typewriterInterval hω).and_eventually hev).exists
    rw [indicator_of_mem hn1] at hn2
    exact absurd hn2 (by norm_num)
  have h1 := measure_mono (μ := volume.restrict (Icc (0 : ℝ) 1)) hsub
  rw [h, Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 Ico_subset_Icc_self,
    Real.volume_Ico] at h1
  norm_num at h1

/-- **The typewriter sequence** (Problem 1.10.3 (iii) and Problem 1.10.4, p. 63–64): on `[0, 1]`
with Lebesgue measure, the measurable maps `1_{Iₙ}` converge to zero in probability, but not
almost surely, not outer almost surely and not almost uniformly. -/
theorem typewriter_tendstoOuterProb_and_not_tendstoOuterAS :
    (∀ n, Measurable (typewriter n)) ∧
    TendstoOuterProb (volume.restrict (Icc (0 : ℝ) 1)) typewriter atTop (fun _ => 0) ∧
    ¬ TendstoAS (volume.restrict (Icc (0 : ℝ) 1)) typewriter atTop (fun _ => 0) ∧
    ¬ TendstoOuterAS (volume.restrict (Icc (0 : ℝ) 1)) typewriter atTop (fun _ => 0) ∧
    ¬ TendstoAlmostUniformly (volume.restrict (Icc (0 : ℝ) 1)) typewriter atTop (fun _ => 0) := by
  set μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_lebesgue_restrict_Icc_zero_one
  have hmeas : ∀ n, Measurable (typewriter n) := fun n =>
    measurable_const.indicator (measurableSet_typewriterInterval n)
  have hAS : ¬ TendstoAS μ typewriter atTop (fun _ => 0) := by
    intro h
    refine not_ae_tendsto_indicator_typewriterInterval ?_
    filter_upwards [h] with ω hω
    rw [tendsto_iff_edist_tendsto_0] at hω
    refine hω.congr fun n => ?_
    by_cases hn : ω ∈ typewriterInterval n <;> simp [typewriter, hn]
  refine ⟨hmeas, ?_, hAS, fun h => hAS h.tendstoAS, fun h => hAS h.tendstoOuterAS.tendstoAS⟩
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_volume_typewriterInterval (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono ?_) (Measure.restrict_apply_le _ _)
  intro ω hω
  change ε < dist (typewriter n ω) 0 at hω
  by_contra hn
  simp [typewriter, hn] at hω
  linarith

end Typewriter

/-! ### Counterexamples for Problem 1.10.4 -/

section Diagram

/-- **Problem 1.10.4** (p. 64), counterexample to (iii) ⇒ (iv), and hence to (iii) ⇒ (i) and
(iii) ⇒ (ii): a net of Borel measurable maps on `[0, 1]` that converges outer almost surely but
neither in outer probability nor almost uniformly (the net of Problem 1.10.3 (i)). -/
theorem exists_tendstoOuterAS_and_not_tendstoOuterProb :
    ∃ X : Finset ℝ → ℝ → ℝ, (∀ α, Measurable (X α)) ∧
      TendstoOuterAS (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) ∧
      ¬ TendstoOuterProb (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) ∧
      ¬ TendstoAlmostUniformly (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) := by
  obtain ⟨hm, -, has, hnp, -, -⟩ := finsetNet_tendstoOuterAS_and_not_tendstoOuterProb
  exact ⟨finsetNet, hm, has, hnp, fun h => hnp h.tendstoOuterProb⟩

/-- **Problem 1.10.4** (p. 64), counterexample to (iv) ⇒ (iii), and hence to (iv) ⇒ (i) and
(iv) ⇒ (ii): a sequence of Borel measurable maps on `[0, 1]` that converges in outer probability
but neither outer almost surely nor almost uniformly (the typewriter sequence). -/
theorem exists_tendstoOuterProb_and_not_tendstoOuterAS :
    ∃ X : ℕ → ℝ → ℝ, (∀ n, Measurable (X n)) ∧
      TendstoOuterProb (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) ∧
      ¬ TendstoOuterAS (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) ∧
      ¬ TendstoAlmostUniformly (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) := by
  obtain ⟨hm, hp, -, has, hau⟩ := typewriter_tendstoOuterProb_and_not_tendstoOuterAS
  exact ⟨typewriter, hm, hp, has, hau⟩

end Diagram

/-! ### Problem 1.10.3 (ii) and (iii) -/

section NonMeasurable

/-- A set `B ⊆ [0, 1]` with `λ*(B) = 1` satisfies `λ*(t ∩ B) = λ(t ∩ [0, 1])` for every Borel
set `t` (`B` is "thick" in `[0, 1]`). -/
theorem volume_inter_eq_of_volume_eq_one {B : Set ℝ} (hB : B ⊆ Icc 0 1) (h1 : volume B = 1)
    {t : Set ℝ} (ht : MeasurableSet t) : volume (t ∩ B) = volume (t ∩ Icc 0 1) := by
  refine le_antisymm (measure_mono (inter_subset_inter_right _ hB)) ?_
  set M := toMeasurable volume B
  have hM : volume (Icc (0 : ℝ) 1 \ M) = 0 := by
    have h2 : volume (Icc (0 : ℝ) 1) = volume (Icc (0 : ℝ) 1 ∩ M) + volume (Icc (0 : ℝ) 1 \ M) :=
      (measure_inter_add_sdiff _ (measurableSet_toMeasurable _ _)).symm
    have h3 : volume (Icc (0 : ℝ) 1 ∩ M) = 1 := by
      refine le_antisymm ((measure_mono inter_subset_left).trans (by simp)) ?_
      rw [← h1]
      exact measure_mono fun x hx => ⟨hB hx, subset_toMeasurable _ _ hx⟩
    rw [h3, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h2
    have h4 : (1 : ℝ≥0∞) + volume (Icc (0 : ℝ) 1 \ M) = 1 + 0 := by rw [add_zero]; exact h2.symm
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h4
  calc volume (t ∩ Icc 0 1) ≤ volume (M ∩ t) + volume (Icc (0 : ℝ) 1 \ M) := by
        refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
        by_cases hxM : x ∈ M
        · exact Or.inl ⟨hxM, hx.1⟩
        · exact Or.inr ⟨hx.2, hxM⟩
    _ = volume (t ∩ B) := by
        rw [hM, add_zero, Measure.measure_toMeasurable_inter_of_sfinite ht, inter_comm]

/-- A non-measurable subset of `[0, 1]`: `λ*(B) = 1` and `λ*([0, 1] − B) > 0`. It is
`[0, 1] − Cₙ` for one of the proper subgroups `Cₙ` of Counterexample 1.9.4 (p. 54). -/
theorem exists_subset_unitInterval_volume_eq_one_and_volume_diff_pos :
    ∃ B : Set ℝ, B ⊆ Icc 0 1 ∧ volume B = 1 ∧ 0 < volume (Icc (0 : ℝ) 1 \ B) := by
  obtain ⟨C, -, hCne, hCcov⟩ := exists_addSubgroup_seq
  have hex : ∃ n, 0 < volume (Icc (0 : ℝ) 1 ∩ C n) := by
    by_contra hc
    push Not at hc
    have h0 : volume (⋃ n, Icc (0 : ℝ) 1 ∩ C n) = 0 :=
      measure_iUnion_null fun n => nonpos_iff_eq_zero.1 (hc n)
    have hsub : Icc (0 : ℝ) 1 ⊆ ⋃ n, Icc (0 : ℝ) 1 ∩ C n := fun x hx => by
      obtain ⟨n, hn⟩ := hCcov x
      exact mem_iUnion.2 ⟨n, hx, hn⟩
    have := measure_mono_null hsub h0
    rw [Real.volume_Icc] at this
    norm_num at this
  obtain ⟨n, hn⟩ := hex
  refine ⟨Icc 0 1 \ C n, sdiff_subset, volume_Icc_diff_addSubgroup (hCne n), ?_⟩
  rwa [sdiff_sdiff_right_self]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If `|T − a| ≤ c 1_A` with `A` measurable, then `E*T − E_*T ≤ 2c P(A)`. -/
theorem outerExp_sub_innerExp_le_of_abs_sub_const_le {T : Ω → ℝ} (hT : IsBoundedMap T) {a c : ℝ}
    {A : Set Ω} (hA : MeasurableSet A)
    (h : ∀ ω, |T ω - a| ≤ c * A.indicator (fun _ => (1 : ℝ)) ω) :
    outerExp μ T - innerExp μ T ≤ 2 * c * μ.real A := by
  have hU : ∀ b : ℝ, Measurable fun ω => b + c * A.indicator (fun _ => (1 : ℝ)) ω := fun b =>
    measurable_const.add (measurable_const.mul (measurable_const.indicator hA))
  have hUi : ∀ b : ℝ, Integrable (fun ω => b + c * A.indicator (fun _ => (1 : ℝ)) ω) μ :=
    fun b => (integrable_const b).add (((integrable_const (1 : ℝ)).indicator hA).const_mul c)
  have hint : ∀ b : ℝ, ∫ ω, (b + c * A.indicator (fun _ => (1 : ℝ)) ω) ∂μ = b + c * μ.real A :=
    fun b => by
      rw [integral_add (integrable_const b) (((integrable_const (1 : ℝ)).indicator hA).const_mul
        c), integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have h1 := outerExp_le_integral (μ := μ) hT (hU a) (hUi a) fun ω => by
    have := (le_abs_self _).trans (h ω); simp only; linarith
  have h2 := outerExp_le_integral (μ := μ) hT.neg (hU (-a)) (hUi (-a)) fun ω => by
    have := (neg_le_abs _).trans (h ω); simp only; linarith
  rw [hint] at h1 h2
  rw [innerExp]
  linarith

/-- **Problem 1.10.3 (iii)** (p. 63): `Xₙ →as 0` and asymptotic measurability of `Xₙ` do not
imply `Xₙ →as* 0` (the book writes `Xₙ →as* X`; the limit is `0`). On `[0, 1]` with Lebesgue
measure, `Xₙ = 1_{Iₙ ∩ Bₙ}`, with `Iₙ` the dyadic intervals of the typewriter sequence and `Bₙ`
the sets of Counterexample 1.9.4, converges to zero everywhere and in outer probability and is
asymptotically measurable, but `d(Xₙ, 0)* = 1_{Iₙ}` does not converge to zero almost surely. -/
theorem exists_tendsto_asymptoticallyMeasurable_and_not_tendstoOuterAS :
    ∃ X : ℕ → ℝ → ℝ, (∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 0)) ∧
      AsymptoticallyMeasurable (fun _ : ℕ => volume.restrict (Icc (0 : ℝ) 1)) X atTop ∧
      TendstoOuterProb (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) ∧
      ¬ TendstoOuterAS (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) := by
  obtain ⟨B, hBanti, hBempty, hB⟩ := exists_antitone_outer_measure_one
  set ν := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_lebesgue_restrict_Icc_zero_one
  set X : ℕ → ℝ → ℝ := fun n => (typewriterInterval n ∩ B n).indicator fun _ => 1 with hXdef
  have hXI : ∀ n ω, X n ω ≠ 0 → ω ∈ typewriterInterval n := fun n ω h => by
    by_contra hω
    exact h (indicator_of_notMem (show ω ∉ typewriterInterval n ∩ B n from fun h' => hω h'.1) _)
  have hνI : Tendsto (fun n => ν (typewriterInterval n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_volume_typewriterInterval
      (fun _ => zero_le) fun _ => Measure.restrict_apply_le _ _
  refine ⟨X, fun ω => ?_, fun f => ?_, fun ε hε => ?_, fun h => ?_⟩
  · have : ∃ N, ω ∉ B N := by
      by_contra hc
      push Not at hc
      have : ω ∈ ⋂ n, B n := mem_iInter.2 hc
      rw [hBempty] at this
      exact this
    obtain ⟨N, hN⟩ := this
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    exact (indicator_of_notMem (show ω ∉ typewriterInterval n ∩ B n from fun h => hN (hBanti hn h.2)) _).symm
  · set c := |f 1 - f 0|
    have hbound : ∀ n, outerExp ν (fun ω => f (X n ω)) - innerExp ν (fun ω => f (X n ω)) ≤
        2 * c * ν.real (typewriterInterval n) := fun n => by
      refine outerExp_sub_innerExp_le_of_abs_sub_const_le (a := f 0) (isBoundedMap_comp f _)
        (measurableSet_typewriterInterval n) fun ω => ?_
      by_cases hω : ω ∈ typewriterInterval n ∩ B n
      · simp [hXdef, hω, hω.1, c]
      · simp only [hXdef, indicator_of_notMem hω, sub_self, abs_zero]
        exact mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
    have hlow : ∀ n, 0 ≤ outerExp ν (fun ω => f (X n ω)) - innerExp ν (fun ω => f (X n ω)) :=
      fun n => sub_nonneg.2 (innerExp_le_outerExp (isBoundedMap_comp f _))
    have hup : Tendsto (fun n => 2 * c * ν.real (typewriterInterval n)) atTop (𝓝 0) := by
      have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hνI).const_mul (2 * c)
      simpa [measureReal_def] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hlow hbound
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hνI (fun _ => zero_le)
      fun n => measure_mono fun ω (hω : ε < dist (X n ω) 0) => hXI n ω fun h0 => ?_
    rw [h0, dist_self] at hω
    linarith
  · rw [tendstoOuterAS_iff_ae_tendsto] at h
    have hedist : ∀ n, (fun ω => edist (X n ω) ((fun _ : ℝ => (0 : ℝ)) ω)) =
        (typewriterInterval n ∩ B n).indicator fun _ => (1 : ℝ≥0∞) := fun n => by
      funext ω
      by_cases hω : ω ∈ typewriterInterval n ∩ B n <;> simp [hXdef, hω, edist_dist]
    have hcov : ∀ n, measurableCover ν (fun ω => edist (X n ω) ((fun _ : ℝ => (0 : ℝ)) ω)) =ᵐ[ν]
        (typewriterInterval n).indicator fun _ => (1 : ℝ≥0∞) := fun n => by
      rw [hedist]
      refine measurableCover_indicator_one_ae_eq_of (measurableSet_typewriterInterval n)
        inter_subset_left ?_
      rw [Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc,
        inter_assoc, inter_eq_left.2 (hB n).1,
        volume_inter_eq_of_volume_eq_one (hB n).1 (hB n).2 (measurableSet_typewriterInterval n)]
    refine not_ae_tendsto_indicator_typewriterInterval ?_
    filter_upwards [h, ae_all_iff.2 hcov] with ω h1 h2
    exact h1.congr fun n => h2 n

/-- **Problem 1.10.3 (ii)** (p. 63): for general nets, `Xα →as* 0` does not imply asymptotic
measurability. On `[0, 1]` with Lebesgue measure, with `B ⊆ [0, 1]` non-measurable
(`λ*(B) = 1`, `λ*([0, 1] − B) > 0`), the net `X_α = 1_{ℝ − α} 1_B`, indexed by the finite subsets
`α` of `ℝ` directed by inclusion, converges to zero everywhere and outer almost surely (with the
versions `1_{ℝ − α} (1_B)*`), but `E* f(X_α) − E_* f(X_α) ≥ λ*([0, 1] − B) > 0` for
`f(x) = 0 ∨ (x ∧ 1)`. -/
theorem exists_tendstoOuterAS_and_not_asymptoticallyMeasurable :
    ∃ X : Finset ℝ → ℝ → ℝ, (∀ ω, Tendsto (fun α => X α ω) atTop (𝓝 0)) ∧
      TendstoOuterAS (volume.restrict (Icc (0 : ℝ) 1)) X atTop (fun _ => 0) ∧
      ¬ AsymptoticallyMeasurable (fun _ : Finset ℝ => volume.restrict (Icc (0 : ℝ) 1)) X
        atTop := by
  obtain ⟨B, hBI, hB1, hBpos⟩ := exists_subset_unitInterval_volume_eq_one_and_volume_diff_pos
  set ν := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_lebesgue_restrict_Icc_zero_one
  set S : Finset ℝ → Set ℝ := fun α => (↑α : Set ℝ)ᶜ ∩ B with hSdef
  set X : Finset ℝ → ℝ → ℝ := fun α => (S α).indicator fun _ => 1 with hXdef
  have hnull : ∀ α : Finset ℝ, ν (↑α : Set ℝ) = 0 := fun α =>
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
      (α.finite_toSet.measure_zero volume)) zero_le
  have hev : ∀ ω, ∀ᶠ α : Finset ℝ in atTop, ω ∈ (↑α : Set ℝ) := fun ω => by
    filter_upwards [eventually_ge_atTop ({ω} : Finset ℝ)] with α hα
    exact Finset.mem_coe.2 (hα (Finset.mem_singleton_self ω))
  refine ⟨X, fun ω => ?_, ?_, fun h => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev ω] with α hα
    exact (indicator_of_notMem (show ω ∉ S α from fun h => h.1 hα) _).symm
  · set g : ℝ → ℝ≥0∞ := B.indicator fun _ => 1
    refine ⟨fun α => (↑α : Set ℝ)ᶜ.indicator (measurableCover ν g), fun α => ⟨?_, ?_⟩, ?_⟩
    · exact (measurable_measurableCover _ _).indicator α.finite_toSet.measurableSet.compl
    · have hae : ∀ᵐ ω ∂ν, ω ∉ (↑α : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 (hnull α)
      have hedist : (fun ω => edist (X α ω) ((fun _ : ℝ => (0 : ℝ)) ω)) =ᵐ[ν] g := by
        filter_upwards [hae] with ω hω
        by_cases hωB : ω ∈ B
        · simp [hXdef, hSdef, g, hω, hωB, edist_dist]
        · simp [hXdef, hSdef, g, hωB]
      have hc : measurableCover ν (fun ω => edist (X α ω) ((fun _ : ℝ => (0 : ℝ)) ω)) =ᵐ[ν]
          measurableCover ν g :=
        (measurableCover_mono_ae hedist.le).antisymm (measurableCover_mono_ae hedist.symm.le)
      refine EventuallyEq.trans ?_ hc.symm
      filter_upwards [hae] with ω hω
      exact indicator_of_mem hω _
    · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [hev ω] with α hα
      exact (indicator_of_notMem (fun h : ω ∈ (↑α : Set ℝ)ᶜ => h hα) _).symm
  · have hc0 : 0 < (volume (Icc (0 : ℝ) 1 \ B)).toReal :=
      ENNReal.toReal_pos hBpos.ne' ((measure_mono sdiff_subset).trans_lt measure_Icc_lt_top).ne
    have hge : ∀ α, (volume (Icc (0 : ℝ) 1 \ B)).toReal ≤
        outerExp ν (fun ω => clampUnit (X α ω)) - innerExp ν (fun ω => clampUnit (X α ω)) := by
      intro α
      have hf : (fun ω => clampUnit (X α ω)) = (S α).indicator fun _ => (1 : ℝ) := by
        funext ω
        by_cases hω : ω ∈ S α <;> simp [hXdef, hω, clampUnit_apply]
      have hneg : (fun ω => -(S α).indicator (fun _ => (1 : ℝ)) ω) =
          fun ω => (S α)ᶜ.indicator (fun _ => (1 : ℝ)) ω + -1 := by
        funext ω
        by_cases hω : ω ∈ S α <;> simp [hω]
      have hb : IsBoundedMap ((S α)ᶜ.indicator fun _ => (1 : ℝ)) := ⟨1, fun ω => by
        by_cases h : ω ∈ S α <;> simp [h]⟩
      rw [hf, innerExp, hneg, outerExp_add_const hb, outerExp_indicator, outerExp_indicator]
      have hS1 : ν (S α) = 1 := by
        refine le_antisymm prob_le_one ?_
        calc (1 : ℝ≥0∞) = ν B := by
              rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.2 hBI, hB1]
          _ ≤ ν (S α ∪ ↑α) := measure_mono fun x hx => by
              by_cases hxα : x ∈ (↑α : Set ℝ)
              · exact Or.inr hxα
              · exact Or.inl ⟨hxα, hx⟩
          _ ≤ ν (S α) + ν ↑α := measure_union_le _ _
          _ = ν (S α) := by rw [hnull, add_zero]
      have hSc : volume (Icc (0 : ℝ) 1 \ B) ≤ ν (S α)ᶜ := by
        rw [Measure.restrict_apply' measurableSet_Icc]
        exact measure_mono fun x hx => ⟨fun h => hx.2 h.2, hx.1⟩
      rw [hS1, ENNReal.toReal_one]
      have := ENNReal.toReal_mono (measure_ne_top _ _) hSc
      linarith
    have hlim := h clampUnit
    have := ge_of_tendsto' hlim hge
    linarith

end NonMeasurable

end EmpiricalProcess
