/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Weak.WeakConvergence

/-!
# Almost sure convergence and asymptotic measurability (Problem 1.9.1)

van der Vaart and Wellner (2023), Problem 1.9.1 (p. 56). On one probability space, for maps
`Xₙ, X : Ω → D` into a (pseudo)metric space with `X` Borel measurable and separable, the
following are equivalent:
(i) `Xₙ →as X` and `d(Xₙ, X)` is asymptotically measurable;
(ii) `Xₙ →as X` and `Xₙ` is asymptotically measurable;
(iii) `Xₙ →as X` and `d(Xₙ, s)` is asymptotically measurable for all `s` in a set `S` with
`P(X ∈ closure S) = 1`;
and they imply (iv) `Xₙ →P* X`. If `Xₙ →as X` is replaced by `Xₙ →P X` (every subsequence has
a further subsequence converging almost surely), then (i)–(iv) are equivalent.

## Main declarations

* `exists_measurable_sandwich_seq`: measurable `Lₙ ≤ Tₙ ≤ Uₙ` with `E(Uₙ − Lₙ) → 0` when
  `E* Tₙ − E_* Tₙ → 0`.
* `tendstoOuterProb_of_tendstoAS_of_sandwich`: if `Zₙ →as Z` with `Z` measurable and
  measurable `Lₙ ≤ Zₙ ≤ Uₙ` with `Uₙ − Lₙ → 0` in probability, then `Zₙ →P* Z`. The proof uses
  that inner probabilities are continuous along decreasing sequences of sets whose
  intersection is null.
* `tendstoOuterProb_of_tendstoAS_of_asymptoticallyMeasurable`: the real-valued case, the key
  step: `Yₙ →as Y`, `Y` measurable and `Yₙ` asymptotically measurable imply `Yₙ →P* Y`.
* `TendstoAS.tendstoOuterProb_of_asymptoticallyMeasurable_dist`: (i) ⇒ (iv).
* `TendstoAS.tendstoOuterProb_of_asymptoticallyMeasurable_dist_points`: (iii) ⇒ (iv).
* `TendstoOuterProb.asymptoticallyMeasurable`: `Xα →P* X` with `X` Borel measurable implies
  asymptotic measurability (any filter); this gives (iv) ⇒ (i), (ii), (iii) (measurability of
  `X` is used only for (ii) and (iii)).
* `tfae_tendstoAS_asymptoticallyMeasurable`: **Problem 1.9.1**, (i) ⇔ (ii) ⇔ (iii) ⇔ (iv) under
  `Xₙ →as X`.
* `TendstoInProbSubseq`, `tfae_tendstoInProbSubseq_asymptoticallyMeasurable`: **Problem 1.9.1**,
  the "fancier formulation" with `Xₙ →P X`.

## Deviations

* Under `Xₙ →as X` the four statements are equivalent, not only (i)–(iii) with (iv) as a
  consequence: (iv) implies each of the asymptotic measurability conditions.
* (i) ⇒ (iv) needs neither measurability nor separability of `X`
  (`TendstoAS.tendstoOuterProb_of_asymptoticallyMeasurable_dist`); separability is used only in
  (iii) ⇒ (iv) and measurability only in (iii) ⇒ (iv) and (iv) ⇒ (ii), (iii).
* `P(X ∈ closure S) = 1` is written `X ∈ closure S` almost surely (`P*(X ∉ closure S) = 0`).
  "Separable" is `P(X ∈ T) = 1` for a separable set `T` (in the same sense).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

section Real

/-- **Measurable sandwiches** (§1.2, p. 6), on one probability space: if bounded maps `Tₙ`
satisfy `E* Tₙ − E_* Tₙ → 0`, there are measurable integrable `Lₙ ≤ Tₙ ≤ Uₙ` with
`E(Uₙ − Lₙ) → 0` (near-optimal measurable majorants of `Tₙ` and `−Tₙ`). This is the
single-space case of `exists_measurable_sandwich_of_tendsto_outerExp_sub_innerExp`
(`Statistics.LocalMinimaxAsymptotic`), restated here to avoid importing that module. -/
theorem exists_measurable_sandwich_seq {T : ℕ → Ω → ℝ} (hT : ∀ n, IsBoundedMap (T n))
    (hlim : Tendsto (fun n => outerExp μ (T n) - innerExp μ (T n)) atTop (𝓝 0)) :
    ∃ L U : ℕ → Ω → ℝ, (∀ n, Measurable (L n)) ∧ (∀ n, Measurable (U n)) ∧
      (∀ n, Integrable (L n) μ) ∧ (∀ n, Integrable (U n) μ) ∧
      (∀ n x, L n x ≤ T n x) ∧ (∀ n x, T n x ≤ U n x) ∧
      Tendsto (fun n => ∫ x, (U n x - L n x) ∂μ) atTop (𝓝 0) := by
  have hmaj : ∀ (n : ℕ) (S : Ω → ℝ), IsBoundedMap S → ∃ U : Ω → ℝ, Measurable U ∧
      Integrable U μ ∧ S ≤ U ∧ ∫ x, U x ∂μ < outerExp μ S + 1 / ((n : ℝ) + 1) := by
    intro n S hS
    obtain ⟨M, hM⟩ := hS.le
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨U, ⟨hU, hUi, hSU⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (majorants_nonempty (μ := μ) hM)
        (lt_add_of_pos_right (outerExp μ S) hpos)
    exact ⟨U, hU, hUi, hSU, hlt⟩
  choose U hU hUi hTU hUlt using fun n => hmaj n (T n) (hT n)
  choose V hV hVi hTV hVlt using fun n => hmaj n (fun x => -T n x) (hT n).neg
  refine ⟨fun n x => -V n x, U, fun n => (hV n).neg, hU, fun n => (hVi n).neg, hUi,
    fun n x => neg_le.1 (hTV n x), fun n x => hTU n x, ?_⟩
  have hint : ∀ n, ∫ x, (U n x - -V n x) ∂μ = ∫ x, U n x ∂μ + ∫ x, V n x ∂μ := by
    intro n
    simp only [sub_neg_eq_add]
    exact integral_add (hUi n) (hVi n)
  have hup : ∀ n, ∫ x, (U n x - -V n x) ∂μ ≤
      (outerExp μ (T n) - innerExp μ (T n)) + 2 / ((n : ℝ) + 1) := by
    intro n
    rw [hint n, innerExp]
    have h1 := hUlt n
    have h2 := hVlt n
    have : (2 : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    linarith
  have hlow : ∀ n, 0 ≤ ∫ x, (U n x - -V n x) ∂μ := fun n =>
    integral_nonneg fun x => by
      have h1 := hTU n x
      have h2 := hTV n x
      simp only [Pi.zero_apply] at h1 h2 ⊢
      linarith
  have h2 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    simp only [mul_zero] at this
    exact this.congr fun n => by rw [mul_one_div]
  have := hlim.add h2
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this hlow hup

/-- Markov's inequality in the form `P(g > ε) ≤ E g / ε` for a nonnegative integrable `g`. -/
theorem measure_lt_le_ofReal_integral_div {g : Ω → ℝ} (hg0 : ∀ ω, 0 ≤ g ω)
    (hgi : Integrable g μ) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε < g ω} ≤ ENNReal.ofReal ((∫ ω, g ω ∂μ) / ε) := by
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hg0) hgi ε
  calc μ {ω | ε < g ω} ≤ μ {ω | ε ≤ g ω} :=
        measure_mono fun ω (hω : ε < g ω) => (le_of_lt hω : ε ≤ g ω)
    _ = ENNReal.ofReal (μ.real {ω | ε ≤ g ω}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((∫ ω, g ω ∂μ) / ε) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hε, mul_comm]
        exact h

/-- If `Zₙ →as Z` with `Z` measurable, and measurable `Lₙ ≤ Zₙ ≤ Uₙ` satisfy `Uₙ − Lₙ → 0` in
probability, then `Zₙ →P* Z`. The measurable sets `Eₙ` on which `Uₙ` or `Lₙ` is far from `Z`
while `Uₙ − Lₙ` is small lie inside `{|Zₙ − Z| > ε/2}`; the sets `⋃_{m ≥ n} E_m` decrease to a
subset of the null set where `Zₙ ↛ Z`, so `P(Eₙ) → 0`. -/
theorem tendstoOuterProb_of_tendstoAS_of_sandwich {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZ₀ : Measurable Z₀) (has : TendstoAS μ Z atTop Z₀) {L U : ℕ → Ω → ℝ}
    (hL : ∀ n, Measurable (L n)) (hU : ∀ n, Measurable (U n)) (hLZ : ∀ n ω, L n ω ≤ Z n ω)
    (hZU : ∀ n ω, Z n ω ≤ U n ω)
    (hgap : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < U n ω - L n ω}) atTop (𝓝 0)) :
    TendstoOuterProb μ Z atTop Z₀ := by
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  set E : ℕ → Set Ω := fun n => ({ω | ε < |U n ω - Z₀ ω|} ∪ {ω | ε < |L n ω - Z₀ ω|}) ∩
    {ω | U n ω - L n ω ≤ ε / 2} with hEdef
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    ((measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hU n).sub hZ₀))).union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hL n).sub hZ₀)))).inter
      (measurableSet_le ((hU n).sub (hL n)) measurable_const)
  have hEsub : ∀ n ω, ω ∈ E n → ε / 2 < |Z n ω - Z₀ ω| := by
    intro n ω ⟨h1, h2⟩
    have hl := hLZ n ω
    have hu := hZU n ω
    simp only [mem_ofPred_eq] at h2
    rw [lt_abs]
    rcases h1 with h1 | h1 <;> simp only [mem_ofPred_eq] at h1 <;> rcases lt_abs.1 h1 with h | h
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  set E' : ℕ → Set Ω := fun n => ⋃ m ≥ n, E m with hE'def
  have hE'm : ∀ n, MeasurableSet (E' n) := fun n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hEm m
  have hanti : Antitone E' := fun n n' hnn' ω hω => by
    obtain ⟨m, hm, hωm⟩ := mem_iUnion₂.1 hω
    exact mem_iUnion₂.2 ⟨m, hnn'.trans hm, hωm⟩
  have hzero : μ (⋂ n, E' n) = 0 := by
    have has' : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Z₀ ω)) := has
    rw [ae_iff] at has'
    refine measure_mono_null ?_ has'
    intro ω hω hlim
    have hev := (Metric.tendsto_atTop.1 hlim) (ε / 2) hδ
    obtain ⟨N, hN⟩ := hev
    obtain ⟨m, hm, hωm⟩ := mem_iUnion₂.1 (mem_iInter.1 hω N)
    have h1 := hEsub m ω hωm
    have h2 := hN m hm
    rw [Real.dist_eq] at h2
    linarith
  have hE' : Tendsto (fun n => μ (E' n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hE'm n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hzero] at this
  have hE : Tendsto (fun n => μ (E n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE' (fun _ => zero_le)
      fun n => measure_mono fun ω hω => mem_iUnion₂.2 ⟨n, le_rfl, hω⟩
  have hsum := hE.add (hgap (ε / 2) hδ)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  change ε < dist (Z n ω) (Z₀ ω) at hω
  rw [Real.dist_eq] at hω
  have hl := hLZ n ω
  have hu := hZU n ω
  by_cases hg : U n ω - L n ω ≤ ε / 2
  · refine Or.inl ⟨?_, hg⟩
    rcases lt_abs.1 hω with h | h
    · exact Or.inl (show ε < |U n ω - Z₀ ω| from lt_abs.2 (Or.inl (by linarith)))
    · exact Or.inr (show ε < |L n ω - Z₀ ω| from lt_abs.2 (Or.inr (by linarith)))
  · exact Or.inr (not_le.1 hg)

/-- The clamp `x ↦ −k ∨ (x ∧ k)` to `[−k, k]` as a bounded continuous function. -/
private noncomputable def clampNat (k : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => max (-(k : ℝ)) (min x k), by fun_prop⟩ (2 * k)
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : -(k : ℝ) ≤ max (-(k : ℝ)) (min x k) := le_max_left _ _
      have h2 : max (-(k : ℝ)) (min x k) ≤ k := max_le (by linarith) (min_le_right _ _)
      have h3 : -(k : ℝ) ≤ max (-(k : ℝ)) (min y k) := le_max_left _ _
      have h4 : max (-(k : ℝ)) (min y k) ≤ k := max_le (by linarith) (min_le_right _ _)
      rw [abs_le]
      constructor <;> linarith

private theorem clampNat_apply (k : ℕ) (x : ℝ) : clampNat k x = max (-(k : ℝ)) (min x k) := rfl

/-- **The real-valued case of Problem 1.9.1** (p. 56): if `Yₙ →as Y` with `Y` measurable and
`Yₙ` is asymptotically measurable, then `Yₙ →P* Y`. The clamped maps `−k ∨ (Yₙ ∧ k)` have
measurable sandwiches with `E(Uₙ − Lₙ) → 0` (asymptotic measurability), hence converge in outer
probability (`tendstoOuterProb_of_tendstoAS_of_sandwich`); `P(|Y| > k − 2ε) → 0` as
`k → ∞`. -/
theorem tendstoOuterProb_of_tendstoAS_of_asymptoticallyMeasurable {Y : ℕ → Ω → ℝ}
    {Y₀ : Ω → ℝ} (hY₀ : Measurable Y₀) (has : TendstoAS μ Y atTop Y₀)
    (ham : AsymptoticallyMeasurable (fun _ : ℕ => μ) Y atTop) : TendstoOuterProb μ Y atTop Y₀ := by
  have hclamp : ∀ k : ℕ, TendstoOuterProb μ (fun n ω => clampNat k (Y n ω)) atTop
      (fun ω => clampNat k (Y₀ ω)) := by
    intro k
    obtain ⟨L, U, hL, hU, hLi, hUi, hLT, hTU, hint⟩ :=
      exists_measurable_sandwich_seq (μ := μ) (T := fun n ω => clampNat k (Y n ω))
        (fun n => isBoundedMap_comp _ _) (ham (clampNat k))
    refine tendstoOuterProb_of_tendstoAS_of_sandwich ((clampNat k).continuous.measurable.comp hY₀)
      ?_ hL hU hLT hTU fun ε hε => ?_
    · filter_upwards [has] with ω hω
      exact ((clampNat k).continuous.tendsto _).comp hω
    · have hg0 : ∀ n ω, 0 ≤ U n ω - L n ω := fun n ω => by
        have := hLT n ω; have := hTU n ω; linarith
      have hb : Tendsto (fun n => ENNReal.ofReal ((∫ ω, (U n ω - L n ω) ∂μ) / ε)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (hint.div_const ε)
        rwa [zero_div, ENNReal.ofReal_zero] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
        fun n => measure_lt_le_ofReal_integral_div (hg0 n) ((hUi n).sub (hLi n)) hε
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have htail : Tendsto (fun k : ℕ => μ {ω | (k : ℝ) < |Y₀ ω| + 2 * ε}) atTop (𝓝 0) := by
    have hm : ∀ k : ℕ, MeasurableSet {ω | (k : ℝ) < |Y₀ ω| + 2 * ε} := fun k =>
      measurableSet_lt measurable_const ((continuous_abs.measurable.comp hY₀).add_const _)
    have hanti : Antitone fun k : ℕ => {ω | (k : ℝ) < |Y₀ ω| + 2 * ε} :=
      fun a b hab ω hω => lt_of_le_of_lt (show (a : ℝ) ≤ b by exact_mod_cast hab)
        (show (b : ℝ) < |Y₀ ω| + 2 * ε from hω)
    have hempty : (⋂ k : ℕ, {ω | (k : ℝ) < |Y₀ ω| + 2 * ε}) = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (|Y₀ ω| + 2 * ε)
      exact absurd (mem_iInter.1 hω k) (not_lt.2 hk)
    have := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hm k).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hempty, measure_empty] at this
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 htail) (η / 2) hη2).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hclamp k ε hε)) (η / 2) hη2] with n hn
  calc μ {ω | ε < dist (Y n ω) (Y₀ ω)}
      ≤ μ ({ω | (k : ℝ) < |Y₀ ω| + 2 * ε} ∪
          {ω | ε < dist (clampNat k (Y n ω)) (clampNat k (Y₀ ω))}) := by
        refine measure_mono ?_
        intro ω hω
        change ε < dist (Y n ω) (Y₀ ω) at hω
        by_cases ht : (k : ℝ) < |Y₀ ω| + 2 * ε
        · exact Or.inl ht
        · right
          push Not at ht
          simp only [mem_ofPred_eq, clampNat_apply, Real.dist_eq] at hω ⊢
          have hab := abs_le.1 (show |Y₀ ω| ≤ k by linarith)
          have hc0 : max (-(k : ℝ)) (min (Y₀ ω) k) = Y₀ ω := by
            rw [min_eq_left hab.2, max_eq_right hab.1]
          rw [hc0]
          have h2 := abs_le.1 (show |Y₀ ω| ≤ k - 2 * ε by linarith)
          rcases lt_abs.1 hω with h | h
          · refine lt_abs.2 (Or.inl ?_)
            have : Y₀ ω + ε < min (Y n ω) k := lt_min (by linarith) (by linarith)
            linarith [le_max_right (-(k : ℝ)) (min (Y n ω) k)]
          · refine lt_abs.2 (Or.inr ?_)
            have : max (-(k : ℝ)) (min (Y n ω) k) < Y₀ ω - ε :=
              max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
            linarith
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add hk hn)
    _ = η := ENNReal.add_halves η

end Real

section Metric

variable {D : Type*} [PseudoMetricSpace D] {X : ℕ → Ω → D} {X₀ : Ω → D}

/-- **Problem 1.9.1, (i) ⇒ (iv)** (p. 56): `Xₙ →as X` and asymptotic measurability of
`d(Xₙ, X)` imply `Xₙ →P* X`. Neither measurability nor separability of `X` is needed. -/
theorem TendstoAS.tendstoOuterProb_of_asymptoticallyMeasurable_dist (has : TendstoAS μ X atTop X₀)
    (ham : AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) (X₀ ω)) atTop) :
    TendstoOuterProb μ X atTop X₀ := by
  have has' : TendstoAS μ (fun n ω => dist (X n ω) (X₀ ω)) atTop (fun _ => 0) := by
    filter_upwards [has] with ω hω
    exact tendsto_iff_dist_tendsto_zero.1 hω
  intro ε hε
  have := tendstoOuterProb_of_tendstoAS_of_asymptoticallyMeasurable measurable_const has' ham ε hε
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using this

/-- For a separable `T` and any `S` there is a countable `c ⊆ S` whose closure contains
`closure S ∩ T`: points of `S` within `1/(k + 1)` of a countable dense subset of
`closure S ∩ T`. -/
theorem exists_countable_subset_closure_inter_subset_closure {S T : Set D}
    (hT : TopologicalSpace.IsSeparable T) :
    ∃ c ⊆ S, c.Countable ∧ closure S ∩ T ⊆ closure c := by
  obtain ⟨d, hdA, hdc, hAd⟩ :=
    (hT.mono (inter_subset_right (s := closure S))).exists_countable_dense_subset
  have hpick : ∀ (y : d) (k : ℕ), ∃ s ∈ S, dist (y : D) s < 1 / ((k : ℝ) + 1) := fun y k =>
    Metric.mem_closure_iff.1 (hdA y.2).1 _ Nat.one_div_pos_of_nat
  choose f hfS hf using hpick
  have : Countable d := hdc.to_subtype
  refine ⟨range fun p : d × ℕ => f p.1 p.2, ?_, countable_range _, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hfS p.1 p.2
  · refine hAd.trans (closure_minimal (fun y hy => ?_) isClosed_closure)
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨_, ⟨(⟨y, hy⟩, k), rfl⟩, (hf ⟨y, hy⟩ k).trans hk⟩

variable [MeasurableSpace D] [OpensMeasurableSpace D]

/-- **Problem 1.9.1, (iii) ⇒ (iv)** (p. 56): if `X` is Borel measurable and separable
(`X ∈ T` almost surely, `T` separable), `Xₙ →as X`, and `d(Xₙ, s)` is asymptotically
measurable for every `s` in a set `S` with `X ∈ closure S` almost surely, then `Xₙ →P* X`.
Each `d(Xₙ, s) →P* d(X, s)` by the real case; finitely many balls `B(s_k, ε/3)` centered in a
countable `c ⊆ S` whose closure contains `closure S ∩ T` carry `X` up to probability `η`. -/
theorem TendstoAS.tendstoOuterProb_of_asymptoticallyMeasurable_dist_points (hX₀ : Measurable X₀)
    {T : Set D} (hT : TopologicalSpace.IsSeparable T) (hXT : ∀ᵐ ω ∂μ, X₀ ω ∈ T) {S : Set D}
    (hXS : ∀ᵐ ω ∂μ, X₀ ω ∈ closure S) (has : TendstoAS μ X atTop X₀)
    (ham : ∀ s ∈ S, AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) s)
      atTop) : TendstoOuterProb μ X atTop X₀ := by
  classical
  have hd : ∀ s ∈ S, TendstoOuterProb μ (fun n ω => dist (X n ω) s) atTop
      (fun ω => dist (X₀ ω) s) := fun s hs => by
    refine tendstoOuterProb_of_tendstoAS_of_asymptoticallyMeasurable
      ((continuous_id.dist continuous_const).measurable.comp hX₀) ?_ (ham s hs)
    filter_upwards [has] with ω hω
    exact ((continuous_id.dist continuous_const).tendsto _).comp hω
  have hST : ∀ᵐ ω ∂μ, X₀ ω ∈ closure S ∩ T := by
    filter_upwards [hXS, hXT] with ω h1 h2 using ⟨h1, h2⟩
  obtain ⟨c, hcS, hcc, hdense⟩ := exists_countable_subset_closure_inter_subset_closure (S := S) hT
  rcases c.eq_empty_or_nonempty with hc | hne
  · exfalso
    have hempty : closure S ∩ T = ∅ := by
      rw [hc, closure_empty] at hdense; exact subset_empty_iff.1 hdense
    rw [hempty] at hST
    have h0 := ae_iff.1 hST
    simp at h0
  obtain ⟨e, rfl⟩ := hcc.exists_eq_range hne
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hε3 : 0 < ε / 3 := by linarith
  set A : ℕ → Set D := fun K => ⋃ k ∈ Finset.range K, ball (e k) (ε / 3) with hAdef
  have htail : Tendsto (fun K => μ {ω | X₀ ω ∉ A K}) atTop (𝓝 0) := by
    have hm : ∀ K, MeasurableSet {ω | X₀ ω ∉ A K} := fun K =>
      (hX₀ (isOpen_biUnion fun k _ => isOpen_ball).measurableSet).compl
    have hanti : Antitone fun K => {ω | X₀ ω ∉ A K} := fun a b hab ω hω hωb => hω (by
      obtain ⟨k, hk, hωk⟩ := mem_iUnion₂.1 hωb
      exact mem_iUnion₂.2 ⟨k, hk, hωk⟩ |> fun h => by
        obtain ⟨k', hk', hωk'⟩ := mem_iUnion₂.1 h
        exact mem_iUnion₂.2 ⟨k', Finset.mem_range.2
          (lt_of_lt_of_le (Finset.mem_range.1 hk') (by simpa using hab)), hωk'⟩)
    have hnull : μ (⋂ K, {ω | X₀ ω ∉ A K}) = 0 := by
      rw [ae_iff] at hST
      refine measure_mono_null ?_ hST
      intro ω hω hmem
      obtain ⟨y, ⟨k, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (hdense hmem) (ε / 3) hε3
      refine mem_iInter.1 hω (k + 1) (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k),
        ?_⟩)
      rw [mem_ball]
      exact hy
    have := tendsto_measure_iInter_atTop (μ := μ) (fun K => (hm K).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hnull] at this
  obtain ⟨K, hK⟩ := ((ENNReal.tendsto_nhds_zero.1 htail) (η / 2) hη2).exists
  have hsum : Tendsto (fun n => ∑ k ∈ Finset.range K,
      μ {ω | ε / 3 < dist (dist (X n ω) (e k)) (dist (X₀ ω) (e k))}) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range K) fun k _ => hd (e k) (hcS ⟨k, rfl⟩) (ε / 3) hε3
    simpa using this
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum) (η / 2) hη2] with n hn
  calc μ {ω | ε < dist (X n ω) (X₀ ω)}
      ≤ μ ({ω | X₀ ω ∉ A K} ∪ ⋃ k ∈ Finset.range K,
          {ω | ε / 3 < dist (dist (X n ω) (e k)) (dist (X₀ ω) (e k))}) := by
        refine measure_mono ?_
        intro ω hω
        change ε < dist (X n ω) (X₀ ω) at hω
        by_cases hA : X₀ ω ∈ A K
        · right
          obtain ⟨k, hk, hωk⟩ := mem_iUnion₂.1 hA
          refine mem_iUnion₂.2 ⟨k, hk, ?_⟩
          by_contra hc
          simp only [mem_ofPred_eq, not_lt, Real.dist_eq] at hc
          rw [mem_ball] at hωk
          have h1 := dist_triangle (X n ω) (e k) (X₀ ω)
          have h2 := (abs_le.1 hc).2
          rw [dist_comm (e k)] at h1
          linarith
        · exact Or.inl hA
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans
        (add_le_add hK ((measure_biUnion_finset_le _ _).trans hn))
    _ = η := ENNReal.add_halves η

/-- **Lemma 1.10.2 (ii)** (p. 57) on one probability space, combined with **Lemma 1.3.8 (i)**:
if `Xα →P* X` with `X` Borel measurable, then `Xα` is asymptotically measurable (any filter). -/
theorem TendstoOuterProb.asymptoticallyMeasurable {ι : Type*} {l : Filter ι} {X : ι → Ω → D}
    (hX₀ : Measurable X₀) (h : TendstoOuterProb μ X l X₀) :
    AsymptoticallyMeasurable (fun _ : ι => μ) X l := by
  have : IsProbabilityMeasure (μ.map X₀) :=
    (Measure.isProbabilityMeasure_map_iff hX₀.aemeasurable).2 inferInstance
  refine (weakConv_of_distTendstoOuterProb (μ := fun _ : ι => μ) (Z := fun _ => X₀)
    (fun _ => hX₀) (fun _ => rfl) fun ε hε => ?_).asymptoticallyMeasurable
  exact (h ε hε).congr fun i => by simp only [dist_comm]

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
/-- `Xₙ →P* X` gives `d(Xₙ, X) →P* 0`, hence asymptotic measurability of `d(Xₙ, X)`. -/
theorem TendstoOuterProb.asymptoticallyMeasurable_dist (h : TendstoOuterProb μ X atTop X₀) :
    AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) (X₀ ω)) atTop := by
  have h' : TendstoOuterProb μ (fun n ω => dist (X n ω) (X₀ ω)) atTop (fun _ => (0 : ℝ)) :=
    fun ε hε => (h ε hε).congr fun n => by
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact h'.asymptoticallyMeasurable measurable_const

omit [IsProbabilityMeasure μ] [MeasurableSpace D] [OpensMeasurableSpace D] in
/-- Asymptotic measurability of `Xₙ` gives asymptotic measurability of every `d(Xₙ, s)`. -/
theorem AsymptoticallyMeasurable.dist_const
    (h : AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop) (s : D) :
    AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) s) atTop :=
  fun f => h (f.compContinuous ⟨fun x => dist x s, continuous_id.dist continuous_const⟩)

/-- **Problem 1.9.1** (p. 56): for `X` Borel measurable and separable and `Xₙ →as X`, the
statements (i) `d(Xₙ, X)` is asymptotically measurable, (ii) `Xₙ` is asymptotically
measurable, (iii) `d(Xₙ, s)` is asymptotically measurable for every `s` in a set `S` with
`X ∈ closure S` almost surely, and (iv) `Xₙ →P* X` are equivalent. (The book states
(i) ⇔ (ii) ⇔ (iii)
and that they imply (iv); the converse (iv) ⇒ (i)–(iii) holds as well.) -/
theorem tfae_tendstoAS_asymptoticallyMeasurable (hX₀ : Measurable X₀) {T : Set D}
    (hT : TopologicalSpace.IsSeparable T) (hXT : ∀ᵐ ω ∂μ, X₀ ω ∈ T)
    (has : TendstoAS μ X atTop X₀) :
    [AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) (X₀ ω)) atTop,
      AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop,
      ∃ S : Set D, (∀ᵐ ω ∂μ, X₀ ω ∈ closure S) ∧ ∀ s ∈ S,
        AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) s) atTop,
      TendstoOuterProb μ X atTop X₀].TFAE := by
  have h14 := has.tendstoOuterProb_of_asymptoticallyMeasurable_dist
  have h34 : (∃ S : Set D, (∀ᵐ ω ∂μ, X₀ ω ∈ closure S) ∧ ∀ s ∈ S,
      AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) s) atTop) →
      TendstoOuterProb μ X atTop X₀ := fun hS => by
    obtain ⟨S, hXS, ham⟩ := hS
    exact has.tendstoOuterProb_of_asymptoticallyMeasurable_dist_points hX₀ hT hXT hXS ham
  have h23 : AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop →
      ∃ S : Set D, (∀ᵐ ω ∂μ, X₀ ω ∈ closure S) ∧ ∀ s ∈ S,
        AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) s) atTop :=
    fun h => ⟨univ, Eventually.of_forall fun _ => subset_closure (mem_univ _),
      fun s _ => h.dist_const s⟩
  have h42 : TendstoOuterProb μ X atTop X₀ → AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop :=
    fun h => h.asymptoticallyMeasurable hX₀
  have h41 := TendstoOuterProb.asymptoticallyMeasurable_dist (μ := μ) (X := X) (X₀ := X₀)
  tfae_have 1 → 4 := h14
  tfae_have 3 → 4 := h34
  tfae_have 2 → 3 := h23
  tfae_have 4 → 2 := h42
  tfae_have 4 → 1 := h41
  tfae_finish

/-- Convergence "in probability" in the sense of Problem 1.9.1 (p. 56), different from
convergence in outer probability: every subsequence has a further subsequence converging almost
surely. -/
def TendstoInProbSubseq (μ : Measure Ω) (X : ℕ → Ω → D) (X₀ : Ω → D) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    TendstoAS μ (fun n => X (φ (ψ n))) atTop X₀

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
/-- `Xₙ →P* X` implies `Xₙ →P X` (Lemma 1.9.2 (ii)). -/
theorem TendstoOuterProb.tendstoInProbSubseq (h : TendstoOuterProb μ X atTop X₀) :
    TendstoInProbSubseq μ X X₀ := fun φ hφ => by
  obtain ⟨ψ, hψ, has⟩ := tendstoOuterProb_iff_subseq.1 h φ hφ
  exact ⟨ψ, hψ, has.tendstoAS⟩

omit [MeasurableSpace D] [OpensMeasurableSpace D] in
/-- The subsequence principle: if a property `P` holds along every subsequence of `Xₙ` and,
together with almost sure convergence, gives convergence in outer probability, then
`Xₙ →P X` and `P` give `Xₙ →P* X` (through Lemma 1.9.2 (ii)). -/
theorem TendstoInProbSubseq.tendstoOuterProb_of_forall_subseq (hX : TendstoInProbSubseq μ X X₀)
    (P : (ℕ → Ω → D) → Prop) (hP : ∀ φ : ℕ → ℕ, StrictMono φ → P (fun n => X (φ n)))
    (hPY : ∀ Y : ℕ → Ω → D, TendstoAS μ Y atTop X₀ → P Y → TendstoOuterProb μ Y atTop X₀) :
    TendstoOuterProb μ X atTop X₀ := by
  refine tendstoOuterProb_iff_subseq.2 fun φ hφ => ?_
  obtain ⟨ψ, hψ, hasψ⟩ := hX φ hφ
  have hp := hPY _ hasψ (hP _ (hφ.comp hψ))
  obtain ⟨ψ', hψ', has'⟩ := tendstoOuterProb_iff_subseq.1 hp id strictMono_id
  exact ⟨ψ ∘ ψ', hψ.comp hψ', has'⟩

/-- **Problem 1.9.1**, the "fancier formulation" (p. 56): for `X` Borel measurable and
separable, (i) `Xₙ →P X` and `d(Xₙ, X)` asymptotically measurable, (ii) `Xₙ →P X` and `Xₙ`
asymptotically measurable, (iii) `Xₙ →P X` and `d(Xₙ, s)` asymptotically measurable for all `s`
in a set `S` with `X ∈ closure S` almost surely, and (iv) `Xₙ →P* X` are equivalent; here
`Xₙ →P X`
means that every subsequence has a further subsequence with `Xₙ →as X`. -/
theorem tfae_tendstoInProbSubseq_asymptoticallyMeasurable (hX₀ : Measurable X₀) {T : Set D}
    (hT : TopologicalSpace.IsSeparable T) (hXT : ∀ᵐ ω ∂μ, X₀ ω ∈ T) :
    [TendstoInProbSubseq μ X X₀ ∧
        AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) (X₀ ω)) atTop,
      TendstoInProbSubseq μ X X₀ ∧ AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop,
      TendstoInProbSubseq μ X X₀ ∧ ∃ S : Set D, (∀ᵐ ω ∂μ, X₀ ω ∈ closure S) ∧ ∀ s ∈ S,
        AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) s) atTop,
      TendstoOuterProb μ X atTop X₀].TFAE := by
  have h14 : TendstoInProbSubseq μ X X₀ ∧
      AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) (X₀ ω)) atTop →
      TendstoOuterProb μ X atTop X₀ := fun h =>
    h.1.tendstoOuterProb_of_forall_subseq
      (fun Y => AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (Y n ω) (X₀ ω)) atTop)
      (fun φ hφ f => (h.2 f).comp hφ.tendsto_atTop)
      (fun Y hY hYam => hY.tendstoOuterProb_of_asymptoticallyMeasurable_dist hYam)
  have h34 : (TendstoInProbSubseq μ X X₀ ∧ ∃ S : Set D, (∀ᵐ ω ∂μ, X₀ ω ∈ closure S) ∧ ∀ s ∈ S,
      AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) s) atTop) →
      TendstoOuterProb μ X atTop X₀ := fun h => by
    obtain ⟨hX, S, hXS, ham⟩ := h
    exact hX.tendstoOuterProb_of_forall_subseq
      (fun Y => ∀ s ∈ S, AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (Y n ω) s)
        atTop)
      (fun φ hφ s hs f => (ham s hs f).comp hφ.tendsto_atTop)
      (fun Y hY hYam => hY.tendstoOuterProb_of_asymptoticallyMeasurable_dist_points hX₀ hT hXT
        hXS hYam)
  have h23 : TendstoInProbSubseq μ X X₀ ∧ AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop →
      TendstoInProbSubseq μ X X₀ ∧ ∃ S : Set D, (∀ᵐ ω ∂μ, X₀ ω ∈ closure S) ∧ ∀ s ∈ S,
        AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) s) atTop :=
    fun h => ⟨h.1, univ, Eventually.of_forall fun _ => subset_closure (mem_univ _),
      fun s _ => h.2.dist_const s⟩
  have h42 : TendstoOuterProb μ X atTop X₀ →
      TendstoInProbSubseq μ X X₀ ∧ AsymptoticallyMeasurable (fun _ : ℕ => μ) X atTop :=
    fun h => ⟨h.tendstoInProbSubseq, h.asymptoticallyMeasurable hX₀⟩
  have h41 : TendstoOuterProb μ X atTop X₀ → TendstoInProbSubseq μ X X₀ ∧
      AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun n ω => dist (X n ω) (X₀ ω)) atTop :=
    fun h => ⟨h.tendstoInProbSubseq, h.asymptoticallyMeasurable_dist⟩
  tfae_have 1 → 4 := h14
  tfae_have 3 → 4 := h34
  tfae_have 2 → 3 := h23
  tfae_have 4 → 2 := h42
  tfae_have 4 → 1 := h41
  tfae_finish

/-- Non-vacuity of `tfae_tendstoAS_asymptoticallyMeasurable`: for a measurable real-valued `Y`,
the constant sequence `Yₙ = Y` satisfies the hypotheses (with `T = ℝ`), and (i) gives (iv).
A non-measurable sequence satisfying (ii) and (iv) but not `Xₙ →as* X` is that of
Problem 1.10.3 (iii) (`exists_tendsto_asymptoticallyMeasurable_and_not_tendstoOuterAS`). -/
example {Y : Ω → ℝ} (hY : Measurable Y) : TendstoOuterProb μ (fun _ : ℕ => Y) atTop Y := by
  have has : TendstoAS μ (fun _ : ℕ => Y) atTop Y :=
    Eventually.of_forall fun _ => tendsto_const_nhds
  have ham : AsymptoticallyMeasurable (fun _ : ℕ => μ) (fun _ : ℕ => Y) atTop := fun f => by
    simp only [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp hY),
      innerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp hY), sub_self,
      tendsto_const_nhds]
  have hsep : TopologicalSpace.IsSeparable (univ : Set ℝ) :=
    TopologicalSpace.isSeparable_univ_iff.2 inferInstance
  exact ((tfae_tendstoAS_asymptoticallyMeasurable hY hsep
    (Eventually.of_forall fun _ => mem_univ _) has).out 2 4).1 ham

end Metric

end EmpiricalProcess
