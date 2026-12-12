/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.OuterConvergence
import EmpiricalProcess.Weak.WeakConvergence

/-!
# Theorem 1.9.6 (iv) ⇒ (i)

van der Vaart and Wellner (2023), Theorem 1.9.6 (p. 55, proof pp. 55–56): for a Borel measurable
and separable `X`, if `Xn →as X` and `d(Xn, s)` is strongly asymptotically measurable for every
`s` in a set `S` with `P(X ∈ S) = 1`, then `Xn →as* X`. With the implications
(i) ⇒ (iii) ⇒ (iv) of `EmpiricalProcess.Weak.OuterConvergence`, this closes the cycle of
Theorem 1.9.6.

## Main declarations

* `tendstoOuterAS_of_cover_sub_minorant`: for uniformly bounded real maps `Yn` and a measurable
  real `Y`, `Yn →as Y` and `Yn* − Yn_* →as 0` give `Yn →as* Y` (the step "combination yields
  `|fⱼ(Xn) − fⱼ(X)|* →as 0`" of the proof).
* **Theorem 1.9.6, (iv) ⇒ (i)**: `tendstoOuterAS_of_tendstoAS_of_dist`; and the full cycle
  (i) ⇔ (iv) for the hypotheses of the theorem: `tendstoOuterAS_iff_tendstoAS_and_dist`.

## Deviations from the book

* Separability of `X` is `X ∈ T` almost surely for a separable `T`, and `P(X ∈ S) = 1` is
  `X ∈ S` almost surely; neither set need be measurable.
* The book "assumes without loss of generality that `S` is countable and `D` complete", builds a
  semimetric `e` from the functions `x ↦ (1 − m d(x, s))⁺`, and takes a compact `K` with
  `P(X ∈ K) ≥ 1 − ε`. Here `S` is replaced by a countable `S₀ ⊆ S` with `X ∈ closure S₀`
  almost surely (a countable `S` itself cannot carry a diffuse `X`), and `D` need not be
  complete: a totally bounded `K` (pre-tightness, Lemma 1.3.2) suffices, and only the functions
  `x ↦ (1 − d(x, s))⁺`, `s ∈ S₀`, are used (the parameter `m` is not needed at scales `< 1`).
  The semimetric `e` is not formed; uniform convergence of `d(Xn, X)` on the good set is proved
  from finitely many centres at each scale.
* Almost uniform convergence on the sets `Aⱼ` comes from the library's Egorov theorem for
  `→as*` (Lemma 1.9.2 (iii)), not from Mathlib's Egorov theorem.
* The "in particular" clause (ball measurable `Xn` and `X`) is not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For uniformly bounded real maps `Yn` and a measurable real `Y`: if `Yn →as Y` and
`Yn* − Yn_* →as 0` (extended-real covers), then `Yn →as* Y` (proof of Theorem 1.9.6
(iv) ⇒ (i), p. 56). -/
theorem tendstoOuterAS_of_cover_sub_minorant [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ}
    {Y₀ : Ω → ℝ} (hY₀ : Measurable Y₀) {C : ℝ} (hC : ∀ n ω, |Y n ω| ≤ C)
    (h1 : TendstoAS μ Y atTop Y₀)
    (h2 : ∀ᵐ ω ∂μ, Tendsto (fun n => erealCover μ (fun ω => (Y n ω : EReal)) ω -
      erealMinorant μ (fun ω => (Y n ω : EReal)) ω) atTop (𝓝 0)) :
    TendstoOuterAS μ Y atTop Y₀ := by
  rw [tendstoOuterAS_iff_ae_tendsto]
  set cv : ℕ → Ω → EReal := fun n => erealCover μ (fun ω => (Y n ω : EReal)) with hcv
  set mn : ℕ → Ω → EReal := fun n => erealMinorant μ (fun ω => (Y n ω : EReal)) with hmn
  have hcvC : ∀ n, ∀ᵐ ω ∂μ, cv n ω ≤ (C : EReal) := fun n =>
    erealCover_ae_le measurable_const (Eventually.of_forall fun ω =>
      EReal.coe_le_coe_iff.2 ((le_abs_self _).trans (hC n ω)))
  have hmnC : ∀ n, ∀ᵐ ω ∂μ, ((-C : ℝ) : EReal) ≤ mn n ω := fun n =>
    ae_le_erealMinorant measurable_const (Eventually.of_forall fun ω =>
      EReal.coe_le_coe_iff.2 (neg_le_of_abs_le (hC n ω)))
  set c : ℕ → Ω → ℝ := fun n ω => (cv n ω).toReal with hc
  set m : ℕ → Ω → ℝ := fun n ω => (mn n ω).toReal with hm
  have hcm : ∀ n, Measurable (c n) := fun n =>
    measurable_ereal_toReal.comp (measurable_erealCover _ _)
  have hmm : ∀ n, Measurable (m n) := fun n =>
    measurable_ereal_toReal.comp (measurable_erealMinorant _ _)
  have hfin : ∀ n, ∀ᵐ ω ∂μ, (c n ω : EReal) = cv n ω ∧ (m n ω : EReal) = mn n ω := by
    intro n
    filter_upwards [hcvC n, hmnC n] with ω h1 h2
    have hlo : ((-C : ℝ) : EReal) ≤ cv n ω := h2.trans (erealMinorant_le_erealCover _ _ _)
    have hhi : mn n ω ≤ (C : EReal) := (erealMinorant_le_erealCover _ _ _).trans h1
    exact ⟨EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h1)
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo),
      EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi)
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2)⟩
  have hbd : ∀ n, ∀ᵐ ω ∂μ, m n ω ≤ Y n ω ∧ Y n ω ≤ c n ω := by
    intro n
    filter_upwards [hfin n] with ω hω
    refine ⟨EReal.coe_le_coe_iff.1 ?_, EReal.coe_le_coe_iff.1 ?_⟩
    · rw [hω.2]; exact erealMinorant_le μ _ ω
    · rw [hω.1]; exact le_erealCover μ (fun ω => (Y n ω : EReal)) ω
  -- the measurable majorants `(max (c − Y₀) (Y₀ − m))⁺`
  set U : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (max (c n ω - Y₀ ω) (Y₀ ω - m n ω))
    with hU
  have hUm : ∀ n, Measurable (U n) := fun n =>
    ENNReal.measurable_ofReal.comp (((hcm n).sub hY₀).max (hY₀.sub (hmm n)))
  have hcov : ∀ n, measurableCover μ (fun ω => edist (Y n ω) (Y₀ ω)) ≤ᵐ[μ] U n := by
    intro n
    refine measurableCover_ae_le (hUm n) ?_
    filter_upwards [hbd n] with ω hω
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
    · have := le_max_right (c n ω - Y₀ ω) (Y₀ ω - m n ω)
      linarith [hω.1]
    · have := le_max_left (c n ω - Y₀ ω) (Y₀ ω - m n ω)
      linarith [hω.2]
  filter_upwards [ae_all_iff.2 hcov, ae_all_iff.2 hfin, ae_all_iff.2 hbd, h1, h2]
    with ω hcovω hfinω hbdω h1ω h2ω
  -- `c − m → 0`
  have hcm0 : Tendsto (fun n => c n ω - m n ω) atTop (𝓝 0) := by
    have : Tendsto (fun n => ((c n ω - m n ω : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) := by
      rw [EReal.coe_zero]
      refine h2ω.congr fun n => ?_
      rw [EReal.coe_sub, (hfinω n).1, (hfinω n).2]
    exact EReal.tendsto_coe.1 this
  have hY : Tendsto (fun n => Y n ω - Y₀ ω) atTop (𝓝 0) := by
    have := (h1ω.sub_const (Y₀ ω))
    rwa [sub_self] at this
  have hc0 : Tendsto (fun n => c n ω - Y₀ ω) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hY (by simpa using hcm0.add hY)
      (fun n => by linarith [(hbdω n).2]) fun n => by
        show c n ω - Y₀ ω ≤ c n ω - m n ω + (Y n ω - Y₀ ω)
        linarith [(hbdω n).1]
  have hm0 : Tendsto (fun n => Y₀ ω - m n ω) atTop (𝓝 0) := by
    have hY' : Tendsto (fun n => Y₀ ω - Y n ω) atTop (𝓝 0) := by
      simpa using hY.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hY' (by simpa using hY'.add hcm0)
      (fun n => by linarith [(hbdω n).1]) fun n => by
        show Y₀ ω - m n ω ≤ Y₀ ω - Y n ω + (c n ω - m n ω)
        linarith [(hbdω n).2]
  have hU0 : Tendsto (fun n => U n ω) atTop (𝓝 0) := by
    have := (hc0.max hm0)
    rw [max_self] at this
    have h' := ENNReal.tendsto_ofReal this
    rw [ENNReal.ofReal_zero] at h'
    exact h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU0 (fun _ => zero_le)
    hcovω

/-- The bounded continuous function `t ↦ max 0 (min 1 (1 − t))`, equal to `(1 − t)⁺` for
`t ≥ 0`. -/
noncomputable def tentOne : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun t => max 0 (min 1 (1 - t)), by fun_prop⟩ 1
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;>
        linarith [le_max_left (0 : ℝ) (min 1 (1 - x)), le_max_left (0 : ℝ) (min 1 (1 - y)),
          max_le (zero_le_one' ℝ) (min_le_left 1 (1 - x)),
          max_le (zero_le_one' ℝ) (min_le_left 1 (1 - y))]

theorem tentOne_apply (t : ℝ) : tentOne t = max 0 (min 1 (1 - t)) := rfl

variable {D : Type*} [PseudoMetricSpace D]

/-- **Theorem 1.9.6, (iv) ⇒ (i)** (p. 55; proof pp. 55–56): let `X` be Borel measurable and
separable (`X ∈ T` almost surely for a separable `T`). If `Xn →as X` and `d(Xn, s)` is strongly
asymptotically measurable for every `s` in a set `S` with `X ∈ S` almost surely, then
`Xn →as* X`. -/
theorem tendstoOuterAS_of_tendstoAS_of_dist [MeasurableSpace D] [OpensMeasurableSpace D]
    [IsProbabilityMeasure μ] {X : ℕ → Ω → D} {X₀ : Ω → D} (hX₀ : Measurable X₀) {T : Set D}
    (hT : TopologicalSpace.IsSeparable T) (hX₀T : ∀ᵐ ω ∂μ, X₀ ω ∈ T) {S : Set D}
    (hX₀S : ∀ᵐ ω ∂μ, X₀ ω ∈ S) (h : TendstoAS μ X atTop X₀)
    (hd : ∀ s ∈ S, StronglyAsymptoticallyMeasurable μ (fun n ω => dist (X n ω) s)) :
    TendstoOuterAS μ X atTop X₀ := by
  -- a countable `S₀ ⊆ S` with `X ∈ closure S₀` almost surely
  obtain ⟨S₀, hS₀S, hS₀c, hS₀d⟩ := (hT.mono inter_subset_right :
    TopologicalSpace.IsSeparable (S ∩ T)).exists_countable_dense_subset
  have hX₀S₀ : ∀ᵐ ω ∂μ, X₀ ω ∈ closure S₀ := by
    filter_upwards [hX₀S, hX₀T] with ω h1 h2
    exact hS₀d ⟨h1, h2⟩
  have hne : S₀.Nonempty := by
    obtain ⟨ω, hω⟩ := hX₀S₀.exists
    by_contra hS
    rw [not_nonempty_iff_eq_empty] at hS
    simp [hS] at hω
  obtain ⟨s, rfl⟩ := hS₀c.exists_eq_range hne
  -- the maps `Yⱼ = tentOne (d(·, sⱼ))` converge outer almost surely
  set g := tentOne
  have hg1 : ∀ t, |g t| ≤ 1 := fun t => by
    rw [tentOne_apply, abs_le]
    constructor
    · linarith [le_max_left (0 : ℝ) (min 1 (1 - t))]
    · exact max_le zero_le_one (min_le_left _ _)
  have hYas : ∀ j, TendstoOuterAS μ (fun n ω => g (dist (X n ω) (s j))) atTop
      (fun ω => g (dist (X₀ ω) (s j))) := by
    intro j
    refine tendstoOuterAS_of_cover_sub_minorant
      ((g.continuous.comp (continuous_id.dist continuous_const)).measurable.comp hX₀)
      (fun n ω => hg1 _) ?_ (hd (s j) (hS₀S (mem_range_self j)).1 g)
    filter_upwards [h] with ω hω
    exact (g.continuous.tendsto _).comp ((hω.dist tendsto_const_nhds))
  rw [tendstoOuterAS_iff_tendstoAlmostUniformly]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.2 hε2).ne' ℕ
  have hA : ∀ j, ∃ A : Set Ω, MeasurableSet A ∧ μ Aᶜ ≤ ENNReal.ofReal (δ j) ∧
      TendstoUniformlyOn (fun n ω => g (dist (X n ω) (s j))) (fun ω => g (dist (X₀ ω) (s j)))
        atTop A :=
    fun j => (hYas j).tendstoAlmostUniformly _ (by exact_mod_cast hδpos j)
  choose A hAm hAμ hAu using hA
  -- a totally bounded `K` carrying most of the law of `X₀`
  set S' := closure (range s)
  have hS'm : MeasurableSet S' := isClosed_closure.measurableSet
  have hLS' : (μ.map X₀) S'ᶜ = 0 := by
    rw [Measure.map_apply hX₀ hS'm.compl]
    exact ae_iff.1 hX₀S₀
  obtain ⟨K, hKm, hKt, hKμ⟩ := exists_totallyBounded_of_isSeparable (μ.map X₀)
    (countable_range s).isSeparable.closure hLS' (ENNReal.ofReal_pos.2 hε2)
  rw [Measure.map_apply hX₀ hKm.compl] at hKμ
  set B := (⋂ j, A j) ∩ X₀ ⁻¹' (K ∩ S')
  refine ⟨B, (MeasurableSet.iInter hAm).inter (hX₀ (hKm.inter hS'm)), ?_, ?_⟩
  · have hsub : Bᶜ ⊆ (⋃ j, (A j)ᶜ) ∪ (X₀ ⁻¹' Kᶜ ∪ X₀ ⁻¹' S'ᶜ) := by
      intro ω hω
      simp only [B, compl_inter, mem_union, mem_compl_iff, mem_iInter, not_forall,
        mem_preimage, mem_inter_iff, not_and_or, mem_iUnion] at hω ⊢
      tauto
    have hS'0 : μ (X₀ ⁻¹' S'ᶜ) = 0 := ae_iff.1 hX₀S₀
    calc μ Bᶜ ≤ μ (⋃ j, (A j)ᶜ) + (μ (X₀ ⁻¹' Kᶜ) + μ (X₀ ⁻¹' S'ᶜ)) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
      _ ≤ ENNReal.ofReal (ε / 2) + (ENNReal.ofReal (ε / 2) + 0) := by
          rw [hS'0]
          refine add_le_add ?_ (add_le_add hKμ le_rfl)
          calc μ (⋃ j, (A j)ᶜ) ≤ ∑' j, μ (A j)ᶜ := measure_iUnion_le _
            _ ≤ ∑' j, (δ j : ℝ≥0∞) := ENNReal.tsum_le_tsum fun j =>
                (hAμ j).trans_eq (ENNReal.ofReal_coe_nnreal)
            _ ≤ ENNReal.ofReal (ε / 2) := hδsum.le
      _ = ENNReal.ofReal ε := by
          rw [add_zero, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε' hε'
    set r := min ε' 1 with hr
    have hr0 : 0 < r := lt_min hε' one_pos
    have hr1 : r ≤ 1 := min_le_right _ _
    obtain ⟨t, htK, htf, hKt'⟩ := finite_approx_of_totallyBounded
      (hKt.subset inter_subset_left) (r / 8) (by positivity)
    have hJ : ∀ y ∈ t, ∃ j, dist y (s j) < r / 8 := fun y hy =>
      mem_closure_range_iff.1 (htK hy).2 _ (by positivity)
    choose J hJ using hJ
    have hev : ∀ᶠ n in atTop, ∀ y : t, ∀ ω ∈ A (J y y.2),
        dist (g (dist (X₀ ω) (s (J y y.2)))) (g (dist (X n ω) (s (J y y.2)))) < r / 4 := by
      have := htf.to_subtype
      exact Filter.eventually_all.2 fun y =>
        Metric.tendstoUniformlyOn_iff.1 (hAu (J y y.2)) (r / 4) (by positivity)
    filter_upwards [hev] with n hn ω hω
    obtain ⟨hωA, hωK⟩ := hω
    obtain ⟨y, hy, hdy⟩ := mem_iUnion₂.1 (hKt' hωK)
    set j := J y hy
    have hd0 : dist (X₀ ω) (s j) < r / 4 := by
      have := dist_triangle (X₀ ω) y (s j)
      have := hJ y hy
      rw [mem_ball] at hdy
      linarith
    have hun := hn ⟨y, hy⟩ ω (mem_iInter.1 hωA j)
    rw [Real.dist_eq] at hun
    -- `g(d(X₀, sⱼ)) = 1 − d(X₀, sⱼ)`
    have hg0 : g (dist (X₀ ω) (s j)) = 1 - dist (X₀ ω) (s j) := by
      rw [tentOne_apply, min_eq_right (by linarith [dist_nonneg (x := X₀ ω) (y := s j)]),
        max_eq_right (by linarith)]
    have hgn : g (dist (X n ω) (s j)) ≤ max 0 (1 - dist (X n ω) (s j)) := by
      rw [tentOne_apply]
      exact max_le_max le_rfl (min_le_right _ _)
    have hlt : 1 - r / 2 < max 0 (1 - dist (X n ω) (s j)) := by
      rw [abs_lt] at hun
      linarith
    have hdn : dist (X n ω) (s j) < r / 2 := by
      rcases lt_max_iff.1 hlt with h0 | h0
      · linarith
      · linarith
    calc dist (X₀ ω) (X n ω) ≤ dist (X₀ ω) (s j) + dist (X n ω) (s j) :=
          dist_triangle_right _ _ _
      _ < r / 4 + r / 2 := add_lt_add hd0 hdn
      _ < ε' := by linarith [min_le_left ε' 1]

/-- **Theorem 1.9.6, (i) ⇔ (iv)** (p. 55): for Borel measurable and separable `X` and a set `S`
with `X ∈ S` almost surely, `Xn →as* X` iff `Xn →as X` and `d(Xn, s)` is strongly
asymptotically measurable for every `s ∈ S`. -/
theorem tendstoOuterAS_iff_tendstoAS_and_dist [MeasurableSpace D] [OpensMeasurableSpace D]
    [IsProbabilityMeasure μ] {X : ℕ → Ω → D} {X₀ : Ω → D} (hX₀ : Measurable X₀) {T : Set D}
    (hT : TopologicalSpace.IsSeparable T) (hX₀T : ∀ᵐ ω ∂μ, X₀ ω ∈ T) {S : Set D}
    (hX₀S : ∀ᵐ ω ∂μ, X₀ ω ∈ S) :
    TendstoOuterAS μ X atTop X₀ ↔ TendstoAS μ X atTop X₀ ∧
      ∀ s ∈ S, StronglyAsymptoticallyMeasurable μ (fun n ω => dist (X n ω) s) :=
  ⟨fun h => ⟨h.tendstoAS, fun s _ => (h.stronglyAsymptoticallyMeasurable hX₀).comp_dist s⟩,
    fun h => tendstoOuterAS_of_tendstoAS_of_dist hX₀ hT hX₀T hX₀S h.1 h.2⟩

end EmpiricalProcess
