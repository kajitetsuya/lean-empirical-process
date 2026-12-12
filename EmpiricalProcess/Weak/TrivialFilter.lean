/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Metrization
import EmpiricalProcess.Weak.AlmostSureRepresentation

/-!
# Trivial directed sets (Problems 1.10.5–1.10.6) and the a.s. representation, trivial case

van der Vaart and Wellner (2023), §1.10: the footnote to Theorem 1.10.4 and the proof of
Theorems 1.10.3–1.10.4 (pp. 58–59), and Problems 1.10.5–1.10.6 (p. 64).

A directed set is *nontrivial* (p. 58) if it permits a net of strictly positive numbers
converging to zero. Problem 1.10.5 calls it trivial if every net `δα → 0` is eventually `0`.

## Main declarations

* `TrivialFilter`: every real net `δα → 0` along `l` is eventually `0`.
* `trivialFilter_or_exists_pos_tendsto_zero`: **Problem 1.10.5**, the equivalence part only:
  for `atTop` on a nonempty directed preorder, either the directed set is trivial or it carries
  a net of strictly positive numbers tending to zero. The existence of trivial directed sets
  (the first sentence of Problem 1.10.5, and its uncountable well-ordered example) is not
  formalized beyond `trivialFilter_pure`.
* `TrivialFilter.eventually_nullMeasurable_map`: **Problem 1.10.6 (i)**: along a trivial filter,
  `Xα ⇝ L` with `L` separable forces `Xα` to be Borel measurable for the completion of `Pα` and
  to have law `L`, eventually.
* `TrivialFilter.eventually_measure_dist_pos_eq_zero`: **Problem 1.10.6 (ii)**: along a trivial
  filter, `Xα → X` almost uniformly forces `P*(d(Xα, X) > 0) = 0` eventually.
* `exists_almostSureRepresentation_of_trivialFilter`: **Theorem 1.10.3 for trivial index sets**
  (p. 59, "In that case, the measurable version of the theorem is trivial").
* `exists_almostSureRepresentation_atTop`: **Theorem 1.10.3** for every nonempty directed set,
  combining the nontrivial case (`exists_almostSureRepresentation`) with the trivial one.

## Deviations

* For a general filter the two alternatives of `trivialFilter_or_exists_pos_tendsto_zero` need
  not be exhaustive: on `ℕ ⊕ Unit` the filter `map inl atTop ⊔ pure (inr ())` admits no positive
  net tending to zero, but `δ (inl n) = 1/(n+1)`, `δ (inr ()) = 0` tends to zero without being
  eventually zero. The combined Theorem 1.10.3 is therefore stated for directed sets (`atTop`).
* The underlying probability spaces need not be complete: Borel measurability for the completion
  is `NullMeasurable`, and probabilities of sets are outer probabilities.
* In Problem 1.10.6 (ii) the conclusion is `P*(d(Xα, X) > 0) = 0` (the book: `P(Xα = X) = 1`,
  which is the same statement for a metric `d` on complete spaces).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-- A filter is **trivial** (Problem 1.10.5, p. 64) if every real net converging to zero along it
is eventually zero. -/
def TrivialFilter {ι : Type*} (l : Filter ι) : Prop :=
  ∀ δ : ι → ℝ, Tendsto δ l (𝓝 0) → ∀ᶠ i in l, δ i = 0

section Directed

variable {ι : Type*}

/-- A principal filter at a point is trivial. -/
theorem trivialFilter_pure (i : ι) : TrivialFilter (pure i : Filter ι) := fun δ hδ =>
  eventually_pure.2 (tendsto_nhds_unique (tendsto_pure_nhds δ i) hδ)

/-- A nontrivial index filter (p. 58) is not trivial. -/
theorem not_trivialFilter_of_exists_pos {l : Filter ι} [l.NeBot]
    (h : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0)) : ¬ TrivialFilter l := by
  obtain ⟨δ, hδ, hδl⟩ := h
  intro ht
  obtain ⟨i, hi⟩ := (ht δ hδl).exists
  exact (hδ i).ne' hi

/-- **Problem 1.10.5** (p. 64), the equivalence part only (the existence of trivial directed
sets is not formalized beyond `trivialFilter_pure`). The two descriptions of trivial directed
sets agree: a nonempty directed set either carries a net of strictly positive numbers converging to
zero (nontrivial, p. 58), or every net converging to zero is eventually zero. -/
theorem trivialFilter_or_exists_pos_tendsto_zero [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] :
    TrivialFilter (atTop : Filter ι) ∨ ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ atTop (𝓝 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hnt, hpos⟩ := hcon
  simp only [TrivialFilter, not_forall, exists_prop] at hnt
  obtain ⟨δ, hδ, hfreq⟩ := hnt
  rw [not_eventually] at hfreq
  -- the running supremum of `min 1 |δ|`
  set g : ι → ℝ := fun j => min 1 |δ j| with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => le_min zero_le_one (abs_nonneg _)
  have hg1 : ∀ j, g j ≤ 1 := fun j => min_le_left _ _
  set ε : ι → ℝ := fun i => ⨆ j : {j // i ≤ j}, g j.1 with hεdef
  have hbdd : ∀ i, BddAbove (range fun j : {j // i ≤ j} => g j.1) := fun i =>
    ⟨1, by rintro _ ⟨j, rfl⟩; exact hg1 _⟩
  have hεpos : ∀ i, 0 < ε i := by
    intro i
    obtain ⟨j, hij, hj⟩ := (frequently_atTop.1 hfreq) i
    have hgj : 0 < g j := lt_min one_pos (abs_pos.2 hj)
    exact hgj.trans_le (le_ciSup (hbdd i) ⟨j, hij⟩)
  refine hpos ε hεpos ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  have hδη : ∀ᶠ j in atTop, |δ j| < η / 2 := by
    have := (Metric.tendsto_nhds.1 hδ) (η / 2) (half_pos hη)
    simpa [Real.dist_eq] using this
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hδη
  filter_upwards [eventually_ge_atTop i₀] with i hi
  have hle : ε i ≤ η / 2 := Real.iSup_le (fun j => (min_le_right _ _).trans
    (hi₀ j (hi.trans j.2)).le) (half_pos hη).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hεpos i).le]
  linarith

end Directed

/-! ### Problem 1.10.6 -/

section Problem6

variable {ι : Type*} {l : Filter ι} {D : Type*} [PseudoMetricSpace D]

/-- **Problem 1.10.6 (ii)** (p. 64): along a trivial filter, almost uniform convergence
`Xα → X` forces `P*(d(Xα, X) > 0) = 0` eventually. -/
theorem TrivialFilter.eventually_measure_dist_pos_eq_zero (hl : TrivialFilter l)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → D}
    {X₀ : Ω → D} (h : TendstoAlmostUniformly μ X l X₀) :
    ∀ᶠ i in l, μ {ω | 0 < dist (X i ω) (X₀ ω)} = 0 := by
  set e : ι → ℝ := fun i => (μ {ω | 0 < dist (X i ω) (X₀ ω)}).toReal with hedef
  have he : Tendsto e l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨A, -, hA, hU⟩ := h (η / 2) (half_pos hη)
    -- the supremum over `A` of `min (d(Xα, X)) 1` tends to zero, hence is eventually zero
    set s : ι → ℝ := fun i => ⨆ ω : A, min (dist (X i ω) (X₀ ω)) 1 with hsdef
    have hs0 : ∀ i, 0 ≤ s i := fun i => Real.iSup_nonneg fun ω =>
      le_min dist_nonneg zero_le_one
    have hbdd : ∀ i, BddAbove (range fun ω : A => min (dist (X i ω) (X₀ ω)) 1) := fun i =>
      ⟨1, by rintro _ ⟨ω, rfl⟩; exact min_le_right _ _⟩
    have hs : Tendsto s l (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU (r / 2) (half_pos hr)] with i hi
      have : s i ≤ r / 2 := Real.iSup_le (fun ω => (min_le_left _ _).trans (by
        rw [dist_comm]; exact (hi ω ω.2).le)) (half_pos hr).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs0 i)]
      linarith
    filter_upwards [hl s hs] with i hi
    have hsub : {ω | 0 < dist (X i ω) (X₀ ω)} ⊆ Aᶜ := by
      intro ω hω hωA
      have h1 : min (dist (X i ω) (X₀ ω)) 1 ≤ s i := le_ciSup (hbdd i) ⟨ω, hωA⟩
      rw [hi] at h1
      have h2 : 0 < min (dist (X i ω) (X₀ ω)) 1 := lt_min hω one_pos
      linarith
    have h3 : μ {ω | 0 < dist (X i ω) (X₀ ω)} ≤ ENNReal.ofReal (η / 2) :=
      (measure_mono hsub).trans hA
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have := ENNReal.toReal_le_of_le_ofReal (half_pos hη).le h3
    linarith
  filter_upwards [hl e he] with i hi
  exact (ENNReal.toReal_eq_zero_iff _).1 hi |>.resolve_right (measure_ne_top _ _)

/-- A set whose outer measure and that of its complement add up to at most the total mass is
null measurable. -/
theorem nullMeasurableSet_of_measure_add_measure_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω} (h : μ A + μ Aᶜ ≤ μ univ) :
    NullMeasurableSet A μ := by
  set T := toMeasurable μ A
  set T' := toMeasurable μ Aᶜ
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT' : MeasurableSet T' := measurableSet_toMeasurable _ _
  have hunion : T ∪ T' = univ := eq_univ_of_forall fun ω => by
    by_cases hω : ω ∈ A
    · exact Or.inl (subset_toMeasurable _ _ hω)
    · exact Or.inr (subset_toMeasurable _ _ hω)
  have hinter : μ (T ∩ T') = 0 := by
    have h1 := measure_union_add_inter (μ := μ) T hT'
    rw [hunion, measure_toMeasurable, measure_toMeasurable] at h1
    have h2 : μ univ + μ (T ∩ T') ≤ μ univ + 0 := by rw [h1, add_zero]; exact h
    exact le_antisymm ((ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 h2) bot_le
  refine hT.nullMeasurableSet.congr (ae_eq_set.2 ⟨?_, ?_⟩)
  · exact measure_mono_null (show T \ A ⊆ T ∩ T' from fun ω hω =>
      ⟨hω.1, subset_toMeasurable _ _ hω.2⟩) hinter
  · rw [sdiff_eq_empty.2 (subset_toMeasurable μ A), measure_empty]

variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] [MeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}

/-- `P*(A) ≤ E*T` for a bounded `T ≥ 0` with `T ≥ 1` on `A`. -/
theorem measure_le_ofReal_outerExp {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {A : Set Ω'} {T : Ω' → ℝ} (hT : IsBoundedMap T)
    (hT0 : ∀ ω, 0 ≤ T ω) (hA : ∀ ω ∈ A, 1 ≤ T ω) : ν A ≤ ENNReal.ofReal (outerExp ν T) := by
  obtain ⟨C, hC⟩ := hT
  rw [outerExp_eq_toReal_outerLIntegral ⟨C, hC⟩ hT0, ENNReal.ofReal_toReal]
  · rw [measure_eq_outerLIntegral_indicator]
    refine outerLIntegral_mono fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]; exact ENNReal.one_le_ofReal.2 (hA ω hω)
    · rw [indicator_of_notMem hω]; exact zero_le
  · refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal C ∂ν) ?_
      (outerLIntegral_le_lintegral measurable_const fun ω =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC ω)))
    simp

omit [MeasurableSpace D] in
/-- The bounded Lipschitz approximations `hₙ = min 1 ((n + 1) d(·, Gᶜ))` of `1_G`. -/
theorem exists_lipschitz_approx_open (G : Set D) (n : ℕ) :
    ∃ h : D → ℝ, Continuous h ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ 1) ∧ (∀ x ∈ Gᶜ, h x = 0) ∧
      (∀ x y, |h x - h y| ≤ (n + 1) * dist x y) ∧
      ∀ x, (1 : ℝ) / (n + 1) ≤ infDist x Gᶜ → h x = 1 := by
  refine ⟨fun x => min 1 ((n + 1) * infDist x Gᶜ),
    continuous_const.min (continuous_const.mul (continuous_infDist_pt _)),
    fun x => le_min zero_le_one (mul_nonneg (by positivity) infDist_nonneg),
    fun x => min_le_left _ _, fun x hx => by simp [infDist_zero_of_mem hx], fun x y => ?_,
    fun x hx => ?_⟩
  · have h1 : |(n + 1 : ℝ) * infDist x Gᶜ - (n + 1) * infDist y Gᶜ| ≤ (n + 1) * dist x y := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨?_, ?_⟩) (by positivity)
      · linarith [infDist_le_infDist_add_dist (x := x) (y := y) (s := Gᶜ)]
      · linarith [infDist_le_infDist_add_dist (x := y) (y := x) (s := Gᶜ), dist_comm x y]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simp only [sub_self, abs_zero]; positivity) h1)
  · refine min_eq_left ?_
    rw [div_le_iff₀ (by positivity)] at hx
    linarith

/-- **Problem 1.10.6 (i)** (p. 64): along a trivial filter, `Xα ⇝ L` with `L` a separable Borel
probability measure forces, eventually, `Xα` to be Borel measurable for the completion of
`Pα` (`NullMeasurable`) with `Pα(Xα ∈ B) = L(B)` for every Borel set `B`. The book's hint
("use metrization of weak convergence") is followed: `sup_{f ∈ BL₁} |E* f(Xα) − ∫ f dL|` tends
to zero, hence vanishes eventually; then outer probabilities of `{Xα ∈ G}` and its complement
are computed from bounded Lipschitz approximations of `1_G`, for open `G`. -/
theorem TrivialFilter.eventually_nullMeasurable_map [BorelSpace D] [IsProbabilityMeasure L]
    (hl : TrivialFilter l) (h : WeakConv μ X l L)
    (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0) :
    ∀ᶠ i in l, NullMeasurable (X i) (μ i) ∧ ∀ B, MeasurableSet B → μ i (X i ⁻¹' B) = L B := by
  obtain ⟨S, hS, hLS⟩ := hsep
  filter_upwards [hl _ (h.tendsto_supBL1 hS hLS)] with i hi
  -- exact equalities for bounded Lipschitz functions
  have hexact : ∀ (f : D → ℝ) (B K : ℝ), (∀ x, |f x| ≤ B) →
      (∀ x y, |f x - f y| ≤ K * dist x y) →
        outerExp (μ i) (fun ω => f (X i ω)) = ∫ x, f x ∂L := by
    intro f B K hB hK
    have hpure : Tendsto (supBL1 μ X L) (pure i) (𝓝 0) := by
      rw [tendsto_pure_left]; intro s hs; rw [hi]; exact mem_of_mem_nhds hs
    exact tendsto_nhds_unique (tendsto_pure_nhds _ i)
      (tendsto_outerExp_of_tendsto_supBL1 hpure hB hK)
  -- open sets
  have hopen : ∀ G : Set D, IsOpen G →
      NullMeasurableSet (X i ⁻¹' G) (μ i) ∧ μ i (X i ⁻¹' G) = L G := by
    intro G hG
    by_cases hGc : Gᶜ.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hGc
      subst hGc
      simp
    choose hf hfc hf0 hf1 hfz hfK hfG using exists_lipschitz_approx_open G
    have hfB : ∀ n x, |hf n x| ≤ 1 := fun n x => abs_le.2 ⟨by linarith [hf0 n x], hf1 n x⟩
    have hfi : ∀ n, Integrable (hf n) L := fun n => Integrable.of_bound
      (hfc n).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hfB n x)
    have hE : ∀ n, outerExp (μ i) (fun ω => hf n (X i ω)) = ∫ x, hf n x ∂L := fun n =>
      hexact _ 1 _ (hfB n) (hfK n)
    have hE' : ∀ n, outerExp (μ i) (fun ω => 1 - hf n (X i ω)) = 1 - ∫ x, hf n x ∂L := by
      intro n
      have := hexact (fun x => 1 - hf n x) 1 (n + 1) (fun x => abs_le.2
        ⟨by linarith [hf1 n x], by linarith [hf0 n x]⟩) (fun x y => by
          rw [show 1 - hf n x - (1 - hf n y) = -(hf n x - hf n y) by ring, abs_neg]
          exact hfK n x y)
      rw [this, integral_sub (integrable_const 1) (hfi n)]
      simp
    have hGL : ∀ n, ∫ x, hf n x ∂L ≤ L.real G := fun n => by
      rw [← integral_indicator_one hG.measurableSet]
      refine integral_mono (hfi n) ((integrable_const 1).indicator hG.measurableSet) fun x => ?_
      by_cases hx : x ∈ G
      · rw [indicator_of_mem hx]; exact hf1 n x
      · rw [indicator_of_notMem hx, hfz n x hx]
    have hposG : ∀ x ∈ G, 0 < infDist x Gᶜ := fun x hx =>
      (infDist_pos_iff_notMem_closure hGc).1 (by
        rw [hG.isClosed_compl.closure_eq, mem_compl_iff, not_not]; exact hx)
    -- the integrals of the approximations converge to `L(G)`
    have hlimL : Tendsto (fun n => ∫ x, hf n x ∂L) atTop (𝓝 (L.real G)) := by
      rw [← integral_indicator_one hG.measurableSet]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (hfc n).aestronglyMeasurable) (integrable_const 1)
        (fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfB n x)
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ G
      · rw [indicator_of_mem hx]
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hposG x hx)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        refine (hfG n x ((one_div_le_one_div_of_le (by positivity : (0 : ℝ) < N + 1)
          (by exact_mod_cast Nat.add_le_add_right hn 1 : (N : ℝ) + 1 ≤ n + 1)).trans ?_)).symm
        exact hN.le
      · rw [indicator_of_notMem hx]
        exact tendsto_const_nhds.congr fun n => (hfz n x hx).symm
    -- outer probability of `{Xα ∈ G}`
    set A : ℕ → Set (Ω i) := fun n =>
      X i ⁻¹' {x | (1 : ℝ) / (n + 1) ≤ infDist x Gᶜ} with hAdef
    have hAmono : Monotone A := fun m n hmn ω hω => by
      exact le_trans (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < m + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1 : (m : ℝ) + 1 ≤ n + 1)) hω
    have hAunion : ⋃ n, A n = X i ⁻¹' G := by
      ext ω
      simp only [hAdef, mem_iUnion, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        by_contra hx
        rw [infDist_zero_of_mem (show X i ω ∈ Gᶜ from hx)] at hn
        have : (0 : ℝ) < 1 / (n + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hposG _ hx)
        exact ⟨N, hN.le⟩
    have hup : μ i (X i ⁻¹' G) ≤ L G := by
      rw [← hAunion, hAmono.measure_iUnion]
      refine iSup_le fun n => ?_
      calc μ i (A n) ≤ ENNReal.ofReal (outerExp (μ i) fun ω => hf n (X i ω)) :=
            measure_le_ofReal_outerExp ⟨1, fun ω => hfB n _⟩ (fun ω => hf0 n _)
              fun ω hω => (hfG n _ hω).ge
        _ ≤ ENNReal.ofReal (L.real G) := ENNReal.ofReal_le_ofReal (by rw [hE]; exact hGL n)
        _ = L G := ofReal_measureReal
    have hupc : μ i (X i ⁻¹' Gᶜ) ≤ L Gᶜ := by
      have hbound : ∀ n, μ i (X i ⁻¹' Gᶜ) ≤ ENNReal.ofReal (1 - ∫ x, hf n x ∂L) := fun n => by
        rw [← hE' n]
        exact measure_le_ofReal_outerExp ⟨1, fun ω => abs_le.2 ⟨by linarith [hf1 n (X i ω)],
          by linarith [hf0 n (X i ω)]⟩⟩ (fun ω => by linarith [hf1 n (X i ω)])
          fun ω hω => by rw [hfz n _ hω]; norm_num
      have hlim : Tendsto (fun n => ENNReal.ofReal (1 - ∫ x, hf n x ∂L)) atTop
          (𝓝 (ENNReal.ofReal (1 - L.real G))) :=
        ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hlimL)
      have := ge_of_tendsto hlim (Eventually.of_forall hbound)
      rwa [← probReal_compl_eq_one_sub hG.measurableSet, ofReal_measureReal] at this
    have hnull : NullMeasurableSet (X i ⁻¹' G) (μ i) := by
      refine nullMeasurableSet_of_measure_add_measure_compl_le ?_
      rw [← preimage_compl, measure_univ]
      calc μ i (X i ⁻¹' G) + μ i (X i ⁻¹' Gᶜ) ≤ L G + L Gᶜ := add_le_add hup hupc
        _ = 1 := by rw [measure_add_measure_compl hG.measurableSet, measure_univ]
    refine ⟨hnull, le_antisymm hup ?_⟩
    calc L G = 1 - L Gᶜ := by rw [prob_compl_eq_one_sub hG.measurableSet,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      _ ≤ 1 - μ i (X i ⁻¹' Gᶜ) := tsub_le_tsub le_rfl hupc
      _ = μ i (X i ⁻¹' G) := by rw [preimage_compl, prob_compl_eq_one_sub₀ hnull,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  -- all Borel sets
  have hall : ∀ B (hB : MeasurableSet B),
      NullMeasurableSet (X i ⁻¹' B) (μ i) ∧ μ i (X i ⁻¹' B) = L B := by
    refine MeasurableSpace.induction_on_inter (C := fun B _ =>
      NullMeasurableSet (X i ⁻¹' B) (μ i) ∧ μ i (X i ⁻¹' B) = L B)
      (BorelSpace.measurable_eq.trans rfl) isPiSystem_isOpen (by simp)
      (fun G hG => hopen G hG) (fun t htm ht => ?_) (fun f hf hfm hfC => ?_)
    · refine ⟨ht.1.compl, ?_⟩
      rw [preimage_compl, prob_compl_eq_one_sub₀ ht.1, ht.2, prob_compl_eq_one_sub htm]
    · refine ⟨by rw [preimage_iUnion]; exact NullMeasurableSet.iUnion fun n => (hfC n).1, ?_⟩
      rw [preimage_iUnion, measure_iUnion₀ (fun m n hmn => (Disjoint.preimage _
        (hf hmn)).aedisjoint) fun n => (hfC n).1, measure_iUnion hf hfm]
      exact tsum_congr fun n => (hfC n).2
  exact ⟨fun B hB => (hall B hB).1, fun B hB => (hall B hB).2⟩

end Problem6

/-! ### Theorem 1.10.3 for trivial index sets -/

section Representation

universe u v w

/-- **Theorem 1.10.3 for trivial index filters** (p. 59: "If the directed set is trivial, then
`Xα ⇝ X` for a separable `X` can happen only if `Xα` is Borel measurable (for the completion of
the underlying probability space) and equal in law to `X` eventually (Problem 1.10.6). In that
case, the measurable version of the theorem is trivial."). The σ-fields `𝒟α` are contained in
the Borel σ-field, as in the book. The representation lives on `D × Πα Ωα` with `L × Πα Pα`:
`X̃α` is the first coordinate when `Xα` has law `L` (eventually), and `Xα` applied to the
`α`-th coordinate otherwise. -/
theorem exists_almostSureRepresentation_of_trivialFilter {ι : Type u} {Ω : ι → Type v}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} {D : Type w} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0)
    (hl : TrivialFilter l) (mD : ι → MeasurableSpace D)
    (hmD : ∀ i, mD i ≤ ‹MeasurableSpace D›) (hXm : ∀ i, @Measurable (Ω i) D _ (mD i) (X i)) :
    ∃ (Ω' : Type (max u v w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X' : ι → Ω' → D)
      (Xinf : Ω' → D), IsProbabilityMeasure P' ∧ (∀ i, @Measurable Ω' D _ (mD i) (X' i)) ∧
      (∀ i, @Measure.map Ω' D _ (mD i) (X' i) P' = @Measure.map (Ω i) D _ (mD i) (X i) (μ i)) ∧
      Measurable Xinf ∧ P'.map Xinf = L ∧
      ∀ δ : ℝ, 0 < δ → ∃ A : Set Ω', MeasurableSet A ∧ P' A ≤ ENNReal.ofReal δ ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ ω ∈ Aᶜ, dist (X' i ω) (Xinf ω) ≤ η := by
  classical
  have hE := hl.eventually_nullMeasurable_map h hsep
  set E : Set ι :=
    {i | NullMeasurable (X i) (μ i) ∧ ∀ B, MeasurableSet B → μ i (X i ⁻¹' B) = L B} with hEdef
  set Q : Measure (∀ i, Ω i) := Measure.infinitePi μ
  set P' : Measure (D × ∀ i, Ω i) := L.prod Q with hP'
  set X' : ι → (D × ∀ i, Ω i) → D := fun i ω => if i ∈ E then ω.1 else X i (ω.2 i) with hX'
  have hXm' : ∀ i, @Measurable _ D _ (mD i) (X' i) := fun i => by
    by_cases hi : i ∈ E
    · simp only [hX', hi, ite_true]
      exact measurable_fst.mono le_rfl (hmD i)
    · simp only [hX', hi, ite_false]
      exact (hXm i).comp ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨D × ∀ i, Ω i, inferInstance, P', X', Prod.fst, inferInstance, hXm', fun i => ?_,
    measurable_fst, by rw [hP', Measure.map_fst_prod, measure_univ, one_smul],
    fun δ hδ => ⟨∅, MeasurableSet.empty, by simp, fun η hη => ?_⟩⟩
  · refine @Measure.ext _ (mD i) _ _ fun B hB => ?_
    rw [@Measure.map_apply _ _ _ (mD i) _ _ (hXm' i) _ hB,
      @Measure.map_apply _ _ _ (mD i) _ _ (hXm i) _ hB]
    by_cases hi : i ∈ E
    · have hpre : X' i ⁻¹' B = B ×ˢ univ := by
        ext ω; simp [hX', hi]
      rw [hpre, hP', Measure.prod_prod, measure_univ, mul_one, hi.2 B (hmD i B hB)]
    · have hpre : X' i ⁻¹' B = univ ×ˢ (Function.eval i ⁻¹' (X i ⁻¹' B)) := by
        ext ω; simp [hX', hi]
      rw [hpre, hP', Measure.prod_prod, measure_univ, one_mul]
      exact (measurePreserving_eval_infinitePi μ i).measure_preimage
        (hXm i hB).nullMeasurableSet
  · filter_upwards [hE] with i hi ω _
    simp [hX', show i ∈ E from hi, hη.le]

/-- **Theorem 1.10.3** (a.s. representations, p. 58) for every nonempty directed index set, with
σ-fields `𝒟α` contained in the Borel σ-field as in the book: the nontrivial case is
`exists_almostSureRepresentation`, the trivial case
`exists_almostSureRepresentation_of_trivialFilter`, and Problem 1.10.5
(`trivialFilter_or_exists_pos_tendsto_zero`) shows that one of them applies. -/
theorem exists_almostSureRepresentation_atTop {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {D : Type w} [PseudoMetricSpace D] [MeasurableSpace D]
    [BorelSpace D] {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv μ X atTop L) (hsep : ∃ S : Set D, TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0)
    (mD : ι → MeasurableSpace D) (hmD : ∀ i, mD i ≤ ‹MeasurableSpace D›)
    (hXm : ∀ i, @Measurable (Ω i) D _ (mD i) (X i)) :
    ∃ (Ω' : Type (max u v w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X' : ι → Ω' → D)
      (Xinf : Ω' → D), IsProbabilityMeasure P' ∧ (∀ i, @Measurable Ω' D _ (mD i) (X' i)) ∧
      (∀ i, @Measure.map Ω' D _ (mD i) (X' i) P' = @Measure.map (Ω i) D _ (mD i) (X i) (μ i)) ∧
      Measurable Xinf ∧ P'.map Xinf = L ∧
      ∀ δ : ℝ, 0 < δ → ∃ A : Set Ω', MeasurableSet A ∧ P' A ≤ ENNReal.ofReal δ ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ ω ∈ Aᶜ, dist (X' i ω) (Xinf ω) ≤ η := by
  rcases trivialFilter_or_exists_pos_tendsto_zero (ι := ι) with ht | hnt
  · exact exists_almostSureRepresentation_of_trivialFilter h hsep ht mD hmD hXm
  · exact exists_almostSureRepresentation h hsep hnt mD hXm

end Representation

/-- The counterexample of the module docstring: on `ℕ ⊕ Unit`, the filter
`map inl atTop ⊔ pure (inr ())` is neither trivial nor nontrivial. -/
example : ¬ TrivialFilter (map Sum.inl atTop ⊔ pure (Sum.inr ()) : Filter (ℕ ⊕ Unit)) ∧
    ¬ ∃ δ : ℕ ⊕ Unit → ℝ, (∀ i, 0 < δ i) ∧
      Tendsto δ (map Sum.inl atTop ⊔ pure (Sum.inr ())) (𝓝 0) := by
  constructor
  · intro ht
    set δ : ℕ ⊕ Unit → ℝ := Sum.elim (fun n => 1 / ((n : ℝ) + 1)) fun _ => 0
    have hδ : Tendsto δ (map Sum.inl atTop ⊔ pure (Sum.inr ())) (𝓝 0) := by
      refine tendsto_sup.2 ⟨?_, ?_⟩
      · rw [tendsto_map'_iff]; exact tendsto_one_div_add_atTop_nhds_zero_nat
      · simpa [δ] using tendsto_pure_nhds δ (Sum.inr ())
    have h1 := (ht δ hδ).filter_mono le_sup_left
    rw [eventually_map] at h1
    obtain ⟨n, hn⟩ := h1.exists
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp [δ] at hn
    linarith [hn ▸ this]
  · rintro ⟨δ, hδ, hlim⟩
    have h1 := tendsto_nhds_unique (tendsto_pure_nhds δ (Sum.inr ()))
      (hlim.mono_left le_sup_right)
    exact (hδ _).ne' h1

/-- Non-vacuity of `TrivialFilter.eventually_measure_dist_pos_eq_zero`: a constant map along
the trivial filter `pure 0`. -/
example (c : ℝ) : ∀ᶠ n in (pure 0 : Filter ℕ),
    Measure.dirac () {ω : Unit | 0 < dist ((fun (_ : ℕ) (_ : Unit) => c) n ω) c} = 0 :=
  (trivialFilter_pure 0).eventually_measure_dist_pos_eq_zero (X₀ := fun _ => c)
    (tendstoAlmostUniformly_of_forall fun δ hδ => ⟨∅, MeasurableSet.empty, by simp,
      fun η hη => Eventually.of_forall fun ω _ => by simp [hη.le]⟩)

/-- Non-vacuity of `exists_almostSureRepresentation_of_trivialFilter`: a constant map along
`pure 0`, with the Borel σ-field. -/
example (c : ℝ) : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
    (X' : ℕ → Ω' → ℝ) (Xinf : Ω' → ℝ), IsProbabilityMeasure P' ∧ (∀ i, Measurable (X' i)) ∧
      (∀ i, P'.map (X' i) = (Measure.dirac ()).map ((fun (_ : ℕ) (_ : Unit) => c) i)) ∧
      Measurable Xinf ∧ P'.map Xinf = Measure.dirac c ∧
      ∀ δ : ℝ, 0 < δ → ∃ A : Set Ω', MeasurableSet A ∧ P' A ≤ ENNReal.ofReal δ ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ i in (pure 0 : Filter ℕ), ∀ ω ∈ Aᶜ, dist (X' i ω) (Xinf ω) ≤ η :=
  exists_almostSureRepresentation_of_trivialFilter (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (weakConv_const_dirac c)
    ⟨{c}, (Set.countable_singleton c).isSeparable, by simp⟩ (trivialFilter_pure 0)
    (fun _ => inferInstance) (fun _ => le_rfl) (fun _ => measurable_const)

/-- Non-vacuity of `exists_almostSureRepresentation_atTop`: a constant sequence. -/
example (c : ℝ) : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
    (X' : ℕ → Ω' → ℝ) (Xinf : Ω' → ℝ), IsProbabilityMeasure P' ∧ (∀ i, Measurable (X' i)) ∧
      (∀ i, P'.map (X' i) = (Measure.dirac ()).map ((fun (_ : ℕ) (_ : Unit) => c) i)) ∧
      Measurable Xinf ∧ P'.map Xinf = Measure.dirac c ∧
      ∀ δ : ℝ, 0 < δ → ∃ A : Set Ω', MeasurableSet A ∧ P' A ≤ ENNReal.ofReal δ ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ ω ∈ Aᶜ, dist (X' i ω) (Xinf ω) ≤ η :=
  exists_almostSureRepresentation_atTop (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (weakConv_const_dirac c)
    ⟨{c}, (Set.countable_singleton c).isSeparable, by simp⟩
    (fun _ => inferInstance) (fun _ => le_rfl) (fun _ => measurable_const)

/-- Non-vacuity of `TrivialFilter.eventually_nullMeasurable_map`: a constant map along the
trivial filter `pure 0`. -/
example (c : ℝ) : ∀ᶠ n in (pure 0 : Filter ℕ),
    NullMeasurable ((fun (_ : ℕ) (_ : Unit) => c) n) (Measure.dirac ()) ∧
      ∀ B, MeasurableSet B →
        Measure.dirac () ((fun (_ : ℕ) (_ : Unit) => c) n ⁻¹' B) = Measure.dirac c B :=
  (trivialFilter_pure 0).eventually_nullMeasurable_map
    (μ := fun _ => Measure.dirac ()) (weakConv_const_dirac c)
    ⟨{c}, (Set.countable_singleton c).isSeparable, by simp⟩

end EmpiricalProcess
