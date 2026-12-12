/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ProhorovConverse
import Mathlib.Topology.MetricSpace.Polish

/-!
# The converse of Prohorov's theorem with limits on a Polish subset: Problem 1.12.3

van der Vaart and Wellner (2023), Problem 1.12.3 (p. 75): let the net `Xα` of arbitrary maps
into a metric space `D` be relatively compact, with all limit points concentrating on a fixed
Polish subset `D₀ ⊆ D`. Then `Xα` is asymptotically tight.

Here `D` is an arbitrary metric space (not necessarily complete) and `D₀` is Polish for the
topology it inherits from `D`; the metric of `D` restricted to `D₀` need not be complete
(for instance `D = D₀ = (0, 1)`). This is the book's statement in full.

## Main declarations

* `limsup_le_of_forall_ultrafilter`: a bound on `limsup` along every finer ultrafilter is a
  bound on `limsup` along the filter.
* `asymptoticallyTight_of_forall_ultrafilter_of_isEmbedding`: the converse of Prohorov's
  theorem for limit points (along ultrafilters) concentrated on the image of a topological
  embedding `e : P → D` of a Polish space `P`.
* `asymptoticallyTight_of_isRelativelyCompact_of_polishSpace`: **Problem 1.12.3** (p. 75), the
  book's statement, with relative compactness in the book's sense (every subnet has a further
  subnet that converges weakly) and `D₀ : Set D` Polish in the subspace topology.
* `WeakConv.asymptoticallyTight_of_isEmbedding`, `WeakConv.asymptoticallyTight_of_polishSpace`:
  the case of a single limit point; a net converging weakly to a Borel probability measure on a
  Polish space `D`, metrized by any (possibly incomplete) compatible metric, is asymptotically
  tight. The closing example applies this on `D = (0, 1)`, which shows that the hypotheses can
  hold with `D` incomplete.

## Deviations

* Relative compactness is weakened as in `asymptoticallyTight_of_isRelativelyCompact`
  (`Weak.ProhorovConverse`): every subnet has a further subnet converging weakly to *some*
  Borel probability measure concentrated on `D₀`. The concentration hypothesis is `ν(D₀ᶜ) = 0`
  for the outer measure, so `D₀` need not be shown measurable (a Polish subset of a metric space
  is a `G_δ` in its closure and hence Borel, but that is not used).
* The proof does not follow the book's hint (compactness of the set of limit points for the
  bounded Lipschitz metric and Problem 1.12.1). Fix a complete metric `d'` on `D₀` compatible
  with its topology and a `d'`-dense sequence `xⱼ`. For the relatively open sets
  `Aₖ,N = ⋃_{j ≤ N} B'(xⱼ, 1/(k+1))` of `D₀`, the open sets
  `Gₖ,N = {y ∈ D : d(y, Aₖ,N) < d(y, D₀ \ Aₖ,N)}` (extended distances) of `D` contain `Aₖ,N`,
  increase in `N` and cover `D₀`; the key step of `Weak.ProhorovConverse` gives `Nₖ` with
  `limsup_α P*(Xα ∉ Gₖ,Nₖ) ≤ εₖ`. The closed sets `Fₖ = {d(y, Aₖ,Nₖ) ≤ d(y, D₀ \ Aₖ,Nₖ)}`
  contain `Gₖ,Nₖ` and meet `D₀` only inside the `d'`-closure of `Aₖ,Nₖ`, so
  `K = ⋂ₖ cl' Aₖ,Nₖ` is `d'`-closed and `d'`-totally bounded, hence compact. Every limit point
  `ν` (along an ultrafilter) has `ν(Fₖᶜ) ≤ εₖ` by the portmanteau theorem for the closed set
  `Fₖ`, hence `ν(Kᶜ) ≤ ∑ εₖ ≤ ε`, and a second application of the portmanteau theorem (for the
  closed set `(K^δ)ᶜ`) along every ultrafilter bounds `limsup_α P*(Xα ∉ K^δ)` by `ε`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-- If `limsup_U f ≤ c` along every ultrafilter `U` finer than `l`, then `limsup_l f ≤ c`. -/
theorem limsup_le_of_forall_ultrafilter {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → limsup f U ≤ c) :
    limsup f l ≤ c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c', hcc', hc'⟩ := exists_between hcon
  have hfreq : ∃ᶠ i in l, c' < f i := frequently_lt_of_lt_limsup (by isBoundedDefault) hc'
  have hne : (l ⊓ 𝓟 {i | c' < f i}).NeBot := frequently_iff_neBot.1 hfreq
  set U := Ultrafilter.of (l ⊓ 𝓟 {i | c' < f i})
  have hUl : (U : Filter ι) ≤ l ⊓ 𝓟 {i | c' < f i} := Ultrafilter.of_le _
  have hev : ∀ᶠ i in (U : Filter ι), c' ≤ f i :=
    Filter.mem_of_superset (hUl.trans inf_le_right (mem_principal_self _)) fun i hi =>
      le_of_lt (show c' < f i from hi)
  have h1 : c' ≤ limsup f U := le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)
  exact absurd ((h1.trans (h U (hUl.trans inf_le_left))).trans_lt hcc') (lt_irrefl _)

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [MetricSpace D]
  [MeasurableSpace D] [BorelSpace D] {X : ∀ i, Ω i → D}

/-- The converse of Prohorov's theorem for limit points (along ultrafilters) concentrated on the
image of a topological embedding `e : P → D` of a complete separable metric space `P` into an
arbitrary metric space `D` (the metric of `P` is unrelated to that of `D`; only the topologies
are linked by `e`). This is the core of `asymptoticallyTight_of_forall_ultrafilter_of_isEmbedding`.
-/
theorem asymptoticallyTight_of_forall_ultrafilter_of_isEmbedding_of_completeSpace {P : Type*}
    [MetricSpace P] [CompleteSpace P] [TopologicalSpace.SeparableSpace P] {e : P → D}
    (he : Topology.IsEmbedding e)
    (hlim : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      ν (range e)ᶜ = 0 ∧ WeakConv μ X U ν) :
    AsymptoticallyTight μ X l := by
  classical
  intro ε hε
  rcases isEmpty_or_nonempty P with hP | hP
  · -- `P` is empty, so the limit points are concentrated on the empty set
    refine ⟨∅, isCompact_empty, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := exists_limsup_le_of_forall_ultrafilter (S := range e) hlim
      (G := fun _ => ∅) (fun _ => isOpen_empty) (fun _ _ _ => le_rfl)
      (by rw [range_eq_empty]; exact empty_subset _) (ENNReal.ofReal_pos.2 hε)
    simpa [thickening_empty] using hN
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq P
  set R := range e with hR_def
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ → ℝ, r = fun k : ℕ => 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hr : ∀ k, 0 < r k := fun k => by rw [hr_def]; exact Nat.one_div_pos_of_nat
  -- the relatively open sets `A k N` of `R` and the open sets `G k N` of `D`
  set B : ℕ → ℕ → Set P := fun k N => ⋃ j ∈ Finset.range (N + 1), ball (x j) (r k) with hB_def
  set A : ℕ → ℕ → Set D := fun k N => e '' B k N with hA_def
  set G : ℕ → ℕ → Set D :=
    fun k N => {y | infEDist y (A k N) < infEDist y (R \ A k N)} with hG_def
  set F : ℕ → ℕ → Set D :=
    fun k N => {y | infEDist y (A k N) ≤ infEDist y (R \ A k N)} with hF_def
  have hBo : ∀ k N, IsOpen (B k N) := fun k N => isOpen_biUnion fun j _ => isOpen_ball
  have hBmono : ∀ k, Monotone (B k) := fun k N M hNM =>
    biUnion_subset_biUnion_left fun j hj =>
      Finset.mem_coe.2 (Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le (by omega)))
  have hAmono : ∀ k, Monotone (A k) := fun k N M hNM => image_mono (hBmono k hNM)
  have hGo : ∀ k N, IsOpen (G k N) := fun k N =>
    isOpen_lt continuous_infEDist continuous_infEDist
  have hFc : ∀ k N, IsClosed (F k N) := fun k N =>
    isClosed_le continuous_infEDist continuous_infEDist
  have hGF : ∀ k N, G k N ⊆ F k N := fun k N y hy => by
    exact (show infEDist y (A k N) < infEDist y (R \ A k N) from hy).le
  have hGmono : ∀ k, Monotone (G k) := by
    intro k N M hNM y hy
    have h1 : infEDist y (A k M) ≤ infEDist y (A k N) :=
      infEDist_anti (hAmono k hNM)
    have h2 : infEDist y (R \ A k N) ≤ infEDist y (R \ A k M) :=
      infEDist_anti (sdiff_subset_sdiff_right (hAmono k hNM))
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hy h2)
  -- `A k N ⊆ G k N`: points of `A k N` are away from `R \ A k N`
  have hAG : ∀ k N, A k N ⊆ G k N := by
    intro k N y hy
    obtain ⟨V, hVo, hVB⟩ := he.isInducing.isOpen_iff.1 (hBo k N)
    have hyV : y ∈ V := by
      obtain ⟨p, hp, rfl⟩ := hy
      rw [← hVB] at hp
      exact hp
    have hdisj : V ∩ (R \ A k N) = ∅ := by
      ext z
      simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
      rintro hzV ⟨p, rfl⟩ hpA
      exact hpA ⟨p, by rw [← hVB]; exact hzV, rfl⟩
    have hncl : y ∉ closure (R \ A k N) := by
      rw [_root_.mem_closure_iff]
      push Not
      exact ⟨V, hVo, hyV, by rw [hdisj]⟩
    have h0 : infEDist y (A k N) = 0 :=
      infEDist_zero_of_mem hy
    change infEDist y (A k N) < infEDist y (R \ A k N)
    rw [h0, pos_iff_ne_zero]
    exact fun h => hncl (mem_closure_iff_infEDist_zero.2 h)
  -- `G k ·` covers `R`
  have hcover : ∀ k, R ⊆ ⋃ N, G k N := by
    rintro k _ ⟨p, rfl⟩
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 (hx.closure_eq ▸ mem_univ p) (r k)
      (hr k)
    refine mem_iUnion.2 ⟨j, hAG k j ⟨p, mem_iUnion₂.2 ⟨j, Finset.mem_range.2 j.lt_succ_self,
      mem_ball.2 ?_⟩, rfl⟩⟩
    exact hj
  -- `F k N ∩ R ⊆ e '' (closed balls)`
  set C : ℕ → ℕ → Set P :=
    fun k N => ⋃ j ∈ Finset.range (N + 1), closedBall (x j) (r k) with hC_def
  have hCc : ∀ k N, IsClosed (C k N) := fun k N =>
    isClosed_biUnion_finset fun j _ => isClosed_closedBall
  have hBC : ∀ k N, B k N ⊆ C k N := fun k N =>
    iUnion₂_mono fun j _ => ball_subset_closedBall
  have hFR : ∀ k N p, e p ∈ F k N → p ∈ C k N := by
    intro k N p hp
    have hcl : e p ∈ closure (A k N) := by
      by_cases hpA : e p ∈ A k N
      · exact subset_closure hpA
      · have h0 : infEDist (e p) (R \ A k N) = 0 :=
          infEDist_zero_of_mem ⟨⟨p, rfl⟩, hpA⟩
        have hp' : infEDist (e p) (A k N) ≤ infEDist (e p) (R \ A k N) := hp
        rw [h0, nonpos_iff_eq_zero] at hp'
        exact mem_closure_iff_infEDist_zero.2 hp'
    have hpB : p ∈ closure (B k N) := by
      rw [he.isInducing.closure_eq_preimage_closure_image]
      exact hcl
    exact closure_minimal (hBC k N) (hCc k N) hpB
  -- choose the radii indices
  obtain ⟨η, hηpos, hηsum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.ofReal_pos.2 hε).ne' ℕ
  have hstep : ∀ k, ∃ N, limsup (fun i => μ i {ω | X i ω ∉ G k N}) l ≤ η k := fun k =>
    exists_limsup_le_of_forall_ultrafilter hlim (hGo k) (hGmono k) (hcover k)
      (ENNReal.coe_pos.2 (hηpos k))
  choose N hN using hstep
  -- the compact set
  set K' : Set P := ⋂ k, C k (N k) with hK'_def
  have hK'c : IsCompact K' := by
    refine isCompact_iInter_of_cover (fun k => hCc k (N k))
      (Z := fun k => (Finset.range (N k + 1)).image x) (r := r) ?_ fun k => ?_
    · rw [hr_def]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    · intro y hy
      obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion₂.2 ⟨x j, Finset.mem_image_of_mem x hj, hy⟩
  refine ⟨e '' K', hK'c.image he.continuous, fun δ hδ => ?_⟩
  refine limsup_le_of_forall_ultrafilter fun U hU => ?_
  obtain ⟨ν, hν, hνR, hconv⟩ := hlim U hU
  -- every limit point puts mass at most `η k` outside `F k (N k)`
  have hνF : ∀ k, ν (F k (N k))ᶜ ≤ η k := by
    intro k
    have hlimU : limsup (fun i => μ i {ω | X i ω ∉ G k (N k)}) U ≤ η k :=
      (limsup_le_limsup_of_le hU (by isBoundedDefault) (by isBoundedDefault)).trans (hN k)
    have hport : limsup (fun i => μ i {ω | X i ω ∈ F k (N k)}) U ≤ ν (F k (N k)) :=
      hconv.limsup_measure_le_of_isClosed (hFc k (N k))
    rw [prob_compl_eq_one_sub (hFc k (N k)).measurableSet]
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have hev : ∀ᶠ i in (U : Filter ι), μ i {ω | X i ω ∉ G k (N k)} < c :=
      eventually_lt_of_limsup_lt (hlimU.trans_lt hc) (by isBoundedDefault)
    have hev' : ∀ᶠ i in (U : Filter ι), 1 - c ≤ μ i {ω | X i ω ∈ F k (N k)} := by
      filter_upwards [hev] with i hi
      have h1 : (1 : ℝ≥0∞) ≤ μ i {ω | X i ω ∈ F k (N k)} + μ i {ω | X i ω ∉ G k (N k)} := by
        rw [← measure_univ (μ := μ i)]
        refine (measure_mono fun ω _ => ?_).trans (measure_union_le _ _)
        by_cases hω : X i ω ∈ G k (N k)
        · exact Or.inl (hGF k (N k) hω)
        · exact Or.inr hω
      calc 1 - c ≤ 1 - μ i {ω | X i ω ∉ G k (N k)} := tsub_le_tsub_left hi.le _
        _ ≤ μ i {ω | X i ω ∈ F k (N k)} := tsub_le_iff_right.2 h1
    have h2 : 1 - c ≤ ν (F k (N k)) :=
      (le_limsup_of_frequently_le hev'.frequently (by isBoundedDefault)).trans hport
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) ≤ c + (1 - c) := le_add_tsub
      _ ≤ c + ν (F k (N k)) := add_le_add le_rfl h2
  -- hence `ν(Kᶜ) ≤ ∑ η k ≤ ε`
  have hKc : (e '' K')ᶜ ⊆ Rᶜ ∪ ⋃ k, (F k (N k))ᶜ := by
    intro y hy
    by_cases hyR : y ∈ R
    · obtain ⟨p, rfl⟩ := hyR
      refine Or.inr (mem_iUnion.2 ?_)
      by_contra hcon
      push Not at hcon
      exact hy ⟨p, mem_iInter.2 fun k => hFR k (N k) p (not_not.1 (hcon k)), rfl⟩
    · exact Or.inl hyR
  have hνK : ν (e '' K')ᶜ ≤ ENNReal.ofReal ε := by
    calc ν (e '' K')ᶜ ≤ ν Rᶜ + ν (⋃ k, (F k (N k))ᶜ) :=
          (measure_mono hKc).trans (measure_union_le _ _)
      _ ≤ 0 + ∑' k, (η k : ℝ≥0∞) := by
          rw [hνR]; exact add_le_add le_rfl ((measure_iUnion_le _).trans
            (ENNReal.tsum_le_tsum hνF))
      _ ≤ ENNReal.ofReal ε := by rw [zero_add]; exact hηsum.le
  have hT : IsClosed (thickening δ (e '' K'))ᶜ := isOpen_thickening.isClosed_compl
  have h1 : limsup (fun i => μ i {ω | X i ω ∈ (thickening δ (e '' K'))ᶜ}) (U : Filter ι) ≤
      ν (thickening δ (e '' K'))ᶜ := hconv.limsup_measure_le_of_isClosed hT
  have h2 : ν (thickening δ (e '' K'))ᶜ ≤ ν (e '' K')ᶜ :=
    measure_mono (compl_subset_compl.2 (self_subset_thickening hδ _))
  exact h1.trans (h2.trans hνK)

/-- **The converse of Prohorov's theorem, limit points on a Polish subset**, ultrafilter form
(Problem 1.12.3, p. 75): let `e : P → D` be a topological embedding of a Polish space `P` into
an arbitrary (possibly incomplete) metric space `D`. If along every ultrafilter finer than `l`
the net `Xα` converges weakly to a Borel probability measure `ν` with `ν((range e)ᶜ) = 0`, then
`Xα` is asymptotically tight. -/
theorem asymptoticallyTight_of_forall_ultrafilter_of_isEmbedding {P : Type*}
    [TopologicalSpace P] [PolishSpace P] {e : P → D} (he : Topology.IsEmbedding e)
    (hlim : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      ν (range e)ᶜ = 0 ∧ WeakConv μ X U ν) :
    AsymptoticallyTight μ X l := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable P
  exact asymptoticallyTight_of_forall_ultrafilter_of_isEmbedding_of_completeSpace he hlim

/-- **Problem 1.12.3** (p. 75): **the converse of Prohorov's theorem for nets.** Let `D` be a
metric space (not necessarily complete) and `D₀ ⊆ D` a subset that is Polish in the subspace
topology. If the net `Xα` is relatively compact in the sense that every subnet (nontrivial
filter `l' ≤ l`) has a further subnet `l'' ≤ l'` along which `Xα` converges weakly to a Borel
probability measure concentrated on `D₀` (`ν(D₀ᶜ) = 0`), then `Xα` is asymptotically tight.
The hypothesis is slightly weaker than the book's (see the module docstring). -/
theorem asymptoticallyTight_of_isRelativelyCompact_of_polishSpace {D₀ : Set D} [PolishSpace D₀]
    (hrc : ∀ l' : Filter ι, l' ≤ l → l'.NeBot → ∃ l'' : Filter ι, l'' ≤ l' ∧ l''.NeBot ∧
      ∃ ν : Measure D, IsProbabilityMeasure ν ∧ ν D₀ᶜ = 0 ∧ WeakConv μ X l'' ν) :
    AsymptoticallyTight μ X l := by
  refine asymptoticallyTight_of_forall_ultrafilter_of_isEmbedding (e := ((↑) : D₀ → D))
    Topology.IsEmbedding.subtypeVal fun U hU => ?_
  obtain ⟨l'', hl'', hne, ν, hν, hνS, hconv⟩ := hrc U hU inferInstance
  have : l'' = U := Ultrafilter.unique U hl''
  exact ⟨ν, hν, by rwa [Subtype.range_coe], this ▸ hconv⟩

/-- A net converging weakly to a Borel probability measure concentrated on the image of a
topological embedding of a Polish space into an arbitrary metric space is asymptotically tight
(the case of a single limit point of Problem 1.12.3, p. 75). -/
theorem WeakConv.asymptoticallyTight_of_isEmbedding {P : Type*} [TopologicalSpace P]
    [PolishSpace P] {e : P → D} (he : Topology.IsEmbedding e) {L : Measure D}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) (hL : L (range e)ᶜ = 0) :
    AsymptoticallyTight μ X l :=
  asymptoticallyTight_of_forall_ultrafilter_of_isEmbedding he fun _ hU =>
    ⟨L, inferInstance, hL, fun f => (h f).mono_left hU⟩

/-- A net converging weakly to a Borel probability measure on a Polish space `D`, metrized by
any compatible metric (complete or not), is asymptotically tight (compare Lemma 1.3.8 (ii),
p. 20, which assumes a tight limit). -/
theorem WeakConv.asymptoticallyTight_of_polishSpace [PolishSpace D] {L : Measure D}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) : AsymptoticallyTight μ X l :=
  h.asymptoticallyTight_of_isEmbedding Topology.IsEmbedding.id (by simp)

/-- Non-vacuity of Problem 1.12.3 for an incomplete space: on `D = (0, 1)` with the usual
(incomplete) metric, which is Polish, the constant net at `1/2` converges weakly to the Dirac
measure and is therefore asymptotically tight. -/
example :
    AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
      (fun (_ : ℕ) (_ : Unit) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1)) atTop := by
  have : PolishSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  refine WeakConv.asymptoticallyTight_of_polishSpace
    (L := Measure.dirac (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1)) fun f => ?_
  simp only [outerExp_const, integral_dirac]
  exact tendsto_const_nhds

/-- Non-vacuity of `asymptoticallyTight_of_isRelativelyCompact_of_polishSpace` itself: in
`D = ℝ` with the Polish subset `D₀ = (0, 1)`, the constant net at `1/2`, every subnet converging
to `δ_{1/2}`. -/
example : AsymptoticallyTight (fun _ : ℕ => Measure.dirac ())
    (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ)) atTop := by
  have : PolishSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  refine asymptoticallyTight_of_isRelativelyCompact_of_polishSpace (D₀ := Ioo (0 : ℝ) 1)
    fun l' _ hne => ⟨l', le_rfl, hne, Measure.dirac (1 / 2), inferInstance, ?_, fun f => ?_⟩
  · rw [Measure.dirac_apply' _ isOpen_Ioo.measurableSet.compl]
    simp only [indicator, mem_compl_iff, mem_Ioo]
    norm_num
  · simp only [outerExp_const, integral_dirac]
    exact tendsto_const_nhds

end EmpiricalProcess
