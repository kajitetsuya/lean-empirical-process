/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Prohorov
import EmpiricalProcess.Weak.LInfty

/-!
# The converse of Prohorov's theorem for nets: Problem 1.12.3

van der Vaart and Wellner (2023), Problem 1.12.3 (p. 75): a relatively compact net `Xα` of
arbitrary maps into a metric space `D`, all of whose limit points concentrate on a fixed Polish
subset `D₀ ⊆ D`, is asymptotically tight.

## Main declarations

* `exists_limsup_le_of_forall_ultrafilter`: the key step. If along every ultrafilter finer than
  `l` the net converges weakly to a Borel probability measure concentrated on `S`, and
  `G₀ ⊆ G₁ ⊆ ⋯` are open sets covering `S`, then for every `η > 0` some `N` has
  `limsup_α P*(Xα ∉ G_N) ≤ η`.
* `asymptoticallyTight_of_forall_ultrafilter`: the converse of Prohorov's theorem with limit
  points along ultrafilters.
* `asymptoticallyTight_of_isRelativelyCompact`: **Problem 1.12.3** (p. 75) with relative
  compactness in the book's sense (every subnet has a further subnet that converges weakly).
* `WeakConv.asymptoticallyTight_of_isSeparable`: a net converging weakly to a Borel probability
  measure concentrated on a separable set of a complete space is asymptotically tight (the case
  of a single limit point; it shows that the hypotheses of Problem 1.12.3 can hold).

## Deviations

* The book assumes that the limit points concentrate on a Polish subset `D₀` of an arbitrary
  metric space `D`. Here `D` is complete and the limit points concentrate on a separable set
  `S` (not necessarily measurable; the hypothesis is `ν(Sᶜ) = 0` for the outer measure). For
  complete `D` every Polish subset is separable, so the book's statement is the special case
  of a complete `D`. Completeness is used to make the constructed set compact. Incomplete `D`
  is not covered here (for instance `D = D₀ = (0, 1)`, which is Polish but not complete for the
  usual metric); the book's statement for an arbitrary metric space `D` and a Polish `D₀` is
  `asymptoticallyTight_of_isRelativelyCompact_of_polishSpace` (`Weak.ProhorovConversePolish`).
* Relative compactness is weakened: it suffices that every subnet has a further subnet that
  converges weakly to *some* Borel probability measure concentrated on `S` (the book: every
  limit point concentrates on `D₀`). Subnets are finer nontrivial filters, as in
  `isRelativelyCompact` (`Weak.Prohorov`).
* The proof does not use the book's route (compactness of the set of limit points for the
  bounded Lipschitz metric, then Problem 1.12.1). Instead, the finite unions `G_N` of balls of
  radius `1/k` around a dense sequence of `S` are shown to carry asymptotic mass `≥ 1 − η` by
  passing to an ultrafilter that contains the sets `{α : P*(Xα ∉ G_N) > η}` for all `N` at
  once; the compact set is then built as in Theorem 1.5.6 (`isCompact_iInter_of_cover`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {D : Type*} [MetricSpace D]
  [MeasurableSpace D] [BorelSpace D] {X : ∀ i, Ω i → D}

/-- **The key step of the converse of Prohorov's theorem** (Problem 1.12.3, p. 75): if along every
ultrafilter finer than `l` the net `Xα` converges weakly to a Borel probability measure `ν` with
`ν(Sᶜ) = 0`, and `G₀ ⊆ G₁ ⊆ ⋯` are open sets with `S ⊆ ⋃ G_N`, then for every `η > 0` there
is `N` with `limsup_α P*(Xα ∉ G_N) ≤ η`. -/
theorem exists_limsup_le_of_forall_ultrafilter {S : Set D}
    (hlim : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      ν Sᶜ = 0 ∧ WeakConv μ X U ν)
    {G : ℕ → Set D} (hGo : ∀ N, IsOpen (G N)) (hGm : Monotone G) (hSG : S ⊆ ⋃ N, G N)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ N, limsup (fun i => μ i {ω | X i ω ∉ G N}) l ≤ η := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ι → ℝ≥0∞, f = fun N i => μ i {ω | X i ω ∈ (G N)ᶜ} := ⟨_, rfl⟩
  have hcon' : ∀ N, η < limsup (f N) l := fun N => by rw [hf]; exact hcon N
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ → Set ι, A = fun N => {i | η < f N i} := ⟨_, rfl⟩
  have hfreq : ∀ N, ∃ᶠ i in l, i ∈ A N := fun N => by
    rw [hA_def]; exact frequently_lt_of_lt_limsup (by isBoundedDefault) (hcon' N)
  have hA : Antitone A := by
    intro N M hNM i hi
    rw [hA_def, hf] at hi ⊢
    exact lt_of_lt_of_le hi (measure_mono (by intro ω hω h'; exact hω (hGm hNM h')))
  have hdir : Directed (· ≥ ·) fun N => l ⊓ 𝓟 (A N) := by
    intro N M
    refine ⟨max N M, ?_, ?_⟩
    · exact inf_le_inf_left _ (principal_mono.2 (hA (le_max_left N M)))
    · exact inf_le_inf_left _ (principal_mono.2 (hA (le_max_right N M)))
  have hl' : (⨅ N, l ⊓ 𝓟 (A N)).NeBot :=
    iInf_neBot_of_directed' hdir fun N => frequently_iff_neBot.1 (hfreq N)
  obtain ⟨U, hU_def⟩ : ∃ U : Ultrafilter ι, U = Ultrafilter.of (⨅ N, l ⊓ 𝓟 (A N)) := ⟨_, rfl⟩
  have hUN : ∀ N, (U : Filter ι) ≤ l ⊓ 𝓟 (A N) := fun N => by
    rw [hU_def]; exact (Ultrafilter.of_le _).trans (iInf_le _ N)
  obtain ⟨ν, hν, hνS, hconv⟩ := hlim U ((hUN 0).trans inf_le_left)
  have hge : ∀ N, η ≤ ν (G N)ᶜ := by
    intro N
    have hAU : A N ∈ (U : Filter ι) := (hUN N).trans inf_le_right (mem_principal_self _)
    have hev : ∀ᶠ i in (U : Filter ι), η ≤ f N i := by
      refine Filter.mem_of_superset hAU fun i hi => ?_
      rw [hA_def] at hi
      exact le_of_lt (show η < f N i from hi)
    have h1 : η ≤ limsup (f N) U := le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)
    have h2 : limsup (f N) U ≤ ν (G N)ᶜ := by
      rw [hf]; exact hconv.limsup_measure_le_of_isClosed (hGo N).isClosed_compl
    exact h1.trans h2
  have hlimν : Tendsto (fun N => ν (G N)ᶜ) atTop (𝓝 (ν (⋂ N, (G N)ᶜ))) :=
    tendsto_measure_iInter_atTop (fun N => (hGo N).isClosed_compl.measurableSet.nullMeasurableSet)
      (fun N M hNM => compl_subset_compl.2 (hGm hNM)) ⟨0, measure_ne_top _ _⟩
  have hzero : ν (⋂ N, (G N)ᶜ) = 0 := by
    refine measure_mono_null ?_ hνS
    rw [← compl_iUnion]
    exact compl_subset_compl.2 hSG
  rw [hzero] at hlimν
  exact absurd (ge_of_tendsto' hlimν hge) (not_le.2 hη)

/-- **The converse of Prohorov's theorem**, ultrafilter form (Problem 1.12.3, p. 75): let `D` be
complete and `S ⊆ D` separable. If along every ultrafilter finer than `l` the net `Xα` converges
weakly to a Borel probability measure `ν` with `ν(Sᶜ) = 0`, then `Xα` is asymptotically
tight. -/
theorem asymptoticallyTight_of_forall_ultrafilter [CompleteSpace D] {S : Set D}
    (hS : TopologicalSpace.IsSeparable S)
    (hlim : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∃ ν : Measure D, IsProbabilityMeasure ν ∧
      ν Sᶜ = 0 ∧ WeakConv μ X U ν) :
    AsymptoticallyTight μ X l := by
  classical
  intro ε hε
  obtain ⟨c, hc, hSc⟩ := hS
  rcases c.eq_empty_or_nonempty with rfl | hne
  · -- `S` is empty
    rw [closure_empty, subset_empty_iff] at hSc
    subst hSc
    refine ⟨∅, isCompact_empty, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := exists_limsup_le_of_forall_ultrafilter (S := ∅) hlim
      (G := fun _ => ∅) (fun _ => isOpen_empty) (fun _ _ _ => le_rfl) (empty_subset _)
      (ENNReal.ofReal_pos.2 hε)
    simpa [thickening_empty] using hN
  obtain ⟨x, rfl⟩ := hc.exists_eq_range hne
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ → ℝ, r = fun k : ℕ => 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hr : ∀ k, 0 < r k := fun k => by rw [hr_def]; exact Nat.one_div_pos_of_nat
  obtain ⟨η, hη_def⟩ : ∃ η : ℕ → ℝ, η = fun k : ℕ => ε * (1 / 2) ^ (k + 1) := ⟨_, rfl⟩
  have hη : ∀ k, 0 < η k := fun k => by rw [hη_def]; positivity
  have hcover : ∀ k, S ⊆ ⋃ N, ⋃ j ∈ Finset.range N, ball (x j) (r k) := by
    intro k s hs
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 (hSc hs) (r k) (hr k)
    exact mem_iUnion.2 ⟨j + 1, mem_iUnion₂.2 ⟨j, Finset.mem_range.2 j.lt_succ_self,
      mem_ball.2 hj⟩⟩
  have hstep : ∀ k, ∃ N, limsup (fun i => μ i {ω | X i ω ∉
      ⋃ j ∈ Finset.range N, ball (x j) (r k)}) l ≤ ENNReal.ofReal (η k) := fun k =>
    exists_limsup_le_of_forall_ultrafilter hlim
      (G := fun N => ⋃ j ∈ Finset.range N, ball (x j) (r k))
      (fun N => isOpen_biUnion fun j _ => isOpen_ball)
      (fun N M hNM => biUnion_subset_biUnion_left fun j hj =>
        Finset.mem_coe.2 (Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hNM)))
      (hcover k) (ENNReal.ofReal_pos.2 (hη k))
  choose N hN using hstep
  obtain ⟨K, hK_def⟩ : ∃ K : ℕ → Set D,
      K = fun k => ⋃ j ∈ Finset.range (N k), closedBall (x j) (r k) := ⟨_, rfl⟩
  have hKc : ∀ k, IsClosed (K k) := fun k => by
    rw [hK_def]; exact isClosed_biUnion_finset fun j _ => isClosed_closedBall
  have hrlim : Tendsto r atTop (𝓝 0) := by
    rw [hr_def]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hZ : ∀ k, K k ⊆ ⋃ z ∈ (Finset.range (N k)).image x, closedBall z (r k) := by
    intro k y hy
    rw [hK_def] at hy
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨x j, Finset.mem_image_of_mem x hj, hy⟩
  refine ⟨⋂ k, K k, isCompact_iInter_of_cover hKc hrlim hZ, fun δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := exists_iInter_le_subset_thickening hKc hrlim hZ hδ
  set s := Finset.range (m + 1)
  calc limsup (fun i => μ i {ω | X i ω ∉ thickening δ (⋂ k, K k)}) l
      ≤ limsup (fun i => ∑ k ∈ s, μ i {ω | X i ω ∉
          ⋃ j ∈ Finset.range (N k), ball (x j) (r k)}) l := by
        refine limsup_mono_ennreal fun i => (measure_mono ?_).trans
          (measure_biUnion_finset_le s _)
        intro ω hω
        by_contra hcon
        have hin : ∀ k ∈ s, X i ω ∈ ⋃ j ∈ Finset.range (N k), ball (x j) (r k) :=
          fun k hk => by
            by_contra h
            exact hcon (mem_iUnion₂.2 ⟨k, hk, h⟩)
        refine hω (hm (mem_iInter₂.2 fun k hk => ?_))
        obtain ⟨j, hj, hjb⟩ := mem_iUnion₂.1 (hin k hk)
        rw [hK_def]
        exact mem_iUnion₂.2 ⟨j, hj, ball_subset_closedBall hjb⟩
    _ ≤ ∑ k ∈ s, limsup (fun i => μ i {ω | X i ω ∉
          ⋃ j ∈ Finset.range (N k), ball (x j) (r k)}) l := limsup_sum_le_ennreal _ _
    _ ≤ ∑ k ∈ s, ENNReal.ofReal (η k) := Finset.sum_le_sum fun k _ => hN k
    _ = ENNReal.ofReal (∑ k ∈ s, η k) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => (hη k).le).symm
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hg := sum_geometric_two_le (m + 1)
        calc ∑ k ∈ s, η k = ε / 2 * ∑ k ∈ s, (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [hη_def, pow_succ]
              ring
          _ ≤ ε / 2 * 2 := by gcongr
          _ = ε := by ring

/-- **Problem 1.12.3** (p. 75): **the converse of Prohorov's theorem for nets.** Let `D` be a
complete metric space and `S ⊆ D` separable. If the net `Xα` is relatively compact in the sense
that every subnet (nontrivial filter `l' ≤ l`) has a further subnet `l'' ≤ l'` along which `Xα`
converges weakly to a Borel probability measure concentrated on `S`, then `Xα` is asymptotically
tight. See the module docstring for the deviations from the book (completeness of `D`,
separable instead of Polish `D₀`). -/
theorem asymptoticallyTight_of_isRelativelyCompact [CompleteSpace D] {S : Set D}
    (hS : TopologicalSpace.IsSeparable S)
    (hrc : ∀ l' : Filter ι, l' ≤ l → l'.NeBot → ∃ l'' : Filter ι, l'' ≤ l' ∧ l''.NeBot ∧
      ∃ ν : Measure D, IsProbabilityMeasure ν ∧ ν Sᶜ = 0 ∧ WeakConv μ X l'' ν) :
    AsymptoticallyTight μ X l := by
  refine asymptoticallyTight_of_forall_ultrafilter hS fun U hU => ?_
  obtain ⟨l'', hl'', hne, ν, hν, hνS, hconv⟩ := hrc U hU inferInstance
  have : l'' = U := Ultrafilter.unique U hl''
  exact ⟨ν, hν, hνS, this ▸ hconv⟩

/-- A net converging weakly to a Borel probability measure concentrated on a separable subset of a
complete metric space is asymptotically tight (the case of a single limit point of
Problem 1.12.3, p. 75; compare Lemma 1.3.8 (ii)). This shows that the hypotheses of
`asymptoticallyTight_of_isRelativelyCompact` can hold. -/
theorem WeakConv.asymptoticallyTight_of_isSeparable [CompleteSpace D] {L : Measure D}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hLS : L Sᶜ = 0) : AsymptoticallyTight μ X l :=
  asymptoticallyTight_of_isRelativelyCompact hS fun l' hl' _ =>
    ⟨l', le_rfl, inferInstance, L, inferInstance, hLS, fun f => (h f).mono_left hl'⟩

end EmpiricalProcess
