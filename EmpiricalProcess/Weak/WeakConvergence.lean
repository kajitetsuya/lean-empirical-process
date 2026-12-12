/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Argmax
import EmpiricalProcess.Weak.MarginalLimit
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence: the rest of §1.3

van der Vaart and Wellner (2023), §1.3, pp. 15–28.

## Main declarations

* `borel_eq_iSup_comap_boundedContinuous`: **Lemma 1.3.1** (p. 15).
* `exists_totallyBounded_of_isSeparable`, `exists_isSeparable_of_totallyBounded`,
  `exists_totallyBounded_of_isTight`, `isTight_of_isSeparable`, `isTight_of_polishSpace`:
  **Lemma 1.3.2** (p. 16; the Polish case for a Polish space `D` only).
* `limsup_outerLIntegral_le_of_usc`, `WeakConv.eventually_outerExp_lt_of_usc`,
  `WeakConv.eventually_lt_innerExp_of_lsc`, `WeakConv.tendsto_measure_of_null_frontier`,
  `weakConv_of_forall_isOpen`, `weakConv_of_lipschitz`, `weakConv_of_null_frontier`,
  `weakConv_tfae`: **Theorem 1.3.4** (portmanteau, p. 17), all seven statements ((iv), (v)
  only for bounded `f`; the book's one-sided-bounded case is not formalized because `outerExp`
  and `innerExp` are defined for bounded maps).
* `WeakConv.map_of_ae_continuousAt` (and `'`, `''`), `aemeasurable_of_ae_continuousAt`,
  `aemeasurable_of_ae_continuousAt_of_pseudoMetrizable`: **Theorem 1.3.6** (continuous mapping,
  p. 19) for maps continuous on a set of full limit measure.
* `weakConv_subtype_iff`: **Theorem 1.3.10** (p. 22).
* `asymptoticallyTight_iff_isOpen` (**Problem 1.3.6**, p. 26),
  `AsymptoticallyTight.comp_continuous`, `AsymptoticallyMeasurable.comp_continuous`
  (**Problem 1.3.7** (i), (ii), p. 27).

## Conventions (the library's own)

* As in `EmpiricalProcess.Weak.Basic`, `μ i s` for an arbitrary set `s` is the outer probability
  `P*(s)`, and the inner probability `P_*(s)` is written `1 − P*(sᶜ)` (p. 6).
* The library's real outer and inner expectations `outerExp`, `innerExp` are those of bounded
  maps. Statements (iv) and (v) of Theorem 1.3.4 are therefore stated for **bounded** semicontinuous
  `f` (the book: bounded below, resp. above). A `liminf`/`limsup` inequality for a bounded real net
  is written in the equivalent form "every number strictly below (above) the bound is eventually
  exceeded (undercut)", which also makes sense along the trivial filter.
* Statement (vi) quantifies over all measurable `B`; this is "every Borel `B`" exactly under
  `BorelSpace D`. Under `OpensMeasurableSpace D` it is a condition on more sets, and the
  equivalence still holds.

## Formalized elsewhere

Theorem 1.3.9 (Prohorov, nets and sequences) is in `EmpiricalProcess.Weak.Prohorov`; Lemmas
1.3.12 (ii) and 1.3.13 are in `EmpiricalProcess.Weak.SeparatingClasses`.

## Not formalized

* Example 1.3.5 (viii)–(x) and (A)–(C); the Cramér–Wold device for measurable vectors is used
  from Mathlib in `EmpiricalProcess.Weak.FiniteDimCLT`.
* Example 1.3.11. Theorem 1.3.14 is in `EmpiricalProcess.Weak.WeakConvThroughMaps`.
* Problems 1.3.1–1.3.5 and 1.3.8–1.3.14.
* The case of Lemma 1.3.2 of a measure giving mass one to a Polish subset of `D` is in
  `EmpiricalProcess.Weak.UlamTight` (`isTight_of_polishSpace_subset`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Lemma 1.3.1 -/

/-- **Lemma 1.3.1** (p. 15): the Borel σ-field of a (pseudo)metric space is the smallest σ-field
making all bounded continuous real functions measurable. -/
theorem borel_eq_iSup_comap_boundedContinuous (D : Type*) [PseudoMetricSpace D] :
    borel D = ⨆ f : D →ᵇ ℝ, MeasurableSpace.comap f (borel ℝ) := by
  refine le_antisymm ?_ (iSup_le fun f => ?_)
  · rw [borel_eq_generateFrom_isClosed]
    refine MeasurableSpace.generateFrom_le fun F hF => ?_
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact MeasurableSpace.measurableSet_empty _
    -- `F` is the zero set of `x ↦ d(x, F) ∧ 1`
    set g : D →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => min (infDist x F) 1, (continuous_infDist_pt F).min continuous_const⟩ 1
      (fun x y => by
        have h1 : 0 ≤ min (infDist x F) 1 := le_min infDist_nonneg zero_le_one
        have h2 : 0 ≤ min (infDist y F) 1 := le_min infDist_nonneg zero_le_one
        have h3 := min_le_right (infDist x F) 1
        have h4 := min_le_right (infDist y F) 1
        simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
        constructor <;> linarith)
    have hF' : F = g ⁻¹' {0} := by
      ext x
      simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
        mem_preimage, mem_singleton_iff]
      rw [hF.mem_iff_infDist_zero hne]
      constructor
      · intro h; rw [h]; simp
      · intro h
        rcases min_eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · exact absurd h1 one_ne_zero
    rw [hF']
    exact le_iSup (fun f : D →ᵇ ℝ => MeasurableSpace.comap f (borel ℝ)) g _
      ⟨{0}, measurableSet_singleton 0, rfl⟩
  · exact (f.continuous.borel_measurable).comap_le

/-! ### Lemma 1.3.2: separability, pre-tightness and tightness -/

section Lemma132

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- **Lemma 1.3.2, separable ⇒ pre-tight** (p. 16): a finite Borel measure that is concentrated
on a separable set (`L(Sᶜ) = 0`) is pre-tight: for every `ε > 0` some totally bounded,
measurable `K` has `L(Kᶜ) ≤ ε` (equivalently `L(K) ≥ 1 − ε` for a probability measure). The
book's proof: finitely many `1/j`-balls around a dense sequence carry mass `≥ 1 − ε/2ʲ`, and
their intersection over `j` is totally bounded. The tolerances `ε/2ʲ` are replaced by any
positive summable sequence with sum `< ε`. -/
theorem exists_totallyBounded_of_isSeparable (L : Measure D) [IsFiniteMeasure L] {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hL : L Sᶜ = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set D, MeasurableSet K ∧ TotallyBounded K ∧ L Kᶜ ≤ ε := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨∅, MeasurableSet.empty, totallyBounded_empty, by rw [compl_empty] at *; simp [hL]⟩
  obtain ⟨c, hc, hSc⟩ := hS
  have hcne : c.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hSne
    simpa [h] using hSc hx
  obtain ⟨x, rfl⟩ := hc.exists_eq_range hcne
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  set U : ℕ → ℕ → Set D := fun j N => ⋃ m ∈ Finset.range N, ball (x m) (1 / ((j : ℝ) + 1))
    with hUdef
  have hUo : ∀ j N, IsOpen (U j N) := fun j N =>
    isOpen_biUnion fun m _ => isOpen_ball
  have hN : ∀ j, ∃ N, L (U j N)ᶜ ≤ ε' j := by
    intro j
    have hanti : Antitone fun N => (U j N)ᶜ := fun N₁ N₂ h => compl_subset_compl.2
      (biUnion_subset_biUnion_left fun m hm => Finset.mem_range.2
        ((Finset.mem_range.1 hm).trans_le h))
    have hlim := tendsto_measure_iInter_atTop (μ := L)
      (fun N => (hUo j N).measurableSet.compl.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h0 : L (⋂ N, (U j N)ᶜ) = 0 := by
      refine measure_mono_null (fun y hy => ?_) hL
      intro hyS
      obtain ⟨m, hm⟩ := mem_closure_range_iff.1 (hSc hyS) _ (Nat.one_div_pos_of_nat (n := j))
      exact (mem_iInter.1 hy (m + 1)) (mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self m))
        (mem_ball.2 hm))
    rw [h0] at hlim
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.coe_pos.2 (hε'pos j)))).exists
    exact ⟨N, hN.le⟩
  choose N hN using hN
  refine ⟨⋂ j, U j (N j), MeasurableSet.iInter fun j => (hUo j (N j)).measurableSet, ?_, ?_⟩
  · refine totallyBounded_iff.2 fun r hr => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
    refine ⟨x '' (Finset.range (N j) : Set ℕ), (Finset.range (N j)).finite_toSet.image x,
      fun y hy => ?_⟩
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 (mem_iInter.1 hy j)
    exact mem_biUnion (mem_image_of_mem x hm) (ball_subset_ball hj.le hym)
  · rw [compl_iInter]
    calc L (⋃ j, (U j (N j))ᶜ) ≤ ∑' j, L (U j (N j))ᶜ := measure_iUnion_le _
      _ ≤ ∑' j, (ε' j : ℝ≥0∞) := ENNReal.tsum_le_tsum hN
      _ ≤ ε := hε'sum.le

omit [OpensMeasurableSpace D] in
/-- **Lemma 1.3.2, pre-tight ⇒ separable** (p. 16): a pre-tight measure is concentrated on a
separable set (a countable union of totally bounded sets). -/
theorem exists_isSeparable_of_totallyBounded (L : Measure D)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set D, MeasurableSet K ∧ TotallyBounded K ∧ L Kᶜ ≤ ε) :
    ∃ S : Set D, MeasurableSet S ∧ TopologicalSpace.IsSeparable S ∧ L Sᶜ = 0 := by
  choose K hKm hKt hKL using fun n : ℕ =>
    h (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine ⟨⋃ n, K n, MeasurableSet.iUnion hKm,
    TopologicalSpace.IsSeparable.iUnion fun n => (hKt n).isSeparable, ?_⟩
  refine le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n => ?_) zero_le
  exact (measure_mono (compl_subset_compl.2 (subset_iUnion K n))).trans (hKL n)

omit [PseudoMetricSpace D] [OpensMeasurableSpace D] in
/-- For a probability measure, `L(Kᶜ) ≤ ε` gives `L(K) ≥ 1 − ε` (measurable `K`). -/
theorem ofReal_one_sub_le_of_compl_le (L : Measure D) [IsProbabilityMeasure L] {K : Set D}
    (hK : MeasurableSet K) {ε : ℝ} (hε : 0 ≤ ε) (h : L Kᶜ ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (1 - ε) ≤ L K := by
  rw [ENNReal.ofReal_sub _ hε, ENNReal.ofReal_one]
  calc 1 - ENNReal.ofReal ε ≤ 1 - L Kᶜ := tsub_le_tsub_left h 1
    _ = L K := by
      rw [prob_compl_eq_one_sub hK, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- **Lemma 1.3.2, separable ⇒ tight on a complete space** (p. 16): on a complete (pseudo)metric
space a Borel probability measure concentrated on a separable set is tight, in the form
`L(K) ≥ 1 − ε` for a compact `K` used in `EmpiricalProcess.Weak.Portmanteau`. Together with
`exists_isSeparable_of_totallyBounded` and `exists_totallyBounded_of_isTight` this gives the
equivalence of separability, pre-tightness and tightness on complete spaces. Mathlib's form
`IsTightMeasureSet {L}`, for finite measures, is `isTightMeasureSet_singleton_of_isSeparable`
and `isTightMeasureSet_singleton_iff_exists_isSeparable` (`Weak.UlamTight`). -/
theorem isTight_of_isSeparable [CompleteSpace D] (L : Measure D) [IsProbabilityMeasure L]
    {S : Set D} (hS : TopologicalSpace.IsSeparable S) (hL : L Sᶜ = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K := by
  intro ε hε
  obtain ⟨K, hKm, hKt, hKL⟩ :=
    exists_totallyBounded_of_isSeparable L hS hL (ENNReal.ofReal_pos.2 hε)
  refine ⟨closure K, hKt.closure.isCompact_of_isClosed isClosed_closure,
    (ofReal_one_sub_le_of_compl_le L hKm hε.le hKL).trans (measure_mono subset_closure)⟩

/-- **Lemma 1.3.2, tight ⇒ pre-tight** (p. 16; a compact set is totally bounded). -/
theorem exists_totallyBounded_of_isTight (L : Measure D) [IsProbabilityMeasure L]
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set D, MeasurableSet K ∧ TotallyBounded K ∧ L Kᶜ ≤ ε := by
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hne
  · exact ⟨∅, MeasurableSet.empty, totallyBounded_empty, le_top⟩
  obtain ⟨K, hK, hLK⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' hne)
  refine ⟨closure K, isClosed_closure.measurableSet, hK.closure.totallyBounded, ?_⟩
  rw [prob_compl_eq_one_sub isClosed_closure.measurableSet, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (ε.toReal + (1 - ε.toReal)) := by simp
    _ ≤ ENNReal.ofReal ε.toReal + ENNReal.ofReal (1 - ε.toReal) := ENNReal.ofReal_add_le
    _ ≤ ε + L (closure K) := by
      rw [ENNReal.ofReal_toReal hne]
      exact add_le_add le_rfl (hLK.trans (measure_mono subset_closure))

/-- **Lemma 1.3.2, Polish measures are tight** (p. 16), for a Borel probability measure on a
Polish space (the book: a measure giving mass one to a Polish subset; that case is
`isTight_of_polishSpace_subset` in `Weak.UlamTight`). From Mathlib's
`isTightMeasureSet_singleton`. -/
theorem isTight_of_polishSpace [PolishSpace D] [BorelSpace D] (L : Measure D)
    [IsProbabilityMeasure L] :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K := by
  intro ε hε
  obtain ⟨K, hK, hKL⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := L)) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  exact ⟨K, hK, ofReal_one_sub_le_of_compl_le L hK.isClosed.measurableSet hε.le
    (hKL L (mem_singleton L))⟩

end Lemma132

/-! ### Inner probabilities and inner expectations of indicators -/

section Indicator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `E_* 1_A = 1 − P*(Aᶜ) = P_*(A)` (p. 6). -/
theorem innerExp_indicator_one (A : Set Ω) :
    innerExp μ (A.indicator fun _ => (1 : ℝ)) = 1 - (μ Aᶜ).toReal := by
  have hb : IsBoundedMap (Aᶜ.indicator fun _ : Ω => (1 : ℝ)) := ⟨1, fun ω => by
    by_cases h : ω ∈ Aᶜ <;> simp [h]⟩
  have heq : (fun ω => -(A.indicator (fun _ => (1 : ℝ)) ω)) =
      fun ω => Aᶜ.indicator (fun _ => (1 : ℝ)) ω + (-1) := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [innerExp, heq, outerExp_add_const hb, outerExp_indicator_const Aᶜ zero_le_one, one_mul]
  ring

/-- `P_*(A) ≤ P*(A)` for a probability measure, with `P_*(A) = 1 − P*(Aᶜ)`. -/
theorem one_sub_measure_compl_le (A : Set Ω) : 1 - μ Aᶜ ≤ μ A := by
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = μ (A ∪ Aᶜ) := by rw [union_compl_self, measure_univ]
    _ ≤ μ A + μ Aᶜ := measure_union_le _ _

end Indicator

/-! ### Theorem 1.3.4: the portmanteau theorem -/

section Portmanteau

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {D : Type*}
  [TopologicalSpace D] [MeasurableSpace D]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → D}
  {l : Filter ι} {L : Measure D}

/-- **Theorem 1.3.4, (ii) ⇔ (iii)** (p. 17, "by taking complements"): the open-set inequality
`liminf P_*(Xα ∈ G) ≥ L(G)` for an open `G` is the closed-set inequality for `Gᶜ`. -/
theorem le_liminf_one_sub_iff_limsup_le [OpensMeasurableSpace D] [IsProbabilityMeasure L]
    {G : Set D} (hG : IsOpen G) :
    L G ≤ liminf (fun i => 1 - μ i {ω | X i ω ∉ G}) l ↔
      limsup (fun i => μ i {ω | X i ω ∈ Gᶜ}) l ≤ L Gᶜ := by
  rcases l.eq_or_neBot with rfl | hne
  · simp
  rw [ENNReal.liminf_const_sub _ _ ENNReal.one_ne_top,
    prob_compl_eq_one_sub hG.measurableSet]
  have hle : limsup (fun i => μ i {ω | X i ω ∉ G}) l ≤ 1 :=
    limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun i => prob_le_one)
  have hLG : L G ≤ 1 := prob_le_one
  change L G ≤ 1 - limsup (fun i => μ i {ω | X i ω ∉ G}) l ↔
    limsup (fun i => μ i {ω | X i ω ∉ G}) l ≤ 1 - L G
  rw [ENNReal.le_sub_iff_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top hle) hle,
    ENNReal.le_sub_iff_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top hLG) hLG, add_comm]

/-- **Theorem 1.3.4, (iii) ⇒ (v)** (p. 17), `[0, ∞]`-valued form for a bounded upper
semicontinuous `g ≥ 0`: if `limsup P*(Xα ∈ F) ≤ L(F)` for every closed `F`, then
`limsup E* g(Xα) ≤ ∫ g dL`. The proof is that of `limsup_outerLIntegral_le_of_forall_isClosed`
(the case of continuous `g`), which uses only that the level sets `{g ≥ c}` are closed; it is
the book's proof of (ii) ⇒ (iv) (p. 18) applied to `−g`. -/
theorem limsup_outerLIntegral_le_of_usc [OpensMeasurableSpace D]
    (hF : ∀ F : Set D, IsClosed F → limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤ L F)
    {g : D → ℝ≥0} (hg : UpperSemicontinuous g) (hgb : ∃ C, ∀ x, g x ≤ C) :
    limsup (fun i => outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) l ≤ ∫⁻ x, g x ∂L := by
  rcases l.eq_or_neBot with rfl | hne
  · simp
  obtain ⟨C0, hC0⟩ := hgb
  set C : ℝ≥0 := C0 + 1 with hCdef
  have hC : ∀ x, g x ≤ C := fun x => (hC0 x).trans le_self_add
  have hCpos : 0 < C := add_pos_of_nonneg_of_pos (zero_le) one_pos
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ε)
  have hkpos : (0 : ℝ≥0) < k := (div_pos hCpos hε).trans hk
  set t : ℝ≥0 := C / k with htdef
  have ht : 0 < t := div_pos hCpos hkpos
  have htε : t ≤ ε := by
    rw [htdef, div_le_iff₀ hkpos, mul_comm]
    exact ((div_lt_iff₀ hε).1 hk).le
  have hCk : C = k * t := by
    rw [htdef, mul_div_cancel₀ _ hkpos.ne']
  set F : ℕ → Set D := fun j => {x | ((j : ℝ≥0) + 1) * t ≤ g x} with hFdef
  have hFc : ∀ j, IsClosed (F j) := fun j => hg.isClosed_preimage _
  have hind : ∀ x, ∑ j ∈ Finset.range k, (F j).indicator (fun _ => (t : ℝ≥0∞)) x =
      ((∑ j ∈ Finset.range k, (if ((j : ℝ≥0) + 1) * t ≤ g x then t else 0) : ℝ≥0) : ℝ≥0∞) := by
    intro x
    rw [ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hFdef]
    split_ifs <;> simp
  have hup : ∀ x, (g x : ℝ≥0∞) ≤
      t + ∑ j ∈ Finset.range k, (F j).indicator (fun _ => (t : ℝ≥0∞)) x := by
    intro x
    rw [hind, ← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.2 (le_add_sum_range_ite t (g x) ht k ((hC x).trans hCk.le))
  have hlow : ∀ x, ∑ j ∈ Finset.range k, (F j).indicator (fun _ => (t : ℝ≥0∞)) x ≤ g x := by
    intro x
    rw [hind]
    exact ENNReal.coe_le_coe.2 (sum_range_ite_le t (g x) ht k)
  have hbound : ∀ i, (outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) ≤
      t + ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j} := by
    intro i
    set U : Ω i → ℝ≥0∞ := fun ω => t + ∑ j ∈ Finset.range k,
      (toMeasurable (μ i) {ω | X i ω ∈ F j}).indicator (fun _ => (t : ℝ≥0∞)) ω
    have hUm : ∀ j, Measurable ((toMeasurable (μ i) {ω | X i ω ∈ F j}).indicator
        (fun _ => (t : ℝ≥0∞))) :=
      fun j => measurable_const.indicator (measurableSet_toMeasurable _ _)
    have hU : Measurable U :=
      measurable_const.add (Finset.measurable_sum _ fun j _ => hUm j)
    calc (outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) ≤ ∫⁻ ω, U ω ∂μ i := by
          refine outerLIntegral_le_lintegral hU fun ω => (hup (X i ω)).trans ?_
          refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
          by_cases h : X i ω ∈ F j
          · rw [indicator_of_mem h, indicator_of_mem
              (subset_toMeasurable _ _ (show ω ∈ {ω | X i ω ∈ F j} from h))]
          · rw [indicator_of_notMem h]
            exact zero_le
      _ = t + ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j} := by
          simp only [U]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum _ fun j _ => hUm j]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
  calc limsup (fun i => outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) l
      ≤ limsup (fun i => (t : ℝ≥0∞) +
          ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j}) l :=
        limsup_mono_ennreal hbound
    _ ≤ limsup (fun _ => (t : ℝ≥0∞)) l + limsup (fun i =>
          ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j}) l :=
        limsup_add_le_ennreal _ _
    _ ≤ t + ∑ j ∈ Finset.range k, limsup (fun i => (t : ℝ≥0∞) * μ i {ω | X i ω ∈ F j}) l := by
        rw [limsup_const]
        exact add_le_add le_rfl (limsup_sum_le_ennreal _ _)
    _ ≤ t + ∑ j ∈ Finset.range k, (t : ℝ≥0∞) * L (F j) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top]
        exact mul_le_mul_of_nonneg_left (hF _ (hFc j)) zero_le
    _ = t + ∫⁻ x, ∑ j ∈ Finset.range k, (F j).indicator (fun _ => (t : ℝ≥0∞)) x ∂L := by
        rw [lintegral_finsetSum _ fun j _ =>
          measurable_const.indicator (hFc j).measurableSet]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_indicator_const (hFc j).measurableSet]
    _ ≤ t + ∫⁻ x, g x ∂L := add_le_add le_rfl (lintegral_mono hlow)
    _ ≤ ∫⁻ x, g x ∂L + ε := by
        rw [add_comm]
        exact add_le_add le_rfl (ENNReal.coe_le_coe.2 htε)

/-- **Theorem 1.3.4, (iii) ⇒ (v)** (p. 17) for a bounded upper semicontinuous `f`: if
`limsup P*(Xα ∈ F) ≤ L(F)` for every closed `F`, then `limsup E* f(Xα) ≤ ∫ f dL`, written as:
every `c > ∫ f dL` eventually exceeds `E* f(Xα)`. The book allows `f` bounded above only;
see the module docstring. -/
theorem eventually_outerExp_lt_of_usc [OpensMeasurableSpace D] [IsProbabilityMeasure L]
    (hF : ∀ F : Set D, IsClosed F → limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤ L F)
    {f : D → ℝ} (hf : UpperSemicontinuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {c : ℝ} (hc : ∫ x, f x ∂L < c) :
    ∀ᶠ i in l, outerExp (μ i) (fun ω => f (X i ω)) < c := by
  obtain ⟨C, hC⟩ := hfb
  have hfc : ∀ x, 0 ≤ f x + C := fun x => by
    have := hC x
    rw [abs_le] at this
    linarith
  have hfC : UpperSemicontinuous fun x => f x + C := fun x y hy => by
    filter_upwards [hf x (y - C) (by linarith)] with z hz
    linarith
  set g : D → ℝ≥0 := fun x => (f x + C).toNNReal with hgdef
  have hg : UpperSemicontinuous g :=
    continuous_real_toNNReal.comp_upperSemicontinuous hfC fun a b hab =>
      Real.toNNReal_le_toNNReal hab
  have hgb : ∃ C', ∀ x, g x ≤ C' := ⟨(C + C).toNNReal, fun x => by
    refine Real.toNNReal_le_toNNReal ?_
    have := hC x
    rw [abs_le] at this
    linarith⟩
  have hfm : Measurable f := hf.measurable
  have hint : Integrable f L := Integrable.of_bound hfm.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hIC : ∫ x, (f x + C) ∂L = ∫ x, f x ∂L + C := by
    rw [integral_add hint (integrable_const C), integral_const, probReal_univ, one_smul]
  have h0 : 0 ≤ ∫ x, f x ∂L + C := hIC ▸ integral_nonneg fun x => hfc x
  have hEq : ∫⁻ x, g x ∂L = ENNReal.ofReal (∫ x, f x ∂L + C) := by
    rw [← hIC]
    exact (ofReal_integral_eq_lintegral_ofReal (f := fun x => f x + C)
      (hint.add (integrable_const C)) (Eventually.of_forall hfc)).symm
  have hlt : limsup (fun i => outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) l <
      ENNReal.ofReal (c + C) := by
    refine (limsup_outerLIntegral_le_of_usc hF hg hgb).trans_lt ?_
    rw [hEq, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  have hb : IsBoundedMap fun ω => f (X i ω) := ⟨C, fun ω => hC _⟩
  have e1 : outerExp (μ i) (fun ω => f (X i ω)) + C =
      (outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)).toReal := by
    rw [← outerExp_add_const hb C,
      outerExp_eq_toReal_outerLIntegral (hb.add_const C) (fun ω => hfc _)]
    rfl
  have e2 := ENNReal.toReal_lt_of_lt_ofReal hi
  linarith

/-- **Theorem 1.3.4, (iii) ⇒ (iv)** (p. 17) for a bounded lower semicontinuous `f`: if
`limsup P*(Xα ∈ F) ≤ L(F)` for every closed `F`, then `liminf E_* f(Xα) ≥ ∫ f dL`, written as:
every `c < ∫ f dL` is eventually exceeded by `E_* f(Xα)`. This is (v) for `−f` (p. 17, "by
replacing `f` by `−f`"). -/
theorem eventually_lt_innerExp_of_lsc [OpensMeasurableSpace D] [IsProbabilityMeasure L]
    (hF : ∀ F : Set D, IsClosed F → limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤ L F)
    {f : D → ℝ} (hf : LowerSemicontinuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {c : ℝ} (hc : c < ∫ x, f x ∂L) :
    ∀ᶠ i in l, c < innerExp (μ i) (fun ω => f (X i ω)) := by
  obtain ⟨C, hC⟩ := hfb
  have h := eventually_outerExp_lt_of_usc hF (f := fun x => -f x) hf.neg
    ⟨C, fun x => by rw [abs_neg]; exact hC x⟩ (c := -c) (by rw [integral_neg]; linarith)
  filter_upwards [h] with i hi
  rw [innerExp]
  linarith

/-- **Theorem 1.3.4, (ii) ⇒ (i)** (p. 17): if `liminf P_*(Xα ∈ G) ≥ L(G)` for every open `G`,
then `Xα ⇝ L`. -/
theorem weakConv_of_forall_isOpen [OpensMeasurableSpace D] [IsProbabilityMeasure L]
    (hG : ∀ G : Set D, IsOpen G → L G ≤ liminf (fun i => 1 - μ i {ω | X i ω ∉ G}) l) :
    WeakConv μ X l L := by
  refine weakConv_of_forall_isClosed fun F hF => ?_
  have := (le_liminf_one_sub_iff_limsup_le (μ := μ) (X := X) (l := l) (L := L)
    hF.isOpen_compl).1 (hG _ hF.isOpen_compl)
  simpa only [compl_compl] using this

/-- **Theorem 1.3.4, (iii) ⇒ (vi)** (p. 17), in the stronger form for an arbitrary set `B`
(with `L B` its outer measure; the book: `B` Borel) whose boundary is `L`-null: both
`P*(Xα ∈ B)` and `P_*(Xα ∈ B) = 1 − P*(Xα ∉ B)` converge to `L(B)`. -/
theorem tendsto_measure_of_null_frontier {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv μ X l L) {B : Set D} (hB : L (frontier B) = 0) :
    Tendsto (fun i => μ i {ω | X i ω ∈ B}) l (𝓝 (L B)) ∧
      Tendsto (fun i => 1 - μ i {ω | X i ω ∉ B}) l (𝓝 (L B)) := by
  have hcl : L (closure B) ≤ L B := by
    rw [closure_eq_self_union_frontier]
    exact (measure_union_le _ _).trans (by rw [hB, add_zero])
  have hint : L B ≤ L (interior B) := by
    calc L B ≤ L (closure B) := measure_mono subset_closure
      _ ≤ L (interior B) + L (frontier B) := by
        rw [closure_eq_interior_union_frontier]; exact measure_union_le _ _
      _ = L (interior B) := by rw [hB, add_zero]
  have hup : limsup (fun i => μ i {ω | X i ω ∈ B}) l ≤ L B := by
    have hsub : ∀ i, μ i {ω | X i ω ∈ B} ≤ μ i {ω | X i ω ∈ closure B} := fun i =>
      measure_mono fun ω (hω : X i ω ∈ B) => (subset_closure hω : X i ω ∈ closure B)
    calc limsup (fun i => μ i {ω | X i ω ∈ B}) l
        ≤ limsup (fun i => μ i {ω | X i ω ∈ closure B}) l := limsup_mono_ennreal hsub
      _ ≤ L (closure B) := h.limsup_measure_le_of_isClosed isClosed_closure
      _ ≤ L B := hcl
  have hlow : L B ≤ liminf (fun i => 1 - μ i {ω | X i ω ∉ B}) l := by
    refine hint.trans ((h.le_liminf_one_sub_measure_of_isOpen isOpen_interior).trans ?_)
    refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
    have hsub : {ω | X i ω ∉ B} ⊆ {ω | X i ω ∉ interior B} :=
      fun ω (hω : X i ω ∉ B) (h' : X i ω ∈ interior B) => hω (interior_subset h')
    exact tsub_le_tsub_left (measure_mono hsub) 1
  have hio : ∀ i, 1 - μ i {ω | X i ω ∉ B} ≤ μ i {ω | X i ω ∈ B} := fun i => by
    have := one_sub_measure_compl_le (μ := μ i) {ω | X i ω ∈ B}
    simpa only [compl_ofPred] using this
  refine ⟨tendsto_of_le_liminf_of_limsup_le ?_ hup,
    tendsto_of_le_liminf_of_limsup_le hlow ?_⟩
  · exact hlow.trans (liminf_le_liminf (Eventually.of_forall hio))
  · exact (limsup_mono_ennreal hio).trans hup

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Theorem 1.3.4, (vi) ⇒ (iii)** (p. 17; proof p. 18): if `P*(Xα ∈ B) → L(B)` for every
Borel `B` with `L(∂B) = 0`, then `limsup P*(Xα ∈ F) ≤ L(F)` for every closed `F`. Only the
outer half of (vi) is used. The radii `εm ↓ 0` with `L(∂F^{εm}) = 0` come from Mathlib's
`exists_null_frontiers_thickening`. -/
theorem limsup_measure_le_of_null_frontier {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L]
    (h : ∀ B : Set D, MeasurableSet B → L (frontier B) = 0 →
      Tendsto (fun i => μ i {ω | X i ω ∈ B}) l (𝓝 (L B)))
    {F : Set D} (hF : IsClosed F) :
    limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤ L F := by
  rcases l.eq_or_neBot with rfl | hne
  · simp
  obtain ⟨rs, hrs, hpos⟩ := exists_null_frontiers_thickening L F
  have hlim : Tendsto (fun n => L (thickening (rs n) F)) atTop (𝓝 (L F)) :=
    (tendsto_measure_thickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF).comp
      (tendsto_nhdsWithin_iff.2 ⟨hrs, Eventually.of_forall fun n => (hpos n).1⟩)
  refine ge_of_tendsto' hlim fun n => ?_
  rw [← (h _ isOpen_thickening.measurableSet (hpos n).2).limsup_eq]
  exact limsup_mono_ennreal fun i => measure_mono fun ω hω => self_subset_thickening (hpos n).1 F hω

/-- **Theorem 1.3.4, (vi) ⇒ (i)** (p. 17). -/
theorem weakConv_of_null_frontier {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L]
    (h : ∀ B : Set D, MeasurableSet B → L (frontier B) = 0 →
      Tendsto (fun i => μ i {ω | X i ω ∈ B}) l (𝓝 (L B))) :
    WeakConv μ X l L :=
  weakConv_of_forall_isClosed fun _ hF => limsup_measure_le_of_null_frontier h hF

/-- The Lipschitz functions `x ↦ min(1, d(x, F)/δ)` used in the proof of (vii) ⇒ (iii): they
vanish on `F`, equal `1` off the `δ`-enlargement `F^δ`, and are `1/δ`-Lipschitz. (The book uses
`m d(x, D − G) ∧ 1` for open `G`, p. 18; this is the same function with `m = 1/δ` and
`F = D − G`.) -/
theorem exists_lipschitz_zero_on_one_off {D : Type*} [PseudoMetricSpace D] {F : Set D}
    (hne : F.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : D →ᵇ ℝ, (∃ K, LipschitzWith K f) ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∀ x ∈ F, f x = 0) ∧ ∀ x, x ∉ thickening δ F → f x = 1 := by
  have h01 : ∀ x, 0 ≤ min 1 (infDist x F / δ) ∧ min 1 (infDist x F / δ) ≤ 1 := fun x =>
    ⟨le_min zero_le_one (div_nonneg infDist_nonneg hδ.le), min_le_left _ _⟩
  refine ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (infDist x F / δ), continuous_const.min
      ((continuous_infDist_pt F).div_const δ)⟩ 1 (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
        constructor <;> linarith [h01 x, h01 y]), ⟨_, LipschitzWith.of_dist_le' (K := 1 / δ)
      fun x y => ?_⟩, fun x => (h01 x).1, fun x => (h01 x).2, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, Real.dist_eq]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hδ,
      div_le_iff₀ hδ]
    have := (lipschitz_infDist_pt F).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at this
    calc |infDist x F - infDist y F| ≤ dist x y := this
      _ = 1 / δ * dist x y * δ := by field_simp
  · simp [infDist_zero_of_mem hx]
  · simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    rw [mem_thickening_iff_infDist_lt hne, not_lt] at hx
    exact min_eq_left ((one_le_div hδ).2 hx)

/-- **Theorem 1.3.4, (vii) ⇒ (iii)** (p. 17): if `liminf E_* f(Xα) ≥ ∫ f dL` for every bounded,
nonnegative Lipschitz `f` (written as in `eventually_lt_innerExp_of_lsc`), then
`limsup P*(Xα ∈ F) ≤ L(F)` for every closed `F`. The book proves (vii) ⇒ (ii) with
`fm ↑ 1_G`; the argument here is the same for `f = min(1, d(·, F)/δ) ≤ 1_{Fᶜ}`, letting
`δ ↓ 0`. -/
theorem limsup_measure_le_of_lipschitz {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L]
    (h : ∀ f : D →ᵇ ℝ, (∃ K, LipschitzWith K f) → (∀ x, 0 ≤ f x) →
      ∀ c < ∫ x, f x ∂L, ∀ᶠ i in l, c < innerExp (μ i) fun ω => f (X i ω))
    {F : Set D} (hF : IsClosed F) :
    limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤ L F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun i => by simp)).trans
      zero_le
  have key : ∀ δ : ℝ, 0 < δ → limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤
      L (thickening δ F) := by
    intro δ hδ
    obtain ⟨f, hlip, hf0, hf1, hfF, hfT⟩ := exists_lipschitz_zero_on_one_off hne hδ
    have hTm : MeasurableSet (thickening δ F) := isOpen_thickening.measurableSet
    have hint : 1 - L.real (thickening δ F) ≤ ∫ x, f x ∂L := by
      rw [← probReal_compl_eq_one_sub hTm, ← integral_indicator_one hTm.compl]
      refine integral_mono ((integrable_const 1).indicator hTm.compl) (f.integrable L)
        fun x => ?_
      by_cases hx : x ∈ thickening δ F
      · simp [indicator_of_notMem (show x ∉ (thickening δ F)ᶜ from not_not.2 hx), hf0 x]
      · rw [indicator_of_mem (show x ∈ (thickening δ F)ᶜ from hx), hfT x hx, Pi.one_apply]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hev := h f hlip hf0 (1 - L.real (thickening δ F) - ε)
      (by linarith [(NNReal.coe_pos.2 hε : (0 : ℝ) < ε)])
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with i hi
    have hbf : IsBoundedMap fun ω => f (X i ω) := isBoundedMap_comp f (X i)
    have hbi : IsBoundedMap ({ω | X i ω ∉ F}.indicator fun _ => (1 : ℝ)) := ⟨1, fun ω => by
      by_cases h' : ω ∈ {ω | X i ω ∉ F} <;> simp [h']⟩
    have hle := innerExp_mono (μ := μ i) hbf hbi fun ω => by
      by_cases h' : X i ω ∈ F
      · rw [indicator_of_notMem (show ω ∉ {ω | X i ω ∉ F} from not_not.2 h'), hfF _ h']
      · rw [indicator_of_mem (show ω ∈ {ω | X i ω ∉ F} from h')]
        exact hf1 _
    rw [innerExp_indicator_one, compl_ofPred] at hle
    simp only [not_not] at hle
    have hlt : (μ i {ω | X i ω ∈ F}).toReal ≤ L.real (thickening δ F) + ε := by linarith
    calc μ i {ω | X i ω ∈ F} = ENNReal.ofReal (μ i {ω | X i ω ∈ F}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (L.real (thickening δ F) + ε) := ENNReal.ofReal_le_ofReal hlt
      _ = L (thickening δ F) + ε := by
          rw [ENNReal.ofReal_add measureReal_nonneg (NNReal.coe_nonneg ε), ofReal_measureReal,
            ENNReal.ofReal_coe_nnreal]
  exact ge_of_tendsto
    (tendsto_measure_thickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF)
    (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)

/-- **Theorem 1.3.4, (vii) ⇒ (i)** (p. 17): weak convergence follows from
`liminf E_* f(Xα) ≥ ∫ f dL` for bounded, nonnegative, Lipschitz `f`. -/
theorem weakConv_of_lipschitz {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L]
    (h : ∀ f : D →ᵇ ℝ, (∃ K, LipschitzWith K f) → (∀ x, 0 ≤ f x) →
      ∀ c < ∫ x, f x ∂L, ∀ᶠ i in l, c < innerExp (μ i) fun ω => f (X i ω)) :
    WeakConv μ X l L :=
  weakConv_of_forall_isClosed fun _ hF => limsup_measure_le_of_lipschitz h hF

/-- **Theorem 1.3.4 (portmanteau)** (p. 17; proof pp. 17–18): for a Borel probability measure
`L` on a (pseudo)metric space, the following are equivalent:
(i) `Xα ⇝ L`;
(ii) `liminf P_*(Xα ∈ G) ≥ L(G)` for every open `G`;
(iii) `limsup P*(Xα ∈ F) ≤ L(F)` for every closed `F`;
(iv) `liminf E_* f(Xα) ≥ ∫ f dL` for every bounded lower semicontinuous `f`;
(v) `limsup E* f(Xα) ≤ ∫ f dL` for every bounded upper semicontinuous `f`;
(vi) `P*(Xα ∈ B) → L(B)` and `P_*(Xα ∈ B) → L(B)` for every Borel `B` with `L(∂B) = 0`;
(vii) `liminf E_* f(Xα) ≥ ∫ f dL` for every bounded, nonnegative, Lipschitz `f`.
Conventions: `P_*(A) = 1 − P*(Aᶜ)`; the `liminf`/`limsup` inequalities for real nets in (iv),
(v), (vii) are written "eventually `> c` for every `c` below the bound" (resp. "`< c` above"),
and (iv), (v) are for bounded `f` (the book: bounded below, resp. above); (vi) quantifies over
measurable `B` (Borel `B` under `BorelSpace D`); see the module docstring. -/
theorem weakConv_tfae {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] :
    List.TFAE [
      WeakConv μ X l L,
      ∀ G : Set D, IsOpen G → L G ≤ liminf (fun i => 1 - μ i {ω | X i ω ∉ G}) l,
      ∀ F : Set D, IsClosed F → limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤ L F,
      ∀ f : D → ℝ, LowerSemicontinuous f → (∃ C, ∀ x, |f x| ≤ C) →
        ∀ c < ∫ x, f x ∂L, ∀ᶠ i in l, c < innerExp (μ i) fun ω => f (X i ω),
      ∀ f : D → ℝ, UpperSemicontinuous f → (∃ C, ∀ x, |f x| ≤ C) →
        ∀ c, ∫ x, f x ∂L < c → ∀ᶠ i in l, outerExp (μ i) (fun ω => f (X i ω)) < c,
      ∀ B : Set D, MeasurableSet B → L (frontier B) = 0 →
        Tendsto (fun i => μ i {ω | X i ω ∈ B}) l (𝓝 (L B)) ∧
          Tendsto (fun i => 1 - μ i {ω | X i ω ∉ B}) l (𝓝 (L B)),
      ∀ f : D →ᵇ ℝ, (∃ K, LipschitzWith K f) → (∀ x, 0 ≤ f x) →
        ∀ c < ∫ x, f x ∂L, ∀ᶠ i in l, c < innerExp (μ i) fun ω => f (X i ω)] := by
  tfae_have 1 → 3 := fun h F hF => h.limsup_measure_le_of_isClosed hF
  tfae_have 3 → 1 := weakConv_of_forall_isClosed
  tfae_have 2 → 3 := fun h F hF => by
    have := (le_liminf_one_sub_iff_limsup_le (μ := μ) (X := X) (l := l) (L := L)
      hF.isOpen_compl).1 (h _ hF.isOpen_compl)
    simpa only [compl_compl] using this
  tfae_have 3 → 2 := fun h G hG =>
    (le_liminf_one_sub_iff_limsup_le hG).2 (h _ hG.isClosed_compl)
  tfae_have 3 → 5 := fun h f hf hb c hc => eventually_outerExp_lt_of_usc h hf hb hc
  tfae_have 5 → 4 := fun h f hf hb c hc => by
    obtain ⟨C, hC⟩ := hb
    have h' := h (fun x => -f x) hf.neg ⟨C, fun x => by rw [abs_neg]; exact hC x⟩ (-c)
      (by rw [integral_neg]; linarith)
    filter_upwards [h'] with i hi
    rw [innerExp]
    linarith
  tfae_have 4 → 7 := fun h f hlip _ c hc => by
    obtain ⟨K, hK⟩ := hlip
    exact h f hK.continuous.lowerSemicontinuous
      ⟨‖f‖, fun x => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x⟩ c hc
  tfae_have 7 → 3 := fun h F hF => limsup_measure_le_of_lipschitz h hF
  tfae_have 1 → 6 := fun h B _ hB => tendsto_measure_of_null_frontier h hB
  tfae_have 6 → 3 := fun h F hF =>
    limsup_measure_le_of_null_frontier (fun B hB h0 => (h B hB h0).1) hF
  tfae_finish

end Portmanteau

/-! ### Theorem 1.3.6: the continuous mapping theorem -/

section ContinuousMapping

/-- The inclusion `cl(g⁻¹(F)) ⊂ g⁻¹(F) ∪ D_g` for closed `F`, with `D_g` the set of
discontinuity points of `g` (proof of Theorem 1.3.6, p. 19). -/
theorem closure_preimage_subset_union {D E : Type*} [TopologicalSpace D] [TopologicalSpace E]
    {g : D → E} {F : Set E} (hF : IsClosed F) :
    closure (g ⁻¹' F) ⊆ g ⁻¹' F ∪ {x | ¬ContinuousAt g x} := by
  intro x hx
  by_cases hc : ContinuousAt g x
  · left
    exact hF.closure_subset
      (closure_mono (image_preimage_subset g F) (hc.continuousWithinAt.mem_closure_image hx))
  · exact Or.inr hc

/-- A map that is continuous at `L`-almost every point is `L`-null-measurable (for Borel `E`):
each `g⁻¹(F)`, `F` closed, differs from the closed set `cl(g⁻¹(F))` by a subset of the
discontinuity set. This is the measurability part of the proof of Theorem 1.3.6 (p. 19). -/
theorem nullMeasurable_of_ae_continuousAt {D E : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {L : Measure D} {g : D → E} (hg : ∀ᵐ x ∂L, ContinuousAt g x) : NullMeasurable g L := by
  have hE : (‹MeasurableSpace E›) = MeasurableSpace.generateFrom {s : Set E | IsClosed s} := by
    rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  rw [NullMeasurable, hE]
  refine measurable_generateFrom fun F (hF : IsClosed F) => ?_
  refine (isClosed_closure.measurableSet.nullMeasurableSet :
    NullMeasurableSet (closure (g ⁻¹' F)) L).congr ?_
  filter_upwards [hg] with x hx
  exact propext ⟨fun h => (closure_preimage_subset_union hF h).resolve_right fun h' => h' hx,
    fun h => subset_closure h⟩

/-- A map that is continuous `L`-almost everywhere into a space with countably generated Borel
σ-field (for instance a separable metric space) is `L`-almost everywhere measurable; so
`g(X)` "can be chosen Borel measurable" (proof of Theorem 1.3.6, p. 19). For a general,
nonseparable `E` this is the hypothesis `AEMeasurable g L` of
`WeakConv.map_of_ae_continuousAt`. -/
theorem aemeasurable_of_ae_continuousAt {D E : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace.CountablyGenerated E] {L : Measure D} {g : D → E}
    (hg : ∀ᵐ x ∂L, ContinuousAt g x) : AEMeasurable g L :=
  (nullMeasurable_of_ae_continuousAt hg).aemeasurable

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- **Theorem 1.3.6 (continuous mapping)** (p. 19): if `Xα ⇝ L` and `g : D → E` is continuous
at `L`-almost every point (the book: at every point of a set `D₀` in which the limit takes its
values), then `g(Xα) ⇝ L ∘ g⁻¹`. The limit `L ∘ g⁻¹ = L.map g` is a Borel law because
`g` is `L`-a.e. measurable. The hypothesis `hgm` is automatic when `E` is (pseudo)metric
(the continuity set is `G_δ`; `WeakConv.map_of_ae_continuousAt''`) or has a countably generated
Borel σ-field (`WeakConv.map_of_ae_continuousAt'`); it is kept as a hypothesis for a general
topological `E`, whose σ-field need only contain the open sets. -/
theorem WeakConv.map_of_ae_continuousAt {D E : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] (h : WeakConv μ X l L)
    {g : D → E} (hg : ∀ᵐ x ∂L, ContinuousAt g x) (hgm : AEMeasurable g L) :
    WeakConv μ (fun i ω => g (X i ω)) l (L.map g) := by
  refine weakConv_of_forall_isClosed fun F hF => ?_
  rw [Measure.map_apply_of_aemeasurable hgm hF.measurableSet]
  have hsub : ∀ i, μ i {ω | g (X i ω) ∈ F} ≤ μ i {ω | X i ω ∈ closure (g ⁻¹' F)} := fun i =>
    measure_mono fun ω (hω : g (X i ω) ∈ F) =>
      (subset_closure (show X i ω ∈ g ⁻¹' F from hω) : X i ω ∈ closure (g ⁻¹' F))
  calc limsup (fun i => μ i {ω | g (X i ω) ∈ F}) l
      ≤ limsup (fun i => μ i {ω | X i ω ∈ closure (g ⁻¹' F)}) l := limsup_mono_ennreal hsub
    _ ≤ L (closure (g ⁻¹' F)) := h.limsup_measure_le_of_isClosed isClosed_closure
    _ ≤ L (g ⁻¹' F ∪ {x | ¬ContinuousAt g x}) := measure_mono (closure_preimage_subset_union hF)
    _ ≤ L (g ⁻¹' F) + L {x | ¬ContinuousAt g x} := measure_union_le _ _
    _ = L (g ⁻¹' F) := by rw [ae_iff.1 hg, add_zero]

/-- **Theorem 1.3.6** (p. 19) for a target with countably generated Borel σ-field (for instance
a separable metric space), where no measurability hypothesis on `g` is needed. -/
theorem WeakConv.map_of_ae_continuousAt' {D E : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace.CountablyGenerated E]
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] (h : WeakConv μ X l L)
    {g : D → E} (hg : ∀ᵐ x ∂L, ContinuousAt g x) :
    WeakConv μ (fun i ω => g (X i ω)) l (L.map g) :=
  h.map_of_ae_continuousAt hg (aemeasurable_of_ae_continuousAt hg)

/-- A map into a (pseudo)metrizable space that is continuous at `L`-almost every point is
`L`-almost everywhere measurable, with no separability: the continuity set `C_g` is a `G_δ`
(Mathlib's `IsGδ.setOfPred_continuousAt`), and `C_g.piecewise g (const e₀)` is Borel, since its
preimage of a closed `F` is `(C_g ∩ cl(g⁻¹(F))) ∪ (C_gᶜ ∩ const⁻¹(F))`; it equals `g` a.e. -/
theorem aemeasurable_of_ae_continuousAt_of_pseudoMetrizable {D E : Type*} [TopologicalSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    {L : Measure D} {g : D → E} (hg : ∀ᵐ x ∂L, ContinuousAt g x) : AEMeasurable g L := by
  classical
  set C : Set D := {x | ContinuousAt g x} with hCdef
  have hCm : MeasurableSet C := (IsGδ.setOfPred_continuousAt g).measurableSet
  obtain ⟨e₀⟩ := ‹Nonempty E›
  set h : D → E := C.piecewise g fun _ => e₀ with hhdef
  have hE : (‹MeasurableSpace E›) = MeasurableSpace.generateFrom {s : Set E | IsClosed s} := by
    rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  have hm : Measurable h := by
    rw [hE]
    refine measurable_generateFrom fun F (hF : IsClosed F) => ?_
    have heq : h ⁻¹' F = (C ∩ closure (g ⁻¹' F)) ∪ (Cᶜ ∩ (fun _ : D => e₀) ⁻¹' F) := by
      ext x
      by_cases hx : x ∈ C
      · rw [mem_preimage, hhdef, piecewise_eq_of_mem _ _ _ hx]
        constructor
        · exact fun h' => Or.inl ⟨hx, subset_closure h'⟩
        · rintro (⟨-, h'⟩ | ⟨h'', -⟩)
          · exact (closure_preimage_subset_union hF h').resolve_right fun h'' => h'' hx
          · exact absurd hx h''
      · rw [mem_preimage, hhdef, piecewise_eq_of_notMem _ _ _ hx]
        constructor
        · exact fun h' => Or.inr ⟨hx, h'⟩
        · rintro (⟨h'', -⟩ | ⟨-, h'⟩)
          · exact absurd h'' hx
          · exact h'
    rw [heq]
    exact (hCm.inter isClosed_closure.measurableSet).union
      (hCm.compl.inter (measurable_const (a := e₀) hF.measurableSet))
  refine ⟨h, hm, ?_⟩
  filter_upwards [hg] with x hx
  exact (piecewise_eq_of_mem _ _ _ (show x ∈ C from hx)).symm

/-- **Theorem 1.3.6** (p. 19) for a (pseudo)metric target, with no measurability hypothesis on
`g` and no separability: `hgm` of `WeakConv.map_of_ae_continuousAt` holds by
`aemeasurable_of_ae_continuousAt_of_pseudoMetrizable`. -/
theorem WeakConv.map_of_ae_continuousAt'' {D E : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [Nonempty E]
    {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L] (h : WeakConv μ X l L)
    {g : D → E} (hg : ∀ᵐ x ∂L, ContinuousAt g x) :
    WeakConv μ (fun i ω => g (X i ω)) l (L.map g) :=
  h.map_of_ae_continuousAt hg (aemeasurable_of_ae_continuousAt_of_pseudoMetrizable hg)

/-! ### Theorem 1.3.10: weak convergence in a subspace -/

/-- **Theorem 1.3.10** (p. 22): for maps `Xα` with values in a subset `D₀ ⊂ D` (with the
induced metric) and a Borel probability limit `L` on `D₀`, `Xα ⇝ L` in `D₀` if and only if
`Xα ⇝ L` in `D` (the limit read as the image law `L ∘ ι⁻¹` under the inclusion `ι`). The
book's proof uses (ii) of the portmanteau theorem; this one uses (iii). -/
theorem weakConv_subtype_iff {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    [BorelSpace D] {D₀ : Set D} {X : ∀ i, Ω i → D₀} {L : Measure D₀} [IsProbabilityMeasure L] :
    WeakConv μ X l L ↔ WeakConv μ (fun i ω => (X i ω : D)) l (L.map Subtype.val) := by
  refine ⟨fun h => h.map continuous_subtype_val, fun h => ?_⟩
  refine weakConv_of_forall_isClosed fun F hF => ?_
  have hFeq : Subtype.val ⁻¹' closure (Subtype.val '' F) = F :=
    (Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image F).symm.trans
      hF.closure_eq
  have := h.limsup_measure_le_of_isClosed (F := closure (Subtype.val '' F)) isClosed_closure
  rw [Measure.map_apply measurable_subtype_coe isClosed_closure.measurableSet, hFeq] at this
  have e : ∀ i, {ω | (X i ω : D) ∈ closure (Subtype.val '' F)} = {ω | X i ω ∈ F} := fun i => by
    ext ω
    exact Set.ext_iff.1 hFeq (X i ω)
  simpa only [e] using this

/-! ### Problems 1.3.6 and 1.3.7 -/

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Problem 1.3.6** (p. 26): `Xα` is asymptotically tight if and only if for every `ε > 0` there
is a compact `K` with `liminf P_*(Xα ∈ G) ≥ 1 − ε` for every open `G ⊃ K`, written
`limsup P*(Xα ∉ G) ≤ ε` as in `AsymptoticallyTight`. -/
theorem asymptoticallyTight_iff_isOpen {E : Type*} [PseudoMetricSpace E] {X : ∀ i, Ω i → E} :
    AsymptoticallyTight μ X l ↔ ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∀ G : Set E, IsOpen G → K ⊆ G →
        limsup (fun i => μ i {ω | X i ω ∉ G}) l ≤ ENNReal.ofReal ε := by
  constructor
  · intro h ε hε
    obtain ⟨K, hK, hKX⟩ := h ε hε
    refine ⟨K, hK, fun G hG hKG => ?_⟩
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hG hKG
    refine (limsup_mono_ennreal fun i => measure_mono ?_).trans (hKX δ hδ)
    exact fun ω (hω : X i ω ∉ G) (h' : X i ω ∈ thickening δ K) => hω (hsub h')
  · intro h ε hε
    obtain ⟨K, hK, hKX⟩ := h ε hε
    exact ⟨K, hK, fun δ hδ => hKX _ isOpen_thickening (self_subset_thickening hδ K)⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Problem 1.3.7 (i)** (p. 27): a continuous image of an asymptotically tight net is
asymptotically tight. -/
theorem AsymptoticallyTight.comp_continuous {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {X : ∀ i, Ω i → E} (h : AsymptoticallyTight μ X l) {g : E → F}
    (hg : Continuous g) : AsymptoticallyTight μ (fun i ω => g (X i ω)) l := by
  intro ε hε
  obtain ⟨K, hK, hKX⟩ := (asymptoticallyTight_iff_isOpen.1 h) ε hε
  refine ⟨g '' K, hK.image hg, fun δ hδ => ?_⟩
  exact hKX (g ⁻¹' thickening δ (g '' K)) (isOpen_thickening.preimage hg)
    fun x hx => self_subset_thickening hδ _ (mem_image_of_mem g hx)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Problem 1.3.7 (ii)** (p. 27): a continuous image of an asymptotically measurable net is
asymptotically measurable. -/
theorem AsymptoticallyMeasurable.comp_continuous {D E : Type*} [TopologicalSpace D]
    [TopologicalSpace E] {X : ∀ i, Ω i → D} (h : AsymptoticallyMeasurable μ X l) {g : D → E}
    (hg : Continuous g) : AsymptoticallyMeasurable μ (fun i ω => g (X i ω)) l :=
  fun f => h (f.compContinuous ⟨g, hg⟩)

end ContinuousMapping

/-- A continuous image of a tight Borel probability measure is tight. -/
theorem isTight_map_of_continuous {D E : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure D}
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {g : D → E} (hg : Continuous g) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν.map g K := by
  intro ε hε
  obtain ⟨K, hK, hνK⟩ := ht ε hε
  refine ⟨g '' K, hK.image hg, hνK.trans ?_⟩
  rw [Measure.map_apply hg.measurable (hK.image hg).isClosed.measurableSet]
  exact measure_mono (subset_preimage_image g K)

end EmpiricalProcess
