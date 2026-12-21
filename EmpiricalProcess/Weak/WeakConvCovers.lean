/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Outer.Signed
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Weak convergence through measurable covers (Problem 1.10.1 (ii))

van der Vaart and Wellner (2023), Problem 1.10.1 (ii) (p. 63): for real-valued maps `Xα` and a
Borel law `L` on `ℝ`, `Xα ⇝ L` if and only if `Xα* ⇝ L` and `Xα_* ⇝ L`, where `Xα*` and `Xα_*`
are the minimal measurable majorant and the maximal measurable minorant. The covers take values
in `[−∞, ∞]`, so their weak convergence is in `EReal`, to the image `L ∘ ι⁻¹` of `L` under the
inclusion `ι : ℝ → [−∞, ∞]`.

## Deviations from the book

* The book states the problem for sequences. Here `α` runs through an arbitrary filter `l`, and
  the limit is a Borel probability law `L` (the law of the book's Borel measurable `X`).
* The book's hint for "⇒" uses almost sure representations with perfect maps, and for "⇐" the
  inequalities `P(Xₙ* ≤ x) ≤ P*(Xₙ ≤ x) ≤ P(Xₙ_* ≤ x)`. The proof here is different and works for
  nets. Both directions go through the half-line bounds
  `limsup P(t ≤ Xα*) ≤ L[t, ∞)` and `limsup P(Xα_* ≤ t) ≤ L(−∞, t]`, which give
  `P(Xα_* + ε < Xα*) → 0` (`tendsto_measure_add_lt_of_limsup_le`); then `Xα*` is close in outer
  probability to `Xα`, and Lemma 1.10.2 (i) transfers weak convergence in either direction.

## Main declarations

* `tendsto_measure_add_lt_of_limsup_le`: measurable `U ≤ V` with the two half-line bounds satisfy
  `P(U + ε < V) → 0`; `tendsto_measure_eq_top_of_limsup_le`, `tendsto_measure_eq_bot_of_limsup_le`.
* `WeakConv.limsup_measure_le_erealCover`, `WeakConv.limsup_measure_erealMinorant_le`: the
  half-line bounds for the covers of a weakly convergent net.
* `WeakConv.tendsto_measure_erealMinorant_add_lt_erealCover`: if `Xα ⇝ L` then
  `P(Xα_* + ε < Xα*) → 0`.
* `weakConv_ereal_iff_weakConv_toReal`: for measurable `[−∞, ∞]`-valued `Yα` that are finite
  with probability tending to one, `Yα ⇝ L ∘ ι⁻¹` iff `Yα ⇝ L` after truncation to `ℝ`.
* `weakConv_iff_weakConv_erealCover_and_erealMinorant`: **Problem 1.10.1 (ii)**.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

/-! ### Elementary facts on laws on the line -/

section Line

variable (L : Measure ℝ) [IsFiniteMeasure L]

omit [IsFiniteMeasure L] in
/-- `L(−∞, t] + L[t, ∞) = L(ℝ) + L{t}`. -/
theorem measure_Iic_add_measure_Ici (t : ℝ) : L (Iic t) + L (Ici t) = L univ + L {t} := by
  rw [← measure_union_add_inter (Iic t) measurableSet_Ici, Iic_union_Ici, Iic_inter_Ici,
    Icc_self]

/-- `L[k, ∞) → 0` as `k → ∞` through the naturals. -/
theorem tendsto_measure_Ici_natCast :
    Tendsto (fun k : ℕ => L (Ici (k : ℝ))) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := L) (s := fun k : ℕ => Ici (k : ℝ))
    (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ hab => Ici_subset_Ici.2 (Nat.cast_le.2 hab)) ⟨0, measure_ne_top _ _⟩
  have he : (⋂ k : ℕ, Ici (k : ℝ)) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt x
    exact absurd (mem_iInter.1 hx k) (not_le.2 hk)
  rw [he, measure_empty] at h
  exact h

/-- `L(−∞, −k] → 0` as `k → ∞` through the naturals. -/
theorem tendsto_measure_Iic_neg_natCast :
    Tendsto (fun k : ℕ => L (Iic (-(k : ℝ)))) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := L) (s := fun k : ℕ => Iic (-(k : ℝ)))
    (fun _ => measurableSet_Iic.nullMeasurableSet)
    (fun _ _ hab => Iic_subset_Iic.2 (neg_le_neg (Nat.cast_le.2 hab))) ⟨0, measure_ne_top _ _⟩
  have he : (⋂ k : ℕ, Iic (-(k : ℝ))) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    have := mem_iInter.1 hx k
    simp only [mem_Iic] at this
    linarith
  rw [he, measure_empty] at h
  exact h

/-- For `ε > 0` and `T`, finitely many points `t` with `L{t} = 0` meet every interval
`(x, x + ε)` with `x ∈ [−T, T]` (the atoms of `L` are countable). -/
theorem exists_finset_null_singleton_cover {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ G : Finset ℝ, (∀ t ∈ G, L {t} = 0) ∧ ∀ x ∈ Icc (-T) T, ∃ t ∈ G, x < t ∧ t < x + ε := by
  have hA : {t : ℝ | 0 < L {t}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun t => measurableSet_singleton t)
      fun s t hst => disjoint_singleton.2 hst
  have hd : Dense {t : ℝ | 0 < L {t}}ᶜ := Set.Countable.dense_compl ℝ hA
  have hcov : Icc (-T) T ⊆ ⋃ t : {t : ℝ // L {t} = 0}, Ioo ((t : ℝ) - ε) t := by
    intro x _
    obtain ⟨c, hc, hcx⟩ := hd.exists_between (lt_add_of_pos_right x hε)
    have hc0 : L {c} = 0 := by simpa using hc
    exact mem_iUnion.2 ⟨⟨c, hc0⟩, ⟨by linarith [hcx.2], hcx.1⟩⟩
  obtain ⟨G, hG⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) hcov
  refine ⟨G.image Subtype.val, fun t ht => ?_, fun x hx => ?_⟩
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    exact s.2
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hG hx)
    exact ⟨s, Finset.mem_image_of_mem _ hs, hxs.2, by linarith [hxs.1]⟩

end Line

/-! ### Half-line bounds and the gap between the cover and the minorant -/

section Gap

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {L : Measure ℝ} [IsProbabilityMeasure L]

/-- If `U ≤ V`, `limsup P(t ≤ V) ≤ L[t, ∞)`, `limsup P(U ≤ t) ≤ L(−∞, t]` and `L{t} = 0`, then
`P(U ≤ t ≤ V) → 0`. -/
theorem tendsto_measure_le_inter_le_of_limsup_le {U V : ∀ i, Ω i → EReal}
    (hV : ∀ i, Measurable (V i)) (hUV : ∀ i ω, U i ω ≤ V i ω) {t : ℝ}
    (h1 : limsup (fun i => μ i {ω | (t : EReal) ≤ V i ω}) l ≤ L (Ici t))
    (h2 : limsup (fun i => μ i {ω | U i ω ≤ t}) l ≤ L (Iic t)) (ht : L {t} = 0) :
    Tendsto (fun i => μ i ({ω | U i ω ≤ t} ∩ {ω | (t : EReal) ≤ V i ω})) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη.ne').ne'
  have e1 : ∀ᶠ i in l, μ i {ω | (t : EReal) ≤ V i ω} < L (Ici t) + η / 2 :=
    eventually_lt_of_limsup_lt (h1.trans_lt (ENNReal.lt_add_right (measure_ne_top _ _) hη2))
  have e2 : ∀ᶠ i in l, μ i {ω | U i ω ≤ t} < L (Iic t) + η / 2 :=
    eventually_lt_of_limsup_lt (h2.trans_lt (ENNReal.lt_add_right (measure_ne_top _ _) hη2))
  filter_upwards [e1, e2] with i hi1 hi2
  have hB : MeasurableSet {ω | (t : EReal) ≤ V i ω} := measurableSet_le measurable_const (hV i)
  have hun : {ω | U i ω ≤ t} ∪ {ω | (t : EReal) ≤ V i ω} = univ := by
    refine eq_univ_of_forall fun ω => ?_
    by_cases h : U i ω ≤ t
    · exact Or.inl h
    · exact Or.inr ((not_le.1 h).le.trans (hUV i ω))
  have key := measure_union_add_inter (μ := μ i) {ω | U i ω ≤ t} hB
  rw [hun, measure_univ] at key
  have hsum : L (Iic t) + L (Ici t) = 1 := by
    rw [measure_Iic_add_measure_Ici, ht, add_zero, measure_univ]
  have hlt : 1 + μ i ({ω | U i ω ≤ t} ∩ {ω | (t : EReal) ≤ V i ω}) < 1 + η := by
    rw [key]
    calc μ i {ω | U i ω ≤ t} + μ i {ω | (t : EReal) ≤ V i ω}
        < (L (Iic t) + η / 2) + (L (Ici t) + η / 2) := ENNReal.add_lt_add hi2 hi1
      _ = 1 + η := by rw [add_add_add_comm, hsum, ENNReal.add_halves]
  exact ((ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).1 hlt).le

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- If `limsup P(t ≤ V) ≤ L[t, ∞)` for every `t`, then `P(V = ∞) → 0`. -/
theorem tendsto_measure_eq_top_of_limsup_le {V : ∀ i, Ω i → EReal}
    (h1 : ∀ t : ℝ, limsup (fun i => μ i {ω | (t : EReal) ≤ V i ω}) l ≤ L (Ici t)) :
    Tendsto (fun i => μ i {ω | V i ω = ⊤}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨k, hk⟩ := ((tendsto_measure_Ici_natCast L).eventually (gt_mem_nhds hη)).exists
  filter_upwards [eventually_lt_of_limsup_lt ((h1 k).trans_lt hk)] with i hi
  refine le_trans (measure_mono ?_) hi.le
  intro ω hω
  change V i ω = ⊤ at hω
  show ((k : ℝ) : EReal) ≤ V i ω
  rw [hω]
  exact le_top

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- If `limsup P(U ≤ t) ≤ L(−∞, t]` for every `t`, then `P(U = −∞) → 0`. -/
theorem tendsto_measure_eq_bot_of_limsup_le {U : ∀ i, Ω i → EReal}
    (h2 : ∀ t : ℝ, limsup (fun i => μ i {ω | U i ω ≤ t}) l ≤ L (Iic t)) :
    Tendsto (fun i => μ i {ω | U i ω = ⊥}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨k, hk⟩ := ((tendsto_measure_Iic_neg_natCast L).eventually (gt_mem_nhds hη)).exists
  filter_upwards [eventually_lt_of_limsup_lt ((h2 (-(k : ℝ))).trans_lt hk)] with i hi
  refine le_trans (measure_mono ?_) hi.le
  intro ω hω
  change U i ω = ⊥ at hω
  show U i ω ≤ ((-(k : ℝ) : ℝ) : EReal)
  rw [hω]
  exact bot_le

/-- **The gap between two measurable maps with the same half-line bounds**: if `U ≤ V` are
measurable, `limsup P(t ≤ V) ≤ L[t, ∞)` and `limsup P(U ≤ t) ≤ L(−∞, t]` for every real `t`,
then `P(U + ε < V) → 0` for every `ε > 0`. -/
theorem tendsto_measure_add_lt_of_limsup_le {U V : ∀ i, Ω i → EReal}
    (hV : ∀ i, Measurable (V i)) (hUV : ∀ i ω, U i ω ≤ V i ω)
    (h1 : ∀ t : ℝ, limsup (fun i => μ i {ω | (t : EReal) ≤ V i ω}) l ≤ L (Ici t))
    (h2 : ∀ t : ℝ, limsup (fun i => μ i {ω | U i ω ≤ t}) l ≤ L (Iic t)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | U i ω + ε < V i ω}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, L (Iic (-(k : ℝ))) < η / 3 ∧ L (Ici (k : ℝ)) < η / 3 :=
    (((tendsto_measure_Iic_neg_natCast L).eventually (gt_mem_nhds hη3)).and
      ((tendsto_measure_Ici_natCast L).eventually (gt_mem_nhds hη3))).exists
  obtain ⟨G, hG0, hGcov⟩ := exists_finset_null_singleton_cover L hε (k : ℝ)
  have hsum : Tendsto (fun i => ∑ t ∈ G,
      μ i ({ω | U i ω ≤ t} ∩ {ω | (t : EReal) ≤ V i ω})) l (𝓝 0) := by
    simpa using tendsto_finsetSum G fun t ht =>
      tendsto_measure_le_inter_le_of_limsup_le hV hUV (h1 t) (h2 t) (hG0 t ht)
  filter_upwards [eventually_lt_of_limsup_lt ((h2 (-(k : ℝ))).trans_lt hk1),
    eventually_lt_of_limsup_lt ((h1 (k : ℝ)).trans_lt hk2),
    (ENNReal.tendsto_nhds_zero.1 hsum) _ hη3] with i hi1 hi2 hi3
  have hsub : {ω | U i ω + ε < V i ω} ⊆
      ({ω | U i ω ≤ ((-(k : ℝ) : ℝ) : EReal)} ∪ {ω | ((k : ℝ) : EReal) ≤ V i ω}) ∪
        ⋃ t ∈ G, ({ω | U i ω ≤ t} ∩ {ω | (t : EReal) ≤ V i ω}) := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_cases ha : U i ω ≤ ((-(k : ℝ) : ℝ) : EReal)
    · exact Or.inl (Or.inl ha)
    by_cases hb : ((k : ℝ) : EReal) ≤ V i ω
    · exact Or.inl (Or.inr hb)
    push Not at ha hb
    have hUbot : U i ω ≠ ⊥ := ne_bot_of_gt ha
    have hUtop : U i ω ≠ ⊤ := ((hUV i ω).trans_lt hb).ne_top
    have hx : ((U i ω).toReal : EReal) = U i ω := EReal.coe_toReal hUtop hUbot
    set x := (U i ω).toReal with hxdef
    have hx1 : -(k : ℝ) < x := by
      rw [← hx] at ha
      exact EReal.coe_lt_coe_iff.1 ha
    have hx2 : x < (k : ℝ) := by
      have := (hUV i ω).trans_lt hb
      rw [← hx] at this
      exact EReal.coe_lt_coe_iff.1 this
    obtain ⟨t, htG, hxt, htx⟩ := hGcov x ⟨hx1.le, hx2.le⟩
    refine Or.inr (mem_iUnion₂.2 ⟨t, htG, ?_, ?_⟩)
    · show U i ω ≤ (t : EReal)
      rw [← hx]
      exact EReal.coe_le_coe_iff.2 hxt.le
    · show (t : EReal) ≤ V i ω
      refine le_of_lt (lt_trans ?_ hω)
      rw [← hx, ← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.2 htx
  calc μ i {ω | U i ω + ε < V i ω}
      ≤ μ i (({ω | U i ω ≤ ((-(k : ℝ) : ℝ) : EReal)} ∪ {ω | ((k : ℝ) : EReal) ≤ V i ω}) ∪
        ⋃ t ∈ G, ({ω | U i ω ≤ t} ∩ {ω | (t : EReal) ≤ V i ω})) := measure_mono hsub
    _ ≤ (μ i {ω | U i ω ≤ ((-(k : ℝ) : ℝ) : EReal)} + μ i {ω | ((k : ℝ) : EReal) ≤ V i ω}) +
        ∑ t ∈ G, μ i ({ω | U i ω ≤ t} ∩ {ω | (t : EReal) ≤ V i ω}) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
        (measure_biUnion_finset_le _ _))
    _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add hi1.le hi2.le) hi3
    _ = η := ENNReal.add_thirds η

variable {X : ∀ i, Ω i → ℝ}

/-- **The upper half-line bound for the cover**: if `Xα ⇝ L` then
`limsup P(t ≤ Xα*) ≤ L[t, ∞)` for every real `t`. -/
theorem WeakConv.limsup_measure_le_erealCover (h : WeakConv μ X l L) (t : ℝ) :
    limsup (fun i => μ i {ω | (t : EReal) ≤ erealCover (μ i) (fun ω => (X i ω : EReal)) ω}) l ≤
      L (Ici t) := by
  set s : ℕ → Set ℝ := fun k => Ici (t - 1 / ((k : ℝ) + 1)) with hs
  have hpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun k => L (s k)) atTop (𝓝 (L (Ici t))) := by
    have h0 := tendsto_measure_iInter_atTop (μ := L) (s := s)
      (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun a b hab => Ici_subset_Ici.2 (sub_le_sub_left
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.2 hab) le_rfl)) t))
      ⟨0, measure_ne_top _ _⟩
    have he : (⋂ k, s k) = Ici t := by
      ext x
      simp only [hs, mem_iInter, mem_Ici]
      constructor
      · intro hx
        by_contra hxt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hxt))
        linarith [hx k]
      · intro hx k
        linarith [hpos k]
    rw [he] at h0
    exact h0
  refine ge_of_tendsto' hlim fun k => ?_
  calc limsup (fun i => μ i {ω | (t : EReal) ≤ erealCover (μ i) (fun ω => (X i ω : EReal)) ω}) l
      ≤ limsup (fun i => μ i {ω | X i ω ∈ s k}) l := by
        refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
        calc μ i {ω | (t : EReal) ≤ erealCover (μ i) (fun ω => (X i ω : EReal)) ω}
            ≤ μ i {ω | ((t - 1 / ((k : ℝ) + 1) : ℝ) : EReal) <
                erealCover (μ i) (fun ω => (X i ω : EReal)) ω} :=
              measure_mono fun ω (hω : (t : EReal) ≤ _) =>
                lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith [hpos k])) hω
          _ = μ i {ω | ((t - 1 / ((k : ℝ) + 1) : ℝ) : EReal) < (X i ω : EReal)} :=
              (measure_lt_eq_measure_lt_erealCover _ _).symm
          _ ≤ μ i {ω | X i ω ∈ s k} :=
              measure_mono fun ω (hω : ((t - 1 / ((k : ℝ) + 1) : ℝ) : EReal) < (X i ω : EReal)) =>
                (EReal.coe_lt_coe_iff.1 hω).le
    _ ≤ L (s k) := h.limsup_measure_le_of_isClosed isClosed_Ici

/-- **The lower half-line bound for the minorant**: if `Xα ⇝ L` then
`limsup P(Xα_* ≤ t) ≤ L(−∞, t]` for every real `t` (the cover bound applied to `−Xα`). -/
theorem WeakConv.limsup_measure_erealMinorant_le (h : WeakConv μ X l L) (t : ℝ) :
    limsup (fun i => μ i {ω | erealMinorant (μ i) (fun ω => (X i ω : EReal)) ω ≤ t}) l ≤
      L (Iic t) := by
  have hneg : WeakConv μ (fun i ω => -X i ω) l (L.map Neg.neg) := h.map continuous_neg
  have : IsProbabilityMeasure (L.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  have h' := hneg.limsup_measure_le_erealCover (-t)
  rw [Measure.map_apply measurable_neg measurableSet_Ici] at h'
  have hpre : (Neg.neg ⁻¹' Ici (-t) : Set ℝ) = Iic t := by
    ext x
    simp
  rw [hpre] at h'
  have hset : ∀ i, {ω | erealMinorant (μ i) (fun ω => (X i ω : EReal)) ω ≤ t} =
      {ω | ((-t : ℝ) : EReal) ≤ erealCover (μ i) (fun ω => ((-X i ω : ℝ) : EReal)) ω} := by
    intro i
    ext ω
    have he : (fun ω => ((-X i ω : ℝ) : EReal)) = fun ω => -(X i ω : EReal) := by
      funext ω
      exact EReal.coe_neg _
    simp only [mem_ofPred_eq, he]
    exact EReal.neg_le
  simp_rw [hset]
  exact h'

/-- If `Xα ⇝ L` then `P(Xα_* + ε < Xα*) → 0` for every `ε > 0`. -/
theorem WeakConv.tendsto_measure_erealMinorant_add_lt_erealCover (h : WeakConv μ X l L)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | erealMinorant (μ i) (fun ω => (X i ω : EReal)) ω + ε <
      erealCover (μ i) (fun ω => (X i ω : EReal)) ω}) l (𝓝 0) :=
  tendsto_measure_add_lt_of_limsup_le
    (U := fun i => erealMinorant (μ i) (fun ω => (X i ω : EReal)))
    (V := fun i => erealCover (μ i) (fun ω => (X i ω : EReal)))
    (fun _ => measurable_erealCover _ _)
    (fun _ ω => erealMinorant_le_erealCover _ _ ω) h.limsup_measure_le_erealCover
    h.limsup_measure_erealMinorant_le hε

/-- If `Xα ⇝ L` then `P(Xα* = ∞) → 0`. -/
theorem WeakConv.tendsto_measure_erealCover_eq_top (h : WeakConv μ X l L) :
    Tendsto (fun i => μ i {ω | erealCover (μ i) (fun ω => (X i ω : EReal)) ω = ⊤}) l (𝓝 0) :=
  tendsto_measure_eq_top_of_limsup_le h.limsup_measure_le_erealCover

/-! ### Distance between a real map and the truncation of its cover -/

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- If the gap `P(U + ε < V)` and `P(V = ∞)` tend to zero and `U ≤ X ≤ V`, then
`d(Xα, V_α ∧ ℝ) →P* 0`, where `V ∧ ℝ` is `V.toReal`. -/
theorem distTendstoOuterProb_toReal_of_le {U V : ∀ i, Ω i → EReal}
    (hUX : ∀ i ω, U i ω ≤ X i ω) (hXV : ∀ i ω, (X i ω : EReal) ≤ V i ω)
    (hgap : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | U i ω + ε < V i ω}) l (𝓝 0))
    (htop : Tendsto (fun i => μ i {ω | V i ω = ⊤}) l (𝓝 0)) :
    DistTendstoOuterProb μ X (fun i ω => (V i ω).toReal) l := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using htop.add (hgap ε hε)) (fun _ => bot_le) fun i => ?_
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  change ε < dist (X i ω) (V i ω).toReal at hω
  by_cases htop' : V i ω = ⊤
  · exact Or.inl htop'
  refine Or.inr ?_
  have hbot : V i ω ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hXV i ω)
  have hv := EReal.coe_toReal htop' hbot
  have hle : X i ω ≤ (V i ω).toReal := by
    have := hXV i ω
    rw [← hv] at this
    exact EReal.coe_le_coe_iff.1 this
  rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hω
  show U i ω + ε < V i ω
  calc U i ω + ε ≤ (X i ω : EReal) + ε := add_le_add (hUX i ω) le_rfl
    _ = ((X i ω + ε : ℝ) : EReal) := (EReal.coe_add _ _).symm
    _ < ((V i ω).toReal : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    _ = V i ω := hv

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The mirror image of `distTendstoOuterProb_toReal_of_le`: if the gap `P(U + ε < V)` and
`P(U = −∞)` tend to zero and `U ≤ X ≤ V`, then `d(Xα, U_α ∧ ℝ) →P* 0`. -/
theorem distTendstoOuterProb_toReal_of_ge {U V : ∀ i, Ω i → EReal}
    (hUX : ∀ i ω, U i ω ≤ X i ω) (hXV : ∀ i ω, (X i ω : EReal) ≤ V i ω)
    (hgap : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | U i ω + ε < V i ω}) l (𝓝 0))
    (hbot : Tendsto (fun i => μ i {ω | U i ω = ⊥}) l (𝓝 0)) :
    DistTendstoOuterProb μ X (fun i ω => (U i ω).toReal) l := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hbot.add (hgap ε hε)) (fun _ => bot_le) fun i => ?_
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  change ε < dist (X i ω) (U i ω).toReal at hω
  by_cases hbot' : U i ω = ⊥
  · exact Or.inl hbot'
  refine Or.inr ?_
  have htop : U i ω ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hUX i ω)
  have hu := EReal.coe_toReal htop hbot'
  have hle : (U i ω).toReal ≤ X i ω := by
    have := hUX i ω
    rw [← hu] at this
    exact EReal.coe_le_coe_iff.1 this
  rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hω
  show U i ω + ε < V i ω
  calc U i ω + ε = (((U i ω).toReal + ε : ℝ) : EReal) := by rw [EReal.coe_add, hu]
    _ < (X i ω : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    _ ≤ V i ω := hXV i ω

end Gap

/-! ### Weak convergence in `[−∞, ∞]` and in `ℝ` -/

section Truncation

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- The portmanteau bound `limsup P(Yα ∈ K) ≤ L(K)` for closed `K`, for measurable maps into a
space with closed sets approximable from outside by continuous functions (for instance a
pseudo-metrizable space such as `[−∞, ∞]`); a consequence of Mathlib's portmanteau theorem. -/
theorem WeakConv.limsup_measure_le_of_isClosed_of_measurable {D : Type*} [TopologicalSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] [HasOuterApproxClosed D] {Y : ∀ i, Ω i → D}
    (hY : ∀ i, Measurable (Y i)) {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv μ Y l L) {K : Set D} (hK : IsClosed K) :
    limsup (fun i => μ i {ω | Y i ω ∈ K}) l ≤ L K := by
  have h' : WeakConv μ Y l (L.map id) := by rwa [Measure.map_id]
  have hD := ((weakConv_iff_tendstoInDistribution hY measurable_id).1 h').tendsto
  have := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hD hK
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_apply (hY _) hK.measurableSet,
    Measure.map_id] at this
  exact this

variable {L : Measure ℝ} [IsProbabilityMeasure L]

/-- For measurable `[−∞, ∞]`-valued maps `Yα` that are finite with probability tending to one,
`Yα ⇝ L ∘ ι⁻¹` in `[−∞, ∞]` if and only if `Yα.toReal ⇝ L` in `ℝ` (`ι : ℝ → [−∞, ∞]` the
inclusion; `toReal` sends `±∞` to `0`). -/
theorem weakConv_ereal_iff_weakConv_toReal {Y : ∀ i, Ω i → EReal} (hY : ∀ i, Measurable (Y i))
    (hN : Tendsto (fun i => μ i {ω | Y i ω = ⊥ ∨ Y i ω = ⊤}) l (𝓝 0)) :
    WeakConv μ Y l (L.map ((↑) : ℝ → EReal)) ↔ WeakConv μ (fun i ω => (Y i ω).toReal) l L := by
  have : IsProbabilityMeasure (L.map ((↑) : ℝ → EReal)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_coe_real_ereal.aemeasurable).2
      inferInstance
  have hfin : ∀ i ω, ¬(Y i ω = ⊥ ∨ Y i ω = ⊤) → (((Y i ω).toReal : ℝ) : EReal) = Y i ω :=
    fun i ω h => EReal.coe_toReal (fun h' => h (Or.inr h')) fun h' => h (Or.inl h')
  constructor
  · intro h
    refine weakConv_of_forall_isClosed fun F hF => ?_
    set K : Set EReal := closure (((↑) : ℝ → EReal) '' F) with hK
    have hKF : ((↑) : ℝ → EReal) ⁻¹' K = F := by
      rw [hK, ← EReal.isEmbedding_coe.isInducing.closure_eq_preimage_closure_image,
        hF.closure_eq]
    calc limsup (fun i => μ i {ω | (Y i ω).toReal ∈ F}) l
        ≤ limsup ((fun i => μ i {ω | Y i ω ∈ K}) +
            fun i => μ i {ω | Y i ω = ⊥ ∨ Y i ω = ⊤}) l := by
          refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
          refine le_trans (measure_mono ?_) (measure_union_le _ _)
          intro ω hω
          change (Y i ω).toReal ∈ F at hω
          by_cases hb : Y i ω = ⊥ ∨ Y i ω = ⊤
          · exact Or.inr hb
          · refine Or.inl (subset_closure ⟨(Y i ω).toReal, hω, hfin i ω hb⟩)
      _ = limsup (fun i => μ i {ω | Y i ω ∈ K}) l :=
          ENNReal.limsup_add_of_right_tendsto_zero hN _
      _ ≤ L.map ((↑) : ℝ → EReal) K :=
          h.limsup_measure_le_of_isClosed_of_measurable hY isClosed_closure
      _ = L F := by
          rw [Measure.map_apply measurable_coe_real_ereal isClosed_closure.measurableSet, hKF]
  · intro h
    refine weakConv_of_forall_isClosed fun K hK => ?_
    have hF : IsClosed (((↑) : ℝ → EReal) ⁻¹' K) := hK.preimage continuous_coe_real_ereal
    calc limsup (fun i => μ i {ω | Y i ω ∈ K}) l
        ≤ limsup ((fun i => μ i {ω | (Y i ω).toReal ∈ ((↑) : ℝ → EReal) ⁻¹' K}) +
            fun i => μ i {ω | Y i ω = ⊥ ∨ Y i ω = ⊤}) l := by
          refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
          refine le_trans (measure_mono ?_) (measure_union_le _ _)
          intro ω hω
          change Y i ω ∈ K at hω
          by_cases hb : Y i ω = ⊥ ∨ Y i ω = ⊤
          · exact Or.inr hb
          · refine Or.inl ?_
            show (((Y i ω).toReal : ℝ) : EReal) ∈ K
            rwa [hfin i ω hb]
      _ = limsup (fun i => μ i {ω | (Y i ω).toReal ∈ ((↑) : ℝ → EReal) ⁻¹' K}) l :=
          ENNReal.limsup_add_of_right_tendsto_zero hN _
      _ ≤ L (((↑) : ℝ → EReal) ⁻¹' K) := h.limsup_measure_le_of_isClosed hF
      _ = L.map ((↑) : ℝ → EReal) K :=
          (Measure.map_apply measurable_coe_real_ereal hK.measurableSet).symm

end Truncation

/-! ### Problem 1.10.1 (ii) -/

section Problem

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {L : Measure ℝ} [IsProbabilityMeasure L] {X : ∀ i, Ω i → ℝ}

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The symmetric form of `DistTendstoOuterProb`. -/
theorem DistTendstoOuterProb.symm {D : Type*} [PseudoMetricSpace D] {Y Z : ∀ i, Ω i → D}
    (h : DistTendstoOuterProb μ Y Z l) : DistTendstoOuterProb μ Z Y l := fun ε hε =>
  (h ε hε).congr fun i => by simp_rw [dist_comm]

/-- **Problem 1.10.1 (ii)** (p. 63): for real-valued maps `Xα` (on possibly different probability
spaces) and a Borel probability law `L` on `ℝ`, `Xα ⇝ L` if and only if `Xα* ⇝ L` and
`Xα_* ⇝ L`. The covers `Xα* = erealCover` and `Xα_* = erealMinorant` are `[−∞, ∞]`-valued and
converge in `EReal` to `L ∘ ι⁻¹`, the image of `L` under the inclusion `ι : ℝ → [−∞, ∞]`.

The book states the problem for sequences; here `α` runs through an arbitrary filter. The proof
differs from the book's hint (almost sure representations for "⇒", distribution functions for
"⇐"): in both directions the half-line bounds `limsup P(t ≤ Xα*) ≤ L[t, ∞)` and
`limsup P(Xα_* ≤ t) ≤ L(−∞, t]` give `P(Xα_* + ε < Xα*) → 0`, `P(Xα* = ∞) → 0` and
`P(Xα_* = −∞) → 0`, so `d(Xα, Xα*) →P* 0` and `d(Xα, Xα_*) →P* 0` (with `±∞` truncated), and
Lemma 1.10.2 (i) transfers weak convergence. -/
theorem weakConv_iff_weakConv_erealCover_and_erealMinorant :
    WeakConv μ X l L ↔
      WeakConv μ (fun i => erealCover (μ i) fun ω => (X i ω : EReal)) l
          (L.map ((↑) : ℝ → EReal)) ∧
        WeakConv μ (fun i => erealMinorant (μ i) fun ω => (X i ω : EReal)) l
          (L.map ((↑) : ℝ → EReal)) := by
  have : IsProbabilityMeasure (L.map ((↑) : ℝ → EReal)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_coe_real_ereal.aemeasurable).2
      inferInstance
  set C : ∀ i, Ω i → EReal := fun i => erealCover (μ i) fun ω => (X i ω : EReal) with hC
  set M : ∀ i, Ω i → EReal := fun i => erealMinorant (μ i) fun ω => (X i ω : EReal) with hM
  have hCm : ∀ i, Measurable (C i) := fun i => measurable_erealCover _ _
  have hMm : ∀ i, Measurable (M i) := fun i => measurable_erealMinorant _ _
  have hMC : ∀ i ω, M i ω ≤ C i ω := fun i ω =>
    erealMinorant_le_erealCover (μ i) (fun ω => (X i ω : EReal)) ω
  have hXC : ∀ i ω, (X i ω : EReal) ≤ C i ω := fun i ω =>
    le_erealCover (μ i) (fun ω => (X i ω : EReal)) ω
  have hMX : ∀ i ω, M i ω ≤ X i ω := fun i ω =>
    erealMinorant_le (μ i) (fun ω => (X i ω : EReal)) ω
  have hCbot : ∀ i ω, C i ω ≠ ⊥ := fun i ω =>
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hXC i ω)
  have hMtop : ∀ i ω, M i ω ≠ ⊤ := fun i ω =>
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hMX i ω)
  -- the consequences of the half-line bounds
  have conseq : (∀ t : ℝ, limsup (fun i => μ i {ω | (t : EReal) ≤ C i ω}) l ≤ L (Ici t)) →
      (∀ t : ℝ, limsup (fun i => μ i {ω | M i ω ≤ t}) l ≤ L (Iic t)) →
      DistTendstoOuterProb μ X (fun i ω => (C i ω).toReal) l ∧
      DistTendstoOuterProb μ X (fun i ω => (M i ω).toReal) l ∧
      Tendsto (fun i => μ i {ω | C i ω = ⊥ ∨ C i ω = ⊤}) l (𝓝 0) ∧
      Tendsto (fun i => μ i {ω | M i ω = ⊥ ∨ M i ω = ⊤}) l (𝓝 0) := by
    intro h1 h2
    have hgap := fun ε (hε : (0 : ℝ) < ε) =>
      tendsto_measure_add_lt_of_limsup_le hCm hMC h1 h2 hε
    have htop := tendsto_measure_eq_top_of_limsup_le h1
    have hbot := tendsto_measure_eq_bot_of_limsup_le h2
    refine ⟨distTendstoOuterProb_toReal_of_le hMX hXC hgap htop,
      distTendstoOuterProb_toReal_of_ge hMX hXC hgap hbot, ?_, ?_⟩
    · refine htop.congr fun i => congrArg (μ i) (ext fun ω => ?_)
      simp [hCbot i ω]
    · refine hbot.congr fun i => congrArg (μ i) (ext fun ω => ?_)
      simp [hMtop i ω]
  constructor
  · intro h
    obtain ⟨hdC, hdM, hNC, hNM⟩ :=
      conseq h.limsup_measure_le_erealCover h.limsup_measure_erealMinorant_le
    exact ⟨(weakConv_ereal_iff_weakConv_toReal hCm hNC).2 (h.of_distTendstoOuterProb hdC),
      (weakConv_ereal_iff_weakConv_toReal hMm hNM).2 (h.of_distTendstoOuterProb hdM)⟩
  · rintro ⟨hCw, hMw⟩
    have h1 : ∀ t : ℝ, limsup (fun i => μ i {ω | (t : EReal) ≤ C i ω}) l ≤ L (Ici t) := by
      intro t
      have := hCw.limsup_measure_le_of_isClosed_of_measurable hCm (isClosed_Ici (a := (t : EReal)))
      rwa [Measure.map_apply measurable_coe_real_ereal measurableSet_Ici,
        show ((↑) : ℝ → EReal) ⁻¹' Ici (t : EReal) = Ici t by ext; simp] at this
    have h2 : ∀ t : ℝ, limsup (fun i => μ i {ω | M i ω ≤ t}) l ≤ L (Iic t) := by
      intro t
      have := hMw.limsup_measure_le_of_isClosed_of_measurable hMm (isClosed_Iic (a := (t : EReal)))
      rwa [Measure.map_apply measurable_coe_real_ereal measurableSet_Iic,
        show ((↑) : ℝ → EReal) ⁻¹' Iic (t : EReal) = Iic t by ext; simp] at this
    obtain ⟨hdC, -, hNC, -⟩ := conseq h1 h2
    exact ((weakConv_ereal_iff_weakConv_toReal hCm hNC).1 hCw).of_distTendstoOuterProb hdC.symm

/-- Non-vacuity of `weakConv_iff_weakConv_erealCover_and_erealMinorant`: a fixed measurable map
`Y` with law `L` (on one probability space for every `α`) converges weakly to `L`, so its covers
and minorants converge weakly in `[−∞, ∞]` to `L ∘ ι⁻¹`. -/
example {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {Y : Ω' → ℝ}
    (hY : Measurable Y) :
    WeakConv (fun _ : ℕ => P) (fun _ => erealCover P fun ω => (Y ω : EReal)) atTop
        ((P.map Y).map ((↑) : ℝ → EReal)) ∧
      WeakConv (fun _ : ℕ => P) (fun _ => erealMinorant P fun ω => (Y ω : EReal)) atTop
        ((P.map Y).map ((↑) : ℝ → EReal)) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  refine weakConv_iff_weakConv_erealCover_and_erealMinorant.1 fun f => ?_
  refine tendsto_const_nhds.congr fun _ => ?_
  rw [outerExp_eq_integral (isBoundedMap_comp f Y) (f.continuous.measurable.comp hY),
    integral_map hY.aemeasurable f.continuous.aestronglyMeasurable]

end Problem

end EmpiricalProcess
