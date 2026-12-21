/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Basic

/-!
# The portmanteau theorem for arbitrary maps

van der Vaart and Wellner (2023), §1.3.

## Main declarations

* `WeakConv.tendsto_outerLIntegral`: `E* g(Xα) → ∫ g dL` for bounded continuous `g ≥ 0`, in
  `[0, ∞]`.
* `WeakConv.limsup_measure_le_of_isClosed`: Theorem 1.3.4 (i) ⇒ (iii), p. 17.
* `WeakConv.le_liminf_one_sub_measure_of_isOpen`: Theorem 1.3.4 (i) ⇒ (ii), p. 17.
* `WeakConv.asymptoticallyTight_of_isTight`, `WeakConv.isTight_of_asymptoticallyTight`:
  Lemma 1.3.8 (ii), p. 20.

Throughout, `μ i s` for a non-measurable `s` is the outer probability `P*(s)`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {D : Type*}
  [TopologicalSpace D] [MeasurableSpace D]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → D}
  {l : Filter ι} {L : Measure D}

omit [MeasurableSpace D] in
/-- The outer integral of a bounded continuous `g ≥ 0` evaluated along `X` is finite. -/
theorem outerLIntegral_comp_lt_top {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    [IsFiniteMeasure ν] (Y : Ω' → D) (g : D →ᵇ ℝ≥0) :
    outerLIntegral ν (fun ω => (g (Y ω) : ℝ≥0∞)) < ∞ := by
  refine (outerLIntegral_le_lintegral (U := fun _ => ((NNDist.nnDist g 0 : ℝ≥0) : ℝ≥0∞))
    measurable_const fun ω => ENNReal.coe_le_coe.2
      (BoundedContinuousFunction.NNReal.upper_bound g (Y ω))).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν univ)

/-- Weak convergence in `[0, ∞]`-valued form: if `Xα ⇝ L` then `E* g(Xα) → ∫ g dL` for every
bounded continuous `g ≥ 0`, with `E*` the outer integral of `EmpiricalProcess.Outer.Basic`. -/
theorem WeakConv.tendsto_outerLIntegral [OpensMeasurableSpace D] [IsFiniteMeasure L]
    (h : WeakConv μ X l L) (g : D →ᵇ ℝ≥0) :
    Tendsto (fun i => outerLIntegral (μ i) fun ω => (g (X i ω) : ℝ≥0∞)) l
      (𝓝 (∫⁻ x, g x ∂L)) := by
  have lip : LipschitzWith 1 ((↑) : ℝ≥0 → ℝ) := NNReal.isometry_coe.lipschitzWith
  set f := BoundedContinuousFunction.comp _ lip g
  have hf : ∀ x, f x = (g x : ℝ) := fun _ => rfl
  refine (ENNReal.tendsto_toReal_iff (fun i => (outerLIntegral_comp_lt_top _ _ g).ne)
    (g.lintegral_lt_top_of_nnreal L).ne).1 ?_
  rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
  refine (h f).congr fun i => ?_
  rw [outerExp_eq_toReal_outerLIntegral (isBoundedMap_comp f (X i))
    (fun ω => by rw [hf]; exact NNReal.coe_nonneg _)]
  simp only [hf, ENNReal.ofReal_coe_nnreal]

/-- **The portmanteau theorem, (i) ⇒ (iii)** (Theorem 1.3.4, p. 17): if `Xα ⇝ L` then
`limsup P*(Xα ∈ F) ≤ L(F)` for every closed `F`. The book takes `L` a Borel probability measure;
here `L` is any finite measure and the σ-field need only contain the open sets. -/
theorem WeakConv.limsup_measure_le_of_isClosed {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsFiniteMeasure L] (h : WeakConv μ X l L) {F : Set D} (hF : IsClosed F) :
    limsup (fun i => μ i {ω | X i ω ∈ F}) l ≤ L F := by
  rcases l.eq_or_neBot with rfl | hne
  · simp
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ge_of_tendsto' (tendsto_lintegral_thickenedIndicator_of_isClosed L hF hδ hlim)
    fun n => ?_
  rw [← ((h.tendsto_outerLIntegral (thickenedIndicator (hδ n) F))).limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
  rw [measure_eq_outerLIntegral_indicator]
  refine outerLIntegral_mono fun ω => ?_
  by_cases hω : X i ω ∈ F
  · rw [indicator_of_mem (show ω ∈ {ω | X i ω ∈ F} from hω),
      thickenedIndicator_one (hδ n) F hω, ENNReal.coe_one]
  · simp [indicator_of_notMem (show ω ∉ {ω | X i ω ∈ F} from hω)]

/-- **The portmanteau theorem, (i) ⇒ (ii)** (Theorem 1.3.4, p. 17): if `Xα ⇝ L` with `L` a
probability measure then `L(G) ≤ liminf P_*(Xα ∈ G)` for every open `G`. The inner probability
is written `P_*(Xα ∈ G) = 1 − P*(Xα ∉ G)` (p. 6). -/
theorem WeakConv.le_liminf_one_sub_measure_of_isOpen {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) {G : Set D} (hG : IsOpen G) :
    L G ≤ liminf (fun i => 1 - μ i {ω | X i ω ∉ G}) l := by
  rcases l.eq_or_neBot with rfl | hne
  · simp
  rw [ENNReal.liminf_const_sub _ _ ENNReal.one_ne_top]
  calc L G = 1 - L Gᶜ := by
        rw [prob_compl_eq_one_sub hG.measurableSet,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    _ ≤ _ := tsub_le_tsub_left (h.limsup_measure_le_of_isClosed hG.isClosed_compl) 1

/-- **Lemma 1.3.8 (ii), first half** (p. 20): if `Xα ⇝ L` and `L` is tight, then `Xα` is
asymptotically tight. Tightness of `L` is written `L(K) ≥ 1 − ε` for compact `K`, the form of
`EmpiricalProcess.Weak.TightMarginal`. -/
theorem WeakConv.asymptoticallyTight_of_isTight {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    AsymptoticallyTight μ X l := by
  intro ε hε
  obtain ⟨K, hK, hLK⟩ := hL ε hε
  refine ⟨K, hK, fun δ hδ => ?_⟩
  refine (h.limsup_measure_le_of_isClosed (F := (thickening δ K)ᶜ)
    isOpen_thickening.isClosed_compl).trans ?_
  rw [prob_compl_eq_one_sub isOpen_thickening.measurableSet, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (ε + (1 - ε)) := by simp
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ε + L (thickening δ K) := by
      gcongr
      exact hLK.trans (measure_mono (self_subset_thickening hδ K))

/-- **Lemma 1.3.8 (ii), second half** (p. 20): if `Xα ⇝ L` along a nontrivial filter and `Xα` is
asymptotically tight, then `L` is tight, in the form `L(K) ≥ 1 − ε` for compact `K`. The compact
returned is the closure of the compact of asymptotic tightness (in a metric space, the same
set). -/
theorem WeakConv.isTight_of_asymptoticallyTight {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] [l.NeBot] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) (hX : AsymptoticallyTight μ X l) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K := by
  intro ε hε
  obtain ⟨K, hK, hKX⟩ := hX ε hε
  refine ⟨closure K, hK.closure, ?_⟩
  -- `L(K^δ) ≥ 1 − ε` for every `δ > 0`
  have key : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (1 - ε) ≤ L (thickening δ K) := by
    intro δ hδ
    have hδ2 : 0 < δ / 2 := half_pos hδ
    set g := thickenedIndicator hδ2 (thickening δ K)ᶜ
    have hcompl : L (thickening δ K)ᶜ ≤ ENNReal.ofReal ε := by
      refine (measure_le_lintegral_thickenedIndicator L
        isOpen_thickening.measurableSet.compl hδ2).trans ?_
      rw [← (h.tendsto_outerLIntegral g).limsup_eq]
      refine (limsup_le_limsup (Eventually.of_forall fun i => ?_)).trans (hKX (δ / 2) hδ2)
      rw [measure_eq_outerLIntegral_indicator]
      refine outerLIntegral_mono fun ω => ?_
      by_cases hω : X i ω ∈ thickening (δ / 2) K
      · rw [thickenedIndicator_zero hδ2 _ ?_]
        · simp
        intro hmem
        obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.1 hmem
        have := thickening_thickening_subset (δ / 2) (δ / 2) K
          (mem_thickening_iff.2 ⟨X i ω, hω, by rw [dist_comm]; exact hdz⟩)
        rw [add_halves] at this
        exact hz this
      · rw [indicator_of_mem (show ω ∈ {ω | X i ω ∉ thickening (δ / 2) K} from hω)]
        exact ENNReal.coe_le_one_iff.2 (thickenedIndicator_le_one hδ2 _ _)
    rw [prob_compl_eq_one_sub isOpen_thickening.measurableSet, tsub_le_iff_right] at hcompl
    rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one, tsub_le_iff_right, add_comm]
    exact hcompl
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := L) (s := closure K)
    ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_closure
  simp only [cthickening_closure] at hlim
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds hlim (s := Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (key δ hδ).trans (measure_mono (thickening_subset_cthickening δ K))

end EmpiricalProcess
