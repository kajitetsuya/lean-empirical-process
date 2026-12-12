/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodHalfLine
import EmpiricalProcess.Weak.SkorokhodCompactness
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The Borel σ-field of `D[0, ∞)`

van der Vaart and Wellner (2023), §1.14.2 (pp. 94–95): **Lemma 1.14.14** (the Borel σ-field of
`D[0, ∞)` is the coordinate σ-field), the separability of `D[0, ∞)` (Problem 1.14.24, p. 112),
**Addendum 1.14.16** (the fixed jump times of a law on `D[0, ∞)` form a countable set), and
**Theorem 1.14.13** in the book's form, without the side conditions of
`EmpiricalProcess.Weak.SkorokhodHalfLine`. Of **Theorem 1.14.15** the parts that do not need
Prohorov's theorem are proved: weak convergence implies convergence of the marginals at
continuity times, and Borel laws are determined by their marginals on a dense set.

## Main declarations

* `IsCadlag.leftLim_eq_iff_continuousAt`; `countable_setOf_measure_ne_leftLim_of_sigmaCompact`:
  Addendum 1.14.3 (second sentence, p. 84) for processes with cadlag paths on a σ-compact time
  set, through `finite_inter_setOf_le_measure_lt_dist_leftLim`.
* `continuousAt_skorokhodHalfLine_apply`: `w ↦ w(s)` is continuous at every path continuous at
  `s`; `isClosed_setOf_forall_mem_block_skorokhodHalfLine`.
* `measurable_skorokhodHalfLine_apply`: the coordinate projections of `D[0, ∞)` are Borel
  measurable (any metric space of values); `borel_skorokhodHalfLine`: **Lemma 1.14.14**;
  `measurable_skorokhodHalfLine_iff`: a map into `D[0, ∞)` is Borel measurable if and only if its
  coordinates are; `borel_skorokhodHalfLine_eq_iSup_dense`: the coordinates in a dense set
  suffice.
* `SkorokhodHalfLine.measurable_restrict_of_measurable`, `SkorokhodHalfLine.measurable_restrict`:
  the restriction maps `D[0, ∞) → D[0, T]` are Borel measurable, for every `T`.
* `SkorokhodHalfLine.separableSpace`: `D[0, ∞)` is separable (Problem 1.14.24, first part).
* `countable_setOf_measure_ne_leftLim_skorokhodHalfLine`,
  `countable_diff_continuityTimesHalfLine`: **Addendum 1.14.16**, second sentence;
  `exists_mem_continuityTimesHalfLine_Ioo`, `exists_mem_continuityTimesHalfLine_ge`: the
  continuity times of a law are dense and unbounded.
* `weakConv_skorokhodHalfLine_of_forall_restrict`, `weakConv_skorokhodHalfLine_iff_restrict`:
  **Theorem 1.14.13** (p. 94) without the measurability hypothesis `hm` and the hypothesis `hC`
  on the continuity times.
* `WeakConv.apply_skorokhodHalfLine`: Addendum 1.14.16, first sentence (which presumes
  `Xα ⇝ X`: the marginals converge at the continuity times of the limit, a dense set by
  `exists_mem_continuityTimesHalfLine_Ioo`), and the marginal part of the "only if" direction of
  Theorem 1.14.15; `measure_eq_of_map_apply_eq_skorokhodHalfLine`: the
  uniqueness step of the "if" direction of Theorem 1.14.15.
* Non-vacuity: examples with real values and the moving jumps `1{1 + 1/(n + 1) ≤ ·}`.

## Conventions and deviations

* The values lie in a metric space `E` (the book: `ℝ`), separable for the statements about the
  Borel σ-field, restrictions and laws. The measurability of the coordinate projections holds
  for any metric `E`; the book proves Lemma 1.14.1, of which this is the analogue, through
  integrals `ε⁻¹ ∫_t^{t+ε} f(z(s)) ds`, and here the event `{z(t) ∈ O}` is a countable union of
  closed sets, as in `measurable_skorokhodSpace_apply`.
* Lemma 1.14.14: the book gives no proof. The inclusion of the Borel σ-field in the coordinate
  σ-field goes through the stopped paths `z(· ∧ (n + 1))`, which depend continuously on the
  restrictions `z|[0, n + 1]`, are measurable for the coordinate σ-field by Lemma 1.14.1, and
  converge to `z` in `d∞`.
* Addendum 1.14.16 is stated for any finite Borel measure; the countability is proved directly
  on the σ-compact time set `[0, ∞)` rather than through the restrictions.
* Theorem 1.14.13: in `weakConv_skorokhodHalfLine_of_forall_restrict` the times `Tₙ ≥ 0` need
  only tend to `∞` (the book: an increasing sequence).

## Not formalized

* Theorem 1.14.15 is `weakConv_skorokhodHalfLine_iff_dense` (separable real Banach values),
  with the "if" direction for separable normed values in
  `exists_weakConv_skorokhodHalfLine_of_marginals_dense`, both in
  `EmpiricalProcess.Weak.SkorokhodHalfLineTight`; the Polish property (Problem 1.14.24) is in
  `EmpiricalProcess.Weak.SkorokhodHalfLinePolish`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Jumps of cadlag processes on a σ-compact time set -/

section Jumps

variable {T E : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]

/-- A cadlag function is continuous at `t` if and only if its left limit at `t` is its value. -/
theorem IsCadlag.leftLim_eq_iff_continuousAt [TopologicalSpace E] [T2Space E] {z : T → E}
    (hz : IsCadlag z) {t : T} : leftLim z t = z t ↔ ContinuousAt z t := by
  refine ⟨IsCadlag.continuousAt_of_leftLim_eq hz, fun hc => ?_⟩
  rcases eq_or_neBot (𝓝[<] t) with h0 | h0
  · exact leftLim_eq_of_eq_bot _ h0
  · exact leftLim_eq_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)

variable {Ω : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
  [FirstCountableTopology T] [SecondCountableTopology E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → T → E}

/-- For `ε > 0`, `c ≠ 0` and a compact set `K` of times, only finitely many `t ∈ K` have
`P(d(X(t), X(t−)) > ε) ≥ c` (the argument of Addendum 1.14.3, p. 85, on a compact subset of a
general time set). -/
theorem finite_inter_setOf_le_measure_lt_dist_leftLim (hX : ∀ ω, IsCadlag (X ω))
    (hXm : ∀ s, Measurable fun ω => X ω s) {K : Set T} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    {c : ℝ≥0∞} (hc : c ≠ 0) :
    (K ∩ {t | c ≤ μ {ω | ε < dist (X ω t) (leftLim (X ω) t)}}).Finite := by
  set J : T → Set Ω := fun t => {ω | ε < dist (X ω t) (leftLim (X ω) t)} with hJ
  have hJm : ∀ t, MeasurableSet (J t) := fun t =>
    measurableSet_lt measurable_const ((hXm t).dist (measurable_leftLim_of_isCadlag hX hXm t))
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  set τ : ℕ → T := fun n => (e n : T) with hτ
  have hτinj : Injective τ := fun m n h => e.injective (Subtype.ext h)
  have hτc : ∀ n, c ≤ μ (J (τ n)) := fun n => (e n).2.2
  set B : ℕ → Set Ω := fun N => ⋃ n ≥ N, J (τ n) with hB
  have hBanti : Antitone B := fun N M hNM =>
    iUnion₂_mono' fun n hn => ⟨n, hNM.trans hn, le_rfl⟩
  have hBm : ∀ N, MeasurableSet (B N) := fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hJm (τ n)
  have hBc : ∀ N, c ≤ μ (B N) := fun N =>
    (hτc N).trans (measure_mono fun ω hω => mem_iUnion₂.2 ⟨N, le_refl N, hω⟩)
  have hI : c ≤ μ (⋂ N, B N) := by
    rw [hBanti.measure_iInter (fun N => (hBm N).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩]
    exact le_iInf hBc
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero (ne_bot_of_le_ne_bot hc hI)
  have hinfω : {n | ω ∈ J (τ n)}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
    obtain ⟨n, hn, hωn⟩ := mem_iUnion₂.1 (mem_iInter.1 hω (N + 1))
    exact absurd (hN hωn) (by simp only [ge_iff_le] at hn; omega)
  exact (hinfω.image hτinj.injOn).not_finite
    ((IsCadlag.finite_inter_setOf_lt_dist_leftLim (hX ω) hK hε).subset (by
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨(e n).2.1, hn⟩))

/-- **Addendum 1.14.3, second sentence, on a σ-compact time set** (p. 84, there for `[0, 1]`;
used for Addendum 1.14.16, p. 95): for a process `X` with cadlag paths on a σ-compact, first
countable time set (for instance `[0, ∞)`), with values in a separable metric space, and
measurable coordinates, the set of `t` with `P(X(t) ≠ X(t−)) > 0` is at most countable. Any
finite measure is allowed. -/
theorem countable_setOf_measure_ne_leftLim_of_sigmaCompact [SigmaCompactSpace T]
    (hX : ∀ ω, IsCadlag (X ω)) (hXm : ∀ s, Measurable fun ω => X ω s) :
    {t | μ {ω | X ω t ≠ leftLim (X ω) t} ≠ 0}.Countable := by
  refine (countable_iUnion fun n : ℕ => countable_iUnion fun m : ℕ => countable_iUnion
    fun k : ℕ => (finite_inter_setOf_le_measure_lt_dist_leftLim (μ := μ) hX hXm
      (isCompact_compactCovering T n) (ε := 1 / ((m : ℝ) + 1)) (by positivity)
      (c := ((k : ℝ≥0∞))⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
      ).countable).mono fun t ht => ?_
  have hsub : {ω | X ω t ≠ leftLim (X ω) t} =
      ⋃ m : ℕ, {ω | 1 / ((m : ℝ) + 1) < dist (X ω t) (leftLim (X ω) t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.2 h)
      exact ⟨m, hm⟩
    · rintro ⟨m, hm⟩ h
      rw [h, dist_self] at hm
      exact absurd hm (not_lt.2 (by positivity))
  have ht' : μ {ω | X ω t ≠ leftLim (X ω) t} ≠ 0 := ht
  rw [hsub] at ht'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, μ {ω | 1 / ((m : ℝ) + 1) < dist (X ω t) (leftLim (X ω) t)} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ht' (measure_iUnion_null hcon)
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hm
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering T).symm ▸ mem_univ t)
  exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨k, hn, hk.le⟩⟩⟩

end Jumps

/-! ### Coordinate projections of `D[0, ∞)` -/

section Coordinates

variable {E : Type*} [MetricSpace E]

/-- **The coordinate projection `w ↦ w(s)` of `D[0, ∞)` is continuous at every `z` continuous
at `s`** (the analogue for `D[0, ∞)` of Problem 1.14.4, p. 108): it is the evaluation at the
right endpoint of `D[0, s]`, which is continuous, after the restriction to `[0, s]`, which is
continuous at `z` (`continuousAt_restrict`). -/
theorem continuousAt_skorokhodHalfLine_apply {s : ℝ≥0} {z : SkorokhodHalfLine E}
    (hz : ContinuousAt (⇑z) s) : ContinuousAt (fun w : SkorokhodHalfLine E => w s) z := by
  have hr : ContinuousAt (SkorokhodHalfLine.restrict (s : ℝ)) z :=
    continuousAt_restrict s.2 (by simpa using hz)
  have he : ContinuousAt (fun w : SkorokhodSpace (Icc (0 : ℝ) s) E => w ⟨s, s.2, le_rfl⟩)
      (SkorokhodHalfLine.restrict (s : ℝ) z) :=
    continuousAt_skorokhodSpace_apply (Or.inl rfl)
  exact he.comp hr

/-- A countable set of times misses some point of every interval `(s, u)`, `s < u`. -/
theorem exists_mem_Ioo_notMem_of_countable {N : Set ℝ≥0} (hN : N.Countable) {s u : ℝ≥0}
    (hsu : s < u) : ∃ r ∈ Ioo s u, r ∉ N := by
  have hd := (hN.image ((↑) : ℝ≥0 → ℝ)).dense_compl ℝ
  obtain ⟨r, hrI, hrN⟩ := hd.inter_open_nonempty (Ioo (s : ℝ) u) isOpen_Ioo
    (nonempty_Ioo.2 (NNReal.coe_lt_coe.2 hsu))
  have hr0 : 0 ≤ r := s.2.trans hrI.1.le
  refine ⟨⟨r, hr0⟩, hrI, fun h => hrN ⟨_, h, rfl⟩⟩

/-- The set of paths of `D[0, ∞)` with values in a closed set `F` on a block `[t, t + h)` is
closed. At continuity points the coordinate projections are continuous
(`continuousAt_skorokhodHalfLine_apply`); the other points of the block are limits from the right
of continuity points. -/
theorem isClosed_setOf_forall_mem_block_skorokhodHalfLine {t : ℝ≥0} {h : ℝ} {F : Set E}
    (hF : IsClosed F) :
    IsClosed {z : SkorokhodHalfLine E | ∀ s : ℝ≥0, t ≤ s → (s : ℝ) < t + h → z s ∈ F} := by
  set A := {z : SkorokhodHalfLine E | ∀ s : ℝ≥0, t ≤ s → (s : ℝ) < t + h → z s ∈ F}
  refine isClosed_of_closure_subset fun z hz s hts hsh => ?_
  have hcont : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + h → ContinuousAt (⇑z) r → z r ∈ F := by
    intro r htr hrh hc
    have h1 := mem_closure_image (continuousAt_skorokhodHalfLine_apply hc) hz
    refine hF.closure_subset_iff.2 ?_ h1
    rintro _ ⟨w, hw, rfl⟩
    exact hw r htr hrh
  have hN := IsCadlag.countable_setOf_not_continuousAt z.isCadlag
  by_cases hsc : ContinuousAt (⇑z) s
  · exact hcont s hts hsh hsc
  have hfreq : ∃ᶠ r in 𝓝[>] s, z r ∈ F := by
    refine frequently_iff.2 fun hU => ?_
    set u' : ℝ := t + h with hu'
    have hsu' : (s : ℝ) < u' := hsh
    have hu'0 : 0 ≤ u' := s.2.trans hsu'.le
    obtain ⟨u, hsu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (a := s)
      (u' := ⟨u', hu'0⟩) (Subtype.coe_lt_coe.1 hsu')).1 hU
    obtain ⟨r, hr, hrN⟩ := exists_mem_Ioo_notMem_of_countable hN
      (lt_min hsu (show s < ⟨u', hu'0⟩ from Subtype.coe_lt_coe.1 hsu'))
    have hr2 : r < u := lt_of_lt_of_le hr.2 (min_le_left _ _)
    have hr3 : (r : ℝ) < u' := NNReal.coe_lt_coe.2 (lt_of_lt_of_le hr.2 (min_le_right _ _))
    refine ⟨r, hsub ⟨hr.1, hr2⟩, hcont r (hts.trans hr.1.le) hr3 ?_⟩
    by_contra hc
    exact hrN hc
  exact hF.mem_of_frequently_of_tendsto hfreq (z.isCadlag.isRightContinuous s)

/-- A neighbourhood of `t` from the right in `[0, ∞)` contains a block `[t, t + 1/(n + 1))`. -/
theorem exists_nat_forall_mem_of_mem_nhdsGE_nnreal {t : ℝ≥0} {U : Set ℝ≥0} (hU : U ∈ 𝓝[≥] t) :
    ∃ n : ℕ, ∀ s : ℝ≥0, t ≤ s → (s : ℝ) < t + 1 / ((n : ℝ) + 1) → s ∈ U := by
  obtain ⟨u, htu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one t)).1 hU
  have hpos : (0 : ℝ) < (u : ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 htu)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  refine ⟨n, fun s hts hst => hsub ⟨hts, ?_⟩⟩
  rw [← NNReal.coe_lt_coe]
  linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- **The coordinate projections of `D[0, ∞)` are Borel measurable** (Lemma 1.14.14, p. 95,
first half), for values in any metric space. As for `D[a, b]` (`measurable_skorokhodSpace_apply`),
the event `{z(t) ∈ O}` for open `O` is a countable union of the closed sets
`{z : z(s) ∈ F for s ∈ [t, t + h)}`, with `F` closed. -/
theorem measurable_skorokhodHalfLine_apply (t : ℝ≥0) :
    Measurable[borel (SkorokhodHalfLine E)] (fun z : SkorokhodHalfLine E => z t) := by
  let _ : MeasurableSpace (SkorokhodHalfLine E) := borel _
  have _ : BorelSpace (SkorokhodHalfLine E) := ⟨rfl⟩
  refine measurable_of_isOpen fun O hO => ?_
  rcases eq_empty_or_nonempty Oᶜ with hc | hc
  · rw [compl_empty_iff.1 hc, preimage_univ]
    exact MeasurableSet.univ
  set F : ℕ → Set E := fun m => {x | 1 / ((m : ℝ) + 1) ≤ infDist x Oᶜ} with hFdef
  have hFc : ∀ m, IsClosed (F m) := fun m =>
    isClosed_le continuous_const (continuous_infDist_pt _)
  have hFO : ∀ m, F m ⊆ O := fun m x hx => by
    by_contra hxO
    have h1 := infDist_zero_of_mem (show x ∈ Oᶜ from hxO)
    have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    simp only [hFdef, mem_ofPred_eq] at hx
    linarith
  set A : ℕ → ℕ → Set (SkorokhodHalfLine E) := fun m n =>
    {z | ∀ s : ℝ≥0, t ≤ s → (s : ℝ) < t + 1 / ((n : ℝ) + 1) → z s ∈ F m} with hAdef
  have hA : ∀ m n, IsClosed (A m n) := fun m n =>
    isClosed_setOf_forall_mem_block_skorokhodHalfLine (hFc m)
  have hset : (fun z : SkorokhodHalfLine E => z t) ⁻¹' O = ⋃ m, ⋃ n, A m n := by
    ext z
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hz
      have hpos : 0 < infDist (z t) Oᶜ :=
        (hO.isClosed_compl.notMem_iff_infDist_pos hc).1 (by simpa using hz)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hpos)
      have hU : (z : ℝ≥0 → E) ⁻¹' ball (z t) (infDist (z t) Oᶜ / 2) ∈ 𝓝[≥] t :=
        continuousWithinAt_Ioi_iff_Ici.1 (z.isCadlag.isRightContinuous t)
          (ball_mem_nhds _ (half_pos hpos))
      obtain ⟨n, hn⟩ := exists_nat_forall_mem_of_mem_nhdsGE_nnreal hU
      refine ⟨m, n, fun s hts hsn => ?_⟩
      have h1 := hn s hts hsn
      have h2 := infDist_le_infDist_add_dist (s := Oᶜ) (x := z t) (y := z s)
      rw [mem_preimage, mem_ball, dist_comm] at h1
      show 1 / ((m : ℝ) + 1) ≤ infDist (z s) Oᶜ
      linarith
    · rintro ⟨m, n, hz⟩
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hFO m (hz t le_rfl (by linarith))
  rw [hset]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => (hA m n).measurableSet

end Coordinates

/-! ### Restriction maps and Lemma 1.14.14 -/

section Borel

variable {E : Type*} [MetricSpace E]

/-- For `T ≤ 0` the restriction to `[0, T]` only depends on the value at `0`. -/
theorem SkorokhodHalfLine.restrict_eq_mk_const {T : ℝ} (hT : T ≤ 0) (z : SkorokhodHalfLine E) :
    SkorokhodHalfLine.restrict T z =
      SkorokhodSpace.mk (fun _ : Icc (0 : ℝ) T => z 0) IsCadlag.const := by
  ext t
  simp only [SkorokhodHalfLine.coe_restrict, restrictIcc_apply, SkorokhodSpace.coe_mk]
  have h0 : (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) = 0 :=
    NNReal.eq (by show (t : ℝ) = 0; linarith [t.2.1, t.2.2])
  rw [h0]
  rfl

/-- The constant paths: a `1`-Lipschitz map `E → D[0, T]`. -/
theorem continuous_skorokhodSpace_mk_const {T : ℝ} :
    Continuous fun x : E => SkorokhodSpace.mk (fun _ : Icc (0 : ℝ) T => x) IsCadlag.const :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact SkorokhodSpace.dist_le_of_forall_dist_le dist_nonneg fun _ => le_rfl).continuous

/-- **Restrictions of maps with measurable coordinates are Borel measurable**: if
`ω ↦ X(ω)(t)` is measurable for every `t`, then `ω ↦ X(ω)|[0, T]` is Borel measurable into
`D[0, T]`, for values in a separable metric space (by Lemma 1.14.1 on `D[0, T]`,
`measurable_skorokhodSpace_iff`, for `T > 0`; for `T ≤ 0` the restriction is a continuous
function of `X(0)`). -/
theorem SkorokhodHalfLine.measurable_restrict_of_measurable [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → SkorokhodHalfLine E} (hX : ∀ t, Measurable fun ω => X ω t) (T : ℝ) :
    Measurable[_, borel (SkorokhodSpace (Icc (0 : ℝ) T) E)]
      fun ω => SkorokhodHalfLine.restrict T (X ω) := by
  rcases le_or_gt T 0 with hT | hT
  · have heq : (fun ω => SkorokhodHalfLine.restrict T (X ω)) =
        (fun x : E => SkorokhodSpace.mk (fun _ : Icc (0 : ℝ) T => x) IsCadlag.const) ∘
          fun ω => X ω 0 := by
      funext ω
      exact SkorokhodHalfLine.restrict_eq_mk_const hT (X ω)
    rw [heq]
    exact @Measurable.comp _ _ _ _ (borel E) (borel _) _ _
      continuous_skorokhodSpace_mk_const.borel_measurable
      ((hX 0).mono le_rfl BorelSpace.measurable_eq.ge)
  · exact (measurable_skorokhodSpace_iff (E := E) hT).2 fun s => hX ⟨s, s.2.1⟩

/-- **The restriction maps `D[0, ∞) → D[0, T]` are Borel measurable** (for values in a separable
metric space), for every `T`. (Under a law for which `T` is a continuity time, a.e.
measurability also follows from the continuity of the restriction at paths continuous at
`T`.) -/
theorem SkorokhodHalfLine.measurable_restrict [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace (SkorokhodHalfLine E)] [BorelSpace (SkorokhodHalfLine E)] (T : ℝ)
    [MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) T) E)]
    [BorelSpace (SkorokhodSpace (Icc (0 : ℝ) T) E)] :
    Measurable (SkorokhodHalfLine.restrict (E := E) T) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have h := SkorokhodHalfLine.measurable_restrict_of_measurable (X := id)
    (fun t => (measurable_skorokhodHalfLine_apply (E := E) t).mono
      BorelSpace.measurable_eq.ge le_rfl) T
  exact h.mono le_rfl BorelSpace.measurable_eq.le

/-- Stopping at `T` and letting `T → ∞` recovers the path: `z(· ∧ (n + 1)) → z` in `D[0, ∞)`. -/
theorem tendsto_extendConst_restrict (z : SkorokhodHalfLine E) :
    Tendsto (fun n : ℕ => extendConst ((n : ℝ) + 1) (by positivity)
      (SkorokhodHalfLine.restrict ((n : ℝ) + 1) z)) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun _ => dist_nonneg) fun n => ?_
  rw [dist_comm]
  exact dist_extendConst_restrict_le _ z

/-- **Lemma 1.14.14** (p. 95): the Borel σ-field of `D[0, ∞)` equals the σ-field generated by
the coordinate projections, for values in a separable metric space `E` with its Borel σ-field
(the book: `E = ℝ`). The coordinates are Borel measurable by
`measurable_skorokhodHalfLine_apply`. Conversely, the restrictions `z ↦ z|[0, n + 1]` are
measurable for the coordinate σ-field (Lemma 1.14.1 on `D[0, n + 1]`), the stopped paths
`z(· ∧ (n + 1))` depend continuously on them and converge to `z`, so the identity is measurable
as a pointwise limit. -/
theorem borel_skorokhodHalfLine [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] :
    borel (SkorokhodHalfLine E) = ⨆ t : ℝ≥0,
      MeasurableSpace.comap (fun z : SkorokhodHalfLine E => z t) ‹MeasurableSpace E› := by
  refine le_antisymm ?_ (iSup_le fun t => (measurable_skorokhodHalfLine_apply t).comap_le)
  set mP := ⨆ t : ℝ≥0,
    MeasurableSpace.comap (fun z : SkorokhodHalfLine E => z t) ‹MeasurableSpace E› with hmP
  have hcoord : ∀ t : ℝ≥0, Measurable[mP] (fun z : SkorokhodHalfLine E => z t) :=
    fun t => Measurable.of_comap_le (le_iSup (fun t => MeasurableSpace.comap
      (fun z : SkorokhodHalfLine E => z t) ‹MeasurableSpace E›) t)
  have hR : ∀ n : ℕ, Measurable[mP, borel (SkorokhodSpace (Icc (0 : ℝ) ((n : ℝ) + 1)) E)]
      (SkorokhodHalfLine.restrict (E := E) ((n : ℝ) + 1)) := fun n =>
    @SkorokhodHalfLine.measurable_restrict_of_measurable _ _ _ _ _ _ mP id hcoord _
  have hext : ∀ n : ℕ, Measurable[borel (SkorokhodSpace (Icc (0 : ℝ) ((n : ℝ) + 1)) E),
      borel (SkorokhodHalfLine E)] (extendConst (E := E) ((n : ℝ) + 1) (by positivity)) :=
    fun n => (continuous_extendConst _).borel_measurable
  let _ : MeasurableSpace (SkorokhodHalfLine E) := borel _
  have _ : BorelSpace (SkorokhodHalfLine E) := ⟨rfl⟩
  have hmeas : Measurable[mP] (id : SkorokhodHalfLine E → SkorokhodHalfLine E) :=
    @measurable_of_tendsto_metrizable _ _ mP _ _ _ _
      (fun n z => extendConst ((n : ℝ) + 1) (by positivity)
        (SkorokhodHalfLine.restrict ((n : ℝ) + 1) z)) id
      (fun n => (hext n).comp (hR n)) (tendsto_pi_nhds.2 tendsto_extendConst_restrict)
  simpa [MeasurableSpace.comap_id] using hmeas.comap_le

/-- **Measurability of maps into `D[0, ∞)`** (after Lemma 1.14.14, p. 95): a map into `D[0, ∞)`
is Borel measurable if and only if all its coordinates are measurable, for values in a separable
metric space. -/
theorem measurable_skorokhodHalfLine_iff [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → SkorokhodHalfLine E} :
    Measurable[_, borel (SkorokhodHalfLine E)] X ↔ ∀ t, Measurable fun ω => X ω t := by
  constructor
  · intro hX t
    exact (measurable_skorokhodHalfLine_apply t).comp hX
  · intro h
    rw [measurable_iff_comap_le, borel_skorokhodHalfLine, MeasurableSpace.comap_iSup]
    exact iSup_le fun t => by
      rw [MeasurableSpace.comap_comp]
      exact (h t).comap_le

/-- **`D[0, ∞)` is separable** (Problem 1.14.24, p. 112, separability part), for values in a
separable metric space: the paths of countable dense subsets of the spaces `D[0, n + 1]`
(Problem 1.14.6), stopped at `n + 1`, form a countable dense set, since stopping is continuous
and `d∞(z, z(· ∧ T)) ≤ e^{-T}`. -/
instance SkorokhodHalfLine.separableSpace [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (SkorokhodHalfLine E) := by
  have hsep : ∀ n : ℕ, ∃ D : Set (SkorokhodSpace (Icc (0 : ℝ) ((n : ℝ) + 1)) E),
      D.Countable ∧ Dense D := fun n => by
    have := separableSpace_skorokhodSpace_Icc (E := E) (a := 0) (b := (n : ℝ) + 1)
      (by positivity)
    exact TopologicalSpace.exists_countable_dense _
  choose D hDc hDd using hsep
  refine ⟨⟨⋃ n : ℕ, extendConst ((n : ℝ) + 1) (by positivity) '' D n,
    countable_iUnion fun n => (hDc n).image _, ?_⟩⟩
  refine Metric.dense_iff.2 fun z ε hε => ?_
  have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hexp).2 (ε / 2) (half_pos hε)).exists
  have hT : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1
    ((continuous_extendConst (E := E) hT).continuousAt
      (x := SkorokhodHalfLine.restrict ((n : ℝ) + 1) z)) (ε / 2) (half_pos hε)
  obtain ⟨w, hwb, hwD⟩ := Metric.dense_iff.1 (hDd n) (SkorokhodHalfLine.restrict _ z) δ hδ
  refine ⟨extendConst _ hT w, ?_, mem_iUnion.2 ⟨n, w, hwD, rfl⟩⟩
  rw [mem_ball]
  have h1 := hδc hwb
  have h2 := dist_extendConst_restrict_le hT z
  calc dist (extendConst _ hT w) z
      ≤ dist (extendConst _ hT w) (extendConst _ hT (SkorokhodHalfLine.restrict _ z)) +
        dist (extendConst _ hT (SkorokhodHalfLine.restrict _ z)) z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_comm _ z]
        exact add_lt_add_of_lt_of_le h1 (h2.trans hn.le)
    _ = ε := by ring

end Borel

/-! ### Addendum 1.14.16: fixed jump times of a law on `D[0, ∞)` -/

section Addendum

variable {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace (SkorokhodHalfLine E)] [BorelSpace (SkorokhodHalfLine E)]

/-- **Addendum 1.14.16, second sentence** (p. 95): for a finite Borel measure `L` on `D[0, ∞)`,
with values in a separable metric space, `z(t) = z(t−)` for `L`-almost every `z` except for at
most countably many `t` (the book: real values, a probability law). The coordinates are
measurable by Lemma 1.14.14 (`measurable_skorokhodHalfLine_apply`). -/
theorem countable_setOf_measure_ne_leftLim_skorokhodHalfLine (L : Measure (SkorokhodHalfLine E))
    [IsFiniteMeasure L] :
    {t : ℝ≥0 | L {z : SkorokhodHalfLine E | z t ≠ leftLim (z : ℝ≥0 → E) t} ≠ 0}.Countable := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have := UniformSpace.secondCountable_of_separable E
  exact countable_setOf_measure_ne_leftLim_of_sigmaCompact (μ := L)
    (X := fun z : SkorokhodHalfLine E => (z : ℝ≥0 → E)) (fun z => z.isCadlag)
    fun s => (measurable_skorokhodHalfLine_apply s).mono BorelSpace.measurable_eq.ge le_rfl

/-- **Addendum 1.14.16** in terms of continuity times (p. 95): all but countably many `T ≥ 0` are
continuity times of a finite Borel measure `L` on `D[0, ∞)`, that is, `L`-almost every path is
continuous at `T`. -/
theorem countable_diff_continuityTimesHalfLine (L : Measure (SkorokhodHalfLine E))
    [IsFiniteMeasure L] : (Ici (0 : ℝ) \ continuityTimesHalfLine L).Countable := by
  refine ((countable_setOf_measure_ne_leftLim_skorokhodHalfLine L).image
    ((↑) : ℝ≥0 → ℝ)).mono ?_
  rintro T ⟨hT, hTC⟩
  refine ⟨Real.toNNReal T, fun h0 => hTC ⟨hT, ?_⟩, Real.coe_toNNReal _ hT⟩
  rw [ae_iff]
  have hset : {z : SkorokhodHalfLine E | ¬ContinuousAt (⇑z) (Real.toNNReal T)} =
      {z : SkorokhodHalfLine E | z (Real.toNNReal T) ≠
        leftLim (z : ℝ≥0 → E) (Real.toNNReal T)} := by
    ext z
    simp only [mem_ofPred_eq]
    rw [ne_comm, Ne, IsCadlag.leftLim_eq_iff_continuousAt z.isCadlag]
  rw [hset]
  exact h0

/-- The continuity times of a finite Borel measure on `D[0, ∞)` are dense in `[0, ∞)`: every
interval `(S, S')` with `0 ≤ S < S'` contains one. -/
theorem exists_mem_continuityTimesHalfLine_Ioo (L : Measure (SkorokhodHalfLine E))
    [IsFiniteMeasure L] {S S' : ℝ} (hS : 0 ≤ S) (hSS' : S < S') :
    ∃ T ∈ continuityTimesHalfLine L, T ∈ Ioo S S' := by
  have hd := (countable_diff_continuityTimesHalfLine L).dense_compl ℝ
  obtain ⟨T, hT1, hT2⟩ := hd.inter_open_nonempty (Ioo S S') isOpen_Ioo (nonempty_Ioo.2 hSS')
  refine ⟨T, ?_, hT1⟩
  by_contra h
  exact hT2 ⟨hS.trans hT1.1.le, h⟩

/-- The continuity times of a finite Borel measure on `D[0, ∞)` are unbounded (the hypothesis
`hC` of `weakConv_skorokhodHalfLine_iff`, from Addendum 1.14.16). -/
theorem exists_mem_continuityTimesHalfLine_ge (L : Measure (SkorokhodHalfLine E))
    [IsFiniteMeasure L] (S : ℝ) : ∃ T ∈ continuityTimesHalfLine L, S ≤ T := by
  obtain ⟨T, hT, hTI⟩ := exists_mem_continuityTimesHalfLine_Ioo L (le_max_right S 0)
    (lt_add_one (max S 0))
  exact ⟨T, hT, (le_max_left S 0).trans hTI.1.le⟩

end Addendum

/-! ### Theorem 1.14.13 in the book's form -/

section WeakConvergence

variable {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
  [MeasurableSpace (SkorokhodHalfLine E)] [BorelSpace (SkorokhodHalfLine E)]
  [∀ T : ℝ, MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) T) E)]
  [∀ T : ℝ, BorelSpace (SkorokhodSpace (Icc (0 : ℝ) T) E)]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {X : ∀ i, Ω i → SkorokhodHalfLine E} {L : Measure (SkorokhodHalfLine E)}

/-- **Theorem 1.14.13, "if", for a sequence of times** (p. 94): if `Xα|[0, Tₙ] ⇝ L|[0, Tₙ]` in
`D[0, Tₙ]` for a sequence `Tₙ → ∞`, then `Xα ⇝ L` in `D[0, ∞)`. Compared with
`weakConv_skorokhodHalfLine_of_restrict`, the measurability side condition is removed: the
restriction maps are Borel measurable for separable values
(`SkorokhodHalfLine.measurable_restrict`). The book
asks for `Tₙ` increasing; any sequence of nonnegative times tending to `∞` is allowed, and the
`Tₙ` need not be continuity times. -/
theorem weakConv_skorokhodHalfLine_of_forall_restrict [IsProbabilityMeasure L] {T : ℕ → ℝ}
    (hT0 : ∀ n, 0 ≤ T n) (hT : Tendsto T atTop atTop)
    (h : ∀ n, WeakConv μ (fun i ω => SkorokhodHalfLine.restrict (T n) (X i ω)) l
      (L.map (SkorokhodHalfLine.restrict (T n)))) :
    WeakConv μ X l L :=
  weakConv_skorokhodHalfLine_of_restrict hT0 hT
    (fun n => (SkorokhodHalfLine.measurable_restrict (T n)).aemeasurable) h

/-- **Theorem 1.14.13** (p. 94), in the book's form: `Xα ⇝ L` in `D[0, ∞)` if and only if
`Xα|[0, T] ⇝ L ∘ (z ↦ z|[0, T])⁻¹` in `D[0, T]` for every `T` such that `L`-almost every path is
continuous at `T`. The values lie in a separable metric space (the book: `ℝ`). Compared with
`weakConv_skorokhodHalfLine_iff`, the hypothesis that the continuity times are unbounded is
removed, by Addendum 1.14.16 (`exists_mem_continuityTimesHalfLine_ge`). -/
theorem weakConv_skorokhodHalfLine_iff_restrict [IsProbabilityMeasure L] :
    WeakConv μ X l L ↔ ∀ T ∈ continuityTimesHalfLine L,
      WeakConv μ (fun i ω => SkorokhodHalfLine.restrict T (X i ω)) l
        (L.map (SkorokhodHalfLine.restrict T)) :=
  weakConv_skorokhodHalfLine_iff (exists_mem_continuityTimesHalfLine_ge L)

omit [∀ T : ℝ, MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) T) E)]
  [∀ T : ℝ, BorelSpace (SkorokhodSpace (Icc (0 : ℝ) T) E)] in
/-- **Addendum 1.14.16, first sentence, "only if" part of Theorem 1.14.15** (p. 95): if
`Xα ⇝ L` in `D[0, ∞)`, then `(Xα(t₁), …, Xα(t_k)) ⇝ L ∘ (π_{t₁}, …, π_{t_k})⁻¹` whenever
`L`-almost every path is continuous at every `tⱼ`, by the continuous mapping theorem
(`continuousAt_skorokhodHalfLine_apply`). The values lie in a separable metric space (the book:
`ℝ`). This is the first sentence of Addendum 1.14.16, which presumes `Xα ⇝ X`: the set `S` of
continuity times of the limit is dense (`exists_mem_continuityTimesHalfLine_Ioo`). -/
theorem WeakConv.apply_skorokhodHalfLine [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure L] (h : WeakConv μ X l L) {k : ℕ} (t : Fin k → ℝ≥0)
    (ht : ∀ j, ∀ᵐ z : SkorokhodHalfLine E ∂L, ContinuousAt (⇑z) (t j)) :
    WeakConv μ (fun i ω j => X i ω (t j)) l (L.map fun z j => z (t j)) := by
  have := UniformSpace.secondCountable_of_separable E
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure L
  have : Nonempty (Fin k → E) := ⟨fun j => z₀ (t j)⟩
  have hg : ∀ᵐ z ∂L, ContinuousAt (fun z : SkorokhodHalfLine E => fun j => z (t j)) z := by
    filter_upwards [ae_all_iff.2 ht] with z hz
    exact continuousAt_pi.2 fun j => continuousAt_skorokhodHalfLine_apply (hz j)
  have : BorelSpace (Fin k → E) := Pi.borelSpace
  exact WeakConv.map_of_ae_continuousAt'' (E := Fin k → E)
    (g := fun z : SkorokhodHalfLine E => fun j => z (t j)) h hg

end WeakConvergence

/-! ### Laws on `D[0, ∞)` are determined by marginals on a dense set -/

section Unique

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Points of a dense subset of `[0, ∞)` approach every `t` strictly from the right. -/
theorem exists_seq_mem_tendsto_nhdsGT_nnreal {S : Set ℝ≥0} (hS : Dense S) (t : ℝ≥0) :
    ∃ s : ℕ → ℝ≥0, (∀ n, s n ∈ S) ∧ Tendsto s atTop (𝓝[>] t) := by
  have hne : ∀ n : ℕ,
      (Ioo t (Real.toNNReal ((t : ℝ) + 1 / ((n : ℝ) + 1))) ∩ S).Nonempty := fun n =>
    hS.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 (Real.lt_toNNReal_iff_coe_lt.2
      (lt_add_of_pos_right _ (by positivity))))
  choose s hs using hne
  refine ⟨s, fun n => (hs n).2, tendsto_nhdsWithin_iff.2
    ⟨?_, Eventually.of_forall fun n => (hs n).1.1⟩⟩
  have hup : Tendsto (fun n : ℕ => Real.toNNReal ((t : ℝ) + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 t) := by
    have := (continuous_real_toNNReal.tendsto _).comp
      ((tendsto_one_div_add_atTop_nhds_zero_nat).const_add (t : ℝ))
    simpa only [add_zero, Real.toNNReal_coe, Function.comp_def] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => (hs n).1.1.le) fun n => (hs n).1.2.le

/-- **The coordinates in a dense set `S ⊆ [0, ∞)` generate the Borel σ-field of `D[0, ∞)`**, for
values in a separable metric space (a refinement of Lemma 1.14.14, p. 95): a coordinate `z(t)`
with `t ∉ S` is the limit of `z(s)` along points `s ∈ S` decreasing to `t`, by
right-continuity. -/
theorem borel_skorokhodHalfLine_eq_iSup_dense [TopologicalSpace.SeparableSpace E]
    {S : Set ℝ≥0} (hS : Dense S) :
    borel (SkorokhodHalfLine E) = ⨆ t : S,
      MeasurableSpace.comap (fun z : SkorokhodHalfLine E => z t) ‹MeasurableSpace E› := by
  set mS := ⨆ t : S,
    MeasurableSpace.comap (fun z : SkorokhodHalfLine E => z t) ‹MeasurableSpace E› with hmS
  refine le_antisymm ?_ (iSup_le fun t =>
    (measurable_skorokhodHalfLine_apply (E := E) t.1).comap_le)
  rw [borel_skorokhodHalfLine]
  refine iSup_le fun t => ?_
  have hS' : ∀ s : ℝ≥0, s ∈ S → Measurable[mS] (fun z : SkorokhodHalfLine E => z s) :=
    fun s hs => Measurable.of_comap_le (le_iSup (fun t : S => MeasurableSpace.comap
      (fun z : SkorokhodHalfLine E => z t) ‹MeasurableSpace E›) ⟨s, hs⟩)
  refine Measurable.comap_le ?_
  obtain ⟨s, hsS, hs⟩ := exists_seq_mem_tendsto_nhdsGT_nnreal hS t
  exact @measurable_of_tendsto_metrizable _ _ mS _ _ _ _
    (fun n (z : SkorokhodHalfLine E) => z (s n)) _ (fun n => hS' _ (hsS n))
    (tendsto_pi_nhds.2 fun z => (z.isCadlag.isRightContinuous t).tendsto.comp hs)

/-- **Borel laws on `D[0, ∞)` are determined by their marginals on a dense set** (the uniqueness
step of Theorem 1.14.15, p. 95; the book gives no proof of Theorem 1.14.15 and presents it as the
analogue of Theorem 1.14.2, whose proof, pp. 84–85, uses this step): two finite Borel measures
on `D[0, ∞)`, with values in a separable metric space, whose finite-dimensional marginals
`L ∘ (π_{t₁}, …, π_{t_k})⁻¹` agree for all `t₁, …, t_k` in a dense set `S ⊆ [0, ∞)` are
equal. -/
theorem measure_eq_of_map_apply_eq_skorokhodHalfLine [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace (SkorokhodHalfLine E)] [BorelSpace (SkorokhodHalfLine E)]
    {S : Set ℝ≥0} (hS : Dense S)
    {L₁ L₂ : Measure (SkorokhodHalfLine E)} [IsFiniteMeasure L₁] [IsFiniteMeasure L₂]
    (h : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ∈ S) →
      L₁.map (fun z j => z (t j)) = L₂.map (fun z j => z (t j))) :
    L₁ = L₂ := by
  classical
  set Φ : SkorokhodHalfLine E → (S → E) := fun z s => z s with hΦ
  have hcoord : ∀ t : ℝ≥0, Measurable fun z : SkorokhodHalfLine E => z t := fun t =>
    (measurable_skorokhodHalfLine_apply (E := E) t).mono BorelSpace.measurable_eq.ge le_rfl
  have hΦm : Measurable Φ := Measurable.of_eval fun s => hcoord s
  have hcomap : ‹MeasurableSpace (SkorokhodHalfLine E)› =
      MeasurableSpace.comap Φ MeasurableSpace.pi := by
    rw [BorelSpace.measurable_eq (α := SkorokhodHalfLine E),
      borel_skorokhodHalfLine_eq_iSup_dense hS, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  have hmarg : ∀ (L : Measure (SkorokhodHalfLine E)) (I : Finset S),
      (L.map Φ).map I.restrict = (L.map fun z (j : Fin I.card) => z (I.equivFin.symm j)).map
        fun x i => x (I.equivFin i) := by
    intro L I
    have hg : Measurable fun (x : Fin I.card → E) (i : I) => x (I.equivFin i) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    rw [Measure.map_map (Finset.measurable_restrict I) hΦm, Measure.map_map hg
      (Measurable.of_eval fun j => hcoord _)]
    congr 1
    funext z i
    simp [hΦ, Finset.restrict]
  have hproj : (L₁.map Φ) = (L₂.map Φ) := by
    refine IsProjectiveLimit.unique (P := fun I => (L₁.map Φ).map I.restrict)
      (fun I => rfl) fun I => ?_
    show _ = (L₁.map Φ).map I.restrict
    rw [hmarg, hmarg, h _ _ fun j => (I.equivFin.symm j).1.2]
  ext A hA
  rw [hcomap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply hΦm hB, ← Measure.map_apply hΦm hB, hproj]

end Unique

/-! ### Non-vacuity -/

section Examples

/-- The Borel σ-field on `D[0, ∞)` with real values, a local instance for the examples. -/
private noncomputable abbrev measurableSpaceHalfLineReal :
    MeasurableSpace (SkorokhodHalfLine ℝ) := borel _

attribute [local instance] measurableSpaceHalfLineReal

private theorem borelSpaceHalfLineReal : BorelSpace (SkorokhodHalfLine ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceHalfLineReal

/-- The Borel σ-fields on the real `D[0, T]`, local instances for the examples. -/
private noncomputable abbrev measurableSpaceIccReal (T : ℝ) :
    MeasurableSpace (SkorokhodSpace (Icc (0 : ℝ) T) ℝ) := borel _

attribute [local instance] measurableSpaceIccReal

private theorem borelSpaceIccReal (T : ℝ) :
    BorelSpace (SkorokhodSpace (Icc (0 : ℝ) T) ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceIccReal

/-- **Non-vacuity of Lemma 1.14.14** (`borel_skorokhodHalfLine`) and of the separability of
`D[0, ∞)`: both apply to real-valued paths. -/
example : borel (SkorokhodHalfLine ℝ) = ⨆ t : ℝ≥0,
    MeasurableSpace.comap (fun z : SkorokhodHalfLine ℝ => z t) (borel ℝ) :=
  borel_skorokhodHalfLine

example : TopologicalSpace.SeparableSpace (SkorokhodHalfLine ℝ) := inferInstance

/-- **Non-vacuity of Addendum 1.14.16** (`countable_diff_continuityTimesHalfLine`): for the Dirac
law at the jump `1{1 ≤ ·}` the exceptional set is countable and nonempty: it contains the fixed
jump time `1`, which is not a continuity time. -/
example : (Ici (0 : ℝ) \ continuityTimesHalfLine (Measure.dirac (halfLineJump 1))).Countable ∧
    (1 : ℝ) ∈ Ici (0 : ℝ) \ continuityTimesHalfLine (Measure.dirac (halfLineJump 1)) := by
  refine ⟨countable_diff_continuityTimesHalfLine _, mem_Ici.2 zero_le_one, fun ⟨_, h⟩ => ?_⟩
  rw [ae_dirac_eq, eventually_pure, Real.toNNReal_one] at h
  exact not_continuousAt_halfLineJump one_pos h

/-- **Non-vacuity of Theorem 1.14.13 in the book's form**
(`weakConv_skorokhodHalfLine_iff_restrict`), "only if": the moving jumps `1{1 + 1/(n + 1) ≤ ·}`
converge weakly to the jump at `1`, hence so do their restrictions to `[0, T]` at every
continuity time `T` of the limit. -/
example : ∀ T ∈ continuityTimesHalfLine (Measure.dirac (halfLineJump 1)),
    WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun n (_ : Unit) => SkorokhodHalfLine.restrict T (halfLineJump (1 + 1 / (n + 1)))) atTop
      ((Measure.dirac (halfLineJump 1)).map (SkorokhodHalfLine.restrict T)) :=
  weakConv_skorokhodHalfLine_iff_restrict.1 weakConv_halfLineJump

/-- **Non-vacuity of `weakConv_skorokhodHalfLine_of_forall_restrict`**: with `Tₙ = n + 2`, the
restrictions of the moving jumps converge weakly in every `D[0, Tₙ]`, and the theorem gives their
weak convergence in `D[0, ∞)`, without a measurability side condition. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => halfLineJump (1 + 1 / (n + 1))) atTop
    (Measure.dirac (halfLineJump 1)) := by
  have hc : ∀ n : ℕ, ∀ᵐ z : SkorokhodHalfLine ℝ ∂Measure.dirac (halfLineJump 1),
      ContinuousAt (⇑z) (Real.toNNReal ((n : ℝ) + 2)) := by
    intro n
    rw [ae_dirac_eq, eventually_pure]
    refine continuousAt_halfLineJump_of_lt ?_
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  exact weakConv_skorokhodHalfLine_of_forall_restrict (T := fun n : ℕ => (n : ℝ) + 2)
    (fun n => by positivity) (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    fun n => weakConv_halfLineJump.restrict_skorokhodHalfLine (by positivity) (hc n)

/-- **Non-vacuity of `WeakConv.apply_skorokhodHalfLine`**: the values of the moving jumps at
`t = 2` converge in distribution to the value `1` of the limit jump. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) (j : Fin 1) => halfLineJump (1 + 1 / (n + 1)) ((fun _ => 2) j)) atTop
    ((Measure.dirac (halfLineJump 1)).map fun z (j : Fin 1) => z ((fun _ => 2) j)) := by
  refine weakConv_halfLineJump.apply_skorokhodHalfLine (fun _ => 2) fun _ => ?_
  rw [ae_dirac_eq, eventually_pure]
  exact continuousAt_halfLineJump_of_lt (by norm_num)

/-- **Non-vacuity of Theorem 1.14.13 in the book's form**
(`weakConv_skorokhodHalfLine_iff_restrict`), "if": the restrictions of the moving jumps converge at
every continuity time of the limit, so the jumps converge weakly in `D[0, ∞)`. -/
example : WeakConv (fun _ : ℕ => Measure.dirac ())
    (fun n (_ : Unit) => halfLineJump (1 + 1 / (n + 1))) atTop
    (Measure.dirac (halfLineJump 1)) :=
  weakConv_skorokhodHalfLine_iff_restrict.2 fun _ hT =>
    weakConv_halfLineJump.restrict_skorokhodHalfLine hT.1 hT.2

/-- **Non-vacuity of `measure_eq_of_map_apply_eq_skorokhodHalfLine`**: two Dirac laws at paths
that agree on a dense set of times are equal. -/
example (z w : SkorokhodHalfLine ℝ) {S : Set ℝ≥0} (hS : Dense S) (h : ∀ t ∈ S, z t = w t) :
    Measure.dirac z = Measure.dirac w := by
  refine measure_eq_of_map_apply_eq_skorokhodHalfLine hS fun k t ht => ?_
  have hm : Measurable fun (v : SkorokhodHalfLine ℝ) (j : Fin k) => v (t j) :=
    Measurable.of_eval fun j => measurable_skorokhodHalfLine_apply (E := ℝ) (t j)
  have hzw : (fun j => z (t j)) = fun j => w (t j) := funext fun j => h _ (ht j)
  exact (Measure.map_dirac' hm z).trans
    ((congrArg Measure.dirac hzw).trans (Measure.map_dirac' hm w).symm)

end Examples

end EmpiricalProcess
