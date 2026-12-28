/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodMartingale
import EmpiricalProcess.Weak.SkorokhodHalfLineCounterexamples

/-!
# Continuous weak limit points and the modulus of continuity in `D[0, ∞)`

van der Vaart and Wellner (2023), §1.14.2.4, p. 104: the hypothesis of **Theorem 1.14.27** that
the predictable quadratic variations `⟨Xₙ⟩` are asymptotically tight in `D[0, ∞)` with continuous
weak limit points. The proof of the theorem uses it only through its consequence that the modulus
of continuity of `⟨Xₙ⟩` on every `[0, T]` tends to zero in probability along every `δₙ → 0`. This
file proves that consequence, for maps into `D[0, ∞)` with values in any metric space, and
derives Theorem 1.14.27 for step martingales in the book's form.

## Main declarations

* `SkorokhodHalfLine.tendstoUniformlyOn_Iic_of_tendsto_of_continuous`: convergence in `D[0, ∞)`
  to a continuous limit is uniform on compacta.
* `halfLineModulusSet T d ε`: the paths `z` with `d(z(s), z(t)) > ε` for some `s, t ≤ T`,
  `|s − t| ≤ d`; `iInter_closure_halfLineModulusSet_subset`: a continuous path lies in the
  closures of these sets for at most finitely many `d = 1/(j + 1)` (the semicontinuity estimate).
* `tendsto_measure_halfLineModulus_of_continuous_limitPoints`: **the modulus condition from
  continuous limit points**: if `Aₙ` is asymptotically tight and asymptotically measurable in
  `D[0, ∞)` and every weak limit of a subsequence is concentrated on continuous paths, then
  `P*(sup_{s, t ≤ T, |s − t| ≤ δₙ} d(Aₙ(s), Aₙ(t)) > ε) → 0` for all `T`, `ε > 0`, `δₙ → 0`.
  `tendsto_measure_halfLineModulus_of_continuous_limitPoints'` takes measurable marginals in
  place of asymptotic measurability (real normed values).
* `asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar_limitPoints`: **Theorem 1.14.27**
  for step martingales with the book's hypothesis on `⟨Xₙ⟩` (asymptotically tight with
  continuous weak limit points), removing the modulus form of
  `asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar`.

## Conventions and deviations

* "Weak limit points" are the Borel probability measures `L` on `D[0, ∞)` with
  `A_{φ(k)} ⇝ L` along a strictly increasing `φ`; "continuous" means `L`-almost every path is
  continuous (`∀ᵐ z ∂L, Continuous z`, which needs no measurability of the set of continuous
  paths).
* Prohorov's theorem (Theorem 1.3.9 (ii)) needs asymptotic measurability, which the book does not
  mention for `⟨Xₙ⟩`. It is a hypothesis of the general statement; it follows from measurable
  marginals `ω ↦ Aₙ(ω)(t)` (the second form), which holds for every predictable quadratic
  variation process with measurable coordinates.
* The proof is the book's (through Theorem 1.5.7 and portmanteau), written as a contradiction
  argument: along a subsequence on which the modulus probability stays above `η`, Prohorov's
  theorem gives a further subsequence with a weak limit `L`; the closures `F_d` of the sets
  `{w_T(z, d) > ε}` are closed, contain the paths of `A_n` once `δₙ ≤ d`, and decrease as
  `d ↓ 0` to a set of discontinuous paths, so `L(F_d) → 0`, against portmanteau.
* Non-vacuity: the step martingales `Xₙ = (n + 1)^{-1/2} ξ 1{1 ≤ ·}` with a fair sign `ξ`, whose
  predictable quadratic variations `(n + 1)⁻¹ 1{1 ≤ ·}` converge to `0` in `D[0, ∞)`, satisfy
  the hypotheses of the book's form.
-/

namespace EmpiricalProcess

open Filter Topology Set Function Metric MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Uniform convergence to continuous limits and the modulus sets -/

section Deterministic

variable {E : Type*} [MetricSpace E]

/-- The intervals `[0, u]` of `ℝ≥0` are compact. -/
theorem isCompact_Iic_nnreal (u : ℝ≥0) : IsCompact (Iic u) := by
  rw [← Set.Icc_bot]
  exact isCompact_Icc

namespace SkorokhodHalfLine

/-- **Convergence in `D[0, ∞)` to a continuous limit is uniform on compacta** (the analogue for
`D[0, ∞)` of Problem 1.14.3, p. 107): if `zₙ → w` and `w` is continuous, then `zₙ → w`
uniformly on every `[0, u]`. Through time changes `λₙ → id` with `zₙ ∘ λₙ → w` uniformly on
compacta (Lemma 1.14.12 (iii)) and the uniform continuity of `w` on `[0, u + 1]`. -/
theorem tendstoUniformlyOn_Iic_of_tendsto_of_continuous {z : ℕ → SkorokhodHalfLine E}
    {w : SkorokhodHalfLine E} (h : Tendsto z atTop (𝓝 w)) (hw : Continuous (⇑w)) (u : ℝ≥0) :
    TendstoUniformlyOn (fun n t => z n t) (⇑w) atTop (Iic u) := by
  obtain ⟨φ, hφ, hz⟩ := exists_timeChange_of_tendsto_skorokhodHalfLine h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have huc : UniformContinuousOn (⇑w) (Iic (u + 1)) :=
    (isCompact_Iic_nnreal (u + 1)).uniformContinuousOn_of_continuous hw.continuousOn
  obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformly_iff.1 hφ (min δ 1) (lt_min hδ one_pos),
    Metric.tendstoUniformlyOn_iff.1 (hz (u + 1)) (ε / 2) (half_pos hε)] with n hn1 hn2 t ht
  set s : ℝ≥0 := (φ n).symm t with hs
  have hφs : φ n s = t := (φ n).apply_symm_apply t
  have hst : dist s t < min δ 1 := by
    have := hn1 s
    rwa [id, hφs] at this
  have hs1 : s ∈ Iic (u + 1) := by
    rw [mem_Iic, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    have h1 : dist s t < 1 := hst.trans_le (min_le_right _ _)
    rw [NNReal.dist_eq] at h1
    have h2 : (t : ℝ) ≤ u := NNReal.coe_le_coe.2 ht
    linarith [(abs_lt.1 h1).2]
  have ht1 : t ∈ Iic (u + 1) := (mem_Iic.1 ht).trans le_self_add
  have h1 : dist (w s) (z n t) < ε / 2 := by
    have := hn2 s hs1
    rwa [hφs] at this
  have h2 : dist (w t) (w s) < ε / 2 :=
    hδw t ht1 s hs1 (by rw [dist_comm]; exact hst.trans_le (min_le_left _ _))
  calc dist (w t) (z n t) ≤ dist (w t) (w s) + dist (w s) (z n t) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

/-- **The continuous paths form a closed subset of `D[0, ∞)`**: a limit `z` of continuous paths
`zₙ` is a uniform limit on compacta of the continuous paths `zₙ ∘ λₙ`, for time changes `λₙ`
(Lemma 1.14.12 (iii)), hence continuous. -/
theorem isClosed_setOf_continuous : IsClosed {z : SkorokhodHalfLine E | Continuous (⇑z)} := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨x, hxC, hx⟩ := mem_closure_iff_seq_limit.1 hz
  obtain ⟨φ, -, hu⟩ := exists_timeChange_of_tendsto_skorokhodHalfLine hx
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hcon : ContinuousOn (⇑z) (Iic (t + 1)) := (hu (t + 1)).continuousOn
    (Frequently.of_forall fun n => ((hxC n).comp (φ n).continuous).continuousOn)
  exact hcon.continuousAt (Iic_mem_nhds (lt_add_one t))

end SkorokhodHalfLine

/-- The paths of `D[0, ∞)` whose modulus of continuity on `[0, T]` at lag `d` exceeds `ε`:
`d(z(s), z(t)) > ε` for some `s, t ≤ T` with `|s − t| ≤ d`. -/
def halfLineModulusSet (T : ℝ≥0) (d ε : ℝ) : Set (SkorokhodHalfLine E) :=
  {z | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ d ∧ ε < dist (z s) (z t)}

theorem halfLineModulusSet_mono (T : ℝ≥0) {d d' : ℝ} (hd : d ≤ d') (ε : ℝ) :
    halfLineModulusSet (E := E) T d ε ⊆ halfLineModulusSet T d' ε := by
  rintro z ⟨s, t, hs, ht, hst, hε⟩
  exact ⟨s, t, hs, ht, hst.trans hd, hε⟩

/-- **The semicontinuity estimate for the modulus at continuous paths**: a continuous path in
the closure of `halfLineModulusSet T d ε` has increments larger than `ε − η` at lag `d` on
`[0, T]`, for every `η > 0`. -/
theorem exists_lt_dist_of_mem_closure_halfLineModulusSet {T : ℝ≥0} {d ε : ℝ}
    {z : SkorokhodHalfLine E} (hz : z ∈ closure (halfLineModulusSet T d ε))
    (hzc : Continuous (⇑z)) {η : ℝ} (hη : 0 < η) :
    ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ d ∧ ε - η < dist (z s) (z t) := by
  obtain ⟨x, hxS, hx⟩ := mem_closure_iff_seq_limit.1 hz
  have hu := SkorokhodHalfLine.tendstoUniformlyOn_Iic_of_tendsto_of_continuous hx hzc T
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 hu (η / 2) (half_pos hη)).exists
  obtain ⟨s, t, hs, ht, hst, hlt⟩ := hxS k
  refine ⟨s, t, hs, ht, hst, ?_⟩
  have h1 := hk s hs
  have h2 := hk t ht
  have h3 : dist (x k s) (x k t) ≤ dist (x k s) (z s) + dist (z s) (z t) + dist (z t) (x k t) :=
    dist_triangle4 _ _ _ _
  rw [dist_comm (x k s) (z s)] at h3
  linarith

/-- **The modulus sets shrink to discontinuous paths**: a path in the closures of
`halfLineModulusSet T (1/(j + 1)) ε` for every `j`, with `ε > 0`, is not continuous. -/
theorem iInter_closure_halfLineModulusSet_subset (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    (⋂ j : ℕ, closure (halfLineModulusSet (E := E) T (1 / ((j : ℝ) + 1)) ε)) ⊆
      {z : SkorokhodHalfLine E | ¬ Continuous (⇑z)} := by
  intro z hz hzc
  rw [mem_iInter] at hz
  have huc : UniformContinuousOn (⇑z) (Iic T) :=
    (isCompact_Iic_nnreal T).uniformContinuousOn_of_continuous hzc.continuousOn
  obtain ⟨h, hh, hzh⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hh
  obtain ⟨s, t, hs, ht, hst, hlt⟩ :=
    exists_lt_dist_of_mem_closure_halfLineModulusSet (hz j) hzc (half_pos hε)
  have hd : dist s t < h := by
    rw [NNReal.dist_eq]
    exact hst.trans_lt hj
  have := hzh s hs t ht hd
  linarith

end Deterministic

/-! ### The modulus condition from continuous weak limit points -/

section LimitPoints

variable {E : Type*} [MetricSpace E] [MeasurableSpace (SkorokhodHalfLine E)]
  [BorelSpace (SkorokhodHalfLine E)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- **The modulus condition from continuous weak limit points** (the use of Theorem 1.5.7 in the
proof of Theorem 1.14.27, p. 104): let `Aₙ` be asymptotically tight and asymptotically measurable
maps into `D[0, ∞)` (values in a metric space) whose weak limit points along subsequences are
concentrated on continuous paths. Then for every `T`, `ε > 0` and `δₙ → 0`,
`P*(∃ s, t ≤ T, |s − t| ≤ δₙ, d(Aₙ(s), Aₙ(t)) > ε) → 0`.

Asymptotic measurability, which Prohorov's theorem needs, is not mentioned in the book. -/
theorem tendsto_measure_halfLineModulus_of_continuous_limitPoints
    {A : ∀ n, Ω n → SkorokhodHalfLine E} (htight : AsymptoticallyTight μ A atTop)
    (hmeas : AsymptoticallyMeasurable μ A atTop)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure (SkorokhodHalfLine E),
      IsProbabilityMeasure L → WeakConv (fun k => μ (φ k)) (fun k => A (φ k)) atTop L →
        ∀ᵐ (z : SkorokhodHalfLine E) ∂L, Continuous (⇑z))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
      ε < dist (A n ω s) (A n ω t)}) atTop (𝓝 0) := by
  set f : ℕ → ℝ≥0∞ := fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
      ε < dist (A n ω s) (A n ω t)} with hf
  by_contra hcon
  rw [ENNReal.tendsto_nhds_zero] at hcon
  simp only [not_forall, Filter.not_eventually, not_le] at hcon
  obtain ⟨η, hη, hfreq⟩ := hcon
  obtain ⟨ψ, hψ, hψη⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨φ, hφ, L, hL, -, hconv⟩ := exists_subseq_weakConv
    (htight.comp_tendsto hψ.tendsto_atTop) (hmeas.comp_tendsto hψ.tendsto_atTop)
  have hc : ∀ᵐ (z : SkorokhodHalfLine E) ∂L, Continuous (⇑z) :=
    hlim (ψ ∘ φ) (hψ.comp hφ) L hL hconv
  set F : ℕ → Set (SkorokhodHalfLine E) := fun j =>
    closure (halfLineModulusSet T (1 / ((j : ℝ) + 1)) ε) with hF
  have hFanti : Antitone F := fun i j hij =>
    closure_mono (halfLineModulusSet_mono T (Nat.one_div_le_one_div hij) ε)
  have hlimF : Tendsto (fun j => L (F j)) atTop (𝓝 (L (⋂ j, F j))) :=
    tendsto_measure_iInter_atTop (fun j => isClosed_closure.measurableSet.nullMeasurableSet)
      hFanti ⟨0, measure_ne_top _ _⟩
  have hnull : L (⋂ j, F j) = 0 :=
    measure_mono_null (iInter_closure_halfLineModulusSet_subset T hε) (ae_iff.1 hc)
  rw [hnull] at hlimF
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hlimF).2 η hη).exists
  have hport := hconv.limsup_measure_le_of_isClosed (isClosed_closure (s := halfLineModulusSet
    T (1 / ((j : ℝ) + 1)) ε))
  have hδev : ∀ᶠ k in atTop, δ (ψ (φ k)) ≤ 1 / ((j : ℝ) + 1) :=
    (hδ.comp ((hψ.comp hφ).tendsto_atTop)).eventually (ge_mem_nhds Nat.one_div_pos_of_nat)
  have hle : η ≤ limsup (fun k => μ (ψ (φ k)) {ω | A (ψ (φ k)) ω ∈ F j}) atTop := by
    refine le_limsup_of_frequently_le (Eventually.frequently ?_)
    filter_upwards [hδev] with k hk
    refine (hψη (φ k)).le.trans (measure_mono fun ω hω => subset_closure ?_)
    obtain ⟨s, t, hs, ht, hst, hlt⟩ := hω
    exact ⟨s, t, hs, ht, hst.trans hk, hlt⟩
  exact absurd (hle.trans hport) (not_le.2 hj)

/-- **Weak limits of almost surely continuous maps are concentrated on continuous paths**: if
`Aₙ` has almost surely continuous paths and `A_{φ(k)} ⇝ L` along some `φ`, then `L`-almost every
path is continuous (portmanteau, with the closed set of continuous paths). -/
theorem ae_continuous_of_weakConv_of_ae_continuous {A : ∀ n, Ω n → SkorokhodHalfLine E}
    (hA : ∀ n, ∀ᵐ ω ∂μ n, Continuous (⇑(A n ω))) (φ : ℕ → ℕ)
    (L : Measure (SkorokhodHalfLine E)) [IsProbabilityMeasure L]
    (hconv : WeakConv (fun k => μ (φ k)) (fun k => A (φ k)) atTop L) :
    ∀ᵐ (z : SkorokhodHalfLine E) ∂L, Continuous (⇑z) := by
  set C := {z : SkorokhodHalfLine E | Continuous (⇑z)} with hCdef
  have hC : IsClosed C := SkorokhodHalfLine.isClosed_setOf_continuous
  have h1 : ∀ k, μ (φ k) {ω | A (φ k) ω ∈ C} = 1 := fun k =>
    le_antisymm prob_le_one (by
      rw [← measure_univ (μ := μ (φ k))]
      exact measure_mono_ae (by filter_upwards [hA (φ k)] with ω hω _ using hω))
  have hle := hconv.limsup_measure_le_of_isClosed hC
  simp only [h1, limsup_const] at hle
  rw [ae_iff]
  change L Cᶜ = 0
  rw [prob_compl_eq_one_sub hC.measurableSet]
  exact tsub_eq_zero_of_le hle

/-- Measurable maps are asymptotically measurable (Definition 1.3.7, p. 20): outer and inner
expectations of `f(Xₙ)` are then integrals. -/
theorem asymptoticallyMeasurable_of_forall_measurable {ι : Type*} {Ω' : ι → Type*}
    [∀ i, MeasurableSpace (Ω' i)] {ν : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (ν i)]
    {D : Type*} [TopologicalSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω' i → D} {l : Filter ι}
    (hX : ∀ i, Measurable (X i)) : AsymptoticallyMeasurable ν X l := by
  intro f
  have h0 : ∀ i, outerExp (ν i) (fun ω => f (X i ω)) - innerExp (ν i) (fun ω => f (X i ω)) =
      0 := fun i => by
    rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp (hX i)),
      innerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp (hX i)),
      sub_self]
  simp only [h0]
  exact tendsto_const_nhds

/-- **The modulus condition from continuous weak limit points**, with measurable marginals in
place of asymptotic measurability: for maps `Aₙ` into `D[0, ∞)` with values in a second
countable real normed space whose coordinates `ω ↦ Aₙ(ω)(t)` are measurable, asymptotic
tightness and continuous weak limit points give the modulus condition of
`tendsto_measure_halfLineModulus_of_continuous_limitPoints`. -/
theorem tendsto_measure_halfLineModulus_of_continuous_limitPoints' {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace (SkorokhodHalfLine B)]
    [BorelSpace (SkorokhodHalfLine B)]
    {A : ∀ n, Ω n → SkorokhodHalfLine B} (htight : AsymptoticallyTight μ A atTop)
    (hAm : ∀ n t, Measurable fun ω => A n ω t)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure (SkorokhodHalfLine B),
      IsProbabilityMeasure L → WeakConv (fun k => μ (φ k)) (fun k => A (φ k)) atTop L →
        ∀ᵐ (z : SkorokhodHalfLine B) ∂L, Continuous (⇑z))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ |(s : ℝ) - t| ≤ δ n ∧
      ε < dist (A n ω s) (A n ω t)}) atTop (𝓝 0) :=
  tendsto_measure_halfLineModulus_of_continuous_limitPoints htight
    (asymptoticallyMeasurable_skorokhodHalfLine_of_marginals dense_univ htight
      fun _ t _ => asymptoticallyMeasurable_of_forall_measurable fun n =>
        measurable_pi_iff.2 fun j => hAm n (t j)) hlim T hε hδ

end LimitPoints

/-! ### Theorem 1.14.27 for step martingales in the book's form -/

section Theorem

variable [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]
  {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
  {N : ℕ → ℝ≥0 → ℕ} {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}

/-- **Theorem 1.14.27** (p. 104) for step martingales, with the book's hypothesis on the
predictable quadratic variation: let `Mₙ` be a square-integrable martingale for a filtration
`(ℱₙ,ₖ)ₖ` with `Mₙ(0) = 0`, `Nₙ : [0, ∞) → ℕ` nondecreasing and `Xₙ(t) = Mₙ(Nₙ(t))`. If maps
`Aₙ` into `D[0, ∞)` with measurable coordinates are versions of `⟨Mₙ⟩ ∘ Nₙ` (which is `⟨Xₙ⟩` when
`Nₙ(0) = 0` and `Nₙ` has unit jumps; see `EmpiricalProcess.Weak.SkorokhodMartingale`), are
asymptotically tight, and every weak limit point of `Aₙ` is concentrated on continuous paths,
then `Xₙ` is asymptotically tight in `D[0, ∞)`.

Deviations: step martingales in place of cadlag martingales (as in
`asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar`), `Mₙ(0) = 0` in place of
`Xₙ(0) = 0`, and measurable coordinates of `Aₙ` (for Prohorov's theorem). The limit-point
hypothesis is the book's; `tendsto_measure_halfLineModulus_of_continuous_limitPoints'` turns it
into the modulus form. -/
theorem asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar_limitPoints
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (hM2 : ∀ n k, MemLp (M n k) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, M n 0 ω = 0) (hN : ∀ n, Monotone (N n))
    (hXM : ∀ n ω t, X n ω t = M n (N n t) ω) {A : ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hAM : ∀ n t, ∀ᵐ ω ∂μ n, A n ω t = predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω)
    (hAm : ∀ n t, Measurable fun ω => A n ω t) (hA : AsymptoticallyTight μ A atTop)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : Measure (SkorokhodHalfLine ℝ),
      IsProbabilityMeasure L → WeakConv (fun k => μ (φ k)) (fun k => A (φ k)) atTop L →
        ∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) :
    AsymptoticallyTight μ X atTop :=
  asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar' hM hM2 hM0 hN hXM hAM hA
    fun T ε hε δ hδ => by
      simpa only [Real.dist_eq] using
        tendsto_measure_halfLineModulus_of_continuous_limitPoints' hA hAm hlim T hε hδ

end Theorem

/-! ### Non-vacuity -/

section Examples

/-- The fair coin on `Bool`. -/
private noncomputable def coinLP : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coinLP :=
  ⟨by simp [coinLP, ENNReal.inv_two_add_inv_two]⟩

private theorem integral_coinLP (g : Bool → ℝ) :
    ∫ ω, g ω ∂coinLP = (g true + g false) / 2 := by
  rw [coinLP, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The filtration `ℱ₀ = {∅, Bool}`, `ℱₖ = 2^Bool` for `k ≥ 1`. -/
private noncomputable def revealLP : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq k := if k = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact bot_le
    · have hj : j ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte, le_refl]
  le' i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact bot_le
    · simp only [hi, ↓reduceIte, le_refl]

private theorem revealLP_zero : revealLP 0 = ⊥ := rfl

private theorem revealLP_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    revealLP k = (inferInstance : MeasurableSpace Bool) := by
  change (if k = 0 then (⊥ : MeasurableSpace Bool) else inferInstance) = _
  simp [hk]

/-- The fair sign `ξ = ±1`. -/
private def signLP (ω : Bool) : ℝ := if ω then 1 else -1

private theorem signLP_sq (ω : Bool) : signLP ω ^ 2 = 1 := by
  cases ω <;> simp [signLP]

/-- The scale `aₙ = (n + 1)^{-1/2}`. -/
private noncomputable def scaleLP (n : ℕ) : ℝ := 1 / Real.sqrt (n + 1)

private theorem scaleLP_sq (n : ℕ) : scaleLP n ^ 2 = 1 / (n + 1) := by
  rw [scaleLP, div_pow, one_pow, Real.sq_sqrt (by positivity)]

/-- The martingale `Mₙ(k) = aₙ ξ 1{k ≥ 1}`. -/
private noncomputable def martLP (n k : ℕ) (ω : Bool) : ℝ :=
  if k = 0 then 0 else signLP ω * scaleLP n

private theorem martLP_martingale (n : ℕ) : Martingale (martLP n) revealLP coinLP := by
  refine ⟨fun k => ?_, fun {i j} hij => ?_⟩
  · by_cases hk : k = 0
    · have : martLP n k = fun _ => 0 := funext fun ω => by simp [martLP, hk]
      rw [this]
      exact stronglyMeasurable_const
    · rw [revealLP_of_ne_zero hk]
      exact (measurable_of_countable _).stronglyMeasurable
  · by_cases hi : i = 0
    · subst hi
      rw [revealLP_zero, condExp_bot, integral_coinLP]
      refine Eventually.of_forall fun ω => ?_
      by_cases hj : j = 0
      · simp [martLP, hj]
      · simp only [martLP, hj, ↓reduceIte, signLP, Bool.false_eq_true]
        ring
    · have hj : j ≠ 0 := by omega
      rw [revealLP_of_ne_zero hi, condExp_of_stronglyMeasurable le_rfl
        (measurable_of_countable _).stronglyMeasurable Integrable.of_finite]
      refine Eventually.of_forall fun ω => ?_
      simp [martLP, hi, hj]

private theorem martLP_quadVar_one (n : ℕ) :
    predictableQuadVar (martLP n) revealLP coinLP 1 = fun _ => scaleLP n ^ 2 := by
  have hsq : ∀ ω, martLP n 1 ω ^ 2 = scaleLP n ^ 2 := fun ω => by
    simp only [martLP, Nat.one_ne_zero, ↓reduceIte]
    rw [mul_pow, signLP_sq, one_mul]
  have h0 : ∀ ω, martLP n 0 ω = 0 := fun ω => by simp [martLP]
  simp only [predictableQuadVar, predictablePart, Finset.range_one, Finset.sum_singleton]
  rw [revealLP_zero, condExp_bot]
  funext ω
  rw [integral_coinLP]
  simp only [Pi.sub_apply, zero_add, hsq, h0]
  ring

/-- The clock `1{1 ≤ t}`. -/
private noncomputable def clockLP (t : ℝ≥0) : ℕ := if 1 ≤ t then 1 else 0

private theorem clockLP_mono : Monotone clockLP := fun s t hst => by
  simp only [clockLP]
  split_ifs with h1 h2 <;> first | exact le_rfl | omega | exact absurd (h1.trans hst) h2

/-- The path `c 1{1 ≤ ·}` in `D[0, ∞)`. -/
private noncomputable def jumpLP (c : ℝ) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk ((Ici 1).indicator fun _ => c) (isCadlag_indicator_Ici 1 c)

private theorem jumpLP_apply (c : ℝ) (t : ℝ≥0) : jumpLP c t = if 1 ≤ t then c else 0 := by
  simp [jumpLP, indicator]

private theorem continuous_jumpLP_zero : Continuous (⇑(jumpLP 0)) := by
  have : ⇑(jumpLP 0) = fun _ => 0 := funext fun t => by rw [jumpLP_apply]; simp
  rw [this]
  exact continuous_const

private theorem tendsto_jumpLP {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => jumpLP (c n)) atTop (𝓝 (jumpLP 0)) := by
  rw [tendsto_skorokhodHalfLine_iff]
  intro T _ _
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => SkorokhodSpace.dist_le_of_forall_dist_le
    (abs_nonneg (c n)) fun t => ?_) (by simpa using hc.abs)
  simp only [SkorokhodHalfLine.coe_restrict, restrictIcc, Function.comp_apply, jumpLP_apply,
    Real.dist_eq]
  split_ifs <;> simp

/-- The Borel σ-field on `D[0, ∞)` with real values, a local instance for the examples. -/
private noncomputable abbrev measurableSpaceHalfLineLP :
    MeasurableSpace (SkorokhodHalfLine ℝ) := borel _

attribute [local instance] measurableSpaceHalfLineLP

private theorem borelSpaceHalfLineLP : BorelSpace (SkorokhodHalfLine ℝ) := ⟨rfl⟩

attribute [local instance] borelSpaceHalfLineLP

/-- **Non-vacuity of Theorem 1.14.27 in the book's form**
(`asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar_limitPoints`): the step
martingales `Xₙ = (n + 1)^{-1/2} ξ 1{1 ≤ ·}`, with a fair sign `ξ` revealed at time `1`, have
`⟨Xₙ⟩ = (n + 1)⁻¹ 1{1 ≤ ·}`, which converges to `0` in `D[0, ∞)`; this is asymptotically tight
and its only weak limit point is the Dirac law at the continuous path `0`. -/
example : AsymptoticallyTight (fun _ : ℕ => coinLP)
    (fun n ω => jumpLP (signLP ω * scaleLP n)) atTop := by
  have hlimA : Tendsto (fun n => jumpLP (scaleLP n ^ 2)) atTop (𝓝 (jumpLP 0)) := by
    refine tendsto_jumpLP ?_
    simp only [scaleLP_sq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine asymptoticallyTight_skorokhodHalfLine_of_predictableQuadVar_limitPoints
    (ℱ := fun _ => revealLP) (M := martLP) (N := fun _ => clockLP) martLP_martingale
    (fun _ _ => MemLp.of_discrete) (fun n => Eventually.of_forall fun ω => by simp [martLP])
    (fun _ => clockLP_mono) (fun n ω t => ?_) (A := fun n _ => jumpLP (scaleLP n ^ 2))
    (fun n t => Eventually.of_forall fun ω => ?_) (fun _ _ => measurable_const)
    (asymptoticallyTight_of_forall_mem hlimA.isCompact_insert_range
      fun n _ => mem_insert_of_mem _ ⟨n, rfl⟩) fun φ hφ L hL hconv => ?_
  · rw [jumpLP_apply]
    simp only [clockLP, martLP]
    split_ifs <;> simp_all
  · rw [jumpLP_apply]
    simp only [clockLP]
    split_ifs
    · rw [martLP_quadVar_one]
    · simp
  · have hd : WeakConv (fun k => (fun _ : ℕ => coinLP) (φ k))
        (fun k (_ : Bool) => jumpLP (scaleLP (φ k) ^ 2)) atTop (Measure.dirac (jumpLP 0)) := by
      refine (weakConv_dirac_iff _).2 fun ε hε => tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_iff_dist_tendsto_zero.1 (hlimA.comp hφ.tendsto_atTop)).eventually
        (gt_mem_nhds hε)] with k hk
      refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
      exact absurd hk (not_lt.2 (le_of_lt hω))
    rw [hconv.unique hd, ae_iff, Measure.dirac_apply]
    simp [continuous_jumpLP_zero]

end Examples

end EmpiricalProcess
