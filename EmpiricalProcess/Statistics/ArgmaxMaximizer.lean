/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxGaussian
import EmpiricalProcess.Statistics.ArgmaxChangingClassesBracketing

/-!
# The maximizer of the limit process: existence, measurability, tightness

van der Vaart and Wellner (2023), §3.2, Theorem 3.2.10 (pp. 400–401) and Example 3.2.13
(pp. 402–403), through Theorem 3.2.2 (p. 394). The conclusion of Theorem 3.2.10 is that
`rₙ(θ̂ₙ − θ₀)` converges in distribution to "the unique maximizer `ĥ`" of
`h ↦ G(h) + ½ h′Vh`. Theorem 3.2.2, which the proof applies, assumes that almost all paths of
the limit have a unique point of maximum at a random element `ĥ` of `H`, which is tight. The
proof of Theorem 3.2.10 (p. 401) asserts that almost all paths attain their supremum at a unique
point and cites Proposition A.2.25 for it; that proposition gives only uniqueness, if a maximum
exists. Existence, measurability and tightness of `ĥ` are not argued. The theorems of
`Statistics/ArgmaxLimits.lean`, `Statistics/ArgmaxGaussian.lean`,
`Statistics/ArgmaxChangingClasses.lean` and `Statistics/ArgmaxChangingClassesBracketing.lean`
therefore take a measurable `ĥ`, its maximizing property and its tightness as inputs (`hl`,
`hlm`, `hpath` or `hmax`, `hltight`). This file constructs `ĥ` for limits whose paths are
almost surely continuous with at most one point of maximum, and states counterparts of those
theorems without these inputs (listed below).

## The argument

* **Existence and tightness** come from the tightness of the estimators. If `ĥₙ` nearly
  maximizes `Mₙ`, `Mₙ ⇝ M` in `ℓ^∞(L)` and `limsup P*(ĥₙ ∉ K) ≤ ε` with `K ⊆ L` compact, then the
  closed-set portmanteau inequality for the event `sup_K z ≥ sup_L z − δ` of `ℓ^∞(L)` gives
  `P(sup_L M > sup_K M + δ) ≤ ε`. Letting `L` run through a compact exhaustion of a σ-compact
  index space and `δ ↓ 0`, with probability at least `1 − ε` the supremum of the path over the
  whole space is attained in `K` (upper semicontinuity on the compact `K`).
* **Measurability** comes from uniqueness. On the event that the path is continuous with a
  unique point of maximum `ĥ`, and for closed `F`, `ĥ ∈ F` holds if and only if for some `R`
  the supremum over a countable dense subset of `F ∩ L_R` (`L_R` the `R`-th set of the
  exhaustion) dominates the values on a countable dense subset of the space. That event is a
  countable combination of sets `{G(d) ≤ G(e) + c}`, so `ĥ` is null measurable, hence almost
  everywhere equal to a Borel measurable map.
* With these, the argmax theorem (`ArgmaxLimits.weakConv_argmax_of_eventually`) applies; for a
  Gaussian limit the uniqueness is Proposition A.2.25
  (`GaussianArgmax.ae_eq_of_isMax_add'`, `Probability/GaussianLimits.lean`).

## Main declarations

* `measure_exists_gt_add_le`, `measure_not_exists_isMax_mem_le`: existence of a point of maximum
  of the limit path in the compact set that carries `ĥₙ`, with probability at least `1 − ε`.
* `exists_measurable_isMax`: a measurable selection of the point of maximum of an almost surely
  continuous process with at most one point of maximum, on a second-countable σ-compact space.
* `exists_weakConv_argmax_of_eventually`, `exists_weakConv_argmax_add_drift_of_uniform`:
  **Theorem 3.2.2 with the maximizer constructed** (counterparts of
  `ArgmaxLimits.weakConv_argmax_of_eventually` and
  `ArgmaxLimits.weakConv_argmax_add_drift_of_uniform`): a measurable `ĥ`, almost surely a point
  of maximum of the limit, with `ĥₙ ⇝ ĥ`.
* Counterparts, for any limit with almost surely continuous paths and at most one point of
  maximum, each named after the theorem it replaces with the prefix `exists_`:
  `exists_weakConv_argmax_of_dominated`, `exists_weakConv_localCrit_argmax`,
  `exists_weakConv_localCrit_argmax_add_drift` (**Theorem 3.2.10, general form**),
  `exists_weakConv_argmax_of_expansion`, `exists_weakConv_argmax_of_quadExpansion`
  (**Theorem 3.2.10 in the book's quadratic form**),
  `exists_weakConv_argmax_of_rate_of_quadExpansion`, `exists_weakConv_cubeRoot_argmax`
  (from `Statistics/ArgmaxLimits.lean`), `exists_weakConv_localCrit_argmax_of_changingClass`
  (from `Statistics/ArgmaxChangingClasses.lean`) and
  `exists_weakConv_localCrit_argmax_of_changingClassBracketing` (from
  `Statistics/ArgmaxChangingClassesBracketing.lean`).
* Gaussian limits, with uniqueness from Proposition A.2.25:
  `exists_weakConv_localCrit_argmax_add_drift_of_gaussian`,
  `exists_weakConv_argmax_of_quadExpansion_of_gaussian`,
  `exists_weakConv_cubeRoot_argmax_of_gaussian` and
  `exists_weakConv_localCrit_argmax_of_changingClass_of_gaussian` do not need the inputs `hl`,
  `hlm`, `hmax`, `hltight` of the primed theorems of the same names (without `exists_`) in
  `Statistics/ArgmaxGaussian.lean`; `exists_weakConv_argmax_of_rate_of_quadExpansion_of_gaussian`
  is the rate form. The bracketing corollary
  `exists_weakConv_localCrit_argmax_of_changingClassBracketing_of_gaussian` replaces the input
  `hpath` (and `hl`, `hlm`, `hltight`) of `weakConv_localCrit_argmax_of_changingClassBracketing`
  with Gaussianity of `G`, almost sure continuity of `G + q` and `var(G(g) − G(h)) ≠ 0` for
  `g ≠ h`.

## Generality and deviations (the library's own conventions)

* The index space of the abstract theorems is any second-countable, σ-compact topological space
  with its Borel σ-algebra; the parameter space of Theorem 3.2.10 is any second-countable,
  σ-compact real normed space (the book: Euclidean space, p. 400). Proper spaces (the rate and
  cube-root forms) are both. The theorems these discharge allow an opens-measurable σ-algebra;
  the measurable selection here needs the Borel σ-algebra.
* Sample paths of the limit are assumed continuous almost surely (the book's version of `G` has
  bounded, uniformly continuous paths on compacta, p. 401); upper semicontinuity, which suffices
  for Theorem 3.2.2, does not suffice for the countable-dense-set description of `ĥ`.
* The index filter is assumed nontrivial (`l.NeBot`; automatic for `atTop` on `ℕ`): along the
  trivial filter weak convergence holds vacuously and gives no information on the limit.
* The conclusion is an existence statement: some measurable `ĥ` that is almost surely the point
  of maximum. By the almost sure uniqueness any two such `ĥ` agree almost surely, so the limit
  law does not depend on the choice.

## Not formalized

* The existence of a version of `G` with bounded, uniformly continuous paths on compacta
  (p. 401) and the Gaussianity of `G` as a process: almost sure continuity and
  `IsGaussianProcess` are inputs, as in `Statistics/ArgmaxGaussian.lean`.
* As in `Statistics/ArgmaxLimits.lean`: the derivation of the hypotheses of Theorems
  2.11.24/2.11.25 for the localized classes from (3.2.8)/(3.2.9) and the conditions on `φ`, and
  the rate of Theorem 3.2.5, which enters as tightness or as an `O*_P(1)` bound.
-/

namespace EmpiricalProcess

namespace ArgmaxMaximizer

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

/-! ### Existence and tightness of a maximizer of the limit -/

/-- The event `sup_K z ≥ sup_L z − δ` in `ℓ^∞(L)`, written without suprema, is closed. -/
theorem isClosed_setOf_le_add {H : Type*} (L K : Set H) (δ : ℝ) :
    IsClosed {z : LInf L | ∀ b : L, ∀ η : ℝ, 0 < η →
      ∃ a : L, (a : H) ∈ K ∧ z b ≤ z a + δ + η} := by
  refine isClosed_of_closure_subset fun z hz => ?_
  intro b η hη
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz (η / 3) (by positivity)
  obtain ⟨a, haK, hwa⟩ := hw b (η / 3) (by positivity)
  refine ⟨a, haK, ?_⟩
  rw [dist_eq_norm] at hzw
  have h1 := abs_le.1 ((abs_apply_sub_le z w b).trans hzw.le)
  have h2 := abs_le.1 ((abs_apply_sub_le z w a).trans hzw.le)
  linarith [h1.1, h1.2, h2.1, h2.2]

section Abstract

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **One compact at a time.** If `Mₙ ⇝ M` in `ℓ^∞(L)`, `ĥₙ` nearly maximizes `Mₙ` and
`limsup P*(ĥₙ ∉ K) ≤ ε` for some `K ⊆ L`, then for every `δ > 0` the probability that
`sup_L M > sup_K M + δ` is at most `ε`. -/
theorem measure_exists_gt_add_le [l.NeBot] {H : Type*} {M : ∀ i, Ω i → H → ℝ} {L K : Set H}
    (hKL : K ⊆ L) {ML : ∀ i, Ω i → LInf L}
    (hML : ∀ᶠ i in l, ∀ ω (h : L), ML i ω h = M i ω h)
    {M' : Ω' → H → ℝ} {ML' : Ω' → LInf L} (hML' : ∀ ω (h : L), ML' ω h = M' ω h)
    (hML'm : AEMeasurable ML' P) (hconv : WeakConv μ ML l (P.map ML'))
    {hn : ∀ i, Ω i → H} {ε : ℝ}
    (hK : limsup (fun i => μ i {ω | hn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h}) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ b ∈ L, ∃ η : ℝ, 0 < η ∧ ∀ a ∈ K, M' ω a + δ + η < M' ω b} ≤
      ENNReal.ofReal ε := by
  set C : Set (LInf L) := {z : LInf L | ∀ b : L, ∀ η : ℝ, 0 < η →
      ∃ a : L, (a : H) ∈ K ∧ z b ≤ z a + δ + η} with hCdef
  have hC : IsClosed C := isClosed_setOf_le_add L K δ
  have : IsProbabilityMeasure (P.map ML') :=
    (Measure.isProbabilityMeasure_map_iff hML'm).2 inferInstance
  have hset : {ω | ∃ b ∈ L, ∃ η : ℝ, 0 < η ∧ ∀ a ∈ K, M' ω a + δ + η < M' ω b} =
      ML' ⁻¹' Cᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, hCdef]
    constructor
    · rintro ⟨b, hb, η, hη, hlt⟩ hall
      obtain ⟨a, haK, hle⟩ := hall ⟨b, hb⟩ η hη
      have := hlt a haK
      rw [hML', hML'] at hle
      linarith
    · intro hnot
      by_contra hcon
      refine hnot fun b η hη => ?_
      by_contra hno
      refine hcon ⟨b, b.2, η, hη, fun a ha => ?_⟩
      by_contra hle
      refine hno ⟨⟨a, hKL ha⟩, ha, ?_⟩
      rw [hML', hML']
      linarith [not_lt.1 hle]
  have hincl : ∀ᶠ i in l, ∀ ω, hn i ω ∈ K →
      (∃ h, M i ω (hn i ω) + δ < M i ω h) ∨ ML i ω ∈ C := by
    filter_upwards [hML] with i hi ω hω
    by_cases h : ∃ h, M i ω (hn i ω) + δ < M i ω h
    · exact Or.inl h
    · right
      push Not at h
      intro b η hη
      refine ⟨⟨hn i ω, hKL hω⟩, hω, ?_⟩
      rw [hi, hi]
      have := h b
      linarith
  have hlim : limsup (fun i => μ i {ω | hn i ω ∈ K}) l ≤ P.map ML' C := by
    calc limsup (fun i => μ i {ω | hn i ω ∈ K}) l
        ≤ limsup (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + δ < M i ω h} +
            μ i {ω | ML i ω ∈ C}) l := by
          refine limsup_le_limsup ?_
          filter_upwards [hincl] with i hi
          exact (measure_mono fun ω hω => hi ω hω).trans (measure_union_le _ _)
      _ ≤ limsup (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + δ < M i ω h}) l +
            limsup (fun i => μ i {ω | ML i ω ∈ C}) l := limsup_add_le_ennreal _ _
      _ ≤ 0 + P.map ML' C :=
          add_le_add (hnear δ hδ).limsup_eq.le (hconv.limsup_measure_le_of_isClosed hC)
      _ = P.map ML' C := zero_add _
  have h1 : (1 : ℝ≥0∞) ≤ P.map ML' C + ENNReal.ofReal ε := by
    calc (1 : ℝ≥0∞) = limsup (fun _ : ι => (1 : ℝ≥0∞)) l := (limsup_const 1).symm
      _ ≤ limsup (fun i => μ i {ω | hn i ω ∈ K} + μ i {ω | hn i ω ∉ K}) l := by
          refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
          rw [← measure_univ (μ := μ i)]
          exact (measure_mono fun ω _ => em (hn i ω ∈ K)).trans (measure_union_le _ _)
      _ ≤ limsup (fun i => μ i {ω | hn i ω ∈ K}) l +
            limsup (fun i => μ i {ω | hn i ω ∉ K}) l := limsup_add_le_ennreal _ _
      _ ≤ P.map ML' C + ENNReal.ofReal ε := add_le_add hlim hK
  rw [hset, ← Measure.map_apply_of_aemeasurable hML'm hC.measurableSet.compl,
    prob_compl_eq_one_sub hC.measurableSet]
  exact tsub_le_iff_left.2 h1

/-- **Existence of a maximizer of the limit, with tightness.** Let `H` be σ-compact, `Mₙ ⇝ M`
in `ℓ^∞(L)` for every compact `L`, let almost all paths of `M` be upper semicontinuous, and let
`ĥₙ` nearly maximize `Mₙ`. If `limsup P*(ĥₙ ∉ K) ≤ ε` for a compact `K`, then with probability at
least `1 − ε` the path of `M` has a point of maximum (over all of `H`) in `K`. -/
theorem measure_not_exists_isMax_mem_le [l.NeBot] {H : Type*} [TopologicalSpace H]
    [SigmaCompactSpace H]
    {M : ∀ i, Ω i → H → ℝ} {MK : ∀ K : Set H, ∀ i, Ω i → LInf K}
    (hMK : ∀ K : Set H, IsCompact K → ∀ᶠ i in l, ∀ ω (h : K), MK K i ω h = M i ω h)
    {M' : Ω' → H → ℝ} {MK' : ∀ K : Set H, Ω' → LInf K}
    (hMK' : ∀ K : Set H, IsCompact K → ∀ ω (h : K), MK' K ω h = M' ω h)
    (hMK'm : ∀ K, IsCompact K → AEMeasurable (MK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (MK K) l (P.map (MK' K)))
    (husc : ∀ᵐ ω ∂P, UpperSemicontinuous (M' ω))
    {hn : ∀ i, Ω i → H}
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h}) l (𝓝 0))
    {K : Set H} (hK : IsCompact K) {ε : ℝ}
    (hKε : limsup (fun i => μ i {ω | hn i ω ∉ K}) l ≤ ENNReal.ofReal ε) :
    P {ω | ¬ ∃ x ∈ K, ∀ h, M' ω h ≤ M' ω x} ≤ ENNReal.ofReal ε := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
      simpa only [notMem_empty, not_false_eq_true, ofPred_true, measure_univ,
        limsup_const] using hKε
    exact prob_le_one.trans h1
  set L : ℕ → Set H := fun m => K ∪ compactCovering H m with hLdef
  have hL : ∀ m, IsCompact (L m) := fun m => hK.union (isCompact_compactCovering H m)
  set B : ℕ → Set Ω' := fun m => {ω | ∃ b ∈ L m, ∃ η : ℝ, 0 < η ∧
      ∀ a ∈ K, M' ω a + 1 / ((m : ℝ) + 1) + η < M' ω b} with hBdef
  have hBm : Monotone B := by
    intro m m' hmm' ω hω
    obtain ⟨b, hb, η, hη, hlt⟩ := hω
    refine ⟨b, ?_, η, hη, fun a ha => ?_⟩
    · rcases hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr (compactCovering_subset H hmm' hb)
    · have : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      linarith [hlt a ha]
  have hB : ∀ m, P (B m) ≤ ENNReal.ofReal ε := fun m =>
    measure_exists_gt_add_le subset_union_left (hMK (L m) (hL m)) (hMK' (L m) (hL m))
      (hMK'm _ (hL m)) (hconv _ (hL m)) hKε hnear Nat.one_div_pos_of_nat
  have hU : P (⋃ m, B m) ≤ ENNReal.ofReal ε := by
    rw [hBm.measure_iUnion]
    exact iSup_le hB
  refine (measure_mono_ae (husc.mono fun ω hω hnot => ?_)).trans hU
  by_contra hnotB
  simp only [mem_iUnion, not_exists] at hnotB
  obtain ⟨x, hxK, hxmax⟩ := (hω.upperSemicontinuousOn K).exists_isMaxOn hne hK
  refine hnot ⟨x, hxK, fun h => le_of_forall_pos_lt_add fun δ hδ => ?_⟩
  obtain ⟨m0, hm0⟩ := mem_iUnion.1 ((iUnion_compactCovering H).symm ▸ mem_univ h)
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 2 by positivity)
  set m := max m0 n
  have hhL : h ∈ L m := Or.inr (compactCovering_subset H (le_max_left _ _) hm0)
  have hm : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    gcongr
    exact_mod_cast le_max_right m0 n
  have hnot' := hnotB m
  simp only [hBdef, mem_ofPred_eq, not_exists, not_and, not_forall, not_lt] at hnot'
  obtain ⟨a, haK, hle⟩ := hnot' h hhL (δ / 2) (by positivity)
  have := isMaxOn_iff.1 hxmax a haK
  linarith

omit [IsProbabilityMeasure P] in
/-- **A measurable selection of the point of maximum.** Let `H` be second countable and
σ-compact with its Borel σ-algebra, and let `Z` be a process on `H` whose coordinates are almost
everywhere measurable and whose paths are almost surely continuous with exactly one point of
maximum. Then there is a measurable `ĥ : Ω' → H` that is almost surely a point of maximum of
the path. -/
theorem exists_measurable_isMax {H : Type*} [TopologicalSpace H] [SecondCountableTopology H]
    [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H] [Nonempty H] {Z : Ω' → H → ℝ}
    (hZm : ∀ h, AEMeasurable (fun ω => Z ω h) P) (hcont : ∀ᵐ ω ∂P, Continuous (Z ω))
    (hex : ∀ᵐ ω ∂P, ∃ x, ∀ h, Z ω h ≤ Z ω x)
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ h, Z ω h ≤ Z ω x) → (∀ h, Z ω h ≤ Z ω y) → x = y) :
    ∃ hl : Ω' → H, Measurable hl ∧ ∀ᵐ ω ∂P, ∀ h, Z ω h ≤ Z ω (hl ω) := by
  classical
  set hl0 : Ω' → H := fun ω =>
    if hω : ∃ x, ∀ h, Z ω h ≤ Z ω x then hω.choose else Classical.arbitrary H with hl0def
  have hmax0 : ∀ᵐ ω ∂P, ∀ h, Z ω h ≤ Z ω (hl0 ω) := hex.mono fun ω hω => by
    simp only [hl0def, hω, ↓reduceDIte]
    exact hω.choose_spec
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have hsub : ∀ s : Set H, ∃ D' : Set H, D'.Countable ∧ D' ⊆ s ∧ s ⊆ closure D' := by
    intro s
    obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense s
    refine ⟨Subtype.val '' t, htc.image _, ?_, fun x hx => ?_⟩
    · rintro _ ⟨y, -, rfl⟩
      exact y.2
    · have : (⟨x, hx⟩ : s) ∈ closure t := htd.closure_eq ▸ mem_univ _
      exact image_closure_subset_closure_image continuous_subtype_val ⟨_, this, rfl⟩
  choose D' hD'c hD's hD'cl using hsub
  have key : ∀ F : Set H, IsClosed F → NullMeasurableSet (hl0 ⁻¹' F) P := by
    intro F hF
    set T : Set Ω' := ⋃ R : ℕ, ⋂ m : ℕ, ⋂ d ∈ D, ⋃ e ∈ D' (F ∩ compactCovering H R),
      {ω | Z ω d ≤ Z ω e + 1 / ((m : ℝ) + 1)} with hTdef
    have hT : NullMeasurableSet T P := by
      refine .iUnion fun R => .iInter fun m => .biInter hDc fun d _ =>
        .biUnion (hD'c _) fun e _ => ?_
      exact nullMeasurableSet_le (hZm d) ((hZm e).add_const _)
    refine hT.congr ?_
    filter_upwards [hcont, hmax0, huniq] with ω hc hm hu
    change (ω ∈ T) = (hl0 ω ∈ F)
    refine propext ⟨fun hω => ?_, fun hω => ?_⟩
    · simp only [hTdef, mem_iUnion, mem_iInter, mem_ofPred_eq] at hω
      obtain ⟨R, hR⟩ := hω
      set s := F ∩ compactCovering H R
      have hs : IsCompact s := (isCompact_compactCovering H R).inter_left hF
      obtain ⟨d0, hd0⟩ := hDd.nonempty
      obtain ⟨e0, he0, -⟩ := hR 0 d0 hd0
      obtain ⟨x, hxs, hxmax⟩ := hs.exists_isMaxOn ⟨e0, hD's _ he0⟩ hc.continuousOn
      have hD : ∀ d ∈ D, Z ω d ≤ Z ω x := by
        intro d hd
        refine le_of_forall_pos_lt_add fun δ hδ => ?_
        obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hδ
        obtain ⟨e, he, hle⟩ := hR m d hd
        have := isMaxOn_iff.1 hxmax e (hD's _ he)
        linarith
      have hall : ∀ h, Z ω h ≤ Z ω x := by
        intro h
        have hcl : closure D ⊆ {y | Z ω y ≤ Z ω x} :=
          closure_minimal hD (isClosed_le hc continuous_const)
        exact hcl (hDd.closure_eq ▸ mem_univ h)
      rw [hu _ _ hm hall]
      exact hxs.1
    · obtain ⟨R, hR⟩ := mem_iUnion.1 ((iUnion_compactCovering H).symm ▸ mem_univ (hl0 ω))
      simp only [hTdef, mem_iUnion, mem_iInter, mem_ofPred_eq]
      refine ⟨R, fun m d _ => ?_⟩
      have hU : IsOpen {y | Z ω (hl0 ω) - 1 / ((m : ℝ) + 1) < Z ω y} :=
        isOpen_lt continuous_const hc
      obtain ⟨e, heU, he⟩ :=
        _root_.mem_closure_iff.1 (hD'cl (F ∩ compactCovering H R) ⟨hω, hR⟩) _ hU
        (by simp only [mem_ofPred_eq]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := m)])
      refine ⟨e, he, ?_⟩
      have := hm d
      simp only [mem_ofPred_eq] at heU
      linarith
  have hnm : NullMeasurable hl0 P := fun s hs =>
    (show @Measurable (NullMeasurableSpace Ω' P) H _ _ hl0 from
      measurable_of_isClosed fun F hF => key F hF) hs
  have hae := hnm.aemeasurable
  refine ⟨hae.mk hl0, hae.measurable_mk, ?_⟩
  filter_upwards [hmax0, hae.ae_eq_mk] with ω hω heq
  rw [← heq]
  exact hω

/-- **Theorem 3.2.2 with the maximizer of the limit constructed** (p. 394). As
`ArgmaxLimits.weakConv_argmax_of_eventually`, but the random maximizer `ĥ` of the limit is not
an input. `H` is second countable and σ-compact with its Borel σ-algebra; almost all paths of
the limit `M` are continuous and have at most one point of maximum. Then a measurable `ĥ` exists
that is almost surely a point of maximum of `M`, and `ĥₙ ⇝ ĥ`. Existence and tightness of `ĥ` come
from the tightness of `ĥₙ` (`measure_not_exists_isMax_mem_le`) and measurability from the
uniqueness (`exists_measurable_isMax`). -/
theorem exists_weakConv_argmax_of_eventually [l.NeBot] {H : Type*} [TopologicalSpace H]
    [SecondCountableTopology H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {M : ∀ i, Ω i → H → ℝ} {MK : ∀ K : Set H, ∀ i, Ω i → LInf K}
    (hMK : ∀ K : Set H, IsCompact K → ∀ᶠ i in l, ∀ ω (h : K), MK K i ω h = M i ω h)
    {M' : Ω' → H → ℝ} {MK' : ∀ K : Set H, Ω' → LInf K}
    (hMK' : ∀ K : Set H, IsCompact K → ∀ ω (h : K), MK' K ω h = M' ω h)
    (hMK'm : ∀ K, IsCompact K → AEMeasurable (MK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (MK K) l (P.map (MK' K)))
    (hcont : ∀ᵐ ω ∂P, Continuous (M' ω))
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ h, M' ω h ≤ M' ω x) → (∀ h, M' ω h ≤ M' ω y) → x = y)
    {hn : ∀ i, Ω i → H}
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | hn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => μ i {ω | ∃ h, M i ω (hn i ω) + ε < M i ω h}) l (𝓝 0)) :
    ∃ hl : Ω' → H, Measurable hl ∧ (∀ᵐ ω ∂P, ∀ h, M' ω h ≤ M' ω (hl ω)) ∧
      WeakConv μ hn l (P.map hl) := by
  have : Nonempty H := by
    obtain ⟨i, -⟩ := (Eventually.of_forall (f := l) fun _ : ι => True.intro).exists
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure (μ i)
    exact ⟨hn i ω⟩
  have husc : ∀ᵐ ω ∂P, UpperSemicontinuous (M' ω) :=
    hcont.mono fun ω hω => hω.upperSemicontinuous
  have hbad : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      P {ω | ¬ ∃ x ∈ K, ∀ h, M' ω h ≤ M' ω x} ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨K, hK, hKε⟩ := hntight ε hε
    exact ⟨K, hK, measure_not_exists_isMax_mem_le hMK hMK' hMK'm hconv husc hnear hK hKε⟩
  have hex : ∀ᵐ ω ∂P, ∃ x, ∀ h, M' ω h ≤ M' ω x := by
    rw [ae_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    obtain ⟨K, -, hK⟩ := hbad ε hε
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine le_trans (measure_mono (t := {ω | ¬ ∃ x ∈ K, ∀ h, M' ω h ≤ M' ω x})
      fun ω hω h' => hω ?_) hK
    obtain ⟨x, -, hx⟩ := h'
    exact ⟨x, hx⟩
  have hZm : ∀ h, AEMeasurable (fun ω => M' ω h) P := by
    intro h
    have hK : IsCompact ({h} : Set H) := isCompact_singleton
    refine ((continuous_apply_linf (⟨h, rfl⟩ : ({h} : Set H))).measurable.comp_aemeasurable
      (hMK'm _ hK)).congr (Eventually.of_forall fun ω => ?_)
    exact hMK' _ hK ω ⟨h, rfl⟩
  obtain ⟨hl, hlm, hmax⟩ := exists_measurable_isMax hZm hcont hex huniq
  have hpath : ∀ᵐ ω ∂P, UpperSemicontinuous (M' ω) ∧
      ∀ h, h ≠ hl ω → M' ω h < M' ω (hl ω) := by
    filter_upwards [hcont, hmax, huniq] with ω hc hm hu
    refine ⟨hc.upperSemicontinuous, fun h hne => lt_of_not_ge fun hle => hne ?_⟩
    exact hu h (hl ω) (fun y => (hm y).trans hle) hm
  have hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      P {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨K, hK, hKε⟩ := hbad ε hε
    refine ⟨K, hK, (measure_mono_ae ?_).trans hKε⟩
    filter_upwards [hmax, huniq] with ω hm hu
    intro hω h'
    obtain ⟨x, hxK, hx⟩ := h'
    exact hω ((hu (hl ω) x hm hx) ▸ hxK)
  exact ⟨hl, hlm, hmax, ArgmaxLimits.weakConv_argmax_of_eventually hMK hMK' hMK'm hconv hlm
    hpath hltight hntight hnear⟩

/-- **The general argmax-limit theorem with the maximizer constructed**:
`ArgmaxLimits.weakConv_argmax_of_dominated` without the inputs `hl`, `hlm`, `hpath`,
`hltight`, when almost all limit paths are continuous with at most one point of maximum
(`exists_weakConv_argmax_of_eventually`). Extra conditions: `H` second countable and σ-compact
with its Borel σ-algebra (in place of an opens-measurable one), and `l.NeBot`. -/
theorem exists_weakConv_argmax_of_dominated [l.NeBot] {H Θ : Type*} [TopologicalSpace H]
    [SecondCountableTopology H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {M : ∀ i, Ω i → Θ → ℝ} {S : ι → Set Θ} {θn : ∀ i, Ω i → Θ}
    {a : ι → ℝ} {c : ∀ i, Ω i → ℝ}
    {Z : ∀ i, Ω i → H → ℝ} {ZK : ∀ K : Set H, ∀ i, Ω i → LInf K}
    (hZK : ∀ K : Set H, IsCompact K → ∀ i ω (h : K), ZK K i ω h = Z i ω h)
    {Z' : Ω' → H → ℝ} {ZK' : ∀ K : Set H, Ω' → LInf K}
    (hZK' : ∀ K : Set H, IsCompact K → ∀ ω (h : K), ZK' K ω h = Z' ω h)
    (hZK'm : ∀ K, IsCompact K → AEMeasurable (ZK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (ZK K) l (P.map (ZK' K)))
    (hcont : ∀ᵐ ω ∂P, Continuous (Z' ω))
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ h, Z' ω h ≤ Z' ω x) → (∀ h, Z' ω h ≤ Z' ω y) → x = y)
    {hn : ∀ i, Ω i → H}
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | hn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (ha : ∀ᶠ i in l, 0 < a i)
    (hcomp : ∀ᶠ i in l, ∀ ω, Z i ω (hn i ω) = a i * (M i ω (θn i ω) - c i ω))
    (hdom : ∀ᶠ i in l, ∀ ω h, ∃ θ ∈ S i, Z i ω h ≤ a i * (M i ω θ - c i ω))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ S i,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0)) :
    ∃ hl : Ω' → H, Measurable hl ∧ (∀ᵐ ω ∂P, ∀ h, Z' ω h ≤ Z' ω (hl ω)) ∧
      WeakConv μ hn l (P.map hl) :=
  exists_weakConv_argmax_of_eventually (fun K hK => Eventually.of_forall (hZK K hK)) hZK' hZK'm
    hconv hcont huniq hntight
    (ArgmaxLimits.tendsto_measure_exists_lt_of_dominated ha hcomp hdom hnear)

/-- **Theorem 3.2.2 for a process plus a deterministic drift, with the maximizer constructed**:
`ArgmaxLimits.weakConv_argmax_add_drift_of_uniform` without the maximizer `ĥ` as an input, under
almost sure continuity of `G' + q'` and at most one point of maximum almost surely
(`exists_weakConv_argmax_of_eventually`). -/
theorem exists_weakConv_argmax_add_drift_of_uniform [l.NeBot] {T : Type*} [TopologicalSpace T]
    [SecondCountableTopology T] [SigmaCompactSpace T] [MeasurableSpace T] [BorelSpace T]
    {G : ∀ i, Ω i → T → ℝ} {GK : ∀ K : Set T, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set T, IsCompact K → ∀ i ω (t : K), GK K i ω t = G i ω t)
    {G' : Ω' → T → ℝ} {GK' : ∀ K : Set T, Ω' → LInf K}
    (hGK' : ∀ K : Set T, IsCompact K → ∀ ω (t : K), GK' K ω t = G' ω t)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {q : ι → T → ℝ} {q' : T → ℝ}
    (hq'b : ∀ K : Set T, IsCompact K → BddAbove (range fun t : K => ‖q' t‖))
    (hq : ∀ K : Set T, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ t ∈ K, |q i t - q' t| ≤ ε)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => G' ω t + q' t)
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ t, G' ω t + q' t ≤ G' ω x + q' x) →
      (∀ t, G' ω t + q' t ≤ G' ω y + q' y) → x = y)
    {sn : ∀ i, Ω i → T}
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | sn i ω ∉ K}) l ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ t,
      G i ω (sn i ω) + q i (sn i ω) + ε < G i ω t + q i t}) l (𝓝 0)) :
    ∃ sl : Ω' → T, Measurable sl ∧
      (∀ᵐ ω ∂P, ∀ t, G' ω t + q' t ≤ G' ω (sl ω) + q' (sl ω)) ∧
      WeakConv μ sn l (P.map sl) := by
  have hqb : ∀ K : Set T, IsCompact K → ∀ᶠ i in l, BddAbove (range fun t : K => ‖q i t‖) :=
    fun K hK => ArgmaxLimits.eventually_bddAbove_of_uniform (hq'b K hK) (hq K hK 1 one_pos)
  refine exists_weakConv_argmax_of_eventually (M := fun i ω t => G i ω t + q i t)
    (M' := fun ω t => G' ω t + q' t)
    (MK := fun K i ω => GK K i ω + CubeRoot.toLInf (fun t : K => q i t))
    (MK' := fun K ω => GK' K ω + CubeRoot.toLInf (fun t : K => q' t)) ?_ ?_ ?_ ?_ hcont huniq
    hntight hnear
  · intro K hK
    filter_upwards [hqb K hK] with i hi ω t
    rw [lp.coeFn_add, Pi.add_apply, hGK K hK, CubeRoot.toLInf_apply hi]
  · intro K hK ω t
    rw [lp.coeFn_add, Pi.add_apply, hGK' K hK, CubeRoot.toLInf_apply (hq'b K hK)]
  · intro K hK
    exact (continuous_id.add continuous_const).measurable.comp_aemeasurable (hGK'm K hK)
  · intro K hK
    set c' : LInf K := CubeRoot.toLInf fun t : K => q' t
    have hc : Continuous fun x : LInf K => x + c' := continuous_id.add continuous_const
    have h1 := (hconv K hK).map hc
    rw [AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable (hGK'm K hK)] at h1
    have : IsProbabilityMeasure (P.map ((fun x => x + c') ∘ GK' K)) :=
      (Measure.isProbabilityMeasure_map_iff
        (hc.measurable.comp_aemeasurable (hGK'm K hK))).2 inferInstance
    refine CubeRoot.weakConv_of_eventually_dist_le h1 fun δ hδ => ?_
    filter_upwards [hq K hK δ hδ, hqb K hK] with i hi hib ω
    rw [dist_eq_norm, add_sub_add_left_eq_sub]
    exact CubeRoot.norm_toLInf_sub_le hib (hq'b K hK) hδ.le fun t => hi t t.2

end Abstract

/-! ### Theorem 3.2.10 with the maximizer constructed -/

section Local

open ArgmaxLimits

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.2.10, general form, with the maximizer constructed** (pp. 400–401):
`ArgmaxLimits.weakConv_localCrit_argmax_add_drift` without `ĥ`, `hlm`, `hpath`, `hltight`.
If almost all paths of `G + q` are continuous with at most one point of maximum, there is a
measurable `ĥ`, almost surely the point of maximum of `G + q`, with `rₙ(θ̂ₙ − θₙ) ⇝ ĥ`. -/
theorem exists_weakConv_localCrit_argmax_add_drift [l.NeBot] [SecondCountableTopology E]
    [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θc : ι → E} (hθc : ∀ᶠ i in l, θc i ∈ Θ)
    {r a : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) (ha : ∀ᶠ i in l, 0 < a i)
    {M : ∀ i, Ω i → E → ℝ} {Mbar : ι → E → ℝ}
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (a i) (r i) (θc i) (M i ω - Mbar i) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ h ∈ K, |localCrit Θ (a i) (r i) (θc i) (Mbar i) h - q h| ≤ ε)
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θc i) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hcont : ∀ᵐ ω ∂P, Continuous fun h => G ω h + q h)
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ h, G ω h + q h ≤ G ω x + q x) →
      (∀ h, G ω h + q h ≤ G ω y + q y) → x = y) :
    ∃ hl : Ω' → E, Measurable hl ∧ (∀ᵐ ω ∂P, ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω)) ∧
      WeakConv μ (fun i ω => r i • (θn i ω - θc i)) l (P.map hl) := by
  refine exists_weakConv_argmax_add_drift_of_uniform
    (G := fun i ω => localCrit Θ (a i) (r i) (θc i) (M i ω - Mbar i))
    (q := fun i => localCrit Θ (a i) (r i) (θc i) (Mbar i)) (q' := q)
    hGK hGK' hGK'm hconv hq'b hq hcont huniq hntight fun ε hε => ?_
  have hsum : ∀ i ω t, localCrit Θ (a i) (r i) (θc i) (M i ω - Mbar i) t +
      localCrit Θ (a i) (r i) (θc i) (Mbar i) t = localCrit Θ (a i) (r i) (θc i) (M i ω) t :=
    fun i ω t => by rw [← localCrit_add, sub_add_cancel]
  simp only [hsum]
  exact tendsto_measure_exists_localCrit_lt hθc hr ha hθnΘ hnear ε hε

/-- **Rescaled M-estimators converge to the argmax of the limit, maximizer constructed**:
`ArgmaxLimits.weakConv_localCrit_argmax` without the inputs `hl`, `hlm`, `hpath`, `hltight`,
when almost all paths of the limit `Z` are continuous with at most one point of maximum. Extra
conditions: `E` second countable and σ-compact with its Borel σ-algebra, and `l.NeBot`. -/
theorem exists_weakConv_localCrit_argmax [l.NeBot] [SecondCountableTopology E]
    [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θc : ι → E} (hθc : ∀ᶠ i in l, θc i ∈ Θ)
    {r a : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) (ha : ∀ᶠ i in l, 0 < a i)
    {M : ∀ i, Ω i → E → ℝ} {ZK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hZK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      ZK K i ω h = localCrit Θ (a i) (r i) (θc i) (M i ω) h)
    {Z' : Ω' → E → ℝ} {ZK' : ∀ K : Set E, Ω' → LInf K}
    (hZK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), ZK' K ω h = Z' ω h)
    (hZK'm : ∀ K, IsCompact K → AEMeasurable (ZK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (ZK K) l (P.map (ZK' K)))
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θc i) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hcont : ∀ᵐ ω ∂P, Continuous (Z' ω))
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ h, Z' ω h ≤ Z' ω x) → (∀ h, Z' ω h ≤ Z' ω y) → x = y) :
    ∃ hl : Ω' → E, Measurable hl ∧ (∀ᵐ ω ∂P, ∀ h, Z' ω h ≤ Z' ω (hl ω)) ∧
      WeakConv μ (fun i ω => r i • (θn i ω - θc i)) l (P.map hl) :=
  exists_weakConv_argmax_of_eventually (fun K hK => Eventually.of_forall (hZK K hK)) hZK' hZK'm
    hconv hcont huniq hntight (tendsto_measure_exists_localCrit_lt hθc hr ha hθnΘ hnear)

/-- **Theorem 3.2.10 with the drift from an expansion of degree `β`, maximizer constructed**:
`ArgmaxLimits.weakConv_argmax_of_expansion` without the inputs `hl`, `hlm`, `hpath`,
`hltight`, when almost all paths of `G + q` are continuous with at most one point of maximum.
Extra conditions: `E` second countable and σ-compact with its Borel σ-algebra, and `l.NeBot`. -/
theorem exists_weakConv_argmax_of_expansion [l.NeBot] [SecondCountableTopology E]
    [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Mn : ∀ i, Ω i → E → ℝ} {M q : E → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hq : ∀ t : ℝ, 0 < t → ∀ h, q (t • h) = t ^ β * q h)
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - q k| ≤ η * ‖k‖ ^ β)
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (r i ^ β) (r i) θ0 (Mn i ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      Mn i ω (θn i ω) + ε / r i ^ β < Mn i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θ0) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hcont : ∀ᵐ ω ∂P, Continuous fun h => G ω h + q h)
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ h, G ω h + q h ≤ G ω x + q x) →
      (∀ h, G ω h + q h ≤ G ω y + q y) → x = y) :
    ∃ hl : Ω' → E, Measurable hl ∧ (∀ᵐ ω ∂P, ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω)) ∧
      WeakConv μ (fun i ω => r i • (θn i ω - θ0)) l (P.map hl) := by
  have hrpos : ∀ᶠ i in l, 0 < r i := hr.eventually_gt_atTop 0
  exact exists_weakConv_localCrit_argmax_add_drift (θc := fun _ => θ0) (Mbar := fun _ => M)
    (Eventually.of_forall fun _ => mem_of_mem_nhds hΘ) (hrpos.mono fun i hi => hi.ne')
    (hrpos.mono fun i hi => Real.rpow_pos_of_pos hi β) hGK hGK' hGK'm hconv hq'b
    (tendsto_localCrit_of_expansion hΘ hr hβ hq hexp) hθnΘ hnear hntight hcont huniq

/-- **Theorem 3.2.10** (p. 400) **in the book's quadratic form, maximizer constructed**:
`ArgmaxLimits.weakConv_argmax_of_quadExpansion` without the inputs `hl`, `hlm`, `hpath`,
`hltight`, for any limit `G` such that almost all paths of `h ↦ G(h) + ½ V h h` are continuous
with at most one point of maximum. Extra conditions: `E` second countable and σ-compact with its
Borel σ-algebra, and `l.NeBot`. -/
theorem exists_weakConv_argmax_of_quadExpansion [l.NeBot] [SecondCountableTopology E]
    [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Mn : ∀ i, Ω i → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (r i ^ 2) (r i) θ0 (Mn i ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      Mn i ω (θn i ω) + ε / r i ^ 2 < Mn i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θ0) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hcont : ∀ᵐ ω ∂P, Continuous fun h => G ω h + 1 / 2 * V h h)
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ h, G ω h + 1 / 2 * V h h ≤ G ω x + 1 / 2 * V x x) →
      (∀ h, G ω h + 1 / 2 * V h h ≤ G ω y + 1 / 2 * V y y) → x = y) :
    ∃ hl : Ω' → E, Measurable hl ∧
      (∀ᵐ ω ∂P, ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω)) ∧
      WeakConv μ (fun i ω => r i • (θn i ω - θ0)) l (P.map hl) := by
  have hrpos : ∀ᶠ i in l, 0 < r i := hr.eventually_gt_atTop 0
  refine exists_weakConv_localCrit_argmax_add_drift (θc := fun _ => θ0)
    (Mbar := fun _ => M) (q := fun h => 1 / 2 * V h h)
    (Eventually.of_forall fun _ => mem_of_mem_nhds hΘ) (hrpos.mono fun i hi => hi.ne')
    (hrpos.mono fun i hi => by positivity) hGK hGK' hGK'm hconv (fun K hK => ?_)
    (tendsto_localCrit_of_quadExpansion hΘ hr hexp) hθnΘ hnear hntight hcont huniq
  refine CubeRoot.bddAbove_quad_of_isCompact (c := 1 / 2 * ‖V‖) (q := fun h => 1 / 2 * V h h) hK
    fun h => ?_
  have := CubeRoot.abs_quad_le V h
  rwa [neg_mul, abs_neg] at this

end Local

/-! ### Theorem 3.2.10 with a rate, and the i.i.d. forms, maximizer constructed -/

section Rate

open ArgmaxLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Theorem 3.2.10 with the rate as input, maximizer constructed** (pp. 400–401):
`ArgmaxLimits.weakConv_argmax_of_rate_of_quadExpansion` without the inputs `hl`, `hlm`, `hpath`,
`hltight` (`exists_weakConv_argmax_of_quadExpansion` with tightness from the `O*_P(1)` rate of
Theorem 3.2.5), for any limit `G` such that almost all paths of `h ↦ G(h) + ½ V h h` are
continuous with at most one point of maximum. Extra condition: the Borel σ-algebra on `E` (in
place of an opens-measurable one); a proper space is second countable and σ-compact. -/
theorem exists_weakConv_argmax_of_rate_of_quadExpansion [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Mn : ∀ n, Ω n → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ n, Ω n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω (h : K),
      GK K n ω h = localCrit Θ (r n ^ 2) (r n) θ0 (Mn n ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) atTop (P.map (GK' K)))
    {θn : ∀ n, Ω n → E} (hθnΘ : ∀ᶠ n in atTop, ∀ ω, θn n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      Mn n ω (θn n ω) + ε / r n ^ 2 < Mn n ω θ}) atTop (𝓝 0))
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => r n * ‖θn n ω - θ0‖)
    (hcont : ∀ᵐ ω ∂P, Continuous fun h => G ω h + 1 / 2 * V h h)
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ h, G ω h + 1 / 2 * V h h ≤ G ω x + 1 / 2 * V x x) →
      (∀ h, G ω h + 1 / 2 * V h h ≤ G ω y + 1 / 2 * V y y) → x = y) :
    ∃ hl : Ω' → E, Measurable hl ∧
      (∀ᵐ ω ∂P, ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω)) ∧
      WeakConv μ (fun n ω => r n • (θn n ω - θ0)) atTop (P.map hl) :=
  exists_weakConv_argmax_of_quadExpansion hΘ hr hexp hGK hGK' hGK'm hconv hθnΘ
    hnear (tight_smul_sub_of_boundedOuterProb (hr.eventually_ge_atTop 0) hrate) hcont huniq

/-- **The cube-root case, maximizer constructed** (Example 3.2.13, pp. 402–403):
`ArgmaxLimits.weakConv_cubeRoot_argmax` without the inputs `hl`, `hlm`, `hpath`, `hltight`, for
any limit `G` such that almost all paths of `h ↦ G(h) + ½ V h h` are continuous with at most one
point of maximum. Extra condition: the Borel σ-algebra on `E`. -/
theorem exists_weakConv_cubeRoot_argmax [ProperSpace E] [MeasurableSpace E]
    [BorelSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0)
    {Mn : ∀ n, Ω n → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ n, Ω n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω (h : K), GK K n ω h =
      localCrit Θ (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ((n : ℝ) ^ (1 / 3 : ℝ)) θ0 (Mn n ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) atTop (P.map (GK' K)))
    {θn : ∀ n, Ω n → E} (hθnΘ : ∀ᶠ n in atTop, ∀ ω, θn n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ n {ω | ∃ θ ∈ Θ,
      Mn n ω (θn n ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < Mn n ω θ}) atTop (𝓝 0))
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θn n ω - θ0‖)
    (hcont : ∀ᵐ ω ∂P, Continuous fun h => G ω h + 1 / 2 * V h h)
    (huniq : ∀ᵐ ω ∂P, ∀ x y, (∀ h, G ω h + 1 / 2 * V h h ≤ G ω x + 1 / 2 * V x x) →
      (∀ h, G ω h + 1 / 2 * V h h ≤ G ω y + 1 / 2 * V y y) → x = y) :
    ∃ hl : Ω' → E, Measurable hl ∧
      (∀ᵐ ω ∂P, ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω)) ∧
      WeakConv μ (fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) • (θn n ω - θ0)) atTop (P.map hl) :=
  exists_weakConv_argmax_of_rate_of_quadExpansion hΘ
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
    hexp hGK hGK' hGK'm
    hconv hθnΘ hnear hrate hcont huniq

end Rate

section Localized

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.2.10 (i.i.d., uniform entropy), maximizer constructed** (pp. 400–401):
`weakConv_localCrit_argmax_of_changingClass` without the inputs `hl`, `hlm`, `hpath`,
`hltight`, when almost all paths of `G + q` are continuous with at most one point of maximum.
Extra conditions: `E` second countable and σ-compact with its Borel σ-algebra (in place of an
opens-measurable one). -/
theorem exists_weakConv_localCrit_argmax_of_changingClass
    [SecondCountableTopology E] [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E} {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    (hθc : ∀ᶠ n in atTop, θc n ∈ Θ) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hcond : ∀ K : Set E, IsCompact K →
      ChangingClassUniformEntropy P (localCritClass Θ a r θc m K)) {Kc : E → E → ℝ}
    (hcov : ∀ K : Set E, IsCompact K → ∀ s t : K, Tendsto (fun n =>
      ∫ z, (localCritClass Θ a r θc m K n s z - ∫ z', localCritClass Θ a r θc m K n s z' ∂P) *
        (localCritClass Θ a r θc m K n t z - ∫ z', localCritClass Θ a r θc m K n t z' ∂P) ∂P)
      atTop (𝓝 (Kc s t)))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (h : K), GK K n x h =
      ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hGK'tight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (GK' K) C)
    (hGK'marg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (GK' K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ h ∈ K, |ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        (fun θ => ∫ z, m θ z ∂P) h - q h| ≤ ε)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / a n <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n => Measure.pi (fun _ : Fin n => P)
        {x | r n • (θn n x - θc n) ∉ K}) atTop ≤ ENNReal.ofReal ε)
    (hcont : ∀ᵐ ω ∂P', Continuous fun h => G ω h + q h)
    (huniq : ∀ᵐ ω ∂P', ∀ x y, (∀ h, G ω h + q h ≤ G ω x + q x) →
      (∀ h, G ω h + q h ≤ G ω y + q y) → x = y) :
    ∃ hl : Ω' → E, Measurable hl ∧ (∀ᵐ ω ∂P', ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θc n))
        atTop (P'.map hl) :=
  exists_weakConv_localCrit_argmax_add_drift (Ω := fun n => Fin n → 𝒳)
    (μ := fun n => Measure.pi fun _ : Fin n => P) hθc hr ha
    (M := fun n x θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) (Mbar := fun _ θ => ∫ z, m θ z ∂P)
    hGK hGK' hGK'm
    (fun K hK => weakConv_localCrit_of_changingClass P hmint hK (hcond K hK)
      (Kc := fun s t => Kc s t) (hcov K hK) (hGK K hK) (hGK'm K hK) (hGK'tight K hK)
      (hGK'marg K hK))
    hq'b hq hθnΘ hnear hntight hcont huniq

/-- **Theorem 3.2.10 (i.i.d., bracketing), maximizer constructed** (pp. 400–401):
`weakConv_localCrit_argmax_of_changingClassBracketing` without the inputs `hl`, `hlm`, `hpath`,
`hltight`, when almost all paths of `G + q` are continuous with at most one point of maximum.
Extra conditions: `E` second countable and σ-compact with its Borel σ-algebra (in place of an
opens-measurable one). -/
theorem exists_weakConv_localCrit_argmax_of_changingClassBracketing
    [SecondCountableTopology E] [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E} {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    (hθc : ∀ᶠ n in atTop, θc n ∈ Θ) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hcond : ∀ K : Set E, IsCompact K →
      ChangingClassBracketing P (localCritClass Θ a r θc m K)) {Kc : E → E → ℝ}
    (hcov : ∀ K : Set E, IsCompact K → ∀ s t : K, Tendsto (fun n =>
      ∫ z, (localCritClass Θ a r θc m K n s z - ∫ z', localCritClass Θ a r θc m K n s z' ∂P) *
        (localCritClass Θ a r θc m K n t z - ∫ z', localCritClass Θ a r θc m K n t z' ∂P) ∂P)
      atTop (𝓝 (Kc s t)))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (h : K), GK K n x h =
      ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hGK'tight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (GK' K) C)
    (hGK'marg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (GK' K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ h ∈ K, |ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        (fun θ => ∫ z, m θ z ∂P) h - q h| ≤ ε)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / a n <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n => Measure.pi (fun _ : Fin n => P)
        {x | r n • (θn n x - θc n) ∉ K}) atTop ≤ ENNReal.ofReal ε)
    (hcont : ∀ᵐ ω ∂P', Continuous fun h => G ω h + q h)
    (huniq : ∀ᵐ ω ∂P', ∀ x y, (∀ h, G ω h + q h ≤ G ω x + q x) →
      (∀ h, G ω h + q h ≤ G ω y + q y) → x = y) :
    ∃ hl : Ω' → E, Measurable hl ∧ (∀ᵐ ω ∂P', ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θc n))
        atTop (P'.map hl) :=
  exists_weakConv_localCrit_argmax_add_drift (Ω := fun n => Fin n → 𝒳)
    (μ := fun n => Measure.pi fun _ : Fin n => P) hθc hr ha
    (M := fun n x θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) (Mbar := fun _ θ => ∫ z, m θ z ∂P)
    hGK hGK' hGK'm
    (fun K hK => weakConv_localCrit_of_changingClassBracketing P hmint hK (hcond K hK)
      (Kc := fun s t => Kc s t) (hcov K hK) (hGK K hK) (hGK'm K hK) (hGK'tight K hK)
      (hGK'marg K hK))
    hq'b hq hθnΘ hnear hntight hcont huniq

end Localized

/-! ### Gaussian limits: Theorem 3.2.10 with no assumption on the maximizer -/

section Gaussian

open ArgmaxLimits

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.2.10, general form, Gaussian limit, maximizer constructed** (pp. 400–401):
`ArgmaxGaussian.weakConv_localCrit_argmax_add_drift_of_gaussian'` without the inputs `hl`,
`hlm`, `hmax`, `hltight`. For a Gaussian `G` with `G + q` almost surely continuous and
`var(G(g) − G(h)) ≠ 0` for `g ≠ h`, there is a measurable `ĥ`, almost surely a point of maximum
of `G + q` (a.s. unique by Proposition A.2.25), with `rₙ(θ̂ₙ − θₙ) ⇝ ĥ`. Extra conditions:
`l.NeBot`, `[SigmaCompactSpace E]`, and `[BorelSpace E]` in place of `OpensMeasurableSpace`. -/
theorem exists_weakConv_localCrit_argmax_add_drift_of_gaussian [l.NeBot]
    [SecondCountableTopology E] [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θc : ι → E} (hθc : ∀ᶠ i in l, θc i ∈ Θ)
    {r a : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) (ha : ∀ᶠ i in l, 0 < a i)
    {M : ∀ i, Ω i → E → ℝ} {Mbar : ι → E → ℝ}
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (a i) (r i) (θc i) (M i ω - Mbar i) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ h ∈ K, |localCrit Θ (a i) (r i) (θc i) (Mbar i) h - q h| ≤ ε)
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      M i ω (θn i ω) + ε / a i < M i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θc i) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun h => G ω h + q h)
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P] ≠ 0) :
    ∃ hl : Ω' → E, Measurable hl ∧ (∀ᵐ ω ∂P, ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω)) ∧
      WeakConv μ (fun i ω => r i • (θn i ω - θc i)) l (P.map hl) :=
  exists_weakConv_localCrit_argmax_add_drift hθc hr ha hGK hGK' hGK'm hconv hq'b hq hθnΘ hnear
    hntight hcont (GaussianArgmax.ae_eq_of_isMax_add' (X := fun h ω => G ω h) hG q hcont hGvar)

/-- **Theorem 3.2.10** (pp. 400–401) **in the book's quadratic form, maximizer constructed**:
`ArgmaxGaussian.weakConv_argmax_of_quadExpansion_of_gaussian'` without the inputs `hl`, `hlm`,
`hmax`, `hltight`. With `θ₀` interior to `Θ`, `rₙ → ∞`, the two-term expansion
`M(θ₀ + k) = M(θ₀) + ½ V k k + o(‖k‖²)`, a Gaussian limit `G` of the centred localized criterion
with almost surely continuous paths and `var(G(g) − G(h)) ≠ 0` for `g ≠ h`, tightness of
`rₙ(θ̂ₙ − θ₀)` and near maximization: there is a measurable `ĥ`, almost surely a point of
maximum of `h ↦ G(h) + ½ V h h` (a.s. unique by Proposition A.2.25), and `rₙ(θ̂ₙ − θ₀) ⇝ ĥ`.
Extra conditions: `l.NeBot`, `[SigmaCompactSpace E]`, and `[BorelSpace E]` in place of
`OpensMeasurableSpace`. -/
theorem exists_weakConv_argmax_of_quadExpansion_of_gaussian [l.NeBot]
    [SecondCountableTopology E] [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ι → ℝ} (hr : Tendsto r l atTop)
    {Mn : ∀ i, Ω i → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ i, Ω i → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ i ω (h : K),
      GK K i ω h = localCrit Θ (r i ^ 2) (r i) θ0 (Mn i ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) l (P.map (GK' K)))
    {θn : ∀ i, Ω i → E} (hθnΘ : ∀ᶠ i in l, ∀ ω, θn i ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ∃ θ ∈ Θ,
      Mn i ω (θn i ω) + ε / r i ^ 2 < Mn i ω θ}) l (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun i => μ i {ω | r i • (θn i ω - θ0) ∉ K}) l ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P)
    (hGcont : ∀ᵐ ω ∂P, Continuous (G ω))
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P] ≠ 0) :
    ∃ hl : Ω' → E, Measurable hl ∧
      (∀ᵐ ω ∂P, ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω)) ∧
      WeakConv μ (fun i ω => r i • (θn i ω - θ0)) l (P.map hl) := by
  have hrpos : ∀ᶠ i in l, 0 < r i := hr.eventually_gt_atTop 0
  refine exists_weakConv_localCrit_argmax_add_drift_of_gaussian (θc := fun _ => θ0)
    (Mbar := fun _ => M) (q := fun h => 1 / 2 * V h h)
    (Eventually.of_forall fun _ => mem_of_mem_nhds hΘ) (hrpos.mono fun i hi => hi.ne')
    (hrpos.mono fun i hi => by positivity) hGK hGK' hGK'm hconv (fun K hK => ?_)
    (tendsto_localCrit_of_quadExpansion hΘ hr hexp) hθnΘ hnear hntight hG
    (hGcont.mono fun _ hω => hω.add (ArgmaxGaussian.continuous_half_quad V)) hGvar
  refine CubeRoot.bddAbove_quad_of_isCompact (c := 1 / 2 * ‖V‖) (q := fun h => 1 / 2 * V h h) hK
    fun h => ?_
  have := CubeRoot.abs_quad_le V h
  rwa [neg_mul, abs_neg] at this

end Gaussian

section GaussianRate

open ArgmaxLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Theorem 3.2.10 with the rate as input, Gaussian limit, maximizer constructed**
(pp. 400–401): as `exists_weakConv_argmax_of_quadExpansion_of_gaussian` in a proper space, with
tightness of `rₙ(θ̂ₙ − θ₀)` replaced by the conclusion `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)` of
Theorem 3.2.5. Extra condition: `[BorelSpace E]` in place of `OpensMeasurableSpace` (a proper
space is second countable and σ-compact). -/
theorem exists_weakConv_argmax_of_rate_of_quadExpansion_of_gaussian [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Mn : ∀ n, Ω n → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ n, Ω n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω (h : K),
      GK K n ω h = localCrit Θ (r n ^ 2) (r n) θ0 (Mn n ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) atTop (P.map (GK' K)))
    {θn : ∀ n, Ω n → E} (hθnΘ : ∀ᶠ n in atTop, ∀ ω, θn n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      Mn n ω (θn n ω) + ε / r n ^ 2 < Mn n ω θ}) atTop (𝓝 0))
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => r n * ‖θn n ω - θ0‖)
    (hG : IsGaussianProcess (fun h ω => G ω h) P)
    (hGcont : ∀ᵐ ω ∂P, Continuous (G ω))
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P] ≠ 0) :
    ∃ hl : Ω' → E, Measurable hl ∧
      (∀ᵐ ω ∂P, ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω)) ∧
      WeakConv μ (fun n ω => r n • (θn n ω - θ0)) atTop (P.map hl) :=
  exists_weakConv_argmax_of_quadExpansion_of_gaussian hΘ hr hexp hGK hGK' hGK'm hconv hθnΘ
    hnear (tight_smul_sub_of_boundedOuterProb (hr.eventually_ge_atTop 0) hrate) hG hGcont hGvar

/-- **The cube-root case, Gaussian limit, maximizer constructed** (Example 3.2.13,
pp. 402–403): `ArgmaxGaussian.weakConv_cubeRoot_argmax_of_gaussian'` without the inputs `hl`,
`hlm`, `hmax`, `hltight`: `n^{1/3}(θ̂ₙ − θ₀) ⇝ ĥ` for a measurable `ĥ` that is almost surely a
point of maximum of `h ↦ G(h) + ½ V h h` (a.s. unique by Proposition A.2.25). Extra condition:
`[BorelSpace E]` in place of `OpensMeasurableSpace`. -/
theorem exists_weakConv_cubeRoot_argmax_of_gaussian [ProperSpace E] [MeasurableSpace E]
    [BorelSpace E]
    {Θ : Set E} {θ0 : E} (hΘ : Θ ∈ 𝓝 θ0)
    {Mn : ∀ n, Ω n → E → ℝ} {M : E → ℝ} {V : E →L[ℝ] E →L[ℝ] ℝ}
    (hexp : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ k : E, ‖k‖ < δ →
      |M (θ0 + k) - M θ0 - 1 / 2 * V k k| ≤ η * ‖k‖ ^ 2)
    {GK : ∀ K : Set E, ∀ n, Ω n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω (h : K), GK K n ω h =
      localCrit Θ (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) ((n : ℝ) ^ (1 / 3 : ℝ)) θ0 (Mn n ω - M) h)
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K → WeakConv μ (GK K) atTop (P.map (GK' K)))
    {θn : ∀ n, Ω n → E} (hθnΘ : ∀ᶠ n in atTop, ∀ ω, θn n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ n {ω | ∃ θ ∈ Θ,
      Mn n ω (θn n ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < Mn n ω θ}) atTop (𝓝 0))
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θn n ω - θ0‖)
    (hG : IsGaussianProcess (fun h ω => G ω h) P)
    (hGcont : ∀ᵐ ω ∂P, Continuous (G ω))
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P] ≠ 0) :
    ∃ hl : Ω' → E, Measurable hl ∧
      (∀ᵐ ω ∂P, ∀ h, G ω h + 1 / 2 * V h h ≤ G ω (hl ω) + 1 / 2 * V (hl ω) (hl ω)) ∧
      WeakConv μ (fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) • (θn n ω - θ0)) atTop (P.map hl) :=
  exists_weakConv_argmax_of_rate_of_quadExpansion_of_gaussian hΘ
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
    hexp hGK hGK' hGK'm
    hconv hθnΘ hnear hrate hG hGcont hGvar

end GaussianRate

section GaussianLocalized

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.2.10 (i.i.d., uniform entropy), Gaussian limit, maximizer constructed**
(pp. 400–401): `ArgmaxGaussian.weakConv_localCrit_argmax_of_changingClass_of_gaussian'` without
the inputs `hl`, `hlm`, `hmax`, `hltight`; the resulting `ĥ` is almost surely a point of
maximum of `G + q` (a.s. unique by Proposition A.2.25). The convergence of the localized
criterion comes from Theorem 2.11.24 (`weakConv_localCrit_of_changingClass`). Extra conditions:
`[SigmaCompactSpace E]`, and `[BorelSpace E]` in place of `OpensMeasurableSpace`. -/
theorem exists_weakConv_localCrit_argmax_of_changingClass_of_gaussian
    [SecondCountableTopology E] [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E} {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    (hθc : ∀ᶠ n in atTop, θc n ∈ Θ) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hcond : ∀ K : Set E, IsCompact K →
      ChangingClassUniformEntropy P (localCritClass Θ a r θc m K)) {Kc : E → E → ℝ}
    (hcov : ∀ K : Set E, IsCompact K → ∀ s t : K, Tendsto (fun n =>
      ∫ z, (localCritClass Θ a r θc m K n s z - ∫ z', localCritClass Θ a r θc m K n s z' ∂P) *
        (localCritClass Θ a r θc m K n t z - ∫ z', localCritClass Θ a r θc m K n t z' ∂P) ∂P)
      atTop (𝓝 (Kc s t)))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (h : K), GK K n x h =
      ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hGK'tight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (GK' K) C)
    (hGK'marg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (GK' K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ h ∈ K, |ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        (fun θ => ∫ z, m θ z ∂P) h - q h| ≤ ε)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / a n <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n => Measure.pi (fun _ : Fin n => P)
        {x | r n • (θn n x - θc n) ∉ K}) atTop ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hcont : ∀ᵐ ω ∂P', Continuous fun h => G ω h + q h)
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0) :
    ∃ hl : Ω' → E, Measurable hl ∧ (∀ᵐ ω ∂P', ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θc n))
        atTop (P'.map hl) :=
  exists_weakConv_localCrit_argmax_add_drift_of_gaussian (Ω := fun n => Fin n → 𝒳)
    (μ := fun n => Measure.pi fun _ : Fin n => P) hθc hr ha
    (M := fun n x θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) (Mbar := fun _ θ => ∫ z, m θ z ∂P)
    hGK hGK' hGK'm
    (fun K hK => weakConv_localCrit_of_changingClass P hmint hK (hcond K hK)
      (Kc := fun s t => Kc s t) (hcov K hK) (hGK K hK) (hGK'm K hK) (hGK'tight K hK)
      (hGK'marg K hK))
    hq'b hq hθnΘ hnear hntight hG hcont hGvar

/-- **Theorem 3.2.10 (i.i.d., bracketing), Gaussian limit, maximizer constructed**
(pp. 400–401): `weakConv_localCrit_argmax_of_changingClassBracketing` with the inputs `hl`,
`hlm`, `hpath`, `hltight` replaced by Gaussianity of `G`, almost sure continuity of `G + q` and
`var(G(g) − G(h)) ≠ 0` for `g ≠ h`; the resulting `ĥ` is almost surely a point of maximum of
`G + q` (a.s. unique by Proposition A.2.25). The convergence of the localized criterion comes
from Theorem 2.11.25 (`weakConv_localCrit_of_changingClassBracketing`). Extra conditions:
`[SigmaCompactSpace E]`, and `[BorelSpace E]` in place of `OpensMeasurableSpace`. -/
theorem exists_weakConv_localCrit_argmax_of_changingClassBracketing_of_gaussian
    [SecondCountableTopology E] [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E} {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    (hθc : ∀ᶠ n in atTop, θc n ∈ Θ) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hcond : ∀ K : Set E, IsCompact K →
      ChangingClassBracketing P (localCritClass Θ a r θc m K)) {Kc : E → E → ℝ}
    (hcov : ∀ K : Set E, IsCompact K → ∀ s t : K, Tendsto (fun n =>
      ∫ z, (localCritClass Θ a r θc m K n s z - ∫ z', localCritClass Θ a r θc m K n s z' ∂P) *
        (localCritClass Θ a r θc m K n t z - ∫ z', localCritClass Θ a r θc m K n t z' ∂P) ∂P)
      atTop (𝓝 (Kc s t)))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (h : K), GK K n x h =
      ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hGK'tight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (GK' K) C)
    (hGK'marg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (GK' K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ h ∈ K, |ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        (fun θ => ∫ z, m θ z ∂P) h - q h| ≤ ε)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / a n <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n => Measure.pi (fun _ : Fin n => P)
        {x | r n • (θn n x - θc n) ∉ K}) atTop ≤ ENNReal.ofReal ε)
    (hG : IsGaussianProcess (fun h ω => G ω h) P')
    (hcont : ∀ᵐ ω ∂P', Continuous fun h => G ω h + q h)
    (hGvar : ∀ g h, g ≠ h → Var[fun ω => G ω g - G ω h; P'] ≠ 0) :
    ∃ hl : Ω' → E, Measurable hl ∧ (∀ᵐ ω ∂P', ∀ h, G ω h + q h ≤ G ω (hl ω) + q (hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θc n))
        atTop (P'.map hl) :=
  exists_weakConv_localCrit_argmax_add_drift_of_gaussian (Ω := fun n => Fin n → 𝒳)
    (μ := fun n => Measure.pi fun _ : Fin n => P) hθc hr ha
    (M := fun n x θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) (Mbar := fun _ θ => ∫ z, m θ z ∂P)
    hGK hGK' hGK'm
    (fun K hK => weakConv_localCrit_of_changingClassBracketing P hmint hK (hcond K hK)
      (Kc := fun s t => Kc s t) (hcov K hK) (hGK K hK) (hGK'm K hK) (hGK'tight K hK)
      (hGK'marg K hK))
    hq'b hq hθnΘ hnear hntight hG hcont hGvar

end GaussianLocalized

end ArgmaxMaximizer

end EmpiricalProcess
