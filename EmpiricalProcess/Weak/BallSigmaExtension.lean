/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.SkorokhodSpace
import EmpiricalProcess.Weak.WeakConvergence
import EmpiricalProcess.Outer.Signed
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-!
# The ball σ-field, continued: Problems 1.7.3, 1.7.4 (iv) and 1.7.5

van der Vaart and Wellner (2023), §1.7, Problems and Complements 3, 4 (iv) and 5 (pp. 47–48).

## Main declarations

* `exists_not_measurableSet_of_continuum_lt`, `exists_not_measurableSet_Icc`: a countably
  generated σ-field on a set of cardinality `𝔠` misses some subsets; `[a, b]` (`a < b`) has a
  non-Borel subset.
* `indicatorProcess`: `ω ↦ 1_{[ω, b]}`, a map `[a, b] → D[a, b]`;
  `measurable_indicatorProcess_ballSigma_and_not_borel`: **Problem 1.7.3** (ball measurable, not
  Borel measurable), with `measurableSet_of_measurable_indicatorProcess_borel` the book's hint.
* `measurableSet_ballSigma_isOpen_inter`, `measurableSet_ballSigma_inter_of_borel`: traces of
  Borel sets on a separable ball measurable set are ball measurable;
  `existsUnique_borel_extension`: **Problem 1.7.4 (iv)**.
* `IsCompletelyRegularPoint`: completely regular points (p. 48);
  `isCompletelyRegularPoint_ballSigma`: every point is completely regular for the ball σ-field;
  `measurable_borel_of_isCompletelyRegularPoint`: **Problem 1.7.5, first claim**;
  `weakConv_of_isCompletelyRegularPoint`: **Problem 1.7.5, second claim**;
  `measurable_borel_of_measurable_ballSigma`, `weakConv_of_measurable_ballSigma`: the ball
  σ-field instances (the last sentence of Problem 1.7.5).

## Conventions and deviations

* `D[a, b]` is `cadlagLInf (Icc a b)` (`EmpiricalProcess.Weak.SkorokhodSpace`) with the uniform
  metric; the book's Problem 1.7.3 has `[0, 1]`, here any `[a, b]` with `a < b`. The book reduces
  non-Borel measurability to "not every subset of `[0, 1]` is a Borel set"; that fact is proved
  here by counting Borel sets (Mathlib's `MeasurableSpace.cardinal_measurableSet_le_continuum`).
* Problem 1.7.4 (iv) is proved for any measure on the ball σ-field of a pseudometric space that
  vanishes off a separable set (the book: a separable probability measure).
* In Problem 1.7.5 the test functions of the second claim are only the bounded ones, a
  strengthening (convergence is required for fewer test functions); "takes all its values in
  a separable set `S`" is `∀ ω, X ω ∈ S`. Problem 1.7.5 is attributed in the book to
  Pollard (1984), p. 88, Exercises 14–16; it is proved here, not assumed.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction Cardinal

/-! ### A countably generated σ-field misses some sets -/

/-- A countably generated σ-field on a type `α` with `𝔠 < 2^#α` does not contain every subset
(it has at most `𝔠` members). For `α = [a, b]` with `a < b` and its Borel σ-field this gives a
non-Borel subset. -/
theorem exists_not_measurableSet_of_continuum_lt {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] (h : 𝔠 < 2 ^ #α) : ∃ s : Set α, ¬MeasurableSet s := by
  by_contra hall
  push Not at hall
  obtain ⟨g, hgc, hg⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := α)
  have hle : #{t : Set α | MeasurableSet t} ≤ 𝔠 := by
    have := MeasurableSpace.cardinal_measurableSet_le_continuum (s := g)
      (hgc.le_aleph0.trans Cardinal.aleph0_le_continuum)
    rwa [← hg] at this
  have huniv : {t : Set α | MeasurableSet t} = univ := eq_univ_of_forall hall
  rw [huniv, Cardinal.mk_univ, Cardinal.mk_set] at hle
  exact absurd h (not_lt.2 hle)

/-- **`[a, b]` has non-Borel subsets** for `a < b`. -/
theorem exists_not_measurableSet_Icc {a b : ℝ} (hab : a < b) :
    ∃ s : Set (Icc a b), ¬MeasurableSet s :=
  exists_not_measurableSet_of_continuum_lt (by
    rw [Cardinal.mk_Icc_real hab]; exact Cardinal.cantor 𝔠)

/-! ### Problem 1.7.3 -/

section Problem173

variable {a b : ℝ}

/-- The process `X(ω) = 1_{[ω, b]}` of Problem 1.7.3 (p. 47), as a map `[a, b] → D[a, b]`: the
empirical distribution function of the single observation `ω`, `t ↦ 1{ω ≤ t}`. -/
noncomputable def indicatorProcess (ω : Icc a b) : cadlagLInf (Icc a b) :=
  ⟨cadlagToLInf (isCadlag_indicator_Ici ω (1 : ℝ)), cadlagToLInf_mem _⟩

theorem indicatorProcess_apply (ω t : Icc a b) :
    ((indicatorProcess ω : cadlagLInf (Icc a b)) : LInf (Icc a b)) t =
      if ω ≤ t then 1 else 0 := by
  simp only [indicatorProcess, coe_cadlagToLInf, indicator_apply, mem_Ici]

/-- Distinct points give paths at uniform distance at least `1`. -/
theorem one_le_dist_indicatorProcess {ω s : Icc a b} (h : ω ≠ s) :
    1 ≤ dist (indicatorProcess ω) (indicatorProcess s) := by
  rw [Subtype.dist_eq, dist_eq_norm]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have := abs_apply_sub_le ((indicatorProcess ω : cadlagLInf (Icc a b)) : LInf (Icc a b))
      (indicatorProcess s) ω
    simpa [indicatorProcess_apply, not_le.2 hlt] using this
  · have := abs_apply_sub_le ((indicatorProcess ω : cadlagLInf (Icc a b)) : LInf (Icc a b))
      (indicatorProcess s) s
    simpa [indicatorProcess_apply, not_le.2 hlt] using this

/-- **Problem 1.7.3, first half** (p. 47): `X(ω) = 1_{[ω, b]}` is ball measurable as a map from
`[a, b]` with its Borel σ-field into `D[a, b]` with the uniform metric (its coordinates
`ω ↦ 1{ω ≤ t}` are measurable, and the ball σ-field is generated by the coordinates,
Problem 1.7.2). The book: `[0, 1]`. -/
theorem measurable_indicatorProcess_ballSigma :
    Measurable[_, ballSigma (cadlagLInf (Icc a b))] (indicatorProcess (a := a) (b := b)) := by
  refine measurable_iff_comap_le.2 ?_
  rw [ballSigma_cadlagLInf_Icc, MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have : ((fun z : cadlagLInf (Icc a b) => (z : LInf (Icc a b)) t) ∘ indicatorProcess) =
      {ω : Icc a b | ω ≤ t}.indicator fun _ => (1 : ℝ) := by
    ext ω
    simp only [Function.comp_apply, indicatorProcess_apply, indicator_apply, mem_ofPred_eq]
  rw [this]
  exact measurable_const.indicator (measurableSet_le measurable_id measurable_const)

/-- **Problem 1.7.3, the key step** (p. 47; the book's hint): if `X(ω) = 1_{[ω, b]}` were Borel
measurable into `D[a, b]`, every subset `S` of `[a, b]` would be Borel, since `S` is the
preimage of the open set `⋃_{s ∈ S} B(1_{[s, b]}, 1/2)`. -/
theorem measurableSet_of_measurable_indicatorProcess_borel
    (hm : Measurable[_, borel (cadlagLInf (Icc a b))] (indicatorProcess (a := a) (b := b)))
    (S : Set (Icc a b)) : MeasurableSet S := by
  set G : Set (cadlagLInf (Icc a b)) := ⋃ s ∈ S, ball (indicatorProcess s) (1 / 2)
  have hG : MeasurableSet[borel (cadlagLInf (Icc a b))] G :=
    MeasurableSpace.measurableSet_generateFrom
      (show IsOpen G from isOpen_biUnion fun s _ => isOpen_ball)
  have hpre : indicatorProcess ⁻¹' G = S := by
    ext ω
    simp only [G, mem_preimage, mem_iUnion₂, mem_ball, exists_prop]
    constructor
    · rintro ⟨s, hs, hd⟩
      by_contra hω
      have hne : ω ≠ s := fun h => hω (h ▸ hs)
      linarith [one_le_dist_indicatorProcess hne]
    · intro hω
      exact ⟨ω, hω, by rw [dist_self]; norm_num⟩
  rw [← hpre]
  exact hm hG

/-- **Problem 1.7.3** (p. 47): for `a < b`, `X(ω) = 1_{[ω, b]}`, as a map from `[a, b]` with
its Borel σ-field into `D[a, b]` with the uniform metric, is ball measurable but not Borel
measurable. The book: `[0, 1]`; it reduces the second claim to the existence of a non-Borel
subset of `[0, 1]`, which is proved here by counting (a countably generated σ-field has at most
`𝔠` members, `exists_not_measurableSet_Icc`). -/
theorem measurable_indicatorProcess_ballSigma_and_not_borel (hab : a < b) :
    Measurable[_, ballSigma (cadlagLInf (Icc a b))] (indicatorProcess (a := a) (b := b)) ∧
      ¬Measurable[_, borel (cadlagLInf (Icc a b))] (indicatorProcess (a := a) (b := b)) := by
  refine ⟨measurable_indicatorProcess_ballSigma, fun hm => ?_⟩
  obtain ⟨S, hS⟩ := exists_not_measurableSet_Icc hab
  exact hS (measurableSet_of_measurable_indicatorProcess_borel hm S)

end Problem173

/-! ### Problem 1.7.4 (iv) -/

section Problem174

variable {D : Type*} [PseudoMetricSpace D]

/-- The trace of an open set on a separable ball measurable set `D₀` is ball measurable: it is a
countable union of traces of balls centered in a countable dense subset of `D₀`. -/
theorem measurableSet_ballSigma_isOpen_inter {D₀ : Set D} (hsep : TopologicalSpace.IsSeparable D₀)
    (hD₀ : MeasurableSet[ballSigma D] D₀) {G : Set D} (hG : IsOpen G) :
    MeasurableSet[ballSigma D] (G ∩ D₀) := by
  obtain ⟨T, hTD, hTc, hTd⟩ := hsep.exists_countable_dense_subset
  set A : Set (D × ℚ) := (T ×ˢ Set.univ) ∩ {p | ball p.1 p.2 ⊆ G}
  have hAc : A.Countable := (hTc.prod countable_univ).mono inter_subset_left
  have heq : G ∩ D₀ = ⋃ p ∈ A, ball p.1 p.2 ∩ D₀ := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, exists_prop, A, mem_prod, mem_univ, and_true,
      mem_ofPred_eq]
    constructor
    · rintro ⟨hxG, hxD⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG x hxG
      obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (half_pos hε)
      obtain ⟨s, hsT, hxs⟩ := Metric.mem_closure_iff.1 (hTd hxD) q (by exact_mod_cast hq0)
      refine ⟨(s, q), ⟨hsT, fun y hy => hball ?_⟩, ?_, hxD⟩
      · rw [mem_ball] at hy ⊢
        have := dist_triangle y s x
        rw [dist_comm s x] at this
        linarith
      · simpa [mem_ball, dist_comm] using hxs
    · rintro ⟨p, ⟨-, hpG⟩, hxp, hxD⟩
      exact ⟨hpG hxp, hxD⟩
  rw [heq]
  exact MeasurableSet.biUnion hAc fun p _ => (measurableSet_ballSigma_ball _ _).inter hD₀

/-- The trace of a Borel set on a separable ball measurable set `D₀` is ball measurable (the
step in the hint to Problem 1.7.4 (iv), p. 48, through (i) for `D₀`). -/
theorem measurableSet_ballSigma_inter_of_borel {D₀ : Set D}
    (hsep : TopologicalSpace.IsSeparable D₀) (hD₀ : MeasurableSet[ballSigma D] D₀) {B : Set D}
    (hB : MeasurableSet[borel D] B) : MeasurableSet[ballSigma D] (B ∩ D₀) := by
  let m : MeasurableSpace D :=
    { MeasurableSet' := fun B => MeasurableSet[ballSigma D] (B ∩ D₀)
      measurableSet_empty := by simp
      measurableSet_compl := fun s hs => by
        have : sᶜ ∩ D₀ = D₀ \ (s ∩ D₀) := by ext; simp; tauto
        rw [this]
        exact hD₀.diff hs
      measurableSet_iUnion := fun f hf => by
        rw [iUnion_inter]
        exact MeasurableSet.iUnion hf }
  have hle : borel D ≤ m := MeasurableSpace.generateFrom_le fun G hG =>
    measurableSet_ballSigma_isOpen_inter hsep hD₀ hG
  exact hle B hB

/-- **Problem 1.7.4 (iv)** (p. 48): a measure `L` on the ball σ-field of a pseudometric space
that is concentrated on a separable set `S` (`L Sᶜ = 0`, an outer measure if `S` is not ball
measurable) has a unique extension to the Borel σ-field. The extension is
`L̃(B) = L(B ∩ cl S)`, as in the book's hint. The book: a separable probability measure on a
(semi)metric space; here any measure. -/
theorem existsUnique_borel_extension {L : @Measure D (ballSigma D)} {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hL : L Sᶜ = 0) :
    ∃! L' : @Measure D (borel D), ∀ B : Set D, MeasurableSet[ballSigma D] B → L' B = L B := by
  set D₀ := closure S
  have hsep : TopologicalSpace.IsSeparable D₀ := hS.closure
  have hD₀ : MeasurableSet[ballSigma D] D₀ := measurableSet_ballSigma_of_isClosed isClosed_closure
    hsep
  have hL0 : L D₀ᶜ = 0 := measure_mono_null (compl_subset_compl.2 subset_closure) hL
  have htr : ∀ B, MeasurableSet[borel D] B → MeasurableSet[ballSigma D] (B ∩ D₀) := fun B hB =>
    measurableSet_ballSigma_inter_of_borel hsep hD₀ hB
  let L' : @Measure D (borel D) := @Measure.ofMeasurable D (borel D)
    (fun B _ => L (B ∩ D₀)) (by simp) fun f hf hdisj => by
      let _ : MeasurableSpace D := ballSigma D
      rw [iUnion_inter]
      exact measure_iUnion (fun i j hij => (hdisj hij).mono inter_subset_left inter_subset_left)
        fun i => htr _ (hf i)
  have hL' : ∀ B, MeasurableSet[borel D] B → L' B = L (B ∩ D₀) := fun B hB =>
    @Measure.ofMeasurable_apply D (borel D) _ _ _ B hB
  refine ⟨L', fun B hB => ?_, fun L'' hL'' => ?_⟩
  · rw [hL' B (ballSigma_le_borel B hB)]
    exact measure_inter_conull hL0
  · have h0 : L'' D₀ᶜ = 0 := by rw [hL'' _ hD₀.compl, hL0]
    refine @Measure.ext D (borel D) _ _ fun B hB => ?_
    rw [hL' B hB, ← measure_inter_conull h0, hL'' _ (htr B hB)]

/-- **Non-vacuity of Problem 1.7.4 (iv)**: a Dirac measure on the ball σ-field of a metric space
is concentrated on a singleton, which is separable. -/
example {E : Type*} [MetricSpace E] (x : E) :
    ∃! L' : @Measure E (borel E), ∀ B : Set E, MeasurableSet[ballSigma E] B →
      L' B = @Measure.dirac E (ballSigma E) x B := by
  refine existsUnique_borel_extension (S := {x}) (countable_singleton x).isSeparable ?_
  have hm : MeasurableSet[ballSigma E] ({x} : Set E)ᶜ :=
    (measurableSet_ballSigma_of_isClosed isClosed_singleton
      (countable_singleton x).isSeparable).compl
  let _ : MeasurableSpace E := ballSigma E
  rw [Measure.dirac_apply' x hm]
  simp

end Problem174

/-! ### Problem 1.7.5 -/

section Problem175

variable {D : Type*} [PseudoMetricSpace D]

/-- A **completely regular point** for a σ-field `𝒜` on a metric space (Pollard (1984), as
defined in Problem 1.7.5, p. 48): every open neighbourhood `G` of `x` admits an `𝒜`-measurable,
uniformly continuous `f : D → ℝ` with `0 ≤ f ≤ 1_G` and `f(x) = 1`. -/
def IsCompletelyRegularPoint (𝒜 : MeasurableSpace D) (x : D) : Prop :=
  ∀ G : Set D, IsOpen G → x ∈ G → ∃ f : D → ℝ, Measurable[𝒜] f ∧ UniformContinuous f ∧
    (∀ y, 0 ≤ f y) ∧ (∀ y, f y ≤ G.indicator 1 y) ∧ f x = 1

/-- Every point is completely regular for the ball σ-field (p. 48): for `B(x, r) ⊆ G` the
function `y ↦ (1 − d(x, y)/r)⁺` is ball measurable, `1/r`-Lipschitz and `0 ≤ f ≤ 1_G`. -/
theorem isCompletelyRegularPoint_ballSigma (x : D) : IsCompletelyRegularPoint (ballSigma D) x := by
  intro G hG hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hG x hx
  refine ⟨fun y => max (1 - dist y x / r) 0, ?_, ?_, fun y => le_max_right _ _, fun y => ?_, ?_⟩
  · exact ((measurable_const.sub ((measurable_dist_ballSigma x).div_const r)).max
      measurable_const)
  · refine LipschitzWith.uniformContinuous (K := (1 / r).toNNReal) ?_
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - dist y x / r - (1 - dist z x / r) = (dist z x - dist y x) / r by ring, abs_div,
      abs_of_pos hr, Real.coe_toNNReal _ (by positivity), one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hr.le
    rw [abs_sub_comm]
    exact abs_dist_sub_le y z x
  · by_cases hy : y ∈ G
    · rw [indicator_of_mem hy, Pi.one_apply]
      refine max_le ?_ zero_le_one
      have : 0 ≤ dist y x / r := by positivity
      linarith
    · rw [indicator_of_notMem hy]
      refine max_le ?_ le_rfl
      have hyr : r ≤ dist y x := by
        by_contra h
        exact hy (hball (mem_ball.2 (not_le.1 h)))
      rw [sub_nonpos, one_le_div hr]
      exact hyr
  · simp

/-- **Problem 1.7.5, first claim** (p. 48): an `𝒜`-measurable map that takes all its values in a
separable set of completely regular points is Borel measurable. The cover of `G ∩ S` by the
open sets `{f_x > 1/2}`, `x ∈ G ∩ S`, has a countable subcover because `S` is separable. -/
theorem measurable_borel_of_isCompletelyRegularPoint {Ω : Type*} [MeasurableSpace Ω]
    {𝒜 : MeasurableSpace D} {X : Ω → D} (hX : Measurable[_, 𝒜] X) {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hXS : ∀ ω, X ω ∈ S)
    (hreg : ∀ x ∈ S, IsCompletelyRegularPoint 𝒜 x) : Measurable[_, borel D] X := by
  refine @measurable_generateFrom Ω D _ {s | IsOpen s} X fun G hG => ?_
  have : TopologicalSpace.SeparableSpace S := hS.separableSpace
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hf : ∀ x : ↥(S ∩ G), ∃ f : D → ℝ, Measurable[𝒜] f ∧ UniformContinuous f ∧
      (∀ y, 0 ≤ f y) ∧ (∀ y, f y ≤ G.indicator 1 y) ∧ f x = 1 := fun x =>
    hreg x x.2.1 G hG x.2.2
  choose f hfm hfu hf0 hfG hfx using hf
  set U : ↥(S ∩ G) → Set S := fun x => Subtype.val ⁻¹' {y | 1 / 2 < f x y}
  have hU : ∀ x, IsOpen (U x) := fun x =>
    (isOpen_lt continuous_const (hfu x).continuous).preimage continuous_subtypeVal
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have heq : X ⁻¹' G = ⋃ x ∈ T, X ⁻¹' {y | 1 / 2 < f x y} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hω
      have hmem : (⟨X ω, hXS ω⟩ : S) ∈ ⋃ x, U x :=
        mem_iUnion.2 ⟨⟨X ω, hXS ω, hω⟩, by simp [U, hfx]; norm_num⟩
      rw [← hTU] at hmem
      simp only [mem_iUnion, exists_prop] at hmem
      exact hmem
    · rintro ⟨x, -, hx⟩
      by_contra hω
      have := hfG x (X ω)
      rw [indicator_of_notMem hω] at this
      linarith
  rw [heq]
  exact MeasurableSet.biUnion hTc fun x _ =>
    hX ((hfm x) (measurableSet_Ioi (a := (1 / 2 : ℝ))))

/-- The pointwise maximum of two uniformly continuous real functions on a pseudometric space is
uniformly continuous. -/
theorem uniformContinuous_max_real {f g : D → ℝ} (hf : UniformContinuous f)
    (hg : UniformContinuous g) : UniformContinuous fun x => max (f x) (g x) := by
  rw [Metric.uniformContinuous_iff] at hf hg ⊢
  intro ε hε
  obtain ⟨δ₁, h₁, hf'⟩ := hf ε hε
  obtain ⟨δ₂, h₂, hg'⟩ := hg ε hε
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun {x y} hxy => ?_⟩
  have a := hf' (hxy.trans_le (min_le_left _ _))
  have b := hg' (hxy.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at a b ⊢
  exact (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt a b)

/-- A countable family of the functions in the definition of completely regular points whose
supremum is `1_G` on `S` (for a separable set `S` of completely regular points and an open
`G`). -/
theorem exists_seq_of_isCompletelyRegularPoint {𝒜 : MeasurableSpace D} {S : Set D}
    (hS : TopologicalSpace.IsSeparable S) (hreg : ∀ x ∈ S, IsCompletelyRegularPoint 𝒜 x)
    {G : Set D} (hG : IsOpen G) :
    ∃ f : ℕ → D → ℝ, (∀ k, Measurable[𝒜] (f k)) ∧ (∀ k, UniformContinuous (f k)) ∧
      (∀ k y, 0 ≤ f k y) ∧ (∀ k y, f k y ≤ G.indicator 1 y) ∧
      ∀ y ∈ S ∩ G, ∀ η : ℝ, 0 < η → ∃ k, 1 - η < f k y := by
  have : TopologicalSpace.SeparableSpace S := hS.separableSpace
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have hf : ∀ x : ↥(S ∩ G), ∃ f : D → ℝ, Measurable[𝒜] f ∧ UniformContinuous f ∧
      (∀ y, 0 ≤ f y) ∧ (∀ y, f y ≤ G.indicator 1 y) ∧ f x = 1 := fun x =>
    hreg x x.2.1 G hG x.2.2
  choose g hgm hgu hg0 hgG hgx using hf
  set U : ℕ → ↥(S ∩ G) → Set S := fun n x =>
    Subtype.val ⁻¹' {y | 1 - 1 / ((n : ℝ) + 1) < g x y}
  have hU : ∀ n x, IsOpen (U n x) := fun n x =>
    (isOpen_lt continuous_const (hgu x).continuous).preimage continuous_subtypeVal
  choose T hTc hTU using fun n => TopologicalSpace.isOpen_iUnion_countable (U n) (hU n)
  -- every point of `S ∩ G` is covered at every level
  have hcov : ∀ y ∈ S ∩ G, ∀ n : ℕ, ∃ x ∈ T n, 1 - 1 / ((n : ℝ) + 1) < g x y := by
    intro y hy n
    have hmem : (⟨y, hy.1⟩ : S) ∈ ⋃ x, U n x := by
      refine mem_iUnion.2 ⟨⟨y, hy⟩, ?_⟩
      simp only [U, mem_preimage, mem_ofPred_eq, hgx]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [← hTU n] at hmem
    simpa only [mem_iUnion, exists_prop, U, mem_preimage, mem_ofPred_eq] using hmem
  have hlevel : ∀ η : ℝ, 0 < η → ∃ n : ℕ, 1 - η < 1 - 1 / ((n : ℝ) + 1) := fun η hη => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    exact ⟨n, by linarith⟩
  by_cases hT : (⋃ n, T n).Nonempty
  · obtain ⟨e, he⟩ := (countable_iUnion hTc).exists_eq_range hT
    refine ⟨fun k => g (e k), fun k => hgm _, fun k => hgu _, fun k => hg0 _, fun k => hgG _,
      fun y hy η hη => ?_⟩
    obtain ⟨n, hn⟩ := hlevel η hη
    obtain ⟨x, hxT, hx⟩ := hcov y hy n
    have : x ∈ range e := he ▸ mem_iUnion.2 ⟨n, hxT⟩
    obtain ⟨k, rfl⟩ := this
    exact ⟨k, hn.trans hx⟩
  · refine ⟨fun _ _ => 0, fun _ => measurable_const, fun _ => uniformContinuous_const,
      fun _ _ => le_rfl, fun _ y => indicator_nonneg (fun _ _ => zero_le_one) y,
      fun y hy η hη => ?_⟩
    obtain ⟨x, hxT, -⟩ := hcov y hy 0
    exact absurd ⟨x, mem_iUnion.2 ⟨0, hxT⟩⟩ hT

/-- **Problem 1.7.5, second claim** (p. 48): let `X` be an `𝒜`-measurable map that takes its
values in a separable set `S` of completely regular points (so that `X` is Borel measurable,
`measurable_borel_of_isCompletelyRegularPoint`). If `E* f(Xα) → E f(X)` for every `𝒜`-measurable,
uniformly continuous, bounded `f`, then `Xα ⇝ X`. The proof uses the closed-set form of the
portmanteau theorem: `1_F ≤ 1 − h_m` for increasing finite maxima `h_m` of the functions in the
definition of complete regularity, with `h_m ↑ 1_{Fᶜ}` on `S`. The book (citing Pollard (1984),
p. 88, Exercises 14–16) does not say "bounded". Restricting the hypothesis to bounded `f` is a
strengthening of the result: convergence is required for fewer test functions. -/
theorem weakConv_of_isCompletelyRegularPoint {𝒜 : MeasurableSpace D} {ι : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {Xα : ∀ i, Ω i → D} [MeasurableSpace D]
    [BorelSpace D] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : Ω₀ → D} (hX : Measurable[_, 𝒜] X) {S : Set D} (hS : TopologicalSpace.IsSeparable S)
    (hXS : ∀ ω, X ω ∈ S) (hreg : ∀ x ∈ S, IsCompletelyRegularPoint 𝒜 x)
    (hconv : ∀ f : D →ᵇ ℝ, Measurable[𝒜] f → UniformContinuous f →
      Tendsto (fun i => outerExp (μ i) fun ω => f (Xα i ω)) l (𝓝 (∫ ω, f (X ω) ∂P))) :
    WeakConv μ Xα l (P.map X) := by
  have hXb : Measurable X := by
    have := measurable_borel_of_isCompletelyRegularPoint hX hS hXS hreg
    rwa [← BorelSpace.measurable_eq (α := D)] at this
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXb.aemeasurable).2 inferInstance
  refine weakConv_of_forall_isClosed fun F hF => ?_
  set G := Fᶜ with hGdef
  obtain ⟨f, hfm, hfu, hf0, hfG, hfS⟩ :=
    exists_seq_of_isCompletelyRegularPoint hS hreg hF.isOpen_compl
  -- increasing finite maxima
  let h : ℕ → D → ℝ := fun m => Nat.rec (f 0) (fun m hm y => max (hm y) (f (m + 1) y)) m
  have hsucc : ∀ m y, h (m + 1) y = max (h m y) (f (m + 1) y) := fun _ _ => rfl
  have hmeas : ∀ m, Measurable[𝒜] (h m) := by
    intro m
    induction m with
    | zero => exact hfm 0
    | succ m ih =>
      let _ : MeasurableSpace D := 𝒜
      exact ih.max (hfm (m + 1))
  have hunif : ∀ m, UniformContinuous (h m) := by
    intro m
    induction m with
    | zero => exact hfu 0
    | succ m ih => exact uniformContinuous_max_real ih (hfu (m + 1))
  have hle1 : ∀ m y, h m y ≤ G.indicator 1 y := by
    intro m y
    induction m with
    | zero => exact hfG 0 y
    | succ m ih => rw [hsucc]; exact max_le ih (hfG _ y)
  have hnn : ∀ m y, 0 ≤ h m y := by
    intro m y
    induction m with
    | zero => exact hf0 0 y
    | succ m ih => rw [hsucc]; exact ih.trans (le_max_left _ _)
  have hge : ∀ k m, k ≤ m → ∀ y, f k y ≤ h m y := by
    intro k m hkm y
    induction m with
    | zero => rw [Nat.le_zero.1 hkm]; exact le_rfl
    | succ m ih =>
      rw [hsucc]
      rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
      · exact (ih (Nat.lt_succ_iff.1 hlt)).trans (le_max_left _ _)
      · exact le_max_right _ _
  have hind1 : ∀ y, G.indicator (1 : D → ℝ) y ≤ 1 := fun y => by
    by_cases hy : y ∈ G <;> simp [hy]
  -- pointwise convergence `h m (X ω) → 1_G (X ω)`
  have hlim : ∀ ω, Tendsto (fun m => h m (X ω)) atTop (𝓝 (G.indicator 1 (X ω))) := by
    intro ω
    by_cases hω : X ω ∈ G
    · rw [indicator_of_mem hω, Pi.one_apply]
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun m =>
        ((hle1 m _).trans (hind1 _)).trans_lt ha⟩
      obtain ⟨k, hk⟩ := hfS (X ω) ⟨hXS ω, hω⟩ (1 - a) (by linarith)
      refine eventually_atTop.2 ⟨k, fun m hm => ?_⟩
      have := hge k m hm (X ω)
      linarith
    · have : ∀ m, h m (X ω) = 0 := fun m =>
        le_antisymm (by simpa [indicator_of_notMem hω] using hle1 m (X ω)) (hnn m _)
      simp only [this, indicator_of_notMem hω]
      exact tendsto_const_nhds
  have hhX : ∀ m, Measurable fun ω => h m (X ω) := fun m =>
    @Measurable.comp Ω₀ D ℝ _ 𝒜 _ _ _ (hmeas m) hX
  have hint : Tendsto (fun m => ∫ ω, h m (X ω) ∂P) atTop
      (𝓝 (∫ ω, G.indicator (1 : D → ℝ) (X ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (hhX m).aestronglyMeasurable) (integrable_const 1)
      (fun m => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn m _)]
        exact (hle1 m _).trans (hind1 _))
      (Eventually.of_forall hlim)
  have hGm : MeasurableSet G := hF.isOpen_compl.measurableSet
  have hIG : ∫ ω, G.indicator (1 : D → ℝ) (X ω) ∂P = (P.map X).real G := by
    have : (fun ω => G.indicator (1 : D → ℝ) (X ω)) = (X ⁻¹' G).indicator 1 := by
      ext ω; by_cases hω : X ω ∈ G <;> simp [hω]
    rw [this, integral_indicator_one (hXb hGm), map_measureReal_apply hXb hGm]
  -- the limit of the bounds
  have hlimF : Tendsto (fun m => ENNReal.ofReal (1 - ∫ ω, h m (X ω) ∂P)) atTop
      (𝓝 ((P.map X) F)) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (hint.const_sub 1)
    rw [hIG, ← probReal_compl_eq_one_sub hGm, hGdef, compl_compl, ofReal_measureReal] at h1
    exact h1
  refine ge_of_tendsto' hlimF fun m => ?_
  -- the bound for fixed `m`
  rcases l.eq_or_neBot with rfl | hl
  · simp
  let k : D →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => 1 - h m y, continuous_const.sub (hunif m).continuous⟩ 1 fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have := (hle1 m x).trans (hind1 x)
      have := (hle1 m y).trans (hind1 y)
      rw [abs_le]
      constructor <;> linarith [hnn m x, hnn m y]
  have hk : ∀ y, k y = 1 - h m y := fun _ => rfl
  have hkm : Measurable[𝒜] (k : D → ℝ) := by
    have : (k : D → ℝ) = fun y => 1 - h m y := rfl
    rw [this]
    let _ : MeasurableSpace D := 𝒜
    exact measurable_const.sub (hmeas m)
  have hku : UniformContinuous (k : D → ℝ) := uniformContinuous_const.sub (hunif m)
  have hEk : ∫ ω, k (X ω) ∂P = 1 - ∫ ω, h m (X ω) ∂P := by
    simp only [hk]
    rw [integral_sub (integrable_const 1) ((integrable_const (1 : ℝ)).mono'
      (hhX m).aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn m _)]
        exact (hle1 m _).trans (hind1 _)))]
    simp
  have htend := (ENNReal.continuous_ofReal.tendsto _).comp (hconv k hkm hku)
  rw [hEk] at htend
  rw [← htend.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply]
  have hb : IsBoundedMap ({ω | Xα i ω ∈ F}.indicator fun _ => (1 : ℝ)) := ⟨1, fun ω => by
    by_cases h : ω ∈ {ω | Xα i ω ∈ F} <;> simp [h]⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ i) {ω | Xα i ω ∈ F}), ← outerExp_indicator]
  refine ENNReal.ofReal_le_ofReal (outerExp_mono hb (isBoundedMap_comp k (Xα i)) fun ω => ?_)
  simp only [hk]
  by_cases hω : ω ∈ {ω | Xα i ω ∈ F}
  · rw [indicator_of_mem hω]
    have : h m (Xα i ω) ≤ 0 := by
      have := hle1 m (Xα i ω)
      rwa [indicator_of_notMem (show Xα i ω ∉ G from fun h' => h' hω)] at this
    linarith
  · rw [indicator_of_notMem hω]
    linarith [(hle1 m (Xα i ω)).trans (hind1 _)]

/-- **Problem 1.7.5 for the ball σ-field** (p. 48, last sentence): a ball measurable map with
values in a separable set is Borel measurable, since every point is completely regular for the
ball σ-field (`isCompletelyRegularPoint_ballSigma`). -/
theorem measurable_borel_of_measurable_ballSigma {Ω : Type*} [MeasurableSpace Ω] {X : Ω → D}
    (hX : Measurable[_, ballSigma D] X) {S : Set D} (hS : TopologicalSpace.IsSeparable S)
    (hXS : ∀ ω, X ω ∈ S) : Measurable[_, borel D] X :=
  measurable_borel_of_isCompletelyRegularPoint hX hS hXS fun x _ =>
    isCompletelyRegularPoint_ballSigma x

/-- **Problem 1.7.5 for the ball σ-field** (p. 48, last sentence): if `X` is ball measurable with
values in a separable set and `E* f(Xα) → E f(X)` for every ball measurable, uniformly
continuous, bounded `f`, then `Xα ⇝ X`. This extends Theorem 1.7.2 (i) (where `f` ranges over
all ball measurable `f ∈ C_b(D)`). -/
theorem weakConv_of_measurable_ballSigma {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} {Xα : ∀ i, Ω i → D} [MeasurableSpace D] [BorelSpace D] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {X : Ω₀ → D}
    (hX : Measurable[_, ballSigma D] X) {S : Set D} (hS : TopologicalSpace.IsSeparable S)
    (hXS : ∀ ω, X ω ∈ S)
    (hconv : ∀ f : D →ᵇ ℝ, Measurable[ballSigma D] f → UniformContinuous f →
      Tendsto (fun i => outerExp (μ i) fun ω => f (Xα i ω)) l (𝓝 (∫ ω, f (X ω) ∂P))) :
    WeakConv μ Xα l (P.map X) :=
  weakConv_of_isCompletelyRegularPoint hX hS hXS (fun x _ => isCompletelyRegularPoint_ballSigma x)
    hconv

end Problem175

end EmpiricalProcess
