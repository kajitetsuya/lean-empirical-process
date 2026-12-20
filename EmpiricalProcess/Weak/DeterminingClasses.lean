/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalCriteria
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Determining classes for weak convergence in `ℝᵏ`: distribution functions and Laplace transforms

van der Vaart and Wellner (2023), Example 1.3.5 (pp. 18–19), and the refinements to countably
many points used in the proof of Theorem 1.13.1 (p. 78). `ℝᵏ` is `EuclideanSpace ℝ ι` for a
finite type `ι`.

## Main declarations

* `tendsto_of_isTightMeasureSet_of_forall_ultrafilter`: a tight sequence of probability
  measures on a Polish space converges to `μ₀` if every limit along an ultrafilter finer than
  `atTop` is `μ₀` (Prohorov's theorem, as used for Example 1.3.5).
* `ext_of_euclidLowerOrthant`: a finite Borel measure on `ℝᵏ` is determined by its distribution
  function `x ↦ L(−∞, x]`.
* `tendsto_of_tendsto_measure_euclidLowerOrthant`: **Example 1.3.5 (viii)** with a set `Q` of
  points that is dense from above: `νₙ(−∞, q] → L(−∞, q]` for `q ∈ Q` gives `νₙ → L`.
* `tendsto_of_tendsto_distribFun`: **Example 1.3.5 (viii)**, sufficiency, at all continuity
  points of the distribution function `distribFun L`.
* `exists_countable_euclidLowerOrthant_continuity`, `continuousAt_distribFun`: a countable set,
  dense from above, of continuity points (coordinates avoiding the atoms of the marginals).
* `ext_of_integral_expNegPos`: a finite measure on `[0, ∞)ᵏ` is determined by its Laplace
  transform at the points with nonpositive integer coordinates (p. 78).
* `tendsto_of_tendsto_integral_expNegPos`, `tendsto_of_tendsto_integral_exp_neg_nat`:
  **Example 1.3.5 (B)** refined to the nonpositive integer points, for a given limit on
  `[0, ∞)ᵏ`.

## Deviations

* Criterion (viii) is proved in the "sufficiency" direction, which is the one used in
  Theorem 1.13.1 (iii); the converse (weak convergence gives convergence at continuity points)
  is the portmanteau theorem and is not restated. Outer probabilities are not involved: the
  statements are for probability measures (Borel measurable maps).
* For (B), the limit is the Laplace transform of a given probability measure `L` on `[0, ∞)ᵏ`
  (the form of Theorem 1.13.1 (vi)); the book's (B) also constructs `L` from a limit function
  `ψ` with `ψ(t) → 1` as `t ↑ 0`, which is not formalized. Only `t ∈ ℤᵏ`, `t ≤ 0`, are used.
* Criteria (ix) (characteristic functions; Mathlib's Lévy continuity theorem
  `ProbabilityMeasure.tendsto_iff_tendsto_charFun`), (A) and (C) are in
  `EmpiricalProcess.Weak.DeterminingClassesTransforms`. The book's (x) is an equivalence; only
  its sufficiency direction is proved, as the special case of (B) with the Laplace transform of
  a probability measure on `[0, ∞)ᵏ` (the necessity direction is the portmanteau theorem for the
  bounded continuous functions `expNegPos m` and is not restated). The Cramér–Wold device is
  Mathlib's `tendstoInDistribution_iff_tendstoInDistribution_inner`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction Pointwise

/-! ### Weak convergence from tightness and identification of the limit points -/

section General

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

/-- Prohorov's theorem in the form used for the determining classes of Example 1.3.5: a tight
sequence of probability measures on a Polish space converges weakly to `μ₀` if every limit
along an ultrafilter finer than `atTop` equals `μ₀`. -/
theorem tendsto_of_isTightMeasureSet_of_forall_ultrafilter {μ : ℕ → ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet {x | ∃ n, (μ n : Measure E) = x}) {μ₀ : ProbabilityMeasure E}
    (h : ∀ (U : Ultrafilter ℕ) (ν : ProbabilityMeasure E), (U : Filter ℕ) ≤ atTop →
      Tendsto μ U (𝓝 ν) → ν = μ₀) :
    Tendsto μ atTop (𝓝 μ₀) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have h_compact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using h_tight)
  obtain ⟨μ', -, hμ'⟩ := h_compact.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  have hμ'' : Tendsto μ U (𝓝 μ') := hμ'
  rwa [h U μ' hU hμ''] at hμ''

end General

/-! ### Distribution functions -/

section Orthant

variable {ι : Type*} [Fintype ι]

/-- The closed lower orthant `{y : yᵢ ≤ xᵢ for all i}`; its measure is the multivariate
distribution function `L(x) = L(−∞, x]` of Example 1.3.5. -/
def euclidLowerOrthant (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) := {y | ∀ i, y i ≤ x i}

/-- The open lower orthant `{y : yᵢ < xᵢ for all i}`. -/
def euclidStrictLowerOrthant (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {y | ∀ i, y i < x i}

omit [Fintype ι] in
theorem isClosed_euclidLowerOrthant (x : EuclideanSpace ℝ ι) : IsClosed (euclidLowerOrthant x) := by
  simp only [euclidLowerOrthant, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem isOpen_euclidStrictLowerOrthant (x : EuclideanSpace ℝ ι) :
    IsOpen (euclidStrictLowerOrthant x) := by
  simp only [euclidStrictLowerOrthant, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

omit [Fintype ι] in
theorem euclidStrictLowerOrthant_subset_euclidLowerOrthant (x : EuclideanSpace ℝ ι) :
    euclidStrictLowerOrthant x ⊆ euclidLowerOrthant x := fun _ hy i => (hy i).le

/-- Two finite measures on `ℝᵏ` with the same distribution function are equal (Example 1.3.5:
"every Borel measure `L` is uniquely determined by its cumulative distribution function"). -/
theorem ext_of_euclidLowerOrthant {μ ν : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (h : ∀ x, μ (euclidLowerOrthant x) = ν (euclidLowerOrthant x)) : μ = ν := by
  set e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hpre : ∀ x : ι → ℝ, e ⁻¹' euclidLowerOrthant (e x) = Iic x := fun x => by
    ext y; simp [euclidLowerOrthant, e, Pi.le_def]
  suffices hm : μ.map e.symm = ν.map e.symm by
    have := congrArg (fun ρ => ρ.map e) hm
    simpa [Measure.map_map e.measurable e.symm.measurable] using this
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) =
      MeasurableSpace.generateFrom (range Iic) := by
    have h1 : (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) =
        @MeasurableSpace.pi ι (fun _ => ℝ)
          (fun _ => MeasurableSpace.generateFrom (range (Iic : ℝ → Set ℝ))) := by
      congr; funext i; exact (borel_eq_generateFrom_Iic ℝ).symm.trans BorelSpace.measurable_eq.symm
        |>.symm
    have hsp : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) :=
      ⟨fun n : ℕ => Iic (n : ℝ), fun n => ⟨_, rfl⟩,
        eq_univ_of_forall fun a => mem_iUnion.2 ⟨⌈a⌉₊, Nat.le_ceil a⟩⟩
    rw [h1, generateFrom_pi_eq fun _ => hsp]
    congr 1
    ext s
    simp only [mem_image, Set.mem_pi, mem_univ, mem_range, forall_const]
    constructor
    · rintro ⟨t, ht, rfl⟩
      choose x hx using ht
      exact ⟨x, by rw [← pi_univ_Iic]; congr 1; funext i; exact hx i⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => Iic (x i), fun i => ⟨x i, rfl⟩, pi_univ_Iic x⟩
  have hpi : IsPiSystem (range (Iic : (ι → ℝ) → Set (ι → ℝ))) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    exact ⟨x ⊓ y, Iic_inter_Iic.symm⟩
  refine ext_of_generate_finite (range Iic) hgen hpi ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [Measure.map_apply e.symm.measurable measurableSet_Iic,
      Measure.map_apply e.symm.measurable measurableSet_Iic]
    have : e.symm ⁻¹' Iic x = euclidLowerOrthant (e x) := by
      rw [← hpre x, ← preimage_comp]; simp
    rw [this, h]
  · rw [Measure.map_apply e.symm.measurable MeasurableSet.univ,
      Measure.map_apply e.symm.measurable MeasurableSet.univ, preimage_univ]
    have hx := fun x => h x
    -- the whole space is the increasing union of lower orthants
    have hU : (univ : Set (EuclideanSpace ℝ ι)) =
        ⋃ n : ℕ, euclidLowerOrthant (e fun _ => (n : ℝ)) := by
      refine (eq_univ_of_forall fun y => ?_).symm
      obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, |y i|)
      refine mem_iUnion.2 ⟨n, fun i => ?_⟩
      have : |y i| ≤ ∑ i, |y i| :=
        Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [e, MeasurableEquiv.toLp_apply, PiLp.toLp_apply]
      linarith [le_abs_self (y i)]
    have hmono : Monotone fun n : ℕ => euclidLowerOrthant (e fun _ => (n : ℝ)) :=
      fun m n hmn y hy i =>
      (hy i).trans (by simp [e]; exact_mod_cast hmn)
    rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
    simp_rw [hx]

theorem measurableSet_euclidLowerOrthant (x : EuclideanSpace ℝ ι) :
    MeasurableSet (euclidLowerOrthant x) :=
  (isClosed_euclidLowerOrthant x).measurableSet

/-- The point `x + δ (1, …, 1)`. -/
noncomputable def shiftDiag (x : EuclideanSpace ℝ ι) (δ : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => x i + δ

omit [Fintype ι] in
@[simp] theorem shiftDiag_apply (x : EuclideanSpace ℝ ι) (δ : ℝ) (i : ι) :
    shiftDiag x δ i = x i + δ := rfl

theorem norm_le_sum_abs_coord (y : EuclideanSpace ℝ ι) : ‖y‖ ≤ ∑ i, |y i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left]
  · calc ∑ i, ‖y i‖ ^ 2 = ∑ i, |y i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ (∑ i, |y i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  · exact Finset.sum_nonneg fun i _ => abs_nonneg _

omit [Fintype ι] in
/-- The lower orthants at `x + (m + 1)⁻¹ (1, …, 1)` decrease to the lower orthant at `x`. -/
theorem iInter_euclidLowerOrthant_shiftDiag (x : EuclideanSpace ℝ ι) :
    ⋂ m : ℕ, euclidLowerOrthant (shiftDiag x (1 / ((m : ℝ) + 1))) = euclidLowerOrthant x := by
  ext y
  simp only [mem_iInter, euclidLowerOrthant, mem_ofPred_eq, shiftDiag_apply]
  refine ⟨fun h i => le_of_forall_pos_lt_add fun ε hε => ?_, fun h m i => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact (h m i).trans_lt (by linarith)
  · have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith [h i]

omit [Fintype ι] in
theorem antitone_euclidLowerOrthant_shiftDiag (x : EuclideanSpace ℝ ι) :
    Antitone fun m : ℕ => euclidLowerOrthant (shiftDiag x (1 / ((m : ℝ) + 1))) := by
  intro m n hmn y hy i
  refine (hy i).trans ?_
  simp only [shiftDiag_apply, add_le_add_iff_left]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

theorem tendsto_measure_euclidLowerOrthant_shiftDiag (ρ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ρ] (x : EuclideanSpace ℝ ι) :
    Tendsto (fun m : ℕ => ρ (euclidLowerOrthant (shiftDiag x (1 / ((m : ℝ) + 1))))) atTop
      (𝓝 (ρ (euclidLowerOrthant x))) := by
  have := tendsto_measure_iInter_atTop (μ := ρ)
    (fun m => (measurableSet_euclidLowerOrthant _).nullMeasurableSet)
    (antitone_euclidLowerOrthant_shiftDiag x)
    ⟨0, measure_ne_top _ _⟩
  rwa [iInter_euclidLowerOrthant_shiftDiag] at this

/-- The lower orthants at `n (1, …, 1)` increase to the whole space. -/
theorem tendsto_measure_euclidLowerOrthant_diag_atTop (ρ : Measure (EuclideanSpace ℝ ι)) :
    Tendsto (fun n : ℕ => ρ (euclidLowerOrthant (shiftDiag 0 n))) atTop (𝓝 (ρ univ)) := by
  have hmono : Monotone fun n : ℕ => euclidLowerOrthant (shiftDiag (0 : EuclideanSpace ℝ ι) n) :=
    fun m n hmn y hy i => (hy i).trans (by
      simp only [shiftDiag_apply, PiLp.zero_apply, zero_add]; exact_mod_cast hmn)
  have hU : (⋃ n : ℕ, euclidLowerOrthant (shiftDiag (0 : EuclideanSpace ℝ ι) n)) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, |y i|)
    refine mem_iUnion.2 ⟨n, fun i => ?_⟩
    have : |y i| ≤ ∑ i, |y i| :=
      Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    simp only [shiftDiag_apply, PiLp.zero_apply, zero_add]
    linarith [le_abs_self (y i)]
  have := tendsto_measure_iUnion_atTop (μ := ρ) hmono
  rwa [hU] at this

omit [Fintype ι] in
/-- The half-spaces `{y : yⱼ ≤ a}` decrease to the empty set as `a → −∞`. -/
theorem tendsto_measure_coord_le_neg (ρ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ρ]
    (j : ι) : Tendsto (fun n : ℕ => ρ {y | y j ≤ -(n : ℝ)}) atTop (𝓝 0) := by
  have hanti : Antitone fun n : ℕ => {y : EuclideanSpace ℝ ι | y j ≤ -(n : ℝ)} :=
    fun m n hmn y (hy : y j ≤ -(n : ℝ)) =>
      show y j ≤ -(m : ℝ) from hy.trans (neg_le_neg (Nat.cast_le.2 hmn))
  have hI : (⋂ n : ℕ, {y : EuclideanSpace ℝ ι | y j ≤ -(n : ℝ)}) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-y j)
    have := mem_iInter.1 hy n
    simp only [mem_ofPred_eq] at this
    linarith
  have := tendsto_measure_iInter_atTop (μ := ρ)
    (fun n => (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rwa [hI, measure_empty] at this

/-- The multivariate distribution function `x ↦ L(−∞, x]` of Example 1.3.5. -/
noncomputable def distribFun (L : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) : ℝ :=
  L.real (euclidLowerOrthant x)

theorem iUnion_euclidLowerOrthant_shiftDiag_neg (x : EuclideanSpace ℝ ι) :
    ⋃ m : ℕ, euclidLowerOrthant (shiftDiag x (-(1 / ((m : ℝ) + 1)))) =
      euclidStrictLowerOrthant x := by
  ext y
  simp only [mem_iUnion, euclidLowerOrthant, euclidStrictLowerOrthant, mem_ofPred_eq,
    shiftDiag_apply]
  constructor
  · rintro ⟨m, hm⟩ i
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith [hm i]
  · intro h
    cases isEmpty_or_nonempty ι
    · exact ⟨0, fun i => isEmptyElim i⟩
    have : ∃ ε > 0, ∀ i, y i ≤ x i - ε := by
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => x i - y i)
        Finset.univ_nonempty
      exact ⟨x i₀ - y i₀, by linarith [h i₀], fun i => by linarith [hi₀ i (Finset.mem_univ _)]⟩
    obtain ⟨ε, hε, hyε⟩ := this
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact ⟨m, fun i => by linarith [hyε i]⟩

omit [Fintype ι] in
theorem monotone_euclidLowerOrthant_shiftDiag_neg (x : EuclideanSpace ℝ ι) :
    Monotone fun m : ℕ => euclidLowerOrthant (shiftDiag x (-(1 / ((m : ℝ) + 1)))) := by
  intro m n hmn y hy i
  refine (hy i).trans ?_
  simp only [shiftDiag_apply, add_le_add_iff_left, neg_le_neg_iff]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- A point whose coordinates are not atoms of the marginals of `L` is a continuity point of the
distribution function: the boundary of `(−∞, x]` is `L`-null. -/
theorem measure_euclidStrictLowerOrthant_eq (L : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure L]
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, L {y | y i = x i} = 0) :
    L (euclidStrictLowerOrthant x) = L (euclidLowerOrthant x) := by
  refine le_antisymm (measure_mono (euclidStrictLowerOrthant_subset_euclidLowerOrthant x)) ?_
  have hsub : euclidLowerOrthant x ⊆ euclidStrictLowerOrthant x ∪ ⋃ i, {y | y i = x i} := by
    intro y hy
    by_cases h : ∀ i, y i < x i
    · exact Or.inl h
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr (mem_iUnion.2 ⟨i, le_antisymm (hy i) hi⟩)
  calc L (euclidLowerOrthant x) ≤ L (euclidStrictLowerOrthant x) + L (⋃ i, {y | y i = x i}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = L (euclidStrictLowerOrthant x) := by rw [measure_iUnion_null hx, add_zero]

/-- Points whose coordinates are not atoms of the marginals are continuity points of the
distribution function of `L`. -/
theorem continuousAt_distribFun (L : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure L]
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, L {y | y i = x i} = 0) :
    ContinuousAt (distribFun L) x := by
  have hup : Tendsto (fun m : ℕ => distribFun L (shiftDiag x (1 / ((m : ℝ) + 1)))) atTop
      (𝓝 (distribFun L x)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_euclidLowerOrthant_shiftDiag L x)
  have hdown : Tendsto (fun m : ℕ => distribFun L (shiftDiag x (-(1 / ((m : ℝ) + 1))))) atTop
      (𝓝 (distribFun L x)) := by
    have := tendsto_measure_iUnion_atTop (μ := L) (monotone_euclidLowerOrthant_shiftDiag_neg x)
    rw [iUnion_euclidLowerOrthant_shiftDiag_neg, measure_euclidStrictLowerOrthant_eq L hx] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hmono : ∀ {y z : EuclideanSpace ℝ ι}, (∀ i, y i ≤ z i) → distribFun L y ≤ distribFun L z :=
    fun hyz => measureReal_mono fun w hw i => (hw i).trans (hyz i)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨m, hm⟩ := (hdown.eventually (lt_mem_nhds ha)).exists
    have hopen : IsOpen {z : EuclideanSpace ℝ ι | ∀ i, x i - 1 / ((m : ℝ) + 1) < z i} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hxmem : x ∈ {z : EuclideanSpace ℝ ι | ∀ i, x i - 1 / ((m : ℝ) + 1) < z i} :=
      fun i => by linarith
    filter_upwards [hopen.mem_nhds hxmem] with z hz
    exact hm.trans_le (hmono fun i => by simp only [shiftDiag_apply]; linarith [hz i])
  · obtain ⟨m, hm⟩ := (hup.eventually (gt_mem_nhds hb)).exists
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hxmem : x ∈ euclidStrictLowerOrthant (shiftDiag x (1 / ((m : ℝ) + 1))) :=
      fun i => by simp only [shiftDiag_apply]; linarith
    filter_upwards [(isOpen_euclidStrictLowerOrthant _).mem_nhds hxmem] with z hz
    exact (hmono fun i => (hz i).le).trans_lt hm

/-- A countable set of points, dense from above, whose coordinates are not atoms of the marginals
of `L` (so they are continuity points of its distribution function). -/
theorem exists_countable_euclidLowerOrthant_continuity (L : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure L] : ∃ Q : Set (EuclideanSpace ℝ ι), Q.Countable ∧
      (∀ x : EuclideanSpace ℝ ι, ∀ δ > 0, ∃ q ∈ Q, ∀ i, x i < q i ∧ q i < x i + δ) ∧
      ∀ q ∈ Q, ∀ i, L {y | y i = q i} = 0 := by
  have hA : ∀ i : ι, {t : ℝ | 0 < L {y | y i = t}}.Countable := fun i =>
    Measure.countable_meas_level_set_pos (by fun_prop)
  have hD : ∀ i : ι, ∃ D : Set ℝ, D ⊆ {t : ℝ | 0 < L {y | y i = t}}ᶜ ∧ D.Countable ∧ Dense D := by
    intro i
    obtain ⟨D, hDs, hDc, hDd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
      {t : ℝ | 0 < L {y | y i = t}}ᶜ).exists_countable_dense_subset
    refine ⟨D, hDs, hDc, ?_⟩
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro t
    exact closure_minimal hDd isClosed_closure ((hA i).dense_compl ℝ t)
  choose D hDs hDc hDd using hD
  refine ⟨WithLp.ofLp ⁻¹' {f : ι → ℝ | ∀ i, f i ∈ D i},
    (countable_pi hDc).preimage (WithLp.ofLp_injective 2), fun x δ hδ => ?_, fun q hq i => ?_⟩
  · have hc : ∀ i, ∃ c ∈ D i, c ∈ Ioo (x i) (x i + δ) := fun i =>
      (hDd i).exists_between (by linarith)
    choose c hcD hc using hc
    exact ⟨WithLp.toLp 2 c, fun i => hcD i, fun i => hc i⟩
  · have := hDs i (hq i)
    simpa using this

/-- Tightness from convergence of distribution functions on a set `Q` that is dense from above
(the first step of the proof of Example 1.3.5 (viii)). -/
theorem isTightMeasureSet_of_tendsto_measure_euclidLowerOrthant
    {ν : ℕ → Measure (EuclideanSpace ℝ ι)}
    [∀ n, IsProbabilityMeasure (ν n)] {L : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure L]
    {Q : Set (EuclideanSpace ℝ ι)}
    (hQ : ∀ x : EuclideanSpace ℝ ι, ∀ δ > 0, ∃ q ∈ Q, ∀ i, x i < q i ∧ q i < x i + δ)
    (h : ∀ q ∈ Q, Tendsto (fun n => ν n (euclidLowerOrthant q)) atTop
      (𝓝 (L (euclidLowerOrthant q)))) :
    IsTightMeasureSet (range ν) := by
  classical
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε' := by
    rcases eq_or_ne ε' ⊤ with h' | h'
    · exact ⟨1, one_pos, h' ▸ le_top⟩
    · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' h', (ENNReal.ofReal_toReal h').le⟩
  set k : ℕ := Fintype.card ι
  set η : ℝ := δ / (k + 1) with hηdef
  have hη : 0 < η := by positivity
  have hcompl : ∀ (ρ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ρ] x,
      ρ (euclidLowerOrthant x)ᶜ = 1 - ρ (euclidLowerOrthant x) := fun ρ _ x =>
    prob_compl_eq_one_sub (measurableSet_euclidLowerOrthant x)
  -- a point `p ∈ Q` with `L((−∞, p]ᶜ) ≤ η`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, L (euclidLowerOrthant (shiftDiag 0 N))ᶜ < ENNReal.ofReal η := by
    have h1 := tendsto_measure_euclidLowerOrthant_diag_atTop L
    rw [measure_univ] at h1
    have h2 : Tendsto (fun n : ℕ => L (euclidLowerOrthant (shiftDiag 0 n))ᶜ) atTop (𝓝 0) := by
      simp_rw [hcompl L]
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
    exact (h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  obtain ⟨p, hpQ, hp⟩ := hQ (shiftDiag 0 N) 1 one_pos
  have hpL : L (euclidLowerOrthant p)ᶜ ≤ ENNReal.ofReal η :=
    (measure_mono (compl_subset_compl.2 fun y (hy : y ∈ euclidLowerOrthant (shiftDiag 0 N)) =>
      show y ∈ euclidLowerOrthant p from fun i => (hy i).trans (hp i).1.le)).trans hN.le
  -- for each coordinate `j`, a point `qⱼ ∈ Q` controlling the lower tail of `yⱼ`
  have hlow : ∀ j : ι, ∃ a : ℝ, ∃ q ∈ Q, L (euclidLowerOrthant q) ≤ ENNReal.ofReal η ∧
      ∀ y, y j < a → y ∈ euclidLowerOrthant p → y ∈ euclidLowerOrthant q := by
    intro j
    obtain ⟨n, hn⟩ := ((tendsto_measure_coord_le_neg L j).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
    set a : ℝ := -(n : ℝ) - 1
    set z : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update (fun i => p i) j a)
    obtain ⟨q, hqQ, hq⟩ := hQ z 1 one_pos
    refine ⟨a, q, hqQ, (measure_mono fun y hy => ?_).trans hn.le, fun y hya hyp i => ?_⟩
    · have := (hy j).trans (hq j).2.le
      simp only [z, Function.update_self] at this
      simp only [mem_ofPred_eq]
      linarith
    · by_cases hij : i = j
      · subst hij
        have := (hq i).1
        simp only [z, Function.update_self] at this
        linarith
      · have := (hq i).1
        simp only [z, Function.update_of_ne hij] at this
        linarith [hyp i]
  choose a q hqQ hqL hqa using hlow
  set R : ℝ := ∑ i, (|a i| + |p i|)
  have hsub : ∀ r, R ≤ r → {y : EuclideanSpace ℝ ι | r < ‖y‖} ⊆
      (euclidLowerOrthant p)ᶜ ∪ ⋃ j, euclidLowerOrthant (q j) := by
    intro r hr y hy
    by_contra hno
    simp only [mem_union, mem_compl_iff, not_not, mem_iUnion, not_or, not_exists] at hno
    obtain ⟨hyp, hyq⟩ := hno
    have hya : ∀ j, a j ≤ y j := fun j => not_lt.1 fun h' => hyq j (hqa j y h' hyp)
    have hyR : ‖y‖ ≤ R := (norm_le_sum_abs_coord y).trans (Finset.sum_le_sum fun i _ =>
      abs_le.2 ⟨by linarith [neg_abs_le (a i), hya i, abs_nonneg (p i)],
        by linarith [le_abs_self (p i), hyp i, abs_nonneg (a i)]⟩)
    exact absurd hy (not_lt.2 (hyR.trans hr))
  -- the upper bound converges
  set g : ℕ → ENNReal := fun n => ν n (euclidLowerOrthant p)ᶜ + ∑ j, ν n (euclidLowerOrthant (q j))
  have hg : Tendsto g atTop
      (𝓝 (L (euclidLowerOrthant p)ᶜ + ∑ j, L (euclidLowerOrthant (q j)))) := by
    refine Tendsto.add ?_ (tendsto_finsetSum _ fun j _ => h (q j) (hqQ j))
    simp_rw [hcompl]
    exact ENNReal.Tendsto.sub tendsto_const_nhds (h p hpQ) (Or.inl ENNReal.one_ne_top)
  have hlim : L (euclidLowerOrthant p)ᶜ + ∑ j, L (euclidLowerOrthant (q j)) ≤ ε' := by
    calc L (euclidLowerOrthant p)ᶜ + ∑ j, L (euclidLowerOrthant (q j))
        ≤ ENNReal.ofReal η + ∑ _j : ι, ENNReal.ofReal η :=
          add_le_add hpL (Finset.sum_le_sum fun j _ => hqL j)
      _ = ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη.le (by positivity)]
          congr 1
          rw [hηdef]
          field_simp
          ring
      _ ≤ ε' := hδε
  filter_upwards [eventually_ge_atTop R] with r hr
  calc limsup (fun n => ν n {x | r < ‖x‖}) atTop ≤ limsup g atTop :=
        limsup_le_limsup (Eventually.of_forall fun n => (measure_mono (hsub r hr)).trans
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))))
    _ = _ := hg.limsup_eq
    _ ≤ ε' := hlim

/-- **Example 1.3.5 (viii)**, with a set of points that is dense from above (pp. 18–19, and the
refinement on pp. 77–78): let `Q ⊂ ℝᵏ` be such that every `x` is approached by points `q ∈ Q`
with `xᵢ < qᵢ < xᵢ + δ` for all `i`. If `νₙ(−∞, q] → L(−∞, q]` for every `q ∈ Q`, then
`νₙ → L` weakly. No continuity condition on the points of `Q` is needed for this implication;
it only makes the hypothesis follow from the book's (convergence at continuity points). A
countable such `Q` of continuity points, as the proof of Theorem 1.13.1 (iii) needs, is
`exists_countable_euclidLowerOrthant_continuity`. -/
theorem tendsto_of_tendsto_measure_euclidLowerOrthant
    {ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    {L : ProbabilityMeasure (EuclideanSpace ℝ ι)} {Q : Set (EuclideanSpace ℝ ι)}
    (hQ : ∀ x : EuclideanSpace ℝ ι, ∀ δ > 0, ∃ q ∈ Q, ∀ i, x i < q i ∧ q i < x i + δ)
    (h : ∀ q ∈ Q, Tendsto (fun n => (ν n : Measure (EuclideanSpace ℝ ι)) (euclidLowerOrthant q))
      atTop
      (𝓝 ((L : Measure (EuclideanSpace ℝ ι)) (euclidLowerOrthant q)))) :
    Tendsto ν atTop (𝓝 L) := by
  refine tendsto_of_isTightMeasureSet_of_forall_ultrafilter ?_ fun U ρ hU hρ => ?_
  · have := isTightMeasureSet_of_tendsto_measure_euclidLowerOrthant
      (ν := fun n => (ν n : Measure (EuclideanSpace ℝ ι))) (L := (L : Measure _)) hQ h
    simpa [range] using this
  · -- identification of the limit through the distribution function
    have hQρ : ∀ q ∈ Q, (L : Measure (EuclideanSpace ℝ ι)) (euclidLowerOrthant q) ≤
          (ρ : Measure (EuclideanSpace ℝ ι)) (euclidLowerOrthant q) ∧
        (ρ : Measure (EuclideanSpace ℝ ι)) (euclidStrictLowerOrthant q) ≤
          (L : Measure (EuclideanSpace ℝ ι)) (euclidLowerOrthant q) := by
      intro q hq
      have hqU := (h q hq).mono_left hU
      constructor
      · rw [← hqU.limsup_eq]
        exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ
          (isClosed_euclidLowerOrthant q)
      · refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ
          (isOpen_euclidStrictLowerOrthant q)).trans ?_
        rw [← hqU.liminf_eq]
        exact liminf_le_liminf (Eventually.of_forall fun n =>
          measure_mono (euclidStrictLowerOrthant_subset_euclidLowerOrthant q))
    have hx : ∀ x, (ρ : Measure (EuclideanSpace ℝ ι)) (euclidLowerOrthant x) =
        (L : Measure (EuclideanSpace ℝ ι)) (euclidLowerOrthant x) := by
      intro x
      have hqm : ∀ m : ℕ, ∃ q ∈ Q, euclidLowerOrthant x ⊆ euclidStrictLowerOrthant q ∧
          euclidLowerOrthant q ⊆ euclidLowerOrthant (shiftDiag x (1 / ((m : ℝ) + 1))) := by
        intro m
        obtain ⟨q, hq, hxq⟩ := hQ x (1 / ((m : ℝ) + 1)) (by positivity)
        exact ⟨q, hq, fun y hy i => (hy i).trans_lt (hxq i).1,
          fun y hy i => (hy i).trans (hxq i).2.le⟩
      refine le_antisymm ?_ ?_
      · refine ge_of_tendsto (tendsto_measure_euclidLowerOrthant_shiftDiag (L : Measure _) x)
          (Eventually.of_forall fun m => ?_)
        obtain ⟨q, hq, h1, h2⟩ := hqm m
        exact (measure_mono h1).trans ((hQρ q hq).2.trans (measure_mono h2))
      · refine ge_of_tendsto (tendsto_measure_euclidLowerOrthant_shiftDiag (ρ : Measure _) x)
          (Eventually.of_forall fun m => ?_)
        obtain ⟨q, hq, h1, h2⟩ := hqm m
        exact (measure_mono (h1.trans (euclidStrictLowerOrthant_subset_euclidLowerOrthant q))).trans
          ((hQρ q hq).1.trans (measure_mono h2))
    exact Subtype.ext (ext_of_euclidLowerOrthant (μ := (ρ : Measure (EuclideanSpace ℝ ι)))
      (ν := (L : Measure (EuclideanSpace ℝ ι))) hx)

/-- **Example 1.3.5 (viii)** (pp. 18–19), sufficiency: if `νₙ(−∞, x] → L(−∞, x]` at every
continuity point `x` of the distribution function of `L`, then `νₙ → L` weakly. -/
theorem tendsto_of_tendsto_distribFun {ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    {L : ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (h : ∀ x, ContinuousAt (distribFun (L : Measure (EuclideanSpace ℝ ι))) x →
      Tendsto (fun n => distribFun (ν n : Measure (EuclideanSpace ℝ ι)) x) atTop
        (𝓝 (distribFun (L : Measure (EuclideanSpace ℝ ι)) x))) :
    Tendsto ν atTop (𝓝 L) := by
  obtain ⟨Q, -, hQ, hQL⟩ :=
    exists_countable_euclidLowerOrthant_continuity (L : Measure (EuclideanSpace ℝ ι))
  refine tendsto_of_tendsto_measure_euclidLowerOrthant hQ fun q hq => ?_
  have := ENNReal.tendsto_ofReal (h q (continuousAt_distribFun _ (hQL q hq)))
  convert this using 2 <;> simp [distribFun, measureReal_def, ENNReal.ofReal_toReal]

end Orthant

/-! ### Laplace transforms on `[0, ∞)ᵏ` -/

section Laplace

variable {ι : Type*} [Fintype ι]

/-- The closed nonnegative orthant `[0, ∞)ᵏ`. -/
def nonnegOrthant : Set (EuclideanSpace ℝ ι) := {x | ∀ i, 0 ≤ x i}

omit [Fintype ι] in
theorem isClosed_nonnegOrthant : IsClosed (nonnegOrthant : Set (EuclideanSpace ℝ ι)) := by
  simp only [nonnegOrthant, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)

/-- The bounded continuous function `x ↦ exp(−Σᵢ mᵢ max(xᵢ, 0))`, which equals the Laplace
kernel `x ↦ exp(⟨t, x⟩)` at `t = −m` on `[0, ∞)ᵏ`. -/
noncomputable def expNegPos (m : ι → ℕ) : EuclideanSpace ℝ ι →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.exp (-∑ i, (m i : ℝ) * max (x i) 0), by fun_prop⟩ 1 fun x y => by
      have h1 : ∀ z : EuclideanSpace ℝ ι, 0 < Real.exp (-∑ i, (m i : ℝ) * max (z i) 0) ∧
          Real.exp (-∑ i, (m i : ℝ) * max (z i) 0) ≤ 1 := fun z =>
        ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun i _ =>
          mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))⟩
      obtain ⟨hx0, hx1⟩ := h1 x
      obtain ⟨hy0, hy1⟩ := h1 y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]; constructor <;> linarith

theorem expNegPos_apply (m : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    expNegPos m x = Real.exp (-∑ i, (m i : ℝ) * max (x i) 0) := rfl

theorem expNegPos_pos (m : ι → ℕ) (x : EuclideanSpace ℝ ι) : 0 < expNegPos m x :=
  Real.exp_pos _

theorem expNegPos_le_one (m : ι → ℕ) (x : EuclideanSpace ℝ ι) : expNegPos m x ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))

theorem expNegPos_zero : expNegPos (0 : ι → ℕ) = 1 := by
  ext x; simp [expNegPos_apply]

theorem expNegPos_add (m m' : ι → ℕ) : expNegPos (m + m') = expNegPos m * expNegPos m' := by
  ext x
  simp only [expNegPos_apply, BoundedContinuousFunction.coe_mul, Pi.mul_apply, ← Real.exp_add,
    Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, neg_add]

theorem expNegPos_eq_of_mem {m : ι → ℕ} {x : EuclideanSpace ℝ ι} (hx : x ∈ nonnegOrthant) :
    expNegPos m x = Real.exp (-∑ i, (m i : ℝ) * x i) := by
  rw [expNegPos_apply]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (hx i)]

theorem integral_expNegPos_eq {ρ : Measure (EuclideanSpace ℝ ι)} (hρ : ρ nonnegOrthantᶜ = 0)
    (m : ι → ℕ) :
    ∫ x, expNegPos m x ∂ρ = ∫ x, Real.exp (-∑ i, (m i : ℝ) * x i) ∂ρ := by
  refine integral_congr_ae ?_
  have : ∀ᵐ x ∂ρ, x ∈ nonnegOrthant :=
    (measure_eq_zero_iff_ae_notMem.1 hρ).mono fun x hx => by simpa using hx
  filter_upwards [this] with x hx using expNegPos_eq_of_mem hx

/-- Two finite measures on `[0, ∞)ᵏ` are equal if their Laplace transforms agree at the points
with nonpositive integer coordinates (Example 1.3.5 (B) and the remark on p. 78: "only vectors
`t` with nonpositive integer coordinates are needed to determine the distribution by moments";
Problem 1.3.13, p. 28). The proof applies the Stone–Weierstrass form of uniqueness to the
algebra spanned by the functions `x ↦ exp(−⟨m, x⟩)`, `m ∈ ℕᵏ`, which separate the points of
`[0, ∞)ᵏ`. -/
theorem ext_of_integral_expNegPos {ρ L : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure ρ]
    [IsFiniteMeasure L] (hρ : ρ nonnegOrthantᶜ = 0) (hL : L nonnegOrthantᶜ = 0)
    (h : ∀ m : ι → ℕ, ∫ x, expNegPos m x ∂ρ = ∫ x, expNegPos m x ∂L) : ρ = L := by
  set O : Set (EuclideanSpace ℝ ι) := nonnegOrthant with hOdef
  have hOc : IsClosed O := isClosed_nonnegOrthant
  have : CompleteSpace O := hOc.completeSpace_coe
  have hemb : MeasurableEmbedding (Subtype.val : O → EuclideanSpace ℝ ι) :=
    MeasurableEmbedding.subtypeVal hOc.measurableSet
  have hmap : ∀ (π : Measure (EuclideanSpace ℝ ι)), π Oᶜ = 0 →
      (π.comap Subtype.val).map Subtype.val = π := fun π hπ => by
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem
      ((measure_eq_zero_iff_ae_notMem.1 hπ).mono fun x hx => by simpa using hx)
  suffices hO : ρ.comap (Subtype.val : O → EuclideanSpace ℝ ι) = L.comap Subtype.val by
    rw [← hmap ρ hρ, ← hmap L hL, hO]
  -- the multiplicative family `m ↦ exp(−⟨m, ·⟩)` restricted to the orthant
  let e : Multiplicative (ι → ℕ) →* (O →ᵇ ℝ) :=
    { toFun := fun m => (expNegPos (Multiplicative.toAdd m)).compContinuous
        ⟨Subtype.val, continuous_subtypeVal⟩
      map_one' := by ext x; simp [expNegPos_apply]
      map_mul' := fun m m' => by
        ext x
        simp only [toAdd_mul, expNegPos_add, BoundedContinuousFunction.compContinuous_apply,
          ContinuousMap.coe_mk, BoundedContinuousFunction.coe_mul, Pi.mul_apply] }
  have he : ∀ m x, e m x = expNegPos (Multiplicative.toAdd m) (x : EuclideanSpace ℝ ι) :=
    fun _ _ => rfl
  have hint : ∀ (π : Measure (EuclideanSpace ℝ ι)), π Oᶜ = 0 → ∀ m,
      ∫ x, e m x ∂(π.comap Subtype.val) = ∫ x, expNegPos (Multiplicative.toAdd m) x ∂π :=
    fun π hπ m => by
      conv_rhs => rw [← hmap π hπ]
      rw [hemb.integral_map]
      rfl
  let A : StarSubalgebra ℝ (O →ᵇ ℝ) := StarAlgebra.adjoin ℝ (MonoidHom.mrange e : Set (O →ᵇ ℝ))
  have hAspan : ∀ g ∈ A, g ∈ Submodule.span ℝ (MonoidHom.mrange e : Set (O →ᵇ ℝ)) := by
    intro g hg
    have hst : ∀ f : O →ᵇ ℝ, star f = f := fun f => by ext x; simp
    have hstar : star (MonoidHom.mrange e : Set (O →ᵇ ℝ)) = MonoidHom.mrange e := by
      ext f; rw [Set.mem_star, hst]
    have h1 : g ∈ (A.toSubalgebra) := hg
    rw [StarAlgebra.adjoin_toSubalgebra, hstar, union_self] at h1
    have h2 : g ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (MonoidHom.mrange e : Set (O →ᵇ ℝ))) :=
      h1
    rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at h2
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (𝕜 := ℝ) (A := A) ?_ fun g hg => ?_
  · intro x y hxy
    have hne : (x : EuclideanSpace ℝ ι) ≠ y := fun h' => hxy (Subtype.ext h')
    obtain ⟨i, hi⟩ : ∃ i, (x : EuclideanSpace ℝ ι) i ≠ (y : EuclideanSpace ℝ ι) i := by
      by_contra hno
      push Not at hno
      exact hne (WithLp.ofLp_injective 2 (funext hno))
    classical
    set g := e (Multiplicative.ofAdd (Pi.single i 1))
    have hgA : g ∈ A := StarAlgebra.subset_adjoin _ _ ⟨_, rfl⟩
    refine ⟨⇑(BoundedContinuousFunction.toContinuousMapStarₐ ℝ g),
      ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ g, ⟨g, hgA, rfl⟩, rfl⟩, ?_⟩
    show g x ≠ g y
    rw [he, he, toAdd_ofAdd, expNegPos_eq_of_mem x.2, expNegPos_eq_of_mem y.2]
    intro heq
    apply hi
    have := Real.exp_injective heq
    simpa [Pi.single_apply] using this
  · refine Submodule.span_induction (p := fun g _ =>
      ∫ x, g x ∂(ρ.comap Subtype.val) = ∫ x, g x ∂(L.comap Subtype.val)) ?_ ?_ ?_ ?_ (hAspan g hg)
    · rintro _ ⟨m, rfl⟩
      rw [hint ρ hρ, hint L hL, h]
    · simp
    · intro f g _ _ hf hg
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (f.integrable _) (g.integrable _),
        integral_add (f.integrable _) (g.integrable _), hf, hg]
    · intro c f _ hf
      simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hf]

theorem expNegPos_nsmul (m : ι → ℕ) (i : ℕ) : expNegPos (i • m) = expNegPos m ^ i := by
  induction i with
  | zero => simp [expNegPos_zero]
  | succ i ih => rw [succ_nsmul, expNegPos_add, ih, pow_succ]

section LaplaceTail

variable [DecidableEq ι]

/-- The tail function `x ↦ (1 − exp(−max(xⱼ, 0)))ᴺ`, a polynomial in the Laplace kernels. -/
noncomputable def laplaceTail (j : ι) (N : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 - expNegPos (Pi.single j 1) x) ^ N

theorem continuous_laplaceTail (j : ι) (N : ℕ) : Continuous (laplaceTail j N) :=
  (continuous_const.sub (expNegPos _).continuous).pow N

theorem laplaceTail_nonneg (j : ι) (N : ℕ) (x : EuclideanSpace ℝ ι) : 0 ≤ laplaceTail j N x :=
  pow_nonneg (by linarith [expNegPos_le_one (Pi.single j 1) x]) N

theorem laplaceTail_le_one (j : ι) (N : ℕ) (x : EuclideanSpace ℝ ι) : laplaceTail j N x ≤ 1 :=
  pow_le_one₀ (by linarith [expNegPos_le_one (Pi.single j 1) x])
    (by linarith [expNegPos_pos (Pi.single j 1) x])

theorem integrable_laplaceTail (j : ι) (N : ℕ) (ρ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ρ] : Integrable (laplaceTail j N) ρ :=
  Integrable.of_bound (continuous_laplaceTail j N).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (laplaceTail_nonneg j N x)]
      exact laplaceTail_le_one j N x)

/-- The binomial expansion of the integral of the tail function. -/
theorem integral_laplaceTail (j : ι) (N : ℕ) (ρ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ρ] : ∫ x, laplaceTail j N x ∂ρ = ∑ i ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ i * (N.choose i : ℝ) * ∫ x, expNegPos (i • Pi.single j 1) x ∂ρ := by
  have hpt : ∀ x, laplaceTail j N x = ∑ i ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ i * (N.choose i : ℝ) * expNegPos (i • Pi.single j 1) x := fun x => by
    rw [laplaceTail, sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expNegPos_nsmul, BoundedContinuousFunction.coe_pow, Pi.pow_apply, neg_pow, one_pow,
      mul_one]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => ((expNegPos _).integrable ρ).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem tendsto_integral_laplaceTail_atTop (j : ι) (ρ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ρ] : Tendsto (fun N => ∫ x, laplaceTail j N x ∂ρ) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂ρ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun N => (continuous_laplaceTail j N).aestronglyMeasurable) (integrable_const 1)
    (fun N => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (laplaceTail_nonneg j N x)]
      exact laplaceTail_le_one j N x) (Eventually.of_forall fun x => ?_)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith [expNegPos_le_one (Pi.single j 1) x])
    (by linarith [expNegPos_pos (Pi.single j 1) x])

/-- On `{xⱼ > M}` with `M ≥ 0` the tail function is at least `(1 − e^{−M})ᴺ`. -/
theorem pow_le_laplaceTail (j : ι) (N : ℕ) {M : ℝ} (hM : 0 ≤ M) {x : EuclideanSpace ℝ ι}
    (hx : M < x j) : (1 - Real.exp (-M)) ^ N ≤ laplaceTail j N x := by
  classical
  have hy : expNegPos (Pi.single j 1) x = Real.exp (-x j) := by
    rw [expNegPos_apply]
    congr 1
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
    simp [max_eq_left (hM.trans hx.le)]
  rw [laplaceTail, hy]
  exact pow_le_pow_left₀ (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hM)])
    (by linarith [Real.exp_lt_exp.2 (neg_lt_neg hx)]) N

end LaplaceTail

/-- Tightness from convergence of the Laplace transforms at the nonpositive integer points, for
measures on `[0, ∞)ᵏ` (the first step of Example 1.3.5 (B) in its refined form, p. 78). -/
theorem isTightMeasureSet_of_tendsto_integral_expNegPos {ν : ℕ → Measure (EuclideanSpace ℝ ι)}
    [∀ n, IsProbabilityMeasure (ν n)] {L : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure L]
    (hν : ∀ n, ν n nonnegOrthantᶜ = 0)
    (h : ∀ m : ι → ℕ, Tendsto (fun n => ∫ x, expNegPos m x ∂ν n) atTop
      (𝓝 (∫ x, expNegPos m x ∂L))) :
    IsTightMeasureSet (range ν) := by
  classical
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε' := by
    rcases eq_or_ne ε' ⊤ with h' | h'
    · exact ⟨1, one_pos, h' ▸ le_top⟩
    · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' h', (ENNReal.ofReal_toReal h').le⟩
  set k : ℕ := Fintype.card ι
  set η : ℝ := δ / (2 * (k + 1)) with hηdef
  have hη : 0 < η := by positivity
  -- one power `N` that makes all the limiting tails small
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j, ∫ x, laplaceTail j N x ∂L < η := by
    have := (Filter.eventually_all (ι := ι)).2 fun j =>
      (tendsto_integral_laplaceTail_atTop j L).eventually (gt_mem_nhds hη)
    exact this.exists
  -- a level `M ≥ 0` with `(1 − e^{−M})ᴺ ≥ 1/2`
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ (1 / 2 : ℝ) ≤ (1 - Real.exp (-M)) ^ N := by
    have hlim : Tendsto (fun M : ℝ => (1 - Real.exp (-M)) ^ N) atTop (𝓝 1) := by
      have : Tendsto (fun M : ℝ => 1 - Real.exp (-M)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero)
      simpa using this.pow N
    obtain ⟨M, hM⟩ := ((hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (eventually_ge_atTop 0)).exists
    exact ⟨M, hM.2, hM.1.le⟩
  have hmarkov : ∀ (ρ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ρ] (j : ι),
      ρ {x | M < x j} ≤ ENNReal.ofReal (2 * ∫ x, laplaceTail j N x ∂ρ) := by
    intro ρ _ j
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => laplaceTail_nonneg j N x) (integrable_laplaceTail j N ρ)
      (1 / 2)
    have h2 : ρ.real {x | M < x j} ≤ ρ.real {x | 1 / 2 ≤ laplaceTail j N x} :=
      measureReal_mono fun x hx => hM.trans (pow_le_laplaceTail j N hM0 hx)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set R : ℝ := (k + 1) * M
  have hsub : ∀ r, R ≤ r → {x : EuclideanSpace ℝ ι | r < ‖x‖} ⊆
      nonnegOrthantᶜ ∪ ⋃ j, {x | M < x j} := by
    intro r hr x hx
    by_contra hno
    simp only [mem_union, mem_compl_iff, not_not, mem_iUnion, not_or, not_exists, mem_ofPred_eq,
      not_lt] at hno
    obtain ⟨hxO, hxM⟩ := hno
    have hnorm : ‖x‖ ≤ R := by
      calc ‖x‖ ≤ ∑ i, |x i| := norm_le_sum_abs_coord x
        _ ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => by
            rw [abs_of_nonneg (hxO i)]; exact hxM i
        _ = k * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ R := by nlinarith
    exact absurd hx (not_lt.2 (hnorm.trans hr))
  set G : ℕ → ENNReal := fun n => ENNReal.ofReal (∑ j, 2 * ∫ x, laplaceTail j N x ∂ν n)
  have hG : Tendsto G atTop (𝓝 (ENNReal.ofReal (∑ j, 2 * ∫ x, laplaceTail j N x ∂L))) := by
    refine ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun j _ => (Tendsto.const_mul 2 ?_))
    simp_rw [integral_laplaceTail]
    exact tendsto_finsetSum _ fun i _ => (h _).const_mul _
  have hlim : ENNReal.ofReal (∑ j, 2 * ∫ x, laplaceTail j N x ∂L) ≤ ε' := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hδε
    calc ∑ j, 2 * ∫ x, laplaceTail j N x ∂L ≤ ∑ _j : ι, 2 * η :=
          Finset.sum_le_sum fun j _ => by linarith [hN j]
      _ = k * (2 * η) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ δ := by
          rw [hηdef]
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          rw [show (k : ℝ) * (2 * (δ / (2 * (k + 1)))) = δ * (k / (k + 1)) by field_simp]
          exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith))
  filter_upwards [eventually_ge_atTop R] with r hr
  calc limsup (fun n => ν n {x | r < ‖x‖}) atTop ≤ limsup G atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
        calc ν n {x | r < ‖x‖} ≤ ν n nonnegOrthantᶜ + ν n (⋃ j, {x | M < x j}) :=
              (measure_mono (hsub r hr)).trans (measure_union_le _ _)
          _ ≤ 0 + ∑ j, ν n {x | M < x j} := by
              rw [hν n]; gcongr; exact measure_iUnion_fintype_le _ _
          _ ≤ ∑ j, ENNReal.ofReal (2 * ∫ x, laplaceTail j N x ∂ν n) := by
              rw [zero_add]; exact Finset.sum_le_sum fun j _ => hmarkov (ν n) j
          _ = G n := (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg zero_le_two
                (integral_nonneg fun x => laplaceTail_nonneg j N x)).symm
    _ = _ := hG.limsup_eq
    _ ≤ ε' := hlim

/-- **Example 1.3.5 (B)**, refined to the nonpositive integer points (pp. 18–19 and the remark on
p. 78): if `νₙ` and `L` are probability measures on `[0, ∞)ᵏ` and the Laplace transforms
`∫ exp(⟨t, x⟩) dνₙ(x)` converge to that of `L` for every `t ∈ ℤᵏ` with `t ≤ 0`, then `νₙ → L`
weakly. The functions `expNegPos m` are the Laplace kernels at `t = −m`, made bounded off the
orthant. The book's (B) uses all `t ≤ 0` and a limit function `ψ` with `ψ(t) → 1` as `t ↑ 0`;
here the limit is the Laplace transform of a given `L` on `[0, ∞)ᵏ`, which is the form used in
Theorem 1.13.1 (vi). The construction of `L` from `ψ` is
`exists_tendsto_of_tendsto_integral_exp_sum` (`Weak.LaplaceLimit`). -/
theorem tendsto_of_tendsto_integral_expNegPos {ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    {L : ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hν : ∀ n, (ν n : Measure (EuclideanSpace ℝ ι)) nonnegOrthantᶜ = 0)
    (hL : (L : Measure (EuclideanSpace ℝ ι)) nonnegOrthantᶜ = 0)
    (h : ∀ m : ι → ℕ, Tendsto (fun n => ∫ x, expNegPos m x ∂(ν n : Measure (EuclideanSpace ℝ ι)))
      atTop (𝓝 (∫ x, expNegPos m x ∂(L : Measure (EuclideanSpace ℝ ι))))) :
    Tendsto ν atTop (𝓝 L) := by
  refine tendsto_of_isTightMeasureSet_of_forall_ultrafilter ?_ fun U ρ hU hρ => ?_
  · have := isTightMeasureSet_of_tendsto_integral_expNegPos
      (ι := ι) (ν := fun n => (ν n : Measure (EuclideanSpace ℝ ι)))
      (L := (L : Measure (EuclideanSpace ℝ ι))) hν h
    simpa [range] using this
  · have hρO : (ρ : Measure (EuclideanSpace ℝ ι)) nonnegOrthantᶜ = 0 := by
      refine le_antisymm ?_ zero_le
      refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ
        isClosed_nonnegOrthant.isOpen_compl).trans ?_
      simp [hν]
    refine Subtype.ext (ext_of_integral_expNegPos (ρ := (ρ : Measure (EuclideanSpace ℝ ι)))
      (L := (L : Measure (EuclideanSpace ℝ ι))) hρO hL fun m => ?_)
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ) (expNegPos m)
    exact tendsto_nhds_unique h1 ((h m).mono_left hU)

/-- **Example 1.3.5 (B)** in Laplace-transform notation: for probability measures on `[0, ∞)ᵏ`,
convergence of `∫ exp(−Σᵢ mᵢ xᵢ) dνₙ(x)` for every `m ∈ ℕᵏ` gives weak convergence. -/
theorem tendsto_of_tendsto_integral_exp_neg_nat
    {ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)} {L : ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hν : ∀ n, (ν n : Measure (EuclideanSpace ℝ ι)) nonnegOrthantᶜ = 0)
    (hL : (L : Measure (EuclideanSpace ℝ ι)) nonnegOrthantᶜ = 0)
    (h : ∀ m : ι → ℕ, Tendsto (fun n => ∫ x, Real.exp (-∑ i, (m i : ℝ) * x i)
      ∂(ν n : Measure (EuclideanSpace ℝ ι))) atTop
      (𝓝 (∫ x, Real.exp (-∑ i, (m i : ℝ) * x i) ∂(L : Measure (EuclideanSpace ℝ ι))))) :
    Tendsto ν atTop (𝓝 L) := by
  refine tendsto_of_tendsto_integral_expNegPos hν hL fun m => ?_
  simp_rw [integral_expNegPos_eq (hν _), integral_expNegPos_eq hL]
  exact h m

end Laplace

/-! ### Non-vacuity

The hypotheses of the criteria hold for constant sequences; nondegenerate instances (Dirac
measures at `−(n + 1)⁻¹ (1, 1)` and `(n + 1)⁻¹ (1, 1)`) are the non-vacuity examples of
Theorem 1.13.1 (iii) and (vi) in `EmpiricalProcess.Weak.ConditionalCriteriaEuclidean`, which
apply these criteria. -/

example (L : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
    Tendsto (fun _ : ℕ => L) atTop (𝓝 L) :=
  tendsto_of_tendsto_distribFun fun _ _ => tendsto_const_nhds

example :
    Tendsto (fun _ : ℕ => diracProba (0 : EuclideanSpace ℝ (Fin 2))) atTop
      (𝓝 (diracProba 0)) := by
  have h0 : (diracProba (0 : EuclideanSpace ℝ (Fin 2)) :
      Measure (EuclideanSpace ℝ (Fin 2))) nonnegOrthantᶜ = 0 := by
    rw [diracProba_toMeasure_apply' _ isClosed_nonnegOrthant.isOpen_compl.measurableSet]
    simp [nonnegOrthant]
  exact tendsto_of_tendsto_integral_exp_neg_nat (fun _ => h0) h0 fun _ => tendsto_const_nhds

end EmpiricalProcess
