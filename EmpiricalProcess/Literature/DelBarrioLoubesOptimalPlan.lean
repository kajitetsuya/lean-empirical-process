/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesDuality

/-!
# del Barrio and Loubes (2019): optimal semi-discrete plans without a no-ties condition

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The Kantorovich duality (2) quoted on p. 930 includes the statement that the primal problem
admits an optimal coupling. For a finitely supported `P = ∑ᵢ pᵢ δ_{xᵢ}` the couplings are the
semi-discrete plans `πᵢ` (`IsSemiDiscretePlan`: `πᵢ(𝒴) = pᵢ`, `∑ᵢ πᵢ = Q`). When `Q` puts no
mass on ties, the plan `πᵢ = Q|_{cell i}` of an optimal potential is optimal
(`semiDiscreteCost_eq_of_isMaxOn`). Without that condition the mass of `Q` on the ties has to be
split among the tied atoms. This file proves that an optimal plan always exists when all
weights are positive, for a general cost on a general measurable space, and that every optimal
plan is carried by the closed cells of every optimal potential (complementary slackness).

## Main declarations

* `tieSet c g S` — the points `y` whose set of minimizing indices `{i : y ∈ closedCell c g i}` is
  exactly `S`; for fixed `g` these sets partition `𝒴`.
* `sum_integral_reducedCost` — for every plan `π` and potential `g`,
  `∑ᵢ ∫ (c i − g i − min_j (c j − g j)) dπᵢ = cost(π) − Φ_p(g)`; the integrands are
  nonnegative.
* `measure_compl_closedCell_eq_zero` — **complementary slackness**: an optimal plan gives no
  mass to the complement of the closed cell `i` in its `i`-th component, for every optimal
  potential.
* `exists_isSemiDiscretePlan_planCost_eq` — **existence of an optimal plan without `NoTies`**:
  for all `pᵢ > 0`, a measurable `Q`-integrable cost and any measurable space, there is a plan
  whose cost is the transport cost.
* `not_isSemiDiscretePlan_restrict_dirac`, `exists_optimalPlan_dirac_twoPoint` — non-vacuity:
  for `Q = δ₀`, atoms `0, 1` with weights `1/2` and the quadratic cost, no plan is of the form
  `πᵢ = Q|_{Aᵢ}`, but an optimal plan exists (it splits the atom of `Q`).

## Method and deviations

* Fix an optimal potential `g`. A plan that is carried by the closed cells is determined, up to
  its cost, by finitely many numbers: the masses `w S i = πᵢ(tieSet c g S)`. These lie in a
  compact polytope `W` (`w ≥ 0`, row sums `Q(tieSet c g S)`, column sums `pᵢ`). The continuous
  function `F(w) = ∑_{i ∉ S} w S i` attains its minimum on `W`; evaluating `F` at the masses of
  `ε`-optimal plans and using the reduced-cost identity and Markov's inequality shows that the
  minimum is `0`. A minimizer gives the plan `πᵢ = ∑_S (w S i / Q(tieSet c g S)) Q|_{tieSet c g S}`,
  which is carried by the closed cells and therefore optimal. No weak compactness of plans is
  used.
* The paper quotes the existence of an optimal coupling from Villani (2003), *Topics in Optimal
  Transportation*, Theorem 1.3, for a lower semicontinuous cost on a Polish space. Here the
  cost is any measurable integrable function and the space is arbitrary, but `P` is finitely
  supported.
* Weights `pᵢ = 0` are not covered here (the dual maximum need not be attained); such atoms
  carry no mass in any plan, so the result extends by dropping them (not formalized).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory Filter Finset
open scoped Topology ENNReal

/-! ### The partition by tie patterns -/

section Patterns

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι] {c : ι → 𝒴 → ℝ}

/-- The points whose set of indices minimizing `c j y − g j` is exactly `S`. -/
def tieSet (c : ι → 𝒴 → ℝ) (g : ι → ℝ) (S : Finset ι) : Set 𝒴 :=
  {y | ∀ i, y ∈ closedCell c g i ↔ i ∈ S}

omit [Fintype ι] [Nonempty ι] in
theorem pairwiseDisjoint_tieSet (g : ι → ℝ) (s : Set (Finset ι)) :
    s.PairwiseDisjoint (tieSet c g) := by
  intro S _ S' _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  exact hne (Finset.ext fun i => (hy i).symm.trans (hy' i))

omit [Nonempty ι] in
theorem iUnion_tieSet (g : ι → ℝ) : ⋃ S ∈ (univ : Finset (Finset ι)), tieSet c g S = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun y => Set.mem_biUnion (x := univ.filter
    fun i => y ∈ closedCell c g i) (mem_univ _) fun i => ?_
  simp

omit [Fintype ι] [Nonempty ι] in
theorem tieSet_subset_closedCell (g : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    tieSet c g S ⊆ closedCell c g i :=
  fun _ hy => (hy i).2 hi

omit [Fintype ι] [Nonempty ι] in
theorem tieSet_subset_compl_closedCell (g : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S) :
    tieSet c g S ⊆ (closedCell c g i)ᶜ :=
  fun _ hy hc => hi ((hy i).1 hc)

theorem compl_closedCell_eq (g : ι → ℝ) (i : ι) :
    (closedCell c g i)ᶜ = {y | 0 < c i y - g i - cMin c g y} := by
  ext y
  have h : y ∈ closedCell c g i ↔ c i y - g i ≤ cMin c g y := le_cMin_iff.symm
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, h, not_le, sub_pos]

theorem reducedCost_nonneg (g : ι → ℝ) (i : ι) (y : 𝒴) : 0 ≤ c i y - g i - cMin c g y := by
  linarith [cMin_le c g y i]

variable [MeasurableSpace 𝒴]

omit [Nonempty ι] in
theorem measurableSet_closedCell (hcm : ∀ i, Measurable (c i)) (g : ι → ℝ) (i : ι) :
    MeasurableSet (closedCell c g i) := by
  have : closedCell c g i = ⋂ j, {y | c i y - g i ≤ c j y - g j} := by
    ext y
    simp [closedCell]
  rw [this]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le ((hcm i).sub measurable_const) ((hcm j).sub measurable_const)

omit [Nonempty ι] in
theorem measurableSet_tieSet (hcm : ∀ i, Measurable (c i)) (g : ι → ℝ) (S : Finset ι) :
    MeasurableSet (tieSet c g S) := by
  have : tieSet c g S = ⋂ i, {y | y ∈ closedCell c g i ↔ i ∈ S} := by
    ext y
    simp [tieSet]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ S
  · have : {y | y ∈ closedCell c g i ↔ i ∈ S} = closedCell c g i := by
      ext y
      simp [hi]
    rw [this]
    exact measurableSet_closedCell hcm g i
  · have : {y | y ∈ closedCell c g i ↔ i ∈ S} = (closedCell c g i)ᶜ := by
      ext y
      simp [hi]
    rw [this]
    exact (measurableSet_closedCell hcm g i).compl

omit [Nonempty ι] in
theorem sum_measureReal_tieSet (hcm : ∀ i, Measurable (c i)) (g : ι → ℝ) (ν : Measure 𝒴)
    [IsFiniteMeasure ν] : ∑ S, ν.real (tieSet c g S) = ν.real Set.univ := by
  rw [← measureReal_biUnion_finset (pairwiseDisjoint_tieSet g _)
    (fun S _ => measurableSet_tieSet hcm g S), iUnion_tieSet]

omit [Nonempty ι] in
theorem sum_measureReal_tieSet_notMem_le [DecidableEq ι] (hcm : ∀ i, Measurable (c i)) (g : ι → ℝ)
    (ν : Measure 𝒴) [IsFiniteMeasure ν] (i : ι) :
    ∑ S ∈ univ.filter (fun S : Finset ι => i ∉ S), ν.real (tieSet c g S) ≤
      ν.real (closedCell c g i)ᶜ := by
  rw [← measureReal_biUnion_finset (pairwiseDisjoint_tieSet g _)
    (fun S _ => measurableSet_tieSet hcm g S)]
  refine measureReal_mono (Set.iUnion₂_subset fun S hS => ?_)
  exact tieSet_subset_compl_closedCell g (mem_filter.1 hS).2

omit [Nonempty ι] in
theorem sum_restrict_tieSet (hcm : ∀ i, Measurable (c i)) (g : ι → ℝ) (Q : Measure 𝒴) :
    ∑ S, Q.restrict (tieSet c g S) = Q := by
  ext s hs
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.restrict_apply hs]
  rw [← measure_biUnion_finset (fun S _ S' _ h => ((pairwiseDisjoint_tieSet g Set.univ)
      (Set.mem_univ S) (Set.mem_univ S') h).mono Set.inter_subset_right Set.inter_subset_right)
    (fun S _ => hs.inter (measurableSet_tieSet hcm g S)), ← Set.inter_iUnion₂, iUnion_tieSet,
    Set.inter_univ]

end Patterns

/-! ### Reduced costs and complementary slackness -/

section Slackness

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒴] {Q : Measure 𝒴}
  {c : ι → 𝒴 → ℝ} {p : ι → ℝ}

omit [Nonempty ι] in
theorem sum_measureReal_of_isSemiDiscretePlan [IsFiniteMeasure Q] {π : ι → Measure 𝒴}
    (hπ : IsSemiDiscretePlan Q p π) (s : Set 𝒴) : ∑ i, (π i).real s = Q.real s := by
  rw [measureReal_def, ← hπ.sum, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.toReal_sum fun i _ => ne_top_of_le_ne_top (measure_ne_top Q s)
      (Measure.le_iff'.1 (hπ.le i) s)]
  rfl

/-- **Reduced-cost identity**: for a plan `π` and a potential `g`, the plan cost exceeds the
dual objective by `∑ᵢ ∫ (c i − g i − min_j (c j − g j)) dπᵢ`, a sum of integrals of nonnegative
functions (`reducedCost_nonneg`). -/
theorem sum_integral_reducedCost [IsFiniteMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 ≤ p i) {π : ι → Measure 𝒴}
    (hπ : IsSemiDiscretePlan Q p π) (g : ι → ℝ) :
    ∑ i, ∫ y, (c i y - g i - cMin c g y) ∂(π i) =
      semiDiscretePlanCost c π - semiDiscreteDual p c Q g := by
  have hint : ∀ i, Integrable (cMin c g) (π i) := fun i =>
    (integrable_cMin hcm hci g).mono_measure (hπ.le i)
  have hQ : ∫ y, cMin c g y ∂Q = ∑ i, ∫ y, cMin c g y ∂(π i) := by
    conv_lhs => rw [← hπ.sum]
    exact integral_finsetSum_measure fun i _ => hint i
  have hterm : ∀ i, ∫ y, (c i y - g i - cMin c g y) ∂(π i) =
      ∫ y, c i y ∂(π i) - p i * g i - ∫ y, cMin c g y ∂(π i) := by
    intro i
    have : IsFiniteMeasure (π i) := isFiniteMeasure_of_le Q (hπ.le i)
    have h1 : ∫ y, (c i y - g i - cMin c g y) ∂(π i) =
        ∫ y, (c i y - g i) ∂(π i) - ∫ y, cMin c g y ∂(π i) :=
      integral_sub (((hci i).mono_measure (hπ.le i)).sub (integrable_const _)) (hint i)
    have h2 : ∫ y, (c i y - g i) ∂(π i) = ∫ y, c i y ∂(π i) - ∫ _y, g i ∂(π i) :=
      integral_sub ((hci i).mono_measure (hπ.le i)) (integrable_const _)
    rw [h1, h2, integral_const, hπ.measureReal_univ (hp i), smul_eq_mul]
  simp only [hterm, semiDiscretePlanCost, semiDiscreteDual, hQ, sum_sub_distrib]
  ring

/-- **Complementary slackness**: if `π` is an optimal plan and `g` an optimal potential (all
`pᵢ > 0`), then `πᵢ` gives no mass to the complement of the closed cell of `i`; equivalently
`c i = g i + min_j (c j − g j)` holds `πᵢ`-almost everywhere. No assumption on ties is made. -/
theorem measure_compl_closedCell_eq_zero [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {π : ι → Measure 𝒴} (hπ : IsSemiDiscretePlan Q p π)
    (hopt : semiDiscretePlanCost c π = semiDiscreteCost Q p c) {g : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) (i : ι) :
    π i (closedCell c g i)ᶜ = 0 := by
  have hsum := sum_integral_reducedCost hcm hci (fun i => (hp i).le) hπ g
  rw [hopt, semiDiscreteCost_eq_semiDiscreteDual hcm hci hp hp1 hg, sub_self] at hsum
  have hint : ∀ i, Integrable (fun y => c i y - g i - cMin c g y) (π i) := fun i =>
    (((hci i).sub (integrable_const _)).sub (integrable_cMin hcm hci g)).mono_measure (hπ.le i)
  have hnn : ∀ i, 0 ≤ ∫ y, (c i y - g i - cMin c g y) ∂(π i) := fun i =>
    integral_nonneg fun y => reducedCost_nonneg g i y
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hsum i (mem_univ i)
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => reducedCost_nonneg g i y) (hint i)).1 hi
  rw [compl_closedCell_eq]
  refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hae)
  simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hy ⊢
  exact hy.ne'

/-- Markov's bound on the mass that a plan puts outside the closed cells: for `δ > 0`,
`∑ᵢ πᵢ((closed cell i)ᶜ) ≤ (cost(π) − Φ_p(g))/δ + ∑ᵢ Q{0 < c i − g i − min_j (c j − g j) < δ}`. -/
theorem sum_measureReal_compl_closedCell_le [IsFiniteMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 ≤ p i) {π : ι → Measure 𝒴}
    (hπ : IsSemiDiscretePlan Q p π) (g : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ i, (π i).real (closedCell c g i)ᶜ ≤
      (semiDiscretePlanCost c π - semiDiscreteDual p c Q g) / δ +
        ∑ i, Q.real {y | 0 < c i y - g i - cMin c g y ∧ c i y - g i - cMin c g y < δ} := by
  rw [← sum_integral_reducedCost hcm hci hp hπ g, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have : IsFiniteMeasure (π i) := isFiniteMeasure_of_le Q (hπ.le i)
  set r : 𝒴 → ℝ := fun y => c i y - g i - cMin c g y with hr
  have hrm : Measurable r := ((hcm i).sub measurable_const).sub (measurable_cMin hcm g)
  have hint : Integrable r (π i) :=
    (((hci i).sub (integrable_const _)).sub (integrable_cMin hcm hci g)).mono_measure (hπ.le i)
  have hsub : (closedCell c g i)ᶜ ⊆ {y | δ ≤ r y} ∪ {y | 0 < r y ∧ r y < δ} := by
    rw [compl_closedCell_eq]
    intro y hy
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hy ⊢
    rcases le_or_gt δ (r y) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  have h1 := measureReal_le_integral_div (fun y => reducedCost_nonneg g i y) hint hδ
  have h2 : (π i).real {y | 0 < r y ∧ r y < δ} ≤ Q.real {y | 0 < r y ∧ r y < δ} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top Q _) (Measure.le_iff'.1 (hπ.le i) _)
  calc (π i).real (closedCell c g i)ᶜ
      ≤ (π i).real ({y | δ ≤ r y} ∪ {y | 0 < r y ∧ r y < δ}) := measureReal_mono hsub
    _ ≤ (π i).real {y | δ ≤ r y} + (π i).real {y | 0 < r y ∧ r y < δ} :=
        measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- The `Q`-mass of `{0 < f < 1/(n+1)}` tends to `0`. -/
theorem tendsto_measureReal_pos_lt_one_div [IsFiniteMeasure Q] {f : 𝒴 → ℝ}
    (hf : Measurable f) :
    Tendsto (fun n : ℕ => Q.real {y | 0 < f y ∧ f y < 1 / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
  set s : ℕ → Set 𝒴 := fun n => {y | 0 < f y ∧ f y < 1 / ((n : ℝ) + 1)}
  have hs : ∀ n, MeasurableSet (s n) := fun n =>
    (measurableSet_lt (measurable_const (a := 0)) hf).inter
      (measurableSet_lt hf (measurable_const (a := 1 / ((n : ℝ) + 1))))
  have hanti : Antitone s := by
    intro m n hmn y hy
    refine ⟨hy.1, hy.2.trans_le ?_⟩
    gcongr
  have hempty : (⋂ n, s n) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y hy => ?_
    rw [Set.mem_iInter] at hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hy 0).1
    exact lt_asymm (hy n).2 hn
  have h := tendsto_measure_iInter_atTop (μ := Q) (fun n => (hs n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top Q _⟩
  rw [hempty, measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

end Slackness

/-! ### Existence of an optimal plan -/

section Existence

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒴] {Q : Measure 𝒴}
  {c : ι → 𝒴 → ℝ} {p : ι → ℝ}

/-- **Existence of an optimal semi-discrete plan without `NoTies`** (the attainment part of the
Kantorovich duality (2), p. 930, for finitely supported `P`): for `P = ∑ᵢ pᵢ δ_{xᵢ}` with all
`pᵢ > 0`, a probability `Q` and measurable `Q`-integrable costs `c i = c(xᵢ, ·)` on any
measurable space, some plan attains the transport cost. By
`measure_compl_closedCell_eq_zero`, every such plan is carried by the closed cells of every
optimal potential; when `Q` has ties, the mass on a tie is split among the tied atoms. -/
theorem exists_isSemiDiscretePlan_planCost_eq [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) :
    ∃ π, IsSemiDiscretePlan Q p π ∧ semiDiscretePlanCost c π = semiDiscreteCost Q p c := by
  classical
  obtain ⟨g, -, hval⟩ := semiDiscreteCost_eq_max_of_pos hcm hci hp hp1
  set qS : Finset ι → ℝ := fun S => Q.real (tieSet c g S) with hqS
  set W : Set (Finset ι → ι → ℝ) := {w | (∀ S i, 0 ≤ w S i) ∧ (∀ S, ∑ i, w S i = qS S) ∧
    ∀ i, ∑ S, w S i = p i} with hWdef
  set F : (Finset ι → ι → ℝ) → ℝ :=
    fun w => ∑ i, ∑ S ∈ univ.filter (fun S : Finset ι => i ∉ S), w S i with hFdef
  -- the masses of a plan on the tie sets
  have hwOf : ∀ π, IsSemiDiscretePlan Q p π →
      (fun S i => (π i).real (tieSet c g S)) ∈ W := by
    intro π hπ
    refine ⟨fun S i => measureReal_nonneg, fun S => sum_measureReal_of_isSemiDiscretePlan hπ _,
      fun i => ?_⟩
    have : IsFiniteMeasure (π i) := isFiniteMeasure_of_le Q (hπ.le i)
    rw [sum_measureReal_tieSet hcm g (π i), hπ.measureReal_univ (hp i).le]
  have hFle : ∀ π, IsSemiDiscretePlan Q p π →
      F (fun S i => (π i).real (tieSet c g S)) ≤ ∑ i, (π i).real (closedCell c g i)ᶜ := by
    intro π hπ
    refine sum_le_sum fun i _ => ?_
    have : IsFiniteMeasure (π i) := isFiniteMeasure_of_le Q (hπ.le i)
    exact sum_measureReal_tieSet_notMem_le hcm g (π i) i
  -- compactness of `W`
  have hqS1 : ∀ S, qS S ≤ 1 := fun S => measureReal_le_one
  have hWb : Bornology.IsBounded W := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun w hw => ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro S
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 S i)]
    calc w S i ≤ ∑ j, w S j :=
          single_le_sum (f := fun j => w S j) (fun j _ => hw.1 S j) (mem_univ i)
      _ = qS S := hw.2.1 S
      _ ≤ 1 := hqS1 S
  have hWc : IsClosed W := by
    have hWeq : W = (⋂ S, ⋂ i, {w : Finset ι → ι → ℝ | 0 ≤ w S i}) ∩
        ((⋂ S, {w : Finset ι → ι → ℝ | ∑ i, w S i = qS S}) ∩
          ⋂ i, {w : Finset ι → ι → ℝ | ∑ S, w S i = p i}) := by
      ext w
      simp only [hWdef, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    have c1 : ∀ S i, Continuous fun w : Finset ι → ι → ℝ => w S i := fun S i =>
      (continuous_apply i).comp (continuous_apply S)
    have c2 : ∀ S, Continuous fun w : Finset ι → ι → ℝ => ∑ i, w S i := fun S =>
      continuous_finsetSum _ fun i _ => c1 S i
    have c3 : ∀ i, Continuous fun w : Finset ι → ι → ℝ => ∑ S, w S i := fun i =>
      continuous_finsetSum _ fun S _ => c1 S i
    rw [hWeq]
    exact (isClosed_iInter fun S => isClosed_iInter fun i =>
      isClosed_le continuous_const (c1 S i)).inter
      ((isClosed_iInter fun S => isClosed_eq (c2 S) continuous_const).inter
      (isClosed_iInter fun i => isClosed_eq (c3 i) continuous_const))
  have hWK : IsCompact W := Metric.isCompact_of_isClosed_isBounded hWc hWb
  have hFc : Continuous F := by fun_prop
  obtain ⟨w, hwW, hwmin⟩ := hWK.exists_isMinOn
    ⟨_, hwOf _ (isSemiDiscretePlan_smul (fun i => (hp i).le) hp1)⟩ hFc.continuousOn
  -- the minimum of `F` on `W` is `0`
  have hF0 : F w ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    rw [zero_add]
    set t : ℕ → ℝ := fun n => ∑ i, Q.real
      {y | 0 < c i y - g i - cMin c g y ∧ c i y - g i - cMin c g y < 1 / ((n : ℝ) + 1)}
    have ht : Tendsto t atTop (𝓝 0) := by
      have := tendsto_finsetSum (univ : Finset ι) fun i _ =>
        tendsto_measureReal_pos_lt_one_div (Q := Q)
          (f := fun y => c i y - g i - cMin c g y)
          (((hcm i).sub measurable_const).sub (measurable_cMin hcm g))
      simpa [t] using this
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (half_pos hη))).exists
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have : Nonempty {π : ι → Measure 𝒴 // IsSemiDiscretePlan Q p π} :=
      ⟨⟨_, isSemiDiscretePlan_smul (fun i => (hp i).le) hp1⟩⟩
    have hlt : semiDiscreteCost Q p c < semiDiscreteCost Q p c + δ * (η / 2) := by
      have : 0 < δ * (η / 2) := by positivity
      linarith
    obtain ⟨⟨π, hπ⟩, hπc⟩ := exists_lt_of_ciInf_lt hlt
    have h1 := sum_measureReal_compl_closedCell_le hcm hci (fun i => (hp i).le) hπ g hδ
    have h2 : (semiDiscretePlanCost c π - semiDiscreteDual p c Q g) / δ ≤ η / 2 := by
      rw [div_le_iff₀ hδ]
      have : semiDiscretePlanCost c π < semiDiscreteDual p c Q g + δ * (η / 2) := by
        rw [← hval]
        exact hπc
      linarith
    have h3 := hwmin (hwOf π hπ)
    simp only [Set.mem_ofPred_eq] at h3
    have h4 := hFle π hπ
    have h5 : t n < η / 2 := hn
    simp only [t] at h5
    linarith
  have hFnn : ∀ i, 0 ≤ ∑ S ∈ univ.filter (fun S : Finset ι => i ∉ S), w S i := fun i =>
    sum_nonneg fun S _ => hwW.1 S i
  have hzero : ∀ S i, i ∉ S → w S i = 0 := by
    intro S i hi
    have hF : F w = 0 := le_antisymm hF0 (sum_nonneg fun i _ => hFnn i)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hFnn i).1 hF i (mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun S _ => hwW.1 S i).1 h1 S
      (mem_filter.2 ⟨mem_univ S, hi⟩)
  -- the plan of `w`
  have hwle : ∀ S i, w S i ≤ qS S := fun S i => by
    rw [← hwW.2.1 S]
    exact single_le_sum (f := fun j => w S j) (fun j _ => hwW.1 S j) (mem_univ i)
  have hQS : ∀ S, Q (tieSet c g S) = ENNReal.ofReal (qS S) := fun S =>
    (ofReal_measureReal (measure_ne_top Q _)).symm
  have hcoef : ∀ S i, ENNReal.ofReal (w S i / qS S) * Q (tieSet c g S) =
      ENNReal.ofReal (w S i) := by
    intro S i
    rcases (measureReal_nonneg : 0 ≤ qS S).lt_or_eq with hq | hq
    · rw [hQS, ← ENNReal.ofReal_mul (div_nonneg (hwW.1 S i) hq.le), div_mul_cancel₀ _ hq.ne']
    · have : w S i = 0 := le_antisymm (hq ▸ hwle S i) (hwW.1 S i)
      rw [this, zero_div, ENNReal.ofReal_zero, zero_mul]
  set π : ι → Measure 𝒴 :=
    fun i => ∑ S, ENNReal.ofReal (w S i / qS S) • Q.restrict (tieSet c g S) with hπdef
  have hπ : IsSemiDiscretePlan Q p π := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [hπdef, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
        smul_eq_mul, Measure.restrict_apply_univ, hcoef]
      rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => hwW.1 S i, hwW.2.2 i]
    · calc ∑ i, π i = ∑ S, (∑ i, ENNReal.ofReal (w S i / qS S)) • Q.restrict (tieSet c g S) := by
            simp only [hπdef]
            rw [Finset.sum_comm]
            exact sum_congr rfl fun S _ => (Finset.sum_smul).symm
        _ = ∑ S, Q.restrict (tieSet c g S) := by
            refine sum_congr rfl fun S _ => ?_
            rcases (measureReal_nonneg : 0 ≤ qS S).lt_or_eq with hq | hq
            · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (hwW.1 S i) hq.le,
                ← sum_div, hwW.2.1 S, div_self hq.ne', ENNReal.ofReal_one, one_smul]
            · have h0 : Q.restrict (tieSet c g S) = 0 := by
                rw [Measure.restrict_eq_zero, hQS, show qS S = 0 from hq.symm, ENNReal.ofReal_zero]
              rw [h0, smul_zero]
        _ = Q := sum_restrict_tieSet hcm g Q
  have hslack : ∀ i, π i (closedCell c g i)ᶜ = 0 := by
    intro i
    simp only [hπdef, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_closedCell hcm g i).compl]
    refine sum_eq_zero fun S _ => ?_
    by_cases hi : i ∈ S
    · have : (closedCell c g i)ᶜ ∩ tieSet c g S = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hy.1 (tieSet_subset_closedCell g hi hy.2)
      rw [this, measure_empty, mul_zero]
    · rw [hzero S i hi, zero_div, ENNReal.ofReal_zero, zero_mul]
  have hae : ∀ i, ∀ᵐ y ∂(π i), c i y = g i + cMin c g y := by
    intro i
    refine ae_iff.2 (measure_mono_null (fun y hy => ?_) (hslack i))
    intro hcell
    apply hy
    rw [cMin_eq_of_mem_closedCell hcell]
    ring
  exact ⟨π, hπ, by rw [planCost_eq_semiDiscreteDual hcm hci (fun i => (hp i).le) hπ hae, hval]⟩

end Existence

/-! ### Non-vacuity: a tie of full mass -/

section Example

/-- For `Q = δ₀`, atoms `0, 1` and weights `1/2`, no plan restricts `Q` to sets: `δ₀(A) ∈ {0, 1}`
while each atom must receive mass `1/2`. In particular the cell plan of no potential is a plan. -/
theorem not_isSemiDiscretePlan_restrict_dirac (A : Fin 2 → Set ℝ) :
    ¬ IsSemiDiscretePlan (Measure.dirac (0 : ℝ)) ![1 / 2, 1 / 2]
      fun i => (Measure.dirac (0 : ℝ)).restrict (A i) := by
  intro h
  have hm := h.mass 0
  simp only [Measure.restrict_apply_univ, Matrix.cons_val_zero] at hm
  rcases Measure.dirac_apply_eq_zero_or_one (a := (0 : ℝ)) (s := A 0) with h0 | h1
  · rw [h0] at hm
    have := congrArg ENNReal.toReal hm
    norm_num at this
  · rw [h1] at hm
    have := congrArg ENNReal.toReal hm
    norm_num at this

/-- **Non-vacuity of `exists_isSemiDiscretePlan_planCost_eq`**: for `Q = δ₀`, atoms `0, 1` with
weights `1/2` and the quadratic cost, `NoTies` fails (`not_noTies_dirac_twoPoint`) and no plan
restricts `Q` to sets (`not_isSemiDiscretePlan_restrict_dirac`), but an optimal plan exists and
its cost is `1/2`. -/
theorem exists_optimalPlan_dirac_twoPoint :
    ∃ π, IsSemiDiscretePlan (Measure.dirac (0 : ℝ)) ![1 / 2, 1 / 2] π ∧
      semiDiscretePlanCost twoPointCost π = 1 / 2 := by
  obtain ⟨π, hπ, hc⟩ := exists_isSemiDiscretePlan_planCost_eq (Q := Measure.dirac (0 : ℝ))
    (p := ![1 / 2, 1 / 2]) measurable_twoPointCost integrable_twoPointCost_dirac
    (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_two]; norm_num)
  exact ⟨π, hπ, hc.trans semiDiscreteCost_dirac_twoPoint.2⟩

end Example

end EmpiricalProcess.DelBarrioLoubes
