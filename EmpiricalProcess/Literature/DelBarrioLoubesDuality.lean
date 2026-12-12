/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesFinite
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# del Barrio and Loubes (2019): semi-discrete Kantorovich duality without a no-ties condition

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The proof of Proposition 4.2 (p. 945) writes the transport cost from a finitely supported
`P = ∑ᵢ pᵢ δ_{xᵢ}` to `Q` as the maximum of the semi-discrete dual objective
`Φ_p(g) = ∑ᵢ pᵢ gᵢ + ∫ min_j (c j y − g j) dQ(y)`, quoting Kantorovich duality ((2), p. 930).
`EmpiricalProcess.Literature.DelBarrioLoubesDiscrete` proves this duality when `Q` puts no mass
on the ties of the cost (`NoTies`), where the cells of an optimal potential carry an optimal
plan. This file removes that condition when every weight is positive: if all `pᵢ > 0`, then
for a general cost on a general measurable space `semiDiscreteCost Q p c = max_g Φ_p(g)`.

## Main declarations

* `perturbedCost` — the cost `c i y + ε aᵢ u` on `𝒴 × [0, 1]`, with distinct slopes
  `aᵢ ∈ [0, 1]` (`tieSlope`); `noTies_perturbedCost`: under `Q ⊗ Lebesgue` it has no ties.
* `isSemiDiscretePlan_map_fst` — a plan from `p` to `Q ⊗ Lebesgue` projects to a plan from `p`
  to `Q`, with no larger cost against `c` (`planCost_map_fst_le`).
* `semiDiscreteCost_eq_semiDiscreteDual` — **semi-discrete Kantorovich duality without
  `NoTies`**: for all `pᵢ > 0`, the transport cost equals `Φ_p(g)` at every optimal potential
  `g`; `semiDiscreteCost_eq_max_of_pos`: the dual maximum is attained and equals the cost.
* `semiDiscreteCost_dirac_twoPoint`, `not_noTies_dirac_twoPoint` — non-vacuity: for `Q = δ₀`,
  atoms `0, 1` with weights `1/2` and the quadratic cost, `NoTies` fails and the theorem gives
  the cost `1/2`.

## Method and deviations

* The tie mass is split by an auxiliary uniform variable: on `𝒴 × [0, 1]` the perturbed cost
  has no ties, so the earlier duality applies and its optimal plan projects to a plan for `Q`
  whose cost exceeds `max Φ_p` by at most `ε`. This replaces the Hall-type splitting of the
  mass on ties.
* Only the value is identified here. Existence of an optimal plan without `NoTies`, which splits
  the tie mass among the tied atoms, is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesOptimalPlan`
  (`exists_isSemiDiscretePlan_planCost_eq`).
* The paper works with the quadratic cost on `ℝᵈ` and quotes the general duality (for a lower
  semicontinuous cost on a Polish space, Villani (2003), *Topics in Optimal Transportation*,
  Theorem 1.3). Here the cost is any measurable `Q`-integrable function and `𝒴` any measurable
  space; plans are the semi-discrete plans of `IsSemiDiscretePlan`.
* Weights `pᵢ = 0` are not covered (the dual maximum need not be attained). The finitely
  supported CLT (Theorem 4.3) in `EmpiricalProcess.Literature.DelBarrioLoubesFinite` uses
  `NoTies` only through the duality, at weights that are all positive; it is restated without
  `NoTies` in `EmpiricalProcess.Literature.DelBarrioLoubesGeneralCost`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory Filter Finset unitInterval
open scoped Topology ENNReal

/-! ### The perturbed cost -/

section Perturbation

variable (ι : Type*) [Fintype ι]

/-- Distinct slopes `aᵢ = k(i)/|ι| ∈ [0, 1]` used to break ties. -/
noncomputable def tieSlope (i : ι) : ℝ := ((Fintype.equivFin ι i : ℕ) : ℝ) / Fintype.card ι

variable {ι}

theorem tieSlope_nonneg (i : ι) : 0 ≤ tieSlope ι i := by
  unfold tieSlope
  positivity

theorem tieSlope_le_one (i : ι) : tieSlope ι i ≤ 1 := by
  unfold tieSlope
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (Fintype.equivFin ι i).isLt.le

theorem tieSlope_injective : Function.Injective (tieSlope ι) := by
  intro i j h
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    exact_mod_cast this.ne'
  unfold tieSlope at h
  rw [div_left_inj' hc] at h
  exact (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast h))

variable {𝒴 : Type*}

/-- The perturbed cost `c i y + ε aᵢ u` on `𝒴 × [0, 1]`. -/
noncomputable def perturbedCost (c : ι → 𝒴 → ℝ) (ε : ℝ) (i : ι) (z : 𝒴 × I) : ℝ :=
  c i z.1 + ε * tieSlope ι i * (z.2 : ℝ)

variable {c : ι → 𝒴 → ℝ} {ε : ℝ}

theorem le_perturbedCost (hε : 0 ≤ ε) (i : ι) (z : 𝒴 × I) : c i z.1 ≤ perturbedCost c ε i z := by
  unfold perturbedCost
  have := tieSlope_nonneg i
  have := z.2.2.1
  have : 0 ≤ ε * tieSlope ι i * (z.2 : ℝ) := by positivity
  linarith

theorem perturbedCost_le (hε : 0 ≤ ε) (i : ι) (z : 𝒴 × I) :
    perturbedCost c ε i z ≤ c i z.1 + ε := by
  unfold perturbedCost
  have h1 := tieSlope_le_one i
  have h2 := tieSlope_nonneg i
  have h3 := z.2.2.1
  have h4 := z.2.2.2
  have : tieSlope ι i * (z.2 : ℝ) ≤ 1 := by nlinarith
  nlinarith

variable [MeasurableSpace 𝒴]

theorem measurable_perturbedCost (hcm : ∀ i, Measurable (c i)) (ε : ℝ) (i : ι) :
    Measurable (perturbedCost c ε i) :=
  ((hcm i).comp measurable_fst).add (measurable_const.mul (measurable_subtype_coe.comp
    measurable_snd))

theorem integrable_perturbedCost {Q : Measure 𝒴} [IsFiniteMeasure Q]
    (hci : ∀ i, Integrable (c i) Q) (ε : ℝ) (i : ι) :
    Integrable (perturbedCost c ε i) (Q.prod volume) := by
  have hb : Integrable (fun z : 𝒴 × I => ε * tieSlope ι i * (z.2 : ℝ)) (Q.prod volume) := by
    refine Integrable.of_bound
      (measurable_const.mul (measurable_subtype_coe.comp measurable_snd)).aestronglyMeasurable
      (|ε * tieSlope ι i|) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have : |(z.2 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [z.2.2.1], z.2.2.2⟩
    have h0 := abs_nonneg (ε * tieSlope ι i)
    nlinarith
  exact ((hci i).comp_fst volume).add hb

/-- Under `Q ⊗ Lebesgue` the perturbed cost has no ties (`ε ≠ 0`): for fixed `y`, the tie
`c i y − c j y + ε (aᵢ − aⱼ) u = t` holds for at most one `u`. -/
theorem noTies_perturbedCost {Q : Measure 𝒴} [SFinite Q] (hcm : ∀ i, Measurable (c i))
    (hε : ε ≠ 0) : NoTies (Q.prod volume) (perturbedCost c ε) := by
  intro i j hij t
  have hs : MeasurableSet {z | perturbedCost c ε i z - perturbedCost c ε j z = t} :=
    measurableSet_eq_fun ((measurable_perturbedCost hcm ε i).sub
      (measurable_perturbedCost hcm ε j)) measurable_const
  have hsec : ∀ y : 𝒴, (volume : Measure I)
      (Prod.mk y ⁻¹' {z | perturbedCost c ε i z - perturbedCost c ε j z = t}) = 0 := by
    intro y
    refine Set.Subsingleton.measure_zero (fun u hu v hv => ?_) _
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, perturbedCost] at hu hv
    have hne : ε * (tieSlope ι i - tieSlope ι j) ≠ 0 :=
      mul_ne_zero hε (sub_ne_zero.2 (tieSlope_injective.ne hij))
    have : ε * (tieSlope ι i - tieSlope ι j) * ((u : ℝ) - v) = 0 := by linear_combination hu - hv
    exact Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne))
  rw [Measure.prod_apply hs, lintegral_congr fun y => hsec y, lintegral_zero]

end Perturbation

/-! ### Projecting plans -/

section Projection

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒴] {Q : Measure 𝒴}
  {c : ι → 𝒴 → ℝ} {p : ι → ℝ}

omit [Nonempty ι] in
/-- A plan from `p` to `Q ⊗ Lebesgue` projects to a plan from `p` to `Q`. -/
theorem isSemiDiscretePlan_map_fst [IsProbabilityMeasure Q] {π : ι → Measure (𝒴 × I)}
    (hπ : IsSemiDiscretePlan (Q.prod volume) p π) :
    IsSemiDiscretePlan Q p fun i => (π i).map Prod.fst where
  mass i := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, hπ.mass i]
  sum := by
    ext s hs
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.map_apply measurable_fst hs]
    have h := congrArg (fun μ : Measure (𝒴 × I) => μ (Prod.fst ⁻¹' s)) hπ.sum
    simp only [Measure.coe_finsetSum, Finset.sum_apply] at h
    rw [h, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]

omit [Nonempty ι] in
/-- Projecting a plan does not increase its cost against `c` when the plan cost is measured
against a cost dominating `c ∘ fst`. -/
theorem planCost_map_fst_le [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {ε : ℝ} (hε : 0 ≤ ε) {π : ι → Measure (𝒴 × I)}
    (hπ : IsSemiDiscretePlan (Q.prod volume) p π) :
    semiDiscretePlanCost c (fun i => (π i).map Prod.fst) ≤
      semiDiscretePlanCost (perturbedCost c ε) π := by
  refine sum_le_sum fun i _ => ?_
  rw [integral_map measurable_fst.aemeasurable (hcm i).aestronglyMeasurable]
  exact integral_mono (((hci i).comp_fst volume).mono_measure (hπ.le i))
    ((integrable_perturbedCost hci ε i).mono_measure (hπ.le i))
    fun z => le_perturbedCost hε i z

/-- The dual objective of the perturbed problem exceeds the original one by at most `ε`. -/
theorem semiDiscreteDual_perturbedCost_le [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {ε : ℝ} (hε : 0 ≤ ε) (g : ι → ℝ) :
    semiDiscreteDual p (perturbedCost c ε) (Q.prod volume) g ≤ semiDiscreteDual p c Q g + ε := by
  simp only [semiDiscreteDual]
  have hpt : ∀ z : 𝒴 × I, cMin (perturbedCost c ε) g z ≤ cMin c g z.1 + ε := by
    intro z
    obtain ⟨j, hj⟩ := exists_cMin_eq c g z.1
    have h1 := cMin_le (perturbedCost c ε) g z j
    have h2 := perturbedCost_le (c := c) hε j z
    linarith
  have hint : Integrable (fun z : 𝒴 × I => cMin c g z.1 + ε) (Q.prod volume) :=
    ((integrable_cMin hcm hci g).comp_fst volume).add (integrable_const ε)
  have h1 := integral_mono (integrable_cMin (measurable_perturbedCost hcm ε)
    (integrable_perturbedCost hci ε) g) hint hpt
  rw [integral_add ((integrable_cMin hcm hci g).comp_fst volume) (integrable_const ε),
    integral_fun_fst, integral_const] at h1
  simp only [probReal_univ, smul_eq_mul, one_mul] at h1
  linarith

end Projection

/-! ### Duality -/

section Duality

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒴] {Q : Measure 𝒴}
  {c : ι → 𝒴 → ℝ} {p : ι → ℝ}

/-- `𝒯_c(P, Q) ≤ Φ_p(g) + ε` at an optimal potential `g`, for every `ε > 0`. -/
theorem semiDiscreteCost_le_semiDiscreteDual_add [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) {g : ι → ℝ} (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g)
    {ε : ℝ} (hε : 0 < ε) : semiDiscreteCost Q p c ≤ semiDiscreteDual p c Q g + ε := by
  obtain ⟨g', -, hcost', hplan', hpc'⟩ := semiDiscreteCost_eq_max (Q := Q.prod volume)
    (measurable_perturbedCost hcm ε) (integrable_perturbedCost hci ε)
    (noTies_perturbedCost hcm hε.ne') hp hp1
  have hplan := isSemiDiscretePlan_map_fst hplan'
  have h1 := semiDiscreteCost_le_planCost hcm hci (fun i => (hp i).le) hplan
  have h2 := planCost_map_fst_le hcm hci hε.le hplan'
  have h3 := semiDiscreteDual_perturbedCost_le (p := p) hcm hci hε.le g'
  have h4 : semiDiscreteDual p c Q g' ≤ semiDiscreteDual p c Q g := hg (Set.mem_univ g')
  linarith

/-- **Semi-discrete Kantorovich duality without a no-ties condition** (the duality quoted in
the proof of Proposition 4.2, p. 945): for `P = ∑ᵢ pᵢ δ_{xᵢ}` with all `pᵢ > 0`, a probability
`Q` and measurable `Q`-integrable costs `c i = c(xᵢ, ·)` on any measurable space, the transport
cost equals `Φ_p(g)` at every maximizer `g` of the dual objective. -/
theorem semiDiscreteCost_eq_semiDiscreteDual [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) {g : ι → ℝ} (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) :
    semiDiscreteCost Q p c = semiDiscreteDual p c Q g :=
  le_antisymm (le_of_forall_pos_le_add fun _ hε =>
      semiDiscreteCost_le_semiDiscreteDual_add hcm hci hp hp1 hg hε)
    (semiDiscreteDual_le_semiDiscreteCost hcm hci (fun i => (hp i).le) hp1 g)

/-- **Semi-discrete Kantorovich duality without a no-ties condition**, attainment form: the
dual maximum is attained and equals the transport cost. -/
theorem semiDiscreteCost_eq_max_of_pos [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    ∃ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g ∧
      semiDiscreteCost Q p c = semiDiscreteDual p c Q g := by
  obtain ⟨g, -, hg⟩ := exists_isMaxOn_semiDiscreteDual hcm hci hp hp1 (Classical.arbitrary ι)
  exact ⟨g, hg, semiDiscreteCost_eq_semiDiscreteDual hcm hci hp hp1 hg⟩

end Duality

/-! ### Non-vacuity: all the mass of `Q` on a tie -/

section Example

theorem integrable_twoPointCost_dirac (i : Fin 2) :
    Integrable (twoPointCost i) (Measure.dirac (0 : ℝ)) :=
  integrable_dirac (by simp)

/-- For `Q = δ₀` and atoms `0, 1` the quadratic cost has ties of full `Q`-mass:
`c₀(0) − c₁(0) = −1`. -/
theorem not_noTies_dirac_twoPoint : ¬ NoTies (Measure.dirac (0 : ℝ)) twoPointCost := by
  intro h
  have := h 0 1 (by decide) (-1)
  rw [Measure.dirac_apply_of_mem (by norm_num [twoPointCost])] at this
  exact one_ne_zero this

/-- **Non-vacuity of `semiDiscreteCost_eq_semiDiscreteDual`**: for `Q = δ₀`, atoms `0, 1` with
weights `1/2` and the quadratic cost, `NoTies` fails (`not_noTies_dirac_twoPoint`), the
potential `g = (0, 1)` is optimal and the transport cost is `Φ(g) = 1/2` (half of the mass at
`0` must travel to `1`). -/
theorem semiDiscreteCost_dirac_twoPoint :
    IsMaxOn (semiDiscreteDual ![1 / 2, 1 / 2] twoPointCost (Measure.dirac (0 : ℝ))) Set.univ
        ![0, 1] ∧
      semiDiscreteCost (Measure.dirac (0 : ℝ)) ![1 / 2, 1 / 2] twoPointCost = 1 / 2 := by
  have hval : ∀ g : Fin 2 → ℝ,
      semiDiscreteDual ![1 / 2, 1 / 2] twoPointCost (Measure.dirac (0 : ℝ)) g =
        g 0 / 2 + g 1 / 2 + cMin twoPointCost g 0 := by
    intro g
    simp only [semiDiscreteDual, integral_dirac, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hle : ∀ g : Fin 2 → ℝ,
      semiDiscreteDual ![1 / 2, 1 / 2] twoPointCost (Measure.dirac (0 : ℝ)) g ≤ 1 / 2 := by
    intro g
    rw [hval]
    have h0 := cMin_le twoPointCost g 0 0
    have h1 := cMin_le twoPointCost g 0 1
    simp only [twoPointCost, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
    linarith
  have hat : semiDiscreteDual ![1 / 2, 1 / 2] twoPointCost (Measure.dirac (0 : ℝ)) ![0, 1] =
      1 / 2 := by
    rw [hval]
    have h0 : cMin twoPointCost ![0, 1] 0 = 0 := by
      refine le_antisymm ?_ (le_cMin_iff.2 fun j => ?_)
      · have := cMin_le twoPointCost ![0, 1] 0 0
        simpa [twoPointCost] using this
      · fin_cases j <;> simp [twoPointCost]
    rw [h0]
    simp
  have hmax : IsMaxOn (semiDiscreteDual ![1 / 2, 1 / 2] twoPointCost (Measure.dirac (0 : ℝ)))
      Set.univ ![0, 1] := isMaxOn_iff.2 fun g _ => by
    rw [hat]
    exact hle g
  refine ⟨hmax, ?_⟩
  rw [semiDiscreteCost_eq_semiDiscreteDual measurable_twoPointCost integrable_twoPointCost_dirac
    (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_two]; norm_num) hmax, hat]

end Example

end EmpiricalProcess.DelBarrioLoubes
