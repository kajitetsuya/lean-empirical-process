/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.CentralLimitTheorem

/-!
# del Barrio and Loubes (2019): semi-discrete Kantorovich duality

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

In the proof of Proposition 4.2 (p. 945) the quadratic transport cost from a finitely supported
`P = ∑ᵢ pᵢ δ_{xᵢ}` to a probability `Q` is written, by Kantorovich duality, as
`∑ᵢ pᵢ ‖xᵢ‖² + ∫ ‖y‖² dQ − 2 min_z V(z)` with
`V(z) = ∑ᵢ pᵢ zᵢ + E max_j (⟨xⱼ, Y⟩ − zⱼ)`, `Y ~ Q` (display (11)), and the minimizers of `V`
are characterised by `Q(Aⱼ(z)) = pⱼ`, `Aⱼ(z)` the Laguerre cells. The paper quotes the duality
from the general theory. This file proves it, for a general cost, in the semi-discrete form.

## Setting

`ι` is a finite nonempty index set (the atoms `xᵢ`), `𝒴` a measurable space, `Q` a probability
on `𝒴`, `p : ι → ℝ` the weights and `c : ι → 𝒴 → ℝ` the cost, `c i y = c(xᵢ, y)`, each `c i`
measurable and `Q`-integrable. A *plan* (`IsSemiDiscretePlan`) is a family of measures `πᵢ`
with `πᵢ(𝒴) = pᵢ` and `∑ᵢ πᵢ = Q`; it is the coupling `∑ᵢ δ_{xᵢ} ⊗ πᵢ` of `P` and `Q`, and
every coupling of `P` and `Q` arises in this way from its slices over the atoms (this
identification is a remark, not formalized). The transport cost is
`semiDiscreteCost Q p c = inf_π ∑ᵢ ∫ c i dπᵢ`. For a potential `g : ι → ℝ` the dual objective is
`Φ_p(g) = ∑ᵢ pᵢ gᵢ + ∫ min_j (c j y − g j) dQ(y)` (`semiDiscreteDual`). For the quadratic cost
`c i y = ‖xᵢ − y‖²` and `gᵢ = ‖xᵢ‖² − 2zᵢ`,
`Φ_p(g) = ∑ᵢ pᵢ ‖xᵢ‖² + ∫ ‖y‖² dQ − 2V(z)`, so maximizing `Φ_p` is minimizing `V`.

## Main declarations

* `semiDiscreteDual_le_semiDiscreteCost` — weak duality, for nonnegative weights summing to one.
* `exists_isMaxOn_semiDiscreteDual` — the dual optimum is attained when all `pᵢ > 0`, by
  coercivity (`sub_le_dualBound`, with a bound uniform over weights bounded below) and
  compactness; `Φ_p` is Lipschitz (`continuous_semiDiscreteDual`) and invariant under adding a
  constant to `g` (`semiDiscreteDual_sub_const`).
* `le_measureReal_closedCell`, `measureReal_openCell_le` — first-order conditions at an optimal
  potential, with no assumption on `Q`: `Q(open cell i) ≤ pᵢ ≤ Q(closed cell i)`.
* `measureReal_openCell_eq` — if `Q` puts no mass on ties (`NoTies`), an optimal potential
  satisfies `Q(cell i) = pᵢ` (Proposition 4.2: `∇V(z) = 0`).
* `isMaxOn_semiDiscreteDual_iff` — under `NoTies`, `g` is optimal iff `Q(cell i) = pᵢ` for all
  `i` (Proposition 4.2: `z` minimizes `V` iff `∇V(z) = 0`).
* `semiDiscreteCost_eq_of_isMaxOn`, `semiDiscreteCost_eq_max` — **semi-discrete Kantorovich
  duality**: under `NoTies` and `pᵢ > 0`, `semiDiscreteCost Q p c = max_g Φ_p(g)`, the maximum is
  attained, and the plan `πᵢ = Q|_{cell i}` of an optimal potential (`cellPlan`) is optimal.
* `noTies_sq` — the quadratic cost on `ℝ` with distinct atoms has no ties under a `Q` without
  atoms.

## Deviations and what is not formalized

* The cost is general and `𝒴` is an arbitrary measurable space; the paper's setting is the
  quadratic cost on `ℝᵈ`. The paper's density assumption on `Q` enters only through `NoTies`
  (for the quadratic cost, a density implies `NoTies` since the level sets are hyperplanes; this
  implication is proved here on `ℝ`, `noTies_sq`, and on finite-dimensional inner product
  spaces in `EmpiricalProcess.Literature.DelBarrioLoubesUniqueness`, `noTies_norm_sub_sq`).
  Finite moments of `Q` beyond integrability of the costs are not needed.
* Strong duality is proved here under `NoTies`, together with optimality of the cell plan. The
  equality of values without `NoTies` is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesDuality` (`semiDiscreteCost_eq_semiDiscreteDual`);
  existence of an optimal plan without `NoTies`, which must split the mass on ties, is proved
  in `EmpiricalProcess.Literature.DelBarrioLoubesOptimalPlan`.
* The quadratic reformulation through `V` (the first display of Proposition 4.2) is the change
  of variables above, stated as a remark. The differentiability of `V` and the formula for `∇V`
  are not formalized; the characterisation of optimal potentials by `Q(Aⱼ(z)) = pⱼ`, which is
  what the proof uses, is (`isMaxOn_semiDiscreteDual_iff`).
* The uniqueness of the minimizer of `V` up to constants under the paper's condition (3) is
  proved in `EmpiricalProcess.Literature.DelBarrioLoubesUniqueness`
  (`exists_const_of_isMaxOn_sq`), with the normalisation `g i₀ = 0` in place of the paper's
  `zᵢ + ‖xᵢ‖²/2 ≥ 0`, `∑ᵢ pᵢ (zᵢ + ‖xᵢ‖²/2) = M`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι]

/-! ### The `c`-transform of a finite potential -/

/-- The `c`-transform `y ↦ min_j (c j y − g j)` of a potential `g` on the finite index set. -/
noncomputable def cMin (c : ι → 𝒴 → ℝ) (g : ι → ℝ) (y : 𝒴) : ℝ :=
  univ.inf' univ_nonempty fun j => c j y - g j

variable {c : ι → 𝒴 → ℝ}

theorem cMin_le (c : ι → 𝒴 → ℝ) (g : ι → ℝ) (y : 𝒴) (j : ι) : cMin c g y ≤ c j y - g j :=
  inf'_le _ (mem_univ j)

theorem le_cMin_iff {g : ι → ℝ} {y : 𝒴} {a : ℝ} : a ≤ cMin c g y ↔ ∀ j, a ≤ c j y - g j := by
  simp [cMin, le_inf'_iff]

theorem exists_cMin_eq (c : ι → 𝒴 → ℝ) (g : ι → ℝ) (y : 𝒴) :
    ∃ j, cMin c g y = c j y - g j := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι)) fun j => c j y - g j
  exact ⟨j, hj⟩

theorem cMin_sub_const (c : ι → 𝒴 → ℝ) (g : ι → ℝ) (t : ℝ) (y : 𝒴) :
    cMin c (g - fun _ => t) y = cMin c g y + t := by
  refine le_antisymm ?_ (le_cMin_iff.2 fun j => ?_)
  · obtain ⟨j, hj⟩ := exists_cMin_eq c g y
    have := cMin_le c (g - fun _ => t) y j
    simp only [Pi.sub_apply] at this
    linarith
  · have := cMin_le c g y j
    simp only [Pi.sub_apply]
    linarith

theorem abs_cMin_sub_le (c : ι → 𝒴 → ℝ) (g g' : ι → ℝ) (y : 𝒴) :
    |cMin c g y - cMin c g' y| ≤ ‖g - g'‖ := by
  have key : ∀ g g' : ι → ℝ, cMin c g y - cMin c g' y ≤ ‖g - g'‖ := by
    intro g g'
    obtain ⟨j, hj⟩ := exists_cMin_eq c g' y
    have h1 := cMin_le c g y j
    have h2 : |(g - g') j| ≤ ‖g - g'‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (g - g') j
    have h3 := neg_abs_le ((g - g') j)
    simp only [Pi.sub_apply] at h2 h3
    linarith
  refine abs_sub_le_iff.2 ⟨key g g', ?_⟩
  rw [← norm_neg (g - g'), neg_sub]
  exact key g' g

theorem cMin_eq_fun (c : ι → 𝒴 → ℝ) (g : ι → ℝ) :
    cMin c g = univ.inf' univ_nonempty fun j y => c j y - g j := by
  funext y
  simp [cMin, Finset.inf'_apply]

theorem abs_cMin_le (c : ι → 𝒴 → ℝ) (g : ι → ℝ) (y : 𝒴) :
    |cMin c g y| ≤ ∑ j, |c j y - g j| := by
  obtain ⟨j, hj⟩ := exists_cMin_eq c g y
  rw [hj]
  exact single_le_sum (f := fun j => |c j y - g j|) (fun _ _ => abs_nonneg _) (mem_univ j)

/-- The cells of a potential `g`: the open cell `{y : c i y − g i < c j y − g j, j ≠ i}` (for the
quadratic cost, the interior of the Laguerre cell `Aᵢ(z)` of Proposition 4.2). -/
def openCell (c : ι → 𝒴 → ℝ) (g : ι → ℝ) (i : ι) : Set 𝒴 :=
  {y | ∀ j, j ≠ i → c i y - g i < c j y - g j}

/-- The closed cell `{y : c i y − g i ≤ c j y − g j for all j}` of `g`. -/
def closedCell (c : ι → 𝒴 → ℝ) (g : ι → ℝ) (i : ι) : Set 𝒴 :=
  {y | ∀ j, c i y - g i ≤ c j y - g j}

omit [Fintype ι] [Nonempty ι] in
theorem openCell_subset_closedCell (g : ι → ℝ) (i : ι) : openCell c g i ⊆ closedCell c g i := by
  intro y hy j
  rcases eq_or_ne j i with rfl | hji
  · exact le_rfl
  · exact (hy j hji).le

theorem cMin_eq_of_mem_closedCell {g : ι → ℝ} {i : ι} {y : 𝒴} (hy : y ∈ closedCell c g i) :
    cMin c g y = c i y - g i :=
  le_antisymm (cMin_le c g y i) (le_cMin_iff.2 hy)

omit [Fintype ι] [Nonempty ι] in
theorem disjoint_openCell (g : ι → ℝ) {i i' : ι} (h : i ≠ i') :
    Disjoint (openCell c g i) (openCell c g i') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have := hy i' h.symm
  have := hy' i h
  linarith

variable [MeasurableSpace 𝒴]

theorem measurable_cMin (hcm : ∀ i, Measurable (c i)) (g : ι → ℝ) : Measurable (cMin c g) := by
  rw [cMin_eq_fun]
  exact Finset.inf'_induction _ _ (fun _ hf _ hg => hf.inf hg)
    fun j _ => (hcm j).sub measurable_const

theorem integrable_cMin {Q : Measure 𝒴} [IsFiniteMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (g : ι → ℝ) : Integrable (cMin c g) Q := by
  have hb : Integrable (fun y => ∑ j, |c j y - g j|) Q :=
    integrable_finsetSum _ fun j _ =>
      (((hci j).sub (integrable_const (g j))).abs : Integrable (fun y => |c j y - g j|) Q)
  refine Integrable.mono' hb (measurable_cMin hcm g).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  simpa [Real.norm_eq_abs] using abs_cMin_le c g y

/-! ### The semi-discrete dual objective -/

/-- The semi-discrete dual objective `Φ_p(g) = ∑ᵢ pᵢ gᵢ + ∫ min_j (c j y − g j) dQ(y)`. -/
noncomputable def semiDiscreteDual (p : ι → ℝ) (c : ι → 𝒴 → ℝ) (Q : Measure 𝒴) (g : ι → ℝ) :
    ℝ :=
  ∑ i, p i * g i + ∫ y, cMin c g y ∂Q

variable {Q : Measure 𝒴} {p : ι → ℝ}

theorem semiDiscreteDual_sub_semiDiscreteDual (q p : ι → ℝ) (g : ι → ℝ) :
    semiDiscreteDual q c Q g - semiDiscreteDual p c Q g = ∑ i, (q i - p i) * g i := by
  simp only [semiDiscreteDual, sub_mul, sum_sub_distrib]
  ring

theorem semiDiscreteDual_sub_const [IsProbabilityMeasure Q] (hp1 : ∑ i, p i = 1)
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (g : ι → ℝ) (t : ℝ) :
    semiDiscreteDual p c Q (g - fun _ => t) = semiDiscreteDual p c Q g := by
  simp only [semiDiscreteDual, cMin_sub_const]
  rw [integral_add (integrable_cMin hcm hci g) (integrable_const t)]
  have : ∑ i, p i * (g - (fun _ => t : ι → ℝ)) i = ∑ i, p i * g i - t := by
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
  rw [this]
  simp

theorem abs_integral_cMin_sub_le [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (g g' : ι → ℝ) :
    |∫ y, cMin c g y ∂Q - ∫ y, cMin c g' y ∂Q| ≤ ‖g - g'‖ := by
  rw [← integral_sub (integrable_cMin hcm hci g) (integrable_cMin hcm hci g')]
  have := norm_integral_le_of_norm_le_const (μ := Q)
    (f := fun y => cMin c g y - cMin c g' y) (C := ‖g - g'‖)
    (Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using abs_cMin_sub_le c g g' y)
  simpa [Real.norm_eq_abs] using this

theorem continuous_semiDiscreteDual [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (p : ι → ℝ) : Continuous (semiDiscreteDual p c Q) := by
  have h2 : Continuous fun g : ι → ℝ => ∫ y, cMin c g y ∂Q :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun g g' => by
      simpa [Real.dist_eq, dist_eq_norm] using abs_integral_cMin_sub_le hcm hci g g').continuous
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).add h2

/-- The bound `(∑_j |∫ c j dQ| − ∫ min_j c j dQ)/m` on the oscillation of a potential that is at
least as good as `0` (`sub_le_dualBound`). -/
noncomputable def dualBound (c : ι → 𝒴 → ℝ) (Q : Measure 𝒴) (m : ℝ) : ℝ :=
  (∑ j, |∫ y, c j y ∂Q| - ∫ y, cMin c 0 y ∂Q) / m

/-- **Coercivity of the dual objective**: if all weights are at least `m > 0` and
`Φ_q(0) ≤ Φ_q(g)`, then `g l − g i ≤ dualBound c Q m` for all `i`, `l`. The bound does not
depend on `q`. -/
theorem sub_le_dualBound [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {q : ι → ℝ} {m : ℝ} (hm : 0 < m) (hq : ∀ i, m ≤ q i)
    (hq1 : ∑ i, q i = 1) {g : ι → ℝ}
    (hg : semiDiscreteDual q c Q 0 ≤ semiDiscreteDual q c Q g) (i l : ι) :
    g l - g i ≤ dualBound c Q m := by
  obtain ⟨j, -, hj⟩ := exists_max_image univ g univ_nonempty
  have h0 : semiDiscreteDual q c Q 0 = ∫ y, cMin c 0 y ∂Q := by simp [semiDiscreteDual]
  have h1 : ∫ y, cMin c g y ∂Q ≤ ∫ y, (c j y - g j) ∂Q :=
    integral_mono (integrable_cMin hcm hci g) ((hci j).sub (integrable_const (g j)))
      fun y => cMin_le c g y j
  rw [integral_sub (hci j) (integrable_const _)] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have h2 : ∫ y, c j y ∂Q ≤ ∑ j, |∫ y, c j y ∂Q| :=
    (le_abs_self _).trans (single_le_sum (f := fun j => |∫ y, c j y ∂Q|)
      (fun _ _ => abs_nonneg _) (mem_univ j))
  have h3 : q i * (g j - g i) ≤ ∑ l, q l * (g j - g l) :=
    single_le_sum (f := fun l => q l * (g j - g l))
      (fun l _ => mul_nonneg (hm.le.trans (hq l)) (sub_nonneg.2 (hj l (mem_univ l))))
      (mem_univ i)
  have h4 : ∑ l, q l * (g j - g l) = g j - ∑ l, q l * g l := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
  have h5 : m * (g j - g i) ≤ q i * (g j - g i) :=
    mul_le_mul_of_nonneg_right (hq i) (sub_nonneg.2 (hj i (mem_univ i)))
  have h6 : (g l - g i) * m ≤ (g j - g i) * m :=
    mul_le_mul_of_nonneg_right (by linarith [hj l (mem_univ l)]) hm.le
  rw [dualBound, le_div_iff₀ hm]
  rw [h0] at hg
  simp only [semiDiscreteDual] at hg
  nlinarith

/-- **Existence of an optimal potential** (attainment of the dual): for strictly positive
weights summing to one there is a maximizer of `Φ_q`, normalised by `g i₀ = 0`. -/
theorem exists_isMaxOn_semiDiscreteDual [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {q : ι → ℝ} (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1)
    (i₀ : ι) : ∃ g, g i₀ = 0 ∧ IsMaxOn (semiDiscreteDual q c Q) Set.univ g := by
  obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι)) q
  set m := univ.inf' univ_nonempty q
  have hm : 0 < m := hk ▸ hq k
  have hmq : ∀ i, m ≤ q i := fun i => inf'_le _ (mem_univ i)
  set B := dualBound c Q m
  have hB : 0 ≤ B := by
    simpa using sub_le_dualBound hcm hci hm hmq hq1 (g := 0) le_rfl i₀ i₀
  set K := Metric.closedBall (0 : ι → ℝ) B ∩ {g | g i₀ = 0}
  have hK : IsCompact K :=
    (isCompact_closedBall 0 B).inter_right (isClosed_eq (continuous_apply i₀) continuous_const)
  have h0K : (0 : ι → ℝ) ∈ K := ⟨Metric.mem_closedBall_self hB, rfl⟩
  obtain ⟨g, hgK, hgmax⟩ := hK.exists_isMaxOn ⟨0, h0K⟩
    (continuous_semiDiscreteDual hcm hci q).continuousOn
  refine ⟨g, hgK.2, fun g' _ => ?_⟩
  rw [isMaxOn_iff] at hgmax
  show semiDiscreteDual q c Q g' ≤ semiDiscreteDual q c Q g
  by_cases h : semiDiscreteDual q c Q g' < semiDiscreteDual q c Q 0
  · exact h.le.trans (hgmax 0 h0K)
  push Not at h
  have hmem : (g' - fun _ => g' i₀) ∈ K := by
    refine ⟨?_, by simp⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
    intro l
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_le_iff]
    exact ⟨sub_le_dualBound hcm hci hm hmq hq1 h i₀ l,
      by linarith [sub_le_dualBound hcm hci hm hmq hq1 h l i₀]⟩
  rw [← semiDiscreteDual_sub_const hq1 hcm hci g' (g' i₀)]
  exact hgmax _ hmem

/-! ### Transport plans and weak duality -/

/-- A semi-discrete transport plan from `P = ∑ᵢ pᵢ δ_{xᵢ}` to `Q`: measures `πᵢ` with
`πᵢ(𝒴) = pᵢ` and `∑ᵢ πᵢ = Q` (`πᵢ` is the part of `Q` coupled with the atom `xᵢ`; the coupling is
`∑ᵢ δ_{xᵢ} ⊗ πᵢ`). -/
structure IsSemiDiscretePlan (Q : Measure 𝒴) (p : ι → ℝ) (π : ι → Measure 𝒴) : Prop where
  mass : ∀ i, π i Set.univ = ENNReal.ofReal (p i)
  sum : ∑ i, π i = Q

/-- The cost `∑ᵢ ∫ c i dπᵢ` of a semi-discrete plan. -/
noncomputable def semiDiscretePlanCost (c : ι → 𝒴 → ℝ) (π : ι → Measure 𝒴) : ℝ :=
  ∑ i, ∫ y, c i y ∂(π i)

/-- The semi-discrete transport cost `inf_π ∑ᵢ ∫ c i dπᵢ` over the plans from
`∑ᵢ pᵢ δ_{xᵢ}` to `Q`, with `c i y = c(xᵢ, y)`. -/
noncomputable def semiDiscreteCost (Q : Measure 𝒴) (p : ι → ℝ) (c : ι → 𝒴 → ℝ) : ℝ :=
  ⨅ π : {π : ι → Measure 𝒴 // IsSemiDiscretePlan Q p π}, semiDiscretePlanCost c π.1

omit [Nonempty ι] in
theorem IsSemiDiscretePlan.le {π : ι → Measure 𝒴} (hπ : IsSemiDiscretePlan Q p π) (i : ι) :
    π i ≤ Q := by
  rw [← hπ.sum, Measure.le_iff']
  intro s
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  exact single_le_sum (f := fun j => π j s) (fun j _ => by positivity) (mem_univ i)

omit [Fintype ι] [Nonempty ι] in
theorem IsSemiDiscretePlan.measureReal_univ [Fintype ι] {π : ι → Measure 𝒴}
    (hπ : IsSemiDiscretePlan Q p π) {i : ι} (hp : 0 ≤ p i) : (π i).real Set.univ = p i := by
  rw [measureReal_def, hπ.mass i, ENNReal.toReal_ofReal hp]

omit [Nonempty ι] in
theorem isSemiDiscretePlan_smul [IsProbabilityMeasure Q] (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) : IsSemiDiscretePlan Q p fun i => ENNReal.ofReal (p i) • Q where
  mass i := by simp
  sum := by
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hp1,
      ENNReal.ofReal_one, one_smul]

/-- The value of a plan against a potential: if `c i = g i + min_j (c j − g j)` holds
`πᵢ`-a.e. for every `i` (complementary slackness), the plan cost equals `Φ_p(g)`; in general
`≤` holds (`semiDiscreteDual_le_planCost`). -/
theorem planCost_eq_semiDiscreteDual [IsFiniteMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 ≤ p i) {π : ι → Measure 𝒴}
    (hπ : IsSemiDiscretePlan Q p π) {g : ι → ℝ}
    (h : ∀ i, ∀ᵐ y ∂(π i), c i y = g i + cMin c g y) :
    semiDiscretePlanCost c π = semiDiscreteDual p c Q g := by
  have hint : ∀ i, Integrable (cMin c g) (π i) := fun i =>
    (integrable_cMin hcm hci g).mono_measure (hπ.le i)
  have hQ : ∫ y, cMin c g y ∂Q = ∑ i, ∫ y, cMin c g y ∂(π i) := by
    conv_lhs => rw [← hπ.sum]
    exact integral_finsetSum_measure fun i _ => hint i
  rw [semiDiscreteDual, hQ, ← sum_add_distrib, semiDiscretePlanCost]
  refine sum_congr rfl fun i _ => ?_
  have : IsFiniteMeasure (π i) := isFiniteMeasure_of_le Q (hπ.le i)
  rw [integral_congr_ae (h i), integral_add (integrable_const _) (hint i), integral_const,
    hπ.measureReal_univ (hp i), smul_eq_mul, mul_comm]

/-- **Weak duality**: every plan costs at least `Φ_p(g)`. -/
theorem semiDiscreteDual_le_planCost [IsFiniteMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 ≤ p i) {π : ι → Measure 𝒴}
    (hπ : IsSemiDiscretePlan Q p π) (g : ι → ℝ) :
    semiDiscreteDual p c Q g ≤ semiDiscretePlanCost c π := by
  have hint : ∀ i, Integrable (cMin c g) (π i) := fun i =>
    (integrable_cMin hcm hci g).mono_measure (hπ.le i)
  have hQ : ∫ y, cMin c g y ∂Q = ∑ i, ∫ y, cMin c g y ∂(π i) := by
    conv_lhs => rw [← hπ.sum]
    exact integral_finsetSum_measure fun i _ => hint i
  rw [semiDiscreteDual, hQ, ← sum_add_distrib, semiDiscretePlanCost]
  refine sum_le_sum fun i _ => ?_
  have : IsFiniteMeasure (π i) := isFiniteMeasure_of_le Q (hπ.le i)
  have h1 : ∫ y, (g i + cMin c g y) ∂(π i) ≤ ∫ y, c i y ∂(π i) :=
    integral_mono ((integrable_const _).add (hint i)) ((hci i).mono_measure (hπ.le i))
      fun y => by have := cMin_le c g y i; dsimp only; linarith
  rw [integral_add (integrable_const _) (hint i), integral_const, hπ.measureReal_univ (hp i),
    smul_eq_mul] at h1
  linarith [mul_comm (p i) (g i)]

theorem bddBelow_semiDiscretePlanCost [IsFiniteMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 ≤ p i) :
    BddBelow (Set.range fun π : {π : ι → Measure 𝒴 // IsSemiDiscretePlan Q p π} =>
      semiDiscretePlanCost c π.1) :=
  ⟨semiDiscreteDual p c Q 0, by
    rintro _ ⟨π, rfl⟩
    exact semiDiscreteDual_le_planCost hcm hci hp π.2 0⟩

theorem semiDiscreteCost_le_planCost [IsFiniteMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 ≤ p i) {π : ι → Measure 𝒴}
    (hπ : IsSemiDiscretePlan Q p π) : semiDiscreteCost Q p c ≤ semiDiscretePlanCost c π :=
  ciInf_le (bddBelow_semiDiscretePlanCost hcm hci hp) ⟨π, hπ⟩

/-- **Weak duality** for the transport cost: `Φ_p(g) ≤ 𝒯_c(P, Q)` for every potential `g`. -/
theorem semiDiscreteDual_le_semiDiscreteCost [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (g : ι → ℝ) : semiDiscreteDual p c Q g ≤ semiDiscreteCost Q p c :=
  haveI : Nonempty {π : ι → Measure 𝒴 // IsSemiDiscretePlan Q p π} :=
    ⟨⟨_, isSemiDiscretePlan_smul hp hp1⟩⟩
  le_ciInf fun π => semiDiscreteDual_le_planCost hcm hci hp π.2 g

/-! ### Ties and first-order conditions -/

/-- `Q` puts no mass on the ties of the cost: for `i ≠ j`, every level set of `c i − c j` is
`Q`-null. For the quadratic cost `c i y = ‖xᵢ − y‖²` on `ℝᵈ` with distinct `xᵢ` these level sets
are hyperplanes, so this holds when `Q` has a density (the paper's condition in Proposition 4.2,
p. 945). -/
def NoTies (Q : Measure 𝒴) (c : ι → 𝒴 → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ t : ℝ, Q {y | c i y - c j y = t} = 0

omit [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒴] in
/-- The quadratic cost `(y − xᵢ)²` on `ℝ` with distinct `xᵢ` has no ties under a `Q` without
atoms: the level sets of `(y − xᵢ)² − (y − xⱼ)²` are single points. -/
theorem noTies_sq {Q : Measure ℝ} [NullSingletonClass Q] {x : ι → ℝ} (hx : Function.Injective x) :
    NoTies Q (fun i y => (y - x i) ^ 2) := by
  intro i j hij t
  have hne : x j - x i ≠ 0 := sub_ne_zero.2 (hx.ne hij).symm
  refine measure_mono_null (t := {(t - x i ^ 2 + x j ^ 2) / (2 * (x j - x i))}) ?_
    (measure_singleton _)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  rw [Set.mem_singleton_iff, eq_div_iff (mul_ne_zero two_ne_zero hne)]
  linear_combination hy

omit [Nonempty ι] in
theorem measurableSet_openCell (hcm : ∀ i, Measurable (c i)) (g : ι → ℝ) (i : ι) :
    MeasurableSet (openCell c g i) := by
  have : openCell c g i = ⋂ j, ⋂ (_ : j ≠ i), {y | c i y - g i < c j y - g j} := by
    ext y; simp [openCell]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((hcm i).sub_const _) ((hcm j).sub_const _)

omit [Nonempty ι] in
theorem measure_closedCell_diff_openCell (hties : NoTies Q c) (g : ι → ℝ) (i : ι) :
    Q (closedCell c g i \ openCell c g i) = 0 := by
  refine measure_mono_null (t := ⋃ j, ⋃ (_ : j ≠ i), {y | c i y - c j y = g i - g j}) ?_
    (measure_iUnion_null fun j => measure_iUnion_null fun hj => hties i j (Ne.symm hj) _)
  intro y ⟨hc, ho⟩
  simp only [openCell, Set.mem_ofPred_eq, not_forall, not_lt] at ho
  obtain ⟨j, hji, hj⟩ := ho
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨j, hji, by have := hc j; linarith⟩

theorem measure_compl_iUnion_openCell (hties : NoTies Q c) (g : ι → ℝ) :
    Q (⋃ i, openCell c g i)ᶜ = 0 := by
  refine measure_mono_null (t := ⋃ i, (closedCell c g i \ openCell c g i)) ?_
    (measure_iUnion_null fun i => measure_closedCell_diff_openCell hties g i)
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hy
  obtain ⟨j, hj⟩ := exists_cMin_eq c g y
  refine Set.mem_iUnion.2 ⟨j, fun l => ?_, hy j⟩
  rw [← hj]
  exact cMin_le c g y l

omit [Nonempty ι] [MeasurableSpace 𝒴] in
theorem sum_mul_pi_single [DecidableEq ι] (p : ι → ℝ) (i : ι) (t : ℝ) :
    ∑ l, p l * (Pi.single i t : ι → ℝ) l = p i * t := by
  rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp

/-- First-order condition at an optimal potential, increasing `gᵢ` by `t > 0`:
`pᵢ ≤ Q{y : c i y − g i − (c j y − g j) < t for all j}`. -/
theorem le_measureReal_of_isMaxOn [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {g : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) (i : ι) {t : ℝ} (ht : 0 < t) :
    p i ≤ Q.real {y | ∀ j, c i y - g i - (c j y - g j) < t} := by
  classical
  set B := {y | ∀ j, c i y - g i - (c j y - g j) < t}
  have hBm : MeasurableSet B := by
    have : B = ⋂ j, {y | c i y - g i - (c j y - g j) < t} := by ext y; simp [B]
    rw [this]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt (((hcm i).sub_const _).sub ((hcm j).sub_const _)) measurable_const
  have hpt : ∀ y, cMin c g y - t * B.indicator 1 y ≤ cMin c (g + Pi.single i t) y := by
    intro y
    refine le_cMin_iff.2 fun l => ?_
    have hind : 0 ≤ B.indicator (1 : 𝒴 → ℝ) y := Set.indicator_nonneg (fun _ _ => zero_le_one) y
    rcases eq_or_ne l i with rfl | hli
    · simp only [Pi.add_apply, Pi.single_eq_same]
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        have := cMin_le c g y l
        simp only [Pi.one_apply]
        linarith
      · rw [Set.indicator_of_notMem hy]
        simp only [B, Set.mem_ofPred_eq, not_forall, not_lt] at hy
        obtain ⟨j, hj⟩ := hy
        have := cMin_le c g y j
        linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hli, add_zero]
      have := cMin_le c g y l
      nlinarith
  have hint := integrable_cMin hcm hci g
  have hint' : Integrable (fun y => t * B.indicator 1 y) Q :=
    ((integrable_const (1 : ℝ)).indicator hBm).const_mul t
  have h1 : ∫ y, cMin c g y ∂Q - t * Q.real B ≤ ∫ y, cMin c (g + Pi.single i t) y ∂Q := by
    rw [← integral_indicator_one hBm, ← integral_const_mul, ← integral_sub hint hint']
    exact integral_mono (hint.sub hint') (integrable_cMin hcm hci _) hpt
  have h2 := hg (Set.mem_univ (g + Pi.single i t))
  simp only [Set.mem_ofPred_eq, semiDiscreteDual] at h2
  simp only [Pi.add_apply, mul_add, sum_add_distrib, sum_mul_pi_single] at h2
  have h3 : p i * t ≤ Q.real B * t := by linarith
  exact le_of_mul_le_mul_right h3 ht

/-- First-order condition at an optimal potential, decreasing `gᵢ` by `t > 0`:
`Q{y : c j y − g j − (c i y − g i) ≥ t for all j ≠ i} ≤ pᵢ`. -/
theorem measureReal_le_of_isMaxOn [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {g : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) (i : ι) {t : ℝ} (ht : 0 < t) :
    Q.real {y | ∀ j, j ≠ i → t ≤ c j y - g j - (c i y - g i)} ≤ p i := by
  classical
  set B := {y | ∀ j, j ≠ i → t ≤ c j y - g j - (c i y - g i)}
  have hBm : MeasurableSet B := by
    have : B = ⋂ j, ⋂ (_ : j ≠ i), {y | t ≤ c j y - g j - (c i y - g i)} := by
      ext y; simp [B]
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (((hcm j).sub_const _).sub ((hcm i).sub_const _))
  have hpt : ∀ y, cMin c g y + t * B.indicator 1 y ≤ cMin c (g - Pi.single i t) y := by
    intro y
    refine le_cMin_iff.2 fun l => ?_
    have hind1 : B.indicator (1 : 𝒴 → ℝ) y ≤ 1 := by
      by_cases hy : y ∈ B
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    rcases eq_or_ne l i with rfl | hli
    · simp only [Pi.sub_apply, Pi.single_eq_same]
      have := cMin_le c g y l
      nlinarith
    · simp only [Pi.sub_apply, Pi.single_eq_of_ne hli, sub_zero]
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        have := cMin_le c g y i
        have := hy l hli
        simp only [Pi.one_apply]
        linarith
      · rw [Set.indicator_of_notMem hy]
        have := cMin_le c g y l
        linarith
  have hint := integrable_cMin hcm hci g
  have hint' : Integrable (fun y => t * B.indicator 1 y) Q :=
    ((integrable_const (1 : ℝ)).indicator hBm).const_mul t
  have h1 : ∫ y, cMin c g y ∂Q + t * Q.real B ≤ ∫ y, cMin c (g - Pi.single i t) y ∂Q := by
    rw [← integral_indicator_one hBm, ← integral_const_mul, ← integral_add hint hint']
    exact integral_mono (hint.add hint') (integrable_cMin hcm hci _) hpt
  have h2 := hg (Set.mem_univ (g - Pi.single i t))
  simp only [Set.mem_ofPred_eq, semiDiscreteDual] at h2
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, sum_mul_pi_single] at h2
  have h3 : Q.real B * t ≤ p i * t := by linarith
  exact le_of_mul_le_mul_right h3 ht

theorem le_measureReal_closedCell [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {g : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) (i : ι) :
    p i ≤ Q.real (closedCell c g i) := by
  let B : ℕ → Set 𝒴 := fun n => {y | ∀ j, c i y - g i - (c j y - g j) < 1 / ((n : ℝ) + 1)}
  have hBm : ∀ n, MeasurableSet (B n) := by
    intro n
    have : B n = ⋂ j, {y | c i y - g i - (c j y - g j) < 1 / ((n : ℝ) + 1)} := by
      ext y; simp [B]
    rw [this]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt (((hcm i).sub_const _).sub ((hcm j).sub_const _)) measurable_const
  have hanti : Antitone B := fun n m hnm y hy j =>
    (hy j).trans_le (Nat.one_div_le_one_div hnm)
  have hinter : ⋂ n, B n = closedCell c g i := by
    ext y
    simp only [Set.mem_iInter, B, closedCell, Set.mem_ofPred_eq]
    refine ⟨fun h j => ?_, fun h n j => ?_⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := h n j
      linarith
    · have := h j
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := Q) (fun n => (hBm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at ht
  have ht' : Tendsto (fun n => Q.real (B n)) atTop (𝓝 (Q.real (closedCell c g i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  exact ge_of_tendsto' ht' fun n => le_measureReal_of_isMaxOn hcm hci hg i Nat.one_div_pos_of_nat

theorem measureReal_openCell_le [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {g : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) (i : ι) :
    Q.real (openCell c g i) ≤ p i := by
  let B : ℕ → Set 𝒴 := fun n =>
    {y | ∀ j, j ≠ i → 1 / ((n : ℝ) + 1) ≤ c j y - g j - (c i y - g i)}
  have hmono : Monotone B := fun n m hnm y hy j hj =>
    (Nat.one_div_le_one_div hnm).trans (hy j hj)
  have hunion : ⋃ n, B n = openCell c g i := by
    ext y
    simp only [Set.mem_iUnion, B, openCell, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, h⟩ j hj => ?_, fun h => ?_⟩
    · have := h j hj
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
    · have hev : ∀ᶠ n : ℕ in atTop,
          ∀ j, j ≠ i → 1 / ((n : ℝ) + 1) ≤ c j y - g j - (c i y - g i) := by
        refine eventually_all.2 fun j => ?_
        by_cases hj : j = i
        · exact Eventually.of_forall fun _ h => absurd hj h
        · have hd : 0 < c j y - g j - (c i y - g i) := by linarith [h j hj]
          exact ((tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hd)).mono
            fun n hn _ => hn.le
      exact hev.exists
  have ht := tendsto_measure_iUnion_atTop (μ := Q) hmono
  rw [hunion] at ht
  have ht' : Tendsto (fun n => Q.real (B n)) atTop (𝓝 (Q.real (openCell c g i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  exact le_of_tendsto' ht' fun n => measureReal_le_of_isMaxOn hcm hci hg i Nat.one_div_pos_of_nat

/-- **First-order condition** (Proposition 4.2, p. 945: `∇V(z) = 0`, i.e. `Q(Aⱼ(z)) = pⱼ`):
at an optimal potential every open cell has `Q`-mass `pᵢ`, when `Q` puts no mass on ties. -/
theorem measureReal_openCell_eq [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hties : NoTies Q c) {g : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) (i : ι) :
    Q.real (openCell c g i) = p i := by
  have h1 := le_measureReal_closedCell hcm hci hg i
  have h2 := measureReal_openCell_le hcm hci hg i
  have h3 : Q.real (closedCell c g i) ≤ Q.real (openCell c g i) := by
    calc Q.real (closedCell c g i)
        ≤ Q.real (openCell c g i ∪ (closedCell c g i \ openCell c g i)) :=
          measureReal_mono (by intro y hy; by_cases h : y ∈ openCell c g i <;> simp [h, hy])
      _ ≤ Q.real (openCell c g i) + Q.real (closedCell c g i \ openCell c g i) :=
          measureReal_union_le _ _
      _ = Q.real (openCell c g i) := by
          simp [measureReal_def, measure_closedCell_diff_openCell hties g i]
  linarith

/-! ### Strong duality -/

/-- The plan induced by a potential: `πᵢ = Q` restricted to the open cell of `i`. -/
noncomputable def cellPlan (Q : Measure 𝒴) (c : ι → 𝒴 → ℝ) (g : ι → ℝ) : ι → Measure 𝒴 :=
  fun i => Q.restrict (openCell c g i)

theorem isSemiDiscretePlan_cellPlan [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hties : NoTies Q c) {g : ι → ℝ} (hmass : ∀ i, Q.real (openCell c g i) = p i) :
    IsSemiDiscretePlan Q p (cellPlan Q c g) where
  mass i := by
    rw [cellPlan, Measure.restrict_apply_univ, ← hmass i, ofReal_measureReal]
  sum := by
    ext s hs
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    simp only [cellPlan, Measure.restrict_apply hs]
    have h := measure_biUnion_finset (μ := Q) (s := univ)
      (f := fun i => s ∩ openCell c g i)
      (fun i _ j _ hij => (disjoint_openCell g hij).mono Set.inter_subset_right
        Set.inter_subset_right)
      (fun i _ => hs.inter (measurableSet_openCell hcm g i))
    rw [← h]
    simp only [mem_univ, Set.iUnion_true]
    rw [← Set.inter_iUnion, measure_inter_conull (measure_compl_iUnion_openCell hties g)]

theorem planCost_cellPlan [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hties : NoTies Q c) (hp : ∀ i, 0 ≤ p i) {g : ι → ℝ}
    (hmass : ∀ i, Q.real (openCell c g i) = p i) :
    semiDiscretePlanCost c (cellPlan Q c g) = semiDiscreteDual p c Q g :=
  planCost_eq_semiDiscreteDual hcm hci hp (isSemiDiscretePlan_cellPlan hcm hties hmass)
    fun i => (ae_restrict_iff' (measurableSet_openCell hcm g i)).2
      (Eventually.of_forall fun y hy => by
        rw [cMin_eq_of_mem_closedCell (openCell_subset_closedCell g i hy)]; ring)

/-- **Optimality of a potential is equivalent to the mass condition** (Proposition 4.2,
p. 945: `z` minimizes `V` iff `∇V(z) = 0`, i.e. `Q(Aⱼ(z)) = pⱼ`). -/
theorem isMaxOn_semiDiscreteDual_iff [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hties : NoTies Q c) (hp : ∀ i, 0 ≤ p i)
    {g : ι → ℝ} :
    IsMaxOn (semiDiscreteDual p c Q) Set.univ g ↔ ∀ i, Q.real (openCell c g i) = p i := by
  refine ⟨fun hg => measureReal_openCell_eq hcm hci hties hg, fun hmass g' _ => ?_⟩
  show semiDiscreteDual p c Q g' ≤ semiDiscreteDual p c Q g
  rw [← planCost_cellPlan hcm hci hties hp hmass]
  exact semiDiscreteDual_le_planCost hcm hci hp (isSemiDiscretePlan_cellPlan hcm hties hmass) g'

/-- **Strong duality at an optimal potential**: if `g` maximizes `Φ_p`, the transport cost is
`Φ_p(g)` and the cell plan of `g` is optimal. -/
theorem semiDiscreteCost_eq_of_isMaxOn [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hties : NoTies Q c) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {g : ι → ℝ} (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) :
    semiDiscreteCost Q p c = semiDiscreteDual p c Q g ∧
      IsSemiDiscretePlan Q p (cellPlan Q c g) ∧
      semiDiscretePlanCost c (cellPlan Q c g) = semiDiscreteCost Q p c := by
  have hmass := measureReal_openCell_eq hcm hci hties hg
  have hplan := isSemiDiscretePlan_cellPlan hcm hties hmass
  have hcost := planCost_cellPlan hcm hci hties hp hmass
  have h1 := semiDiscreteCost_le_planCost hcm hci hp hplan
  have h2 := semiDiscreteDual_le_semiDiscreteCost hcm hci hp hp1 g
  refine ⟨le_antisymm (hcost ▸ h1) h2, hplan, le_antisymm ?_ h1⟩
  rw [hcost]
  exact h2

/-- **Semi-discrete Kantorovich duality** (the duality used in the proof of Proposition 4.2,
p. 945): for `P = ∑ᵢ pᵢ δ_{xᵢ}` with all `pᵢ > 0`, a probability `Q` with integrable costs
`c i = c(xᵢ, ·)` and no mass on ties, the dual objective `Φ_p` attains its maximum at some `g`,
the transport cost equals `max Φ_p = Φ_p(g)`, and the cell plan of `g` is an optimal plan. -/
theorem semiDiscreteCost_eq_max [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hties : NoTies Q c) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) :
    ∃ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g ∧
      semiDiscreteCost Q p c = semiDiscreteDual p c Q g ∧
      IsSemiDiscretePlan Q p (cellPlan Q c g) ∧
      semiDiscretePlanCost c (cellPlan Q c g) = semiDiscreteCost Q p c := by
  obtain ⟨g, -, hg⟩ := exists_isMaxOn_semiDiscreteDual hcm hci hp hp1 (Classical.arbitrary ι)
  exact ⟨g, hg, semiDiscreteCost_eq_of_isMaxOn hcm hci hties (fun i => (hp i).le) hp1 hg⟩

end EmpiricalProcess.DelBarrioLoubes
