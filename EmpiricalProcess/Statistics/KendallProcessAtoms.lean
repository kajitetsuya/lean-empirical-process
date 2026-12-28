/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KendallProcessGaussian

/-!
# Kendall's process when the distribution function has jumps

van der Vaart and Wellner (2023), §3.13.4.2, Corollary 3.13.20 (p. 581), on `ℝ^ι` (`ι` finite),
without continuity of the distribution function `F(x) = P(−∞, x]`.

## Setting

`P` is a law on `ℝ^ι`; a real `t` is an *atom of the `j`-th coordinate* if `P(x_j = t) > 0`.
`F` is discontinuous exactly across the hyperplanes `{x_j = t}` at such atoms, and so are the
paths of the limit of `√n(𝔽ₙ − F)` (the `P`-Brownian sheet). `D = coordAtomSet P` is the union
of these hyperplanes. The book's (i) requires a density `k₀` of `F(X₁)` continuous on a
neighborhood of `[a, b]`; the positive library theorems below need continuity only at the
points of `[a, b]`. The book's (ii) asks for a regular version `κ` of the conditional law of
`X₁` given `F(X₁) = s` (`hlaw`), weakly continuous at every `s ∈ [a, b]`.

## Main results

* `weakConv_kendall_edf_pi_gaussian_of_atoms`: **Corollary 3.13.20 with the limit identified,
  without continuity of `F`**: under (i)–(ii) and the condition `κ(s)(D) = 0` for `s ∈ [a, b]`
  (the conditional laws at the levels in `[a, b]` do not charge the hyperplanes of atoms),
  Kendall's process converges in `ℓ^∞[a, b]` to the tight centered Gaussian law with covariance
  `cov_P(f_s, f_t)`. When the coordinate marginals have no atoms, `D = ∅`
  (`coordAtomSet_eq_empty`) and this is `weakConv_kendall_edf_pi_gaussian`.
* `tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_atoms`: the asymptotic linearity
  `√n(𝕂ₙ − K₀) = 𝔾ₙ f_θ + o_P(1)` uniformly on `[a, b]` under the same hypotheses.

## Method

The abstract form of the corollary (`weakConv_kendall_edf`) allows any topology on the sample
space for which the order has a measurable graph, the open sets are measurable, `κ` is weakly
continuous on `[a, b]` and the local parameters concentrate on compacta of continuous paths. On
`ℝ^ι` the topology is refined (`AtomRefinedPi P`) by declaring the closed half-spaces
`{x : t ≤ x_j}` at the atoms open. There are countably many, so the refined topology is second
countable with the same Borel sets (`AtomRefinedPi.instBorelSpace`);
the paths `y ↦ 𝔾(1{· ≤ y})` of the tight limit are
continuous for it (they are continuous from above across the hyperplanes of atoms); and a
function continuous for it is continuous in the usual sense off `D`, so `κ(s)(D) = 0` turns the
usual weak continuity of `κ` at `s` into weak continuity for the refined topology (continuous
mapping theorem).

For `d = 1` the gain is void: `hlaw` gives `F(X₁)` a density, which rules out atoms of `P`
(an atom of `X₁` is an atom of `F(X₁)`). The condition `κ(s)(D) = 0` matters for `d ≥ 2`.

## Not formalized

* No law with atoms satisfying all hypotheses is formalized (for the refined theorem, a law
  with atoms is formalized: `weakConv_kendall_edf_twoLine_gaussian` in
  `KendallProcessAtomsRefined`); the non-vacuity example is the atomless
  `weakConv_kendall_edf_tent_gaussian` (where `D = ∅`). An informal witness (not
  formalized): `X = (Y, Z)` with `Y = 0` with probability `1/2` and otherwise uniform on
  `(1, 2)`, `Z` uniform on `(0, 1)` and independent of `Y`, and `[a, b] ⊂ (1/2, 1)`. Then
  `F(0, z) = z/2 ≤ 1/2` and `F(y, z) = yz/2` for `y ∈ (1, 2)`, so `D = {x₁ = 0}`, the
  conditional law of `X` given `F(X) = s > 1/2` lives on the curve `yz = 2s` with `y > 1`, and
  `κ(s)(D) = 0`.
* The case where `κ(s)` charges `D` for some `s ∈ [a, b]` (for instance `d = 2`, `X = (0, U)`,
  where every `κ(s)` is the point mass at `(0, s)`) is not covered here. It is covered, under
  weak continuity of `κ` for the refined topology, by
  `weakConv_kendall_edf_pi_gaussian_of_refined` (module
  `EmpiricalProcess.Statistics.KendallProcessAtomsRefined`), which applies to `X = (0, U)` and
  to the non-degenerate example `weakConv_kendall_edf_twoLine_gaussian`; the case where the
  mass of `κ(s')` approaches the hyperplanes from below is covered under ordinary weak
  continuity and explicit local pointwise level-set support by
  `weakConv_kendall_edf_pi_gaussian_of_proper` (module `KendallProcessCdfGraph`). Its
  nondegenerate augmented two-line model fails refined weak continuity. Under the ordinary
  measurable Markov/a.e. regular-version interpretation, the printed assumptions do not
  suffice: `KendallAtomCrossing.unitSquare_counterexample` (module
  `KendallProcessCounterexampleSquare`) gives a law on the unit square satisfying them whose
  actual empirical Kendall process has no uniform weak limit. Its selected critical
  conditional value is nonproper, so the separate locally proper positive theorem is intact.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

variable {ι : Type*} [Fintype ι]

/-! ### The hyperplanes of atoms and the refined topology -/

section Refined

/-- The union of the hyperplanes `{x : x_j = t}` with `P(x_j = t) > 0`. -/
def coordAtomSet (P : Measure (ι → ℝ)) : Set (ι → ℝ) := {x | ∃ j, 0 < P {y | y j = x j}}

omit [Fintype ι] in
/-- Without atoms in the coordinate marginals there are no hyperplanes of atoms. -/
theorem coordAtomSet_eq_empty {P : Measure (ι → ℝ)} (hatom : ∀ j t, P {x | x j = t} = 0) :
    coordAtomSet P = ∅ :=
  eq_empty_of_forall_notMem fun x ⟨j, hj⟩ => by rw [hatom] at hj; exact lt_irrefl _ hj

/-- The closed half-spaces `{x : t ≤ x_j}` at the atoms `t` of the coordinate marginals. -/
def atomHalfSpaces (P : Measure (ι → ℝ)) : Set (Set (ι → ℝ)) :=
  ⋃ j, (fun t : ℝ => {x : ι → ℝ | t ≤ x j}) '' {t | 0 < P {y | y j = t}}

theorem countable_atomHalfSpaces (P : Measure (ι → ℝ)) [IsFiniteMeasure P] :
    (atomHalfSpaces P).Countable :=
  countable_iUnion fun j =>
    (Measure.countable_meas_level_set_pos (μ := P) (measurable_pi_apply j)).image _

omit [Fintype ι] in
/-- `ℝ^ι` with the topology refined at the atoms of `P`: generated by the usual open sets and
the half-spaces `{x : t ≤ x_j}` with `P(x_j = t) > 0`. -/
def AtomRefinedPi (_P : Measure (ι → ℝ)) : Type _ := ι → ℝ

namespace AtomRefinedPi

variable (P : Measure (ι → ℝ))

instance : MeasurableSpace (AtomRefinedPi P) := inferInstanceAs (MeasurableSpace (ι → ℝ))

instance : Preorder (AtomRefinedPi P) := inferInstanceAs (Preorder (ι → ℝ))

noncomputable instance : TopologicalSpace (AtomRefinedPi P) :=
  TopologicalSpace.generateFrom (TopologicalSpace.countableBasis (ι → ℝ) ∪ atomHalfSpaces P)

/-- The identity from `AtomRefinedPi P` to `ℝ^ι`. -/
def toPi (x : AtomRefinedPi P) : ι → ℝ := x

/-- The identity from `ℝ^ι` to `AtomRefinedPi P`. -/
def ofPi (x : ι → ℝ) : AtomRefinedPi P := x

/-- `P` as a law on `AtomRefinedPi P`. -/
def measure : Measure (AtomRefinedPi P) := P

/-- A kernel into `ℝ^ι` as a kernel into `AtomRefinedPi P`. -/
def kernel (κ : Kernel ℝ (ι → ℝ)) : Kernel ℝ (AtomRefinedPi P) := κ

instance [IsProbabilityMeasure P] : IsProbabilityMeasure (measure P) :=
  inferInstanceAs (IsProbabilityMeasure P)

instance (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ] : IsMarkovKernel (kernel P κ) :=
  inferInstanceAs (IsMarkovKernel κ)

omit [Fintype ι] in
theorem measurable_toPi : Measurable (toPi P) := measurable_id

omit [Fintype ι] in
theorem measurable_ofPi : Measurable (ofPi P) := measurable_id

theorem nhds_eq (x : AtomRefinedPi P) :
    𝓝 x = ⨅ s ∈ {s | x ∈ s ∧ s ∈ TopologicalSpace.countableBasis (ι → ℝ) ∪ atomHalfSpaces P},
      𝓟 s :=
  TopologicalSpace.nhds_generateFrom

/-- The identity to `ℝ^ι` with its usual topology is continuous. -/
theorem continuous_toPi : Continuous (toPi P) := by
  refine continuous_def.2 fun s hs => ?_
  obtain ⟨S, hS, rfl⟩ := (TopologicalSpace.isBasis_countableBasis (ι → ℝ)).open_eq_sUnion hs
  exact @isOpen_sUnion (AtomRefinedPi P) _ S fun t ht =>
    @TopologicalSpace.isOpen_generateFrom_of_mem (AtomRefinedPi P) _ t (Or.inl (hS ht))

/-- The half-space `{x : t ≤ x_j}` at an atom `t` is open. -/
theorem isOpen_halfSpace {j : ι} {t : ℝ} (ht : 0 < P {y | y j = t}) :
    IsOpen {x : AtomRefinedPi P | t ≤ toPi P x j} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩))

instance [IsFiniteMeasure P] : SecondCountableTopology (AtomRefinedPi P) :=
  TopologicalSpace.SecondCountableTopology.mk' (α := AtomRefinedPi P)
    ((TopologicalSpace.countable_countableBasis (ι → ℝ)).union (countable_atomHalfSpaces P))

instance [IsFiniteMeasure P] : OpensMeasurableSpace (AtomRefinedPi P) := by
  refine ⟨?_⟩
  rw [borel_eq_generateFrom_of_subbasis (α := AtomRefinedPi P) rfl]
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  rcases hs with hs | hs
  · exact (TopologicalSpace.isOpen_of_mem_countableBasis hs).measurableSet
  · obtain ⟨j, t, -, rfl⟩ := mem_iUnion.1 hs
    exact measurableSet_le measurable_const (measurable_pi_apply j)

/-- The refined topology has the same Borel sets as the usual one. -/
instance instBorelSpace [IsFiniteMeasure P] : BorelSpace (AtomRefinedPi P) := by
  refine ⟨le_antisymm ?_ OpensMeasurableSpace.borel_le⟩
  have h := BorelSpace.measurable_eq (α := ι → ℝ)
  show (inferInstance : MeasurableSpace (ι → ℝ)) ≤ borel (AtomRefinedPi P)
  rw [h]
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  exact MeasurableSpace.measurableSet_generateFrom ((continuous_toPi P).isOpen_preimage s hs)

/-- Off the hyperplanes of atoms the refined neighbourhoods are the usual ones: the identity
from `ℝ^ι` to `AtomRefinedPi P` is continuous at every point outside `coordAtomSet P`. -/
theorem continuousAt_ofPi {x : ι → ℝ} (hx : x ∉ coordAtomSet P) : ContinuousAt (ofPi P) x := by
  show Tendsto (ofPi P) (𝓝 x) (𝓝 (ofPi P x))
  rw [nhds_eq]
  refine tendsto_iInf.2 fun s => tendsto_iInf.2 fun hs => tendsto_principal.2 ?_
  obtain ⟨hxs, hs | hs⟩ := hs
  · exact (TopologicalSpace.isOpen_of_mem_countableBasis hs).mem_nhds hxs
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hs
    have hxs' : t ≤ x j := hxs
    have hlt : t < x j := by
      refine lt_of_le_of_ne hxs' fun he => hx ⟨j, ?_⟩
      rw [← he]; exact ht
    exact mem_of_superset ((isOpen_lt continuous_const (continuous_apply j)).mem_nhds hlt)
      fun y (hy : t < y j) => show t ≤ y j from le_of_lt hy

end AtomRefinedPi

/-- **Weak continuity for the refined topology**: if `κ` is weakly continuous at `s` (for the
usual topology of `ℝ^ι`) and `κ(s)` does not charge the hyperplanes of atoms of `P`, then `κ` is
weakly continuous at `s` for the refined topology. By the continuous mapping theorem
(Theorem 1.3.6, p. 19), since a refined-continuous function is continuous off those
hyperplanes. -/
theorem isWeaklyContinuousAt_atomRefinedPi (P : Measure (ι → ℝ)) [IsFiniteMeasure P]
    {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ] {s : ℝ} (hκ : IsWeaklyContinuousAt κ s)
    (hD : κ s (coordAtomSet P) = 0) :
    IsWeaklyContinuousAt (AtomRefinedPi.kernel P κ) s := by
  intro φ
  set g : (ι → ℝ) → ℝ := fun y => φ (AtomRefinedPi.ofPi P y) with hgdef
  set M := ‖φ‖ with hMdef
  have hM0 : 0 ≤ M := norm_nonneg _
  have hgM : ∀ y, |g y| ≤ M := fun y => by
    rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm _
  have hgm : Measurable g := φ.continuous.measurable.comp (AtomRefinedPi.measurable_ofPi P)
  have hgc : ∀ᵐ y ∂κ s, ContinuousAt g y := by
    refine measure_mono_null (fun y hy => ?_) hD
    by_contra hyD
    exact hy (φ.continuous.continuousAt.comp (AtomRefinedPi.continuousAt_ofPi P hyD))
  have hW : WeakConv (fun s' : ℝ => κ s') (fun (_ : ℝ) (ω : ι → ℝ) => ω) (𝓝 s) (κ s) := by
    intro f
    have heq : (fun s' : ℝ => outerExp (κ s') fun ω => f ω) = fun s' => ∫ ω, f ω ∂κ s' := by
      funext s'
      exact outerExp_eq_integral ⟨‖f‖, fun ω => by
        rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm ω⟩ f.continuous.measurable
    rw [heq]
    exact (hκ f).tendsto
  have hW' := hW.map_of_ae_continuousAt'' (E := ℝ) hgc
  let c : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun r => max (-M) (min M r), by fun_prop⟩ (2 * M) fun u v => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : -M ≤ max (-M) (min M u) := le_max_left _ _
      have h2 : max (-M) (min M u) ≤ M := max_le (by linarith) (min_le_left _ _)
      have h3 : -M ≤ max (-M) (min M v) := le_max_left _ _
      have h4 : max (-M) (min M v) ≤ M := max_le (by linarith) (min_le_left _ _)
      rw [abs_le]; constructor <;> linarith
  have hc : ∀ y, c (g y) = g y := fun y => by
    have := abs_le.1 (hgM y)
    show max (-M) (min M (g y)) = g y
    rw [min_eq_right this.2, max_eq_right this.1]
  have h := hW' c
  simp only [hc] at h
  have heq : (fun s' : ℝ => outerExp (κ s') fun ω => g ω) = fun s' => ∫ ω, g ω ∂κ s' := by
    funext s'
    exact outerExp_eq_integral ⟨M, hgM⟩ hgm
  rw [heq, integral_map hgm.aemeasurable c.continuous.aestronglyMeasurable] at h
  simp only [hc] at h
  exact h

/-! ### Continuity of the limit paths for the refined topology -/

/-- The slab of half-width `e` around `y₀` in the coordinate `j`, with the hyperplane
`{x_j = y₀_j}` removed when `y₀_j` is an atom. -/
def refinedSlab (P : Measure (ι → ℝ)) (y₀ : ι → ℝ) (e : ℝ) (j : ι) : Set (ι → ℝ) :=
  {x | x j ∈ Icc (y₀ j - e) (y₀ j + e) ∧ (x j = y₀ j → P {x' | x' j = y₀ j} = 0)}

omit [Fintype ι] in
theorem measurableSet_refinedSlab (P : Measure (ι → ℝ)) (y₀ : ι → ℝ) (e : ℝ) (j : ι) :
    MeasurableSet (refinedSlab P y₀ e j) := by
  by_cases h : P {x' | x' j = y₀ j} = 0
  · have : refinedSlab P y₀ e j = {x | x j ∈ Icc (y₀ j - e) (y₀ j + e)} := by
      ext x; simp [refinedSlab, h]
    rw [this]; exact measurable_pi_apply j measurableSet_Icc
  · have : refinedSlab P y₀ e j =
        {x | x j ∈ Icc (y₀ j - e) (y₀ j + e)} ∩ {x | x j = y₀ j}ᶜ := by
      ext x; simp [refinedSlab, h]
    rw [this]
    exact (measurable_pi_apply j measurableSet_Icc).inter
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_const).compl

omit [Fintype ι] in
/-- If `|y_j − y₀_j| ≤ e` for all `j` and `y_j ≥ y₀_j` whenever `y₀_j` is an atom of the `j`-th
coordinate, the orthant indicators at `y` and `y₀` differ only on the refined slabs. -/
theorem abs_indicator_Iic_sub_le_refinedSlab (P : Measure (ι → ℝ)) {y y₀ : ι → ℝ} {e : ℝ}
    (h : ∀ j, |y j - y₀ j| ≤ e) (hat : ∀ j, 0 < P {x | x j = y₀ j} → y₀ j ≤ y j)
    (x : ι → ℝ) :
    |(Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x| ≤
      (⋃ j, refinedSlab P y₀ e j).indicator 1 x := by
  have h0 : (0 : ℝ) ≤ (⋃ j, refinedSlab P y₀ e j).indicator 1 x :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hslab : ∀ j, x ∈ refinedSlab P y₀ e j →
      (⋃ j, refinedSlab P y₀ e j).indicator (1 : (ι → ℝ) → ℝ) x = 1 :=
    fun j hj => indicator_of_mem (mem_iUnion.2 ⟨j, hj⟩) _
  have hex : ∀ v w : ι → ℝ, ¬ v ≤ w → ∃ j, w j < v j := fun v w hv => by
    by_contra hcon
    push Not at hcon
    exact hv hcon
  by_cases ha : x ≤ y <;> by_cases hb : x ≤ y₀
  · rw [indicator_of_mem (show x ∈ Iic y from ha), indicator_of_mem (show x ∈ Iic y₀ from hb)]
    simpa using h0
  · obtain ⟨j, hj⟩ := hex x y₀ hb
    have := abs_le.1 (h j)
    rw [indicator_of_mem (show x ∈ Iic y from ha),
      indicator_of_notMem (show x ∉ Iic y₀ from hb)]
    simp only [Pi.one_apply, sub_zero, abs_one]
    exact (hslab j ⟨⟨by linarith, by linarith [ha j]⟩, fun he => absurd he hj.ne'⟩).ge
  · obtain ⟨j, hj⟩ := hex x y ha
    have := abs_le.1 (h j)
    rw [indicator_of_notMem (show x ∉ Iic y from ha),
      indicator_of_mem (show x ∈ Iic y₀ from hb)]
    simp only [Pi.one_apply, zero_sub, abs_neg, abs_one]
    refine (hslab j ⟨⟨by linarith, by linarith [hb j]⟩, fun he => ?_⟩).ge
    by_contra hne
    have hpos : 0 < P {x' | x' j = y₀ j} := pos_iff_ne_zero.2 hne
    have := hat j hpos
    rw [he] at hj
    linarith
  · rw [indicator_of_notMem (show x ∉ Iic y from ha),
      indicator_of_notMem (show x ∉ Iic y₀ from hb)]
    simpa using h0

/-- **The `L₂(P)` distance of orthant indicators, refined at atoms**: under the hypotheses of
`abs_indicator_Iic_sub_le_refinedSlab`, `P(1{· ≤ y} − 1{· ≤ y₀})² ≤ ∑_j P(refined slab_j)`. -/
theorem integral_sq_indicator_Iic_sub_le_refinedSlab (P : Measure (ι → ℝ)) [IsFiniteMeasure P]
    {y y₀ : ι → ℝ} {e : ℝ} (h : ∀ j, |y j - y₀ j| ≤ e)
    (hat : ∀ j, 0 < P {x | x j = y₀ j} → y₀ j ≤ y j) :
    ∫ x, ((Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x) ^ 2 ∂P ≤
      ∑ j, P.real (refinedSlab P y₀ e j) := by
  have hU : MeasurableSet (⋃ j, refinedSlab P y₀ e j) :=
    MeasurableSet.iUnion fun j => measurableSet_refinedSlab P y₀ e j
  have hpt : ∀ x, ((Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x) ^ 2 ≤
      (⋃ j, refinedSlab P y₀ e j).indicator 1 x := by
    intro x
    have h1 := abs_indicator_Iic_sub_le_refinedSlab P h hat x
    have h2 : |(Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x| ≤ 1 := by
      by_cases ha : x ∈ Iic y <;> by_cases hb : x ∈ Iic y₀ <;> simp [ha, hb]
    rw [← sq_abs]
    nlinarith [abs_nonneg ((Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x)]
  have hsl : Integrable ((⋃ j, refinedSlab P y₀ e j).indicator (1 : (ι → ℝ) → ℝ)) P :=
    (integrable_const 1).indicator hU
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hsl
    (Eventually.of_forall hpt)).trans ?_
  rw [integral_indicator_one hU]
  exact measureReal_iUnion_fintype_le _

/-- **Refined slabs of small width have small mass**, for every `P` and `y₀`. -/
theorem exists_sum_measureReal_refinedSlab_lt (P : Measure (ι → ℝ)) [IsFiniteMeasure P]
    (y₀ : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∑ j, P.real (refinedSlab P y₀ e j) < η := by
  set s : ι → ℕ → Set (ι → ℝ) := fun j n => refinedSlab P y₀ (1 / ((n : ℝ) + 1)) j with hs
  have hj : ∀ j, Tendsto (fun n => P.real (s j n)) atTop (𝓝 0) := by
    intro j
    have hanti : Antitone (s j) := fun n m hnm x hx => by
      have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_le_one_div hnm
      exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
    have h := tendsto_measure_iInter_atTop (μ := P)
      (fun n => (measurableSet_refinedSlab P y₀ _ j).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hsub : (⋂ n, s j n) ⊆ {x | x j = y₀ j ∧ P {x' | x' j = y₀ j} = 0} := by
      intro x hx
      simp only [hs, mem_iInter] at hx
      have hxe : x j = y₀ j := by
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
        have := (hx n).1
        rcases lt_or_gt_of_ne hne with h' | h'
        · rw [abs_of_neg (sub_neg.2 h')] at hn; linarith [this.1]
        · rw [abs_of_pos (sub_pos.2 h')] at hn; linarith [this.2]
      exact ⟨hxe, (hx 0).2 hxe⟩
    have hnull : P (⋂ n, s j n) = 0 := by
      refine measure_mono_null hsub ?_
      by_cases h0 : P {x' | x' j = y₀ j} = 0
      · exact measure_mono_null (fun x hx => hx.1) h0
      · have : {x : ι → ℝ | x j = y₀ j ∧ P {x' | x' j = y₀ j} = 0} = ∅ :=
          eq_empty_of_forall_notMem fun x hx => h0 hx.2
        rw [this, measure_empty]
    have h' : Tendsto (fun n => P (s j n)) atTop (𝓝 (P (⋂ n, s j n))) := h
    rw [hnull] at h'
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h'
  have hsum : Tendsto (fun n => ∑ j, P.real (s j n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hj j
  obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds hη)).exists
  exact ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, hn⟩

/-- **The multivariate Donsker theorem with refined-continuous limit paths**, for every law `P`
on `ℝ^ι`: `𝔾ₙ` indexed by the lower orthant indicators converges weakly in `ℓ^∞` to a tight
Borel law `ν`, almost every path `y ↦ z(1{· ≤ y})` of `ν` is continuous on `AtomRefinedPi P`
(the paths are continuous in the usual sense off the hyperplanes of atoms and continuous from
above across them), and `𝔾ₙ` is asymptotically concentrated on compacta of such paths. This is
`exists_weakConv_orthant_continuous` without atomless marginals, for the refined topology. -/
theorem exists_weakConv_orthant_refinedContinuous (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf (orthantClass ι)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (orthantClass ι)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (integrable_const (1 : ℝ))
        abs_le_one_of_mem_orthantClass (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ᵐ z ∂ν, Continuous fun y : AtomRefinedPi P =>
        z (orthantIndicator (AtomRefinedPi.toPi P y))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (orthantClass ι)), IsCompact K ∧
        (∀ z ∈ K, Continuous fun y : AtomRefinedPi P =>
          z (orthantIndicator (AtomRefinedPi.toPi P y))) ∧
        ∀ δ : ℝ, 0 < δ →
          limsup (fun n => canonLaw P {ω | empProcLInf P (integrable_const (1 : ℝ))
            abs_le_one_of_mem_orthantClass (fun i : Fin n => canonSample i ω) ∉
              Metric.thickening δ K}) atTop ≤ ENNReal.ofReal ε := by
  classical
  have hne : Nonempty (orthantClass ι) := ⟨orthantIndicator 0⟩
  obtain ⟨ν, hν, htν, hw, -⟩ := (isDonskerL2_orthantClass P).exists_weakConv
    measurable_of_mem_orthantClass (integrable_const (1 : ℝ)) abs_le_one_of_mem_orthantClass
  have hae := ae_uniformContinuous_incMoment htν 2
  set C := {z : LInf (orthantClass ι) |
    Continuous fun y : AtomRefinedPi P => z (orthantIndicator (AtomRefinedPi.toPi P y))} with hC
  have hCc : IsClosed C :=
    isClosed_setOf_continuous_comp
      (fun y : AtomRefinedPi P => orthantIndicator (AtomRefinedPi.toPi P y))
  have haeC : ∀ᵐ z ∂ν, z ∈ C := by
    filter_upwards [hae] with z hz
    show Continuous fun y : AtomRefinedPi P => z (orthantIndicator (AtomRefinedPi.toPi P y))
    refine continuous_iff_continuousAt.2 fun y₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδz⟩ := hz ε hε
    obtain ⟨r, hr0, hr0', hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    have hr : 0 < r := ENNReal.ofReal_pos.1 hr0'
    obtain ⟨e, he, hes⟩ := exists_sum_measureReal_refinedSlab_lt P (AtomRefinedPi.toPi P y₀) hr
    have hball := ((AtomRefinedPi.continuous_toPi P).tendsto y₀).eventually
      (Metric.ball_mem_nhds (AtomRefinedPi.toPi P y₀) he)
    have hat : ∀ᶠ y : AtomRefinedPi P in 𝓝 y₀,
        ∀ j, 0 < P {x | x j = AtomRefinedPi.toPi P y₀ j} →
          AtomRefinedPi.toPi P y₀ j ≤ AtomRefinedPi.toPi P y j := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : 0 < P {x | x j = AtomRefinedPi.toPi P y₀ j}
      · have hmem : {x : AtomRefinedPi P | AtomRefinedPi.toPi P y₀ j ≤ AtomRefinedPi.toPi P x j}
            ∈ 𝓝 y₀ := (AtomRefinedPi.isOpen_halfSpace P hj).mem_nhds
          (show AtomRefinedPi.toPi P y₀ j ≤ AtomRefinedPi.toPi P y₀ j from le_rfl)
        exact Filter.mem_of_superset hmem fun y hy _ => hy
      · exact Eventually.of_forall fun y h => absurd h hj
    filter_upwards [hball, hat] with y hy hya
    have hcoord : ∀ j, |AtomRefinedPi.toPi P y j - AtomRefinedPi.toPi P y₀ j| ≤ e := by
      intro j
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist (AtomRefinedPi.toPi P y) (AtomRefinedPi.toPi P y₀) j).trans
        (Metric.mem_ball.1 hy).le
    rw [Real.dist_eq]
    refine hδz _ _ (lt_of_le_of_lt ?_ hrδ)
    set u := orthantIndicator (AtomRefinedPi.toPi P y) with hu
    set u₀ := orthantIndicator (AtomRefinedPi.toPi P y₀) with hu₀
    have h2 : MemLp ((u : (ι → ℝ) → ℝ) - (u₀ : (ι → ℝ) → ℝ)) 2 P :=
      MemLp.of_bound ((measurable_of_mem_orthantClass _ u.2).sub
        (measurable_of_mem_orthantClass _ u₀.2)).aestronglyMeasurable 2
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, Pi.sub_apply]
          have := abs_le_one_of_mem_orthantClass _ u.2 x
          have := abs_le_one_of_mem_orthantClass _ u₀.2 x
          exact (abs_sub _ _).trans (by linarith))
    refine (incMoment_le_integral_sq measurable_of_mem_orthantClass _ _ hw _ _ h2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact (integral_sq_indicator_Iic_sub_le_refinedSlab P hcoord hya).trans hes.le
  refine ⟨ν, hν, htν, hw, haeC, fun ε hε => ?_⟩
  obtain ⟨K, hK, hKν⟩ := htν ε hε
  have hK' : IsCompact (K ∩ C) := hK.inter_right hCc
  have hCnull : ν Cᶜ = 0 := ae_iff.1 haeC
  have hK'ν : ENNReal.ofReal (1 - ε) ≤ ν (K ∩ C) := by rwa [measure_inter_conull hCnull]
  refine ⟨K ∩ C, hK', fun z hz => hz.2, fun δ hδ => ?_⟩
  have hF : IsClosed (Metric.thickening δ (K ∩ C))ᶜ := Metric.isOpen_thickening.isClosed_compl
  refine (hw.limsup_measure_le_of_isClosed hF).trans ?_
  refine (measure_mono (compl_subset_compl.2 (Metric.self_subset_thickening hδ _))).trans ?_
  exact measure_compl_le_of_ofReal_one_sub_le hK'.isClosed.measurableSet hK'ν

/-- **Tightness of the local parameters** `√n(𝔽ₙ − F)` on compacta of paths continuous on
`AtomRefinedPi P`, for every law `P` on `ℝ^ι` (`exists_isCompact_continuous_empProcOrthantPath`
without atomless marginals, for the refined topology). -/
theorem exists_isCompact_refinedContinuous_empProcOrthantPath (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    ∃ K ∈ {K : Set (MeasurableOrthantPaths ι) | IsCompact K ∧
        ∀ h ∈ K, Continuous fun y : AtomRefinedPi P => h.eval (AtomRefinedPi.toPi P y)},
      ∀ δ : ℝ, 0 < δ → limsup (fun n => canonLaw P
        {ω | empProcOrthantPath P (fun i : Fin n => canonSample i ω) ∉ Metric.thickening δ K})
          atTop ≤ ENNReal.ofReal ε := by
  obtain ⟨-, -, -, -, -, hK⟩ := exists_weakConv_orthant_refinedContinuous P
  obtain ⟨K, hKc, hKcont, hKlim⟩ := hK ε hε
  set v : MeasurableOrthantPaths ι → LInf (orthantClass ι) := fun h => h.1 with hv
  have hind : Topology.IsInducing v := (show Isometry v from fun _ _ => rfl).isUniformInducing.isInducing
  have hmeas : ∀ z ∈ K, Measurable fun y : ι → ℝ => z (orthantIndicator y) := fun z hz =>
    (hKcont z hz).measurable
  refine ⟨v ⁻¹' K, ⟨?_, fun h hh => hKcont _ hh⟩, fun δ hδ => ?_⟩
  · refine hind.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hmeas z hz⟩, rfl⟩]
    exact hKc
  · refine (limsup_mono_ennreal fun n => measure_mono fun ω hω => ?_).trans (hKlim δ hδ)
    intro hin
    obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.1 hin
    exact hω (Metric.mem_thickening_iff.2 ⟨⟨z, hmeas z hz⟩, hz, hdz⟩)

end Refined

/-! ### Corollary 3.13.20 without continuity of `F` -/

section Corollary

/-- **Corollary 3.13.20, asymptotic linearity, without continuity of `F`** (van der Vaart and
Wellner (2023), p. 581): for an i.i.d. sample from any law `P` on `ℝ^ι` (`ι` finite), under
(i) a density `k₀` of `F(X₁)` continuous at the points of `[a, b]`, (ii) a version `κ` of the
conditional law of `X₁` given `F(X₁) = s` (`hlaw`) weakly continuous at every `s ∈ [a, b]`, and
`κ(s)(D) = 0` for `s ∈ [a, b]`, `D = coordAtomSet P` the union of the hyperplanes
`{x_j = t}` with `P(x_j = t) > 0` (`hD`),
`√n(𝕂ₙ − K₀) = 𝔾ₙ f_θ + o_P(1)` uniformly in `θ ∈ [a, b]`, `f_θ = kendallInfluence P k₀ κ θ`.

`hD` replaces the atomless coordinate marginals of
`tendsto_measure_sup_kendall_sub_empProc_edf_pi` (under which `D = ∅`,
`coordAtomSet_eq_empty`); the distribution function `F` may jump. Deviations from the book as in
`tendsto_measure_sup_kendall_sub_empProc_edf_pi` (`[a, b]` arbitrary, `k₀` continuous only at
the points of `[a, b]`, canonical i.i.d. sample); `hD` is a hypothesis the book does not state
(the book assumes continuity of the limit paths implicitly). Non-vacuity: with atomless
marginals `hD` holds trivially, and the example `weakConv_kendall_edf_tent` applies; no law with
atoms is formalized (an informal witness is in the module docstring). For `d = 1`, `hlaw`
already excludes atoms, so the gain over atomless marginals is for `d ≥ 2`. -/
theorem tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_atoms (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s)
    {a b : ℝ} (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ))
    [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s)
    (hD : ∀ s ∈ Icc a b, κ s (coordAtomSet P) = 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw P {ω | ∃ θ ∈ Icc a b, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, (Iic θ).indicator (1 : ℝ → ℝ)
        (empDistrib (fun j : Fin n => canonSample j ω) (canonSample i ω)) -
          ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) (P.real (Iic z)) ∂P) -
      empProc P (kendallInfluence P k₀ κ θ) (fun i : Fin n => canonSample i ω)|}) atTop
      (𝓝 0) := by
  set Q := AtomRefinedPi.measure P with hQ
  have hP := map_canonSample Q 0
  have h := tendsto_measure_sup_kendall_sub_empProc_edf (𝒳 := AtomRefinedPi P)
    (μ := canonLaw Q) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample Q) (identDistrib_canonSample Q)
    measurableSet_setOf_fst_le_snd_pi hk₀m hk₀0 hk₀K (AtomRefinedPi.kernel P κ)
    (by rw [hP]; exact hlaw)
    (fun s hs => isWeaklyContinuousAt_atomRefinedPi P (hκ s hs) (hD s hs))
    (H := MeasurableOrthantPaths ι) (ev := fun h y => h.eval (AtomRefinedPi.toPi P y))
    (fun h => h.measurable_eval) (fun h h' z => h.abs_eval_sub_le h' _)
    (fun h => ⟨_, fun z => h.abs_eval_le _⟩)
    (𝒦 := {K | IsCompact K ∧
      ∀ h ∈ K, Continuous fun y : AtomRefinedPi P => h.eval (AtomRefinedPi.toPi P y)})
    (fun K hK => hK.1) (fun h hh => by obtain ⟨K, hK, hhK⟩ := hh; exact hK.2 h hhK)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact empProcOrthantPath_eval P _ z)
    (fun ε hε => exists_isCompact_refinedContinuous_empProcOrthantPath P hε) hx
  rw [hP] at h
  exact h

/-- **Corollary 3.13.20 with the limit identified, without continuity of `F`** (van der Vaart
and Wellner (2023), p. 581): under the hypotheses of
`tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_atoms` (the book's (i)–(ii) and `κ(s)(D) = 0`
for `s ∈ [a, b]`), there is a tight Borel probability measure `ν` on `ℓ^∞[a, b]` under which the
coordinate process is a centered Gaussian process with covariance `cov_P(f_s, f_t)` (marginals
`N(0, (cov_P(f_{θⱼ}, f_{θₗ}))_{j,l})`), a Gaussian measure and the only tight law with these
marginals, such that `(𝔾ₙ f_θ) ⇝ ν` and Kendall's process `√n(𝕂ₙ − K₀) ⇝ ν` in `ℓ^∞[a, b]`.
With atomless coordinate marginals this is `weakConv_kendall_edf_pi_gaussian`. Deviations from
the book: as in `tendsto_measure_sup_kendall_sub_empProc_edf_pi_of_atoms`. Non-vacuity: see
there (`weakConv_kendall_edf_tent_gaussian` for an atomless law). -/
theorem weakConv_kendall_edf_pi_gaussian_of_atoms (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s)
    {a b : ℝ} (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ))
    [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s)
    (hD : ∀ s ∈ Icc a b, κ s (coordAtomSet P) = 0) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (Icc a b)) => z θ)
        (fun s t => cov[kendallInfluence P k₀ κ s, kendallInfluence P k₀ κ t; P]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => cov[kendallInfluence P k₀ κ (c j),
          kendallInfluence P k₀ κ (c l); P])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ K) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ G : ℕ → (ℕ → ι → ℝ) → LInf (Icc a b),
        (∀ n ω (θ : Icc a b), G n ω θ = empProc P (kendallInfluence P k₀ κ θ)
          (fun i : Fin n => canonSample i ω)) →
        WeakConv (fun _ : ℕ => canonLaw P) G atTop ν) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => kendallProcess P
        (fun z => P.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
        (fun i : Fin n => canonSample i ω)) atTop ν := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuousAt_Icc hk₀K
  obtain ⟨ν, hνP, hνt, hGP, hmarg, hGa, huniq, ⟨G₀, hG₀⟩, hGν⟩ :=
    exists_weakConv_empProc_kendallInfluence_gaussian P hM κ
  refine ⟨ν, hνP, hνt, hGP, hmarg, hGa, huniq, hGν, ?_⟩
  set Q := AtomRefinedPi.measure P with hQ
  have hP := map_canonSample Q 0
  have h := weakConv_kendall_edf (𝒳 := AtomRefinedPi P)
    (μ := canonLaw Q) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample Q) (identDistrib_canonSample Q)
    measurableSet_setOf_fst_le_snd_pi hk₀m hk₀0 hk₀K (AtomRefinedPi.kernel P κ)
    (by rw [hP]; exact hlaw)
    (fun s hs => isWeaklyContinuousAt_atomRefinedPi P (hκ s hs) (hD s hs))
    (H := MeasurableOrthantPaths ι) (ev := fun h y => h.eval (AtomRefinedPi.toPi P y))
    (fun h => h.measurable_eval) (fun h h' z => h.abs_eval_sub_le h' _)
    (fun h => ⟨_, fun z => h.abs_eval_le _⟩)
    (𝒦 := {K | IsCompact K ∧
      ∀ h ∈ K, Continuous fun y : AtomRefinedPi P => h.eval (AtomRefinedPi.toPi P y)})
    (fun K hK => hK.1) (fun h hh => by obtain ⟨K, hK, hhK⟩ := hh; exact hK.2 h hhK)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact empProcOrthantPath_eval P _ z)
    (fun ε hε => exists_isCompact_refinedContinuous_empProcOrthantPath P hε)
    (G := G₀) (fun n ω θ => by rw [hP]; exact hG₀ n ω θ) (hGν G₀ hG₀)
  have hK : WeakConv (fun _ : ℕ => canonLaw Q) (fun n ω => kendallProcess Q
      (fun z => Q.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
      (fun i : Fin n => canonSample i ω)) atTop ν := by
    simpa only [hP] using h
  exact hK

/-- **Corollary 3.13.20 in the book's form, without continuity of `F`**: under the hypotheses of
`weakConv_kendall_edf_pi_gaussian_of_atoms`, Kendall's process converges weakly in `ℓ^∞[a, b]`
to every tight Borel law under which the coordinate process is a centered Gaussian process with
covariance `cov_P(f_s, f_t)` (the law of `𝔾_P f_θ`). Non-vacuity: as for
`weakConv_kendall_edf_pi_gaussian_of_atoms`. -/
theorem weakConv_kendall_edf_pi_of_isCenteredGaussianProcess_of_atoms (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s)
    {a b : ℝ} (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ))
    [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s)
    (hD : ∀ s ∈ Icc a b, κ s (coordAtomSet P) = 0) {L : Measure (LInf (Icc a b))}
    (hL : IsCenteredGaussianProcess (fun θ (z : LInf (Icc a b)) => z θ)
      (fun s t => cov[kendallInfluence P k₀ κ s, kendallInfluence P k₀ κ t; P]) L)
    (htL : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L K) :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => kendallProcess P
      (fun z => P.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
      (fun i : Fin n => canonSample i ω)) atTop L := by
  obtain ⟨ν, -, hνt, hGP, -, -, -, -, hK⟩ :=
    weakConv_kendall_edf_pi_gaussian_of_atoms P hk₀m hk₀0 hk₀K κ hlaw hκ hD
  rwa [eq_of_isCenteredGaussianProcess_coord hL hGP htL hνt]

end Corollary

end EmpiricalProcess
