/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesFinite
import Mathlib.Analysis.Convex.Measure

/-!
# del Barrio and Loubes (2019): uniqueness of the optimal potential

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The last assertion of Proposition 4.2 (p. 945) is that, for a finitely supported
`P = ∑ᵢ pᵢ δ_{xᵢ}` and `Q` satisfying condition (3) (p. 932: *`Q` has a positive density in the
interior of its convex support*), the minimizer of the function `V` of display (11) is unique up
to an additive constant. In the semi-discrete notation of
`EmpiricalProcess.Literature.DelBarrioLoubesDiscrete` (dual objective
`Φ_p(g) = ∑ᵢ pᵢ gᵢ + ∫ min_j (c j y − g j) dQ(y)`, `gᵢ = ‖xᵢ‖² − 2zᵢ` for the quadratic cost)
this says that the maximizer of `Φ_p` is unique up to an additive constant. Theorem 4.3
(p. 948) uses it, and `EmpiricalProcess.Literature.DelBarrioLoubesFinite` proves Theorem 4.3
with this uniqueness as an explicit hypothesis. This file proves the uniqueness and so gives
Theorem 4.3 under the paper's hypotheses with no uniqueness hypothesis.

## Main declarations

* `sum_le_measureReal_cMinOn_sub_lt`, `measureReal_cMinOn_sub_le_le_sum` — first-order
  conditions for a group `I` of atoms at an optimal potential `g` (shift `g` by `±t` on `I`):
  with `f = min_{i ∈ I} (c i − g i) − min_{j ∉ I} (c j − g j)`,
  `Q{f ≤ −t} ≤ ∑_{i ∈ I} pᵢ ≤ Q{f < t}` for every `t > 0`. No assumption on ties is needed.
* `exists_const_of_isMaxOn_of_isPreconnected` — **uniqueness of the optimal potential up to a
  constant** for a general cost on a topological space: if all `pᵢ > 0`, `Q` is concentrated on
  an open preconnected set `A` on which the costs are continuous, and `Q` charges every nonempty
  open subset of `A`, then any two maximizers of `Φ_p` differ by a constant.
* `PosDensityOnConvex` — condition (3) on a finite-dimensional real inner product space with an
  additive Haar measure `μ`: `Q = μ.withDensity f` is concentrated on a convex set `S` and
  `f > 0` on the interior of `S`.
* `noTies_norm_sub_sq` — for distinct atoms the quadratic cost has no ties under any `Q ≪ μ`
  (the level sets are hyperplanes).
* `exists_const_of_isMaxOn_sq` — **Proposition 4.2, last assertion**: under (3) and a finite
  second moment, the optimal potential for the quadratic cost is unique up to a constant;
  `existsUnique_isMaxOn_sq` gives the unique optimal potential normalised by `g i₀ = 0`.
* `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_sq` — **Theorem 4.3** under (3) and a
  finite second moment, with no uniqueness hypothesis.
* `posDensityOnConvex_uniformIcc01`, `tendstoInDistribution_twoPoint_of_posDensity` —
  non-vacuity: the uniform law on `[0, 1]` satisfies (3), and the theorem gives the limit
  `N(0, (2p₀ − 1)² p₀ (1 − p₀))` for two atoms.
* `not_exists_const_twoBlock` — the connectedness cannot be dropped (Remark 2.3, p. 932,
  adapted to the semi-discrete setting): for `Q` uniform on `[−1/2, 0] ∪ [1, 3/2]` and two atoms
  `0, 1` with equal weights, two optimal potentials do not differ by a constant.

## Deviations

* The proof is not the paper's. The paper argues that the Laguerre cells are determined up to
  their boundaries by the optimal map (uniqueness of the map from Section 2) and concludes from
  their polyhedral structure. Here a direct argument is used: if `g' − g` is not constant, let
  `I` be the set where it is maximal; the group first-order conditions for `g` and `g'` give
  `Q{δ/4 < f < δ/2} = 0` for a gap `δ > 0`, the set is open in the support, so it is empty, and
  connectedness forces `f` to stay on one side, which contradicts the mass conditions.
* The abstract theorem needs neither absence of ties nor a density: only that `Q` charges every
  nonempty open subset of a connected open set carrying `Q`, and continuity of the costs there.
  For the quadratic cost, the atoms need not be distinct for uniqueness, and the paper's finite
  fourth moment is replaced by a finite second moment.
* `PosDensityOnConvex μ Q S` is stated for any convex `S` carrying `Q`; condition (3) is the case
  where `S` is the convex support (the smallest closed convex set of full `Q`-measure), so (3)
  implies it. Conversely (a remark, not formalized), if it holds for some `S`, the frontier of
  `S` is Haar-null, so the support of `Q` is the closure of `S`, which is then the convex
  support; the two conditions are equivalent.
* The paper's normalisation `zᵢ + ‖xᵢ‖²/2 ≥ 0`, `∑ᵢ pᵢ (zᵢ + ‖xᵢ‖²/2) = M` is replaced by
  `g i₀ = 0`; both pick one representative of the class of optimal potentials.
* Lemma 2.1 and Corollary 2.2 (uniqueness of the convex potential on `ℝᵈ` from the a.e.
  uniqueness of its gradient) are formalized in
  `EmpiricalProcess.Literature.DelBarrioLoubesConvexPotential` and
  `EmpiricalProcess.Literature.DelBarrioLoubesPotential`; they are not needed for the
  semi-discrete case. Remark 4.4 (variance limit and CLT centred at the mean) is proved for finitely
  supported `P` in `EmpiricalProcess.Literature.DelBarrioLoubesMeanCentred`.
* Paper typo (p. 948): the remark before Theorem 4.3 derives uniqueness of the potential "by
  Theorem 2.1"; Section 2 has no Theorem 2.1, and the result meant is Corollary 2.2 (from
  Lemma 2.1). In the statement of Proposition 4.2 the cells `Aⱼ(z)` are indexed by
  `j = 1, …, n` instead of `j = 1, …, k`, and its proof (p. 946) also writes `j = 1, …, n` and
  `max_{1≤j≤n}` for `k`. The proof swaps `ℝᵈ` and `ℝᵏ` (`min_{z∈ℝᵈ} V(z)`, `y ∈ ℝᵏ`), as does
  the definition of `C_M` on p. 948. The statement of Theorem 4.3 defines `σ²(P, Q)` "as in
  Theorem 4.3" (a self-reference; Theorem 4.1 is meant).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

/-! ### The `c`-transform over a group of atoms -/

section Group

variable {ι 𝒴 : Type*}

/-- The `c`-transform over a nonempty group `I` of atoms: `y ↦ min_{j ∈ I} (c j y − g j)`. -/
noncomputable def cMinOn (c : ι → 𝒴 → ℝ) (g : ι → ℝ) (I : Finset ι) (hI : I.Nonempty)
    (y : 𝒴) : ℝ :=
  I.inf' hI fun j => c j y - g j

variable {c : ι → 𝒴 → ℝ}

theorem cMinOn_le (g : ι → ℝ) {I : Finset ι} (hI : I.Nonempty) (y : 𝒴) {j : ι} (hj : j ∈ I) :
    cMinOn c g I hI y ≤ c j y - g j :=
  inf'_le _ hj

theorem le_cMinOn_iff {g : ι → ℝ} {I : Finset ι} {hI : I.Nonempty} {y : 𝒴} {a : ℝ} :
    a ≤ cMinOn c g I hI y ↔ ∀ j ∈ I, a ≤ c j y - g j := by
  simp [cMinOn, le_inf'_iff]

theorem exists_cMinOn_eq (g : ι → ℝ) {I : Finset ι} (hI : I.Nonempty) (y : 𝒴) :
    ∃ j ∈ I, cMinOn c g I hI y = c j y - g j :=
  exists_mem_eq_inf' hI fun j => c j y - g j

theorem cMinOn_eq_fun (g : ι → ℝ) {I : Finset ι} (hI : I.Nonempty) :
    cMinOn c g I hI = I.inf' hI fun j y => c j y - g j := by
  funext y
  simp [cMinOn, Finset.inf'_apply]

theorem continuousOn_cMinOn [TopologicalSpace 𝒴] {A : Set 𝒴} (hc : ∀ i, ContinuousOn (c i) A)
    (g : ι → ℝ) {I : Finset ι} (hI : I.Nonempty) : ContinuousOn (cMinOn c g I hI) A := by
  rw [cMinOn_eq_fun]
  exact Finset.inf'_induction (p := fun f : 𝒴 → ℝ => ContinuousOn f A) _ _
    (fun _ hf _ hg => ContinuousOn.inf hf hg) fun j _ => (hc j).sub continuousOn_const

variable [MeasurableSpace 𝒴]

theorem measurable_cMinOn (hcm : ∀ i, Measurable (c i)) (g : ι → ℝ) {I : Finset ι}
    (hI : I.Nonempty) : Measurable (cMinOn c g I hI) := by
  rw [cMinOn_eq_fun]
  exact Finset.inf'_induction _ _ (fun _ hf _ hg => hf.inf hg)
    fun j _ => (hcm j).sub measurable_const

variable [Fintype ι] [Nonempty ι]

omit [MeasurableSpace 𝒴] in
theorem cMin_le_cMinOn (g : ι → ℝ) {I : Finset ι} (hI : I.Nonempty) (y : 𝒴) :
    cMin c g y ≤ cMinOn c g I hI y := by
  obtain ⟨j, -, hj⟩ := exists_cMinOn_eq (c := c) g hI y
  rw [hj]
  exact cMin_le c g y j

omit [Nonempty ι] [MeasurableSpace 𝒴] in
theorem sum_mul_ite_mem [DecidableEq ι] (p : ι → ℝ) (I : Finset ι) (t : ℝ) :
    ∑ i, p i * (if i ∈ I then t else 0) = (∑ i ∈ I, p i) * t := by
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, univ_inter, sum_mul]

variable {Q : Measure 𝒴} {p : ι → ℝ} [DecidableEq ι]

/-- **First-order condition for a group of atoms**, raising `g` by `t > 0` on `I`: at an optimal
potential, `∑_{i ∈ I} pᵢ ≤ Q{min_I (c − g) − min_{Iᶜ} (c − g) < t}`. -/
theorem sum_le_measureReal_cMinOn_sub_lt [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {g : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) {I : Finset ι} (hI : I.Nonempty)
    (hJ : Iᶜ.Nonempty) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ I, p i ≤ Q.real {y | cMinOn c g I hI y - cMinOn c g Iᶜ hJ y < t} := by
  classical
  set B := {y | cMinOn c g I hI y - cMinOn c g Iᶜ hJ y < t}
  have hBm : MeasurableSet B :=
    measurableSet_lt ((measurable_cMinOn hcm g hI).sub (measurable_cMinOn hcm g hJ))
      measurable_const
  set s : ι → ℝ := fun i => if i ∈ I then t else 0 with hs
  have hpt : ∀ y, cMin c g y - t * B.indicator 1 y ≤ cMin c (g + s) y := by
    intro y
    refine le_cMin_iff.2 fun l => ?_
    have hind : 0 ≤ B.indicator (1 : 𝒴 → ℝ) y := Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have hcl := cMin_le c g y l
    by_cases hl : l ∈ I
    · simp only [Pi.add_apply, hs, hl, ↓reduceIte]
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        simp only [Pi.one_apply]
        linarith
      · rw [Set.indicator_of_notMem hy]
        simp only [B, Set.mem_ofPred_eq, not_lt] at hy
        have h1 := cMinOn_le (c := c) g hI y hl
        have h2 := cMin_le_cMinOn (c := c) g hJ y
        linarith
    · simp only [Pi.add_apply, hs, hl, ↓reduceIte, add_zero]
      nlinarith
  have hint := integrable_cMin hcm hci g
  have hint' : Integrable (fun y => t * B.indicator 1 y) Q :=
    ((integrable_const (1 : ℝ)).indicator hBm).const_mul t
  have h1 : ∫ y, cMin c g y ∂Q - t * Q.real B ≤ ∫ y, cMin c (g + s) y ∂Q := by
    rw [← integral_indicator_one hBm, ← integral_const_mul, ← integral_sub hint hint']
    exact integral_mono (hint.sub hint') (integrable_cMin hcm hci _) hpt
  have h2 := hg (Set.mem_univ (g + s))
  simp only [Set.mem_ofPred_eq, semiDiscreteDual] at h2
  have hsum : ∑ i, p i * (g + s) i = ∑ i, p i * g i + (∑ i ∈ I, p i) * t := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hs, sum_mul_ite_mem]
  rw [hsum] at h2
  have h3 : (∑ i ∈ I, p i) * t ≤ Q.real B * t := by linarith
  exact le_of_mul_le_mul_right h3 ht

/-- **First-order condition for a group of atoms**, lowering `g` by `t > 0` on `I`: at an
optimal potential, `Q{min_I (c − g) − min_{Iᶜ} (c − g) ≤ −t} ≤ ∑_{i ∈ I} pᵢ`. -/
theorem measureReal_cMinOn_sub_le_le_sum [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) {g : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g) {I : Finset ι} (hI : I.Nonempty)
    (hJ : Iᶜ.Nonempty) {t : ℝ} (ht : 0 < t) :
    Q.real {y | cMinOn c g I hI y - cMinOn c g Iᶜ hJ y ≤ -t} ≤ ∑ i ∈ I, p i := by
  classical
  set B := {y | cMinOn c g I hI y - cMinOn c g Iᶜ hJ y ≤ -t}
  have hBm : MeasurableSet B :=
    measurableSet_le ((measurable_cMinOn hcm g hI).sub (measurable_cMinOn hcm g hJ))
      measurable_const
  set s : ι → ℝ := fun i => if i ∈ I then t else 0 with hs
  have hpt : ∀ y, cMin c g y + t * B.indicator 1 y ≤ cMin c (g - s) y := by
    intro y
    refine le_cMin_iff.2 fun l => ?_
    have hind1 : B.indicator (1 : 𝒴 → ℝ) y ≤ 1 := by
      by_cases hy : y ∈ B
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    have hcl := cMin_le c g y l
    by_cases hl : l ∈ I
    · simp only [Pi.sub_apply, hs, hl, ↓reduceIte]
      nlinarith
    · simp only [Pi.sub_apply, hs, hl, ↓reduceIte, sub_zero]
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        simp only [B, Set.mem_ofPred_eq] at hy
        have h1 := cMinOn_le (c := c) g hJ y (mem_compl.2 hl)
        have h2 := cMin_le_cMinOn (c := c) g hI y
        simp only [Pi.one_apply]
        linarith
      · rw [Set.indicator_of_notMem hy]
        linarith
  have hint := integrable_cMin hcm hci g
  have hint' : Integrable (fun y => t * B.indicator 1 y) Q :=
    ((integrable_const (1 : ℝ)).indicator hBm).const_mul t
  have h1 : ∫ y, cMin c g y ∂Q + t * Q.real B ≤ ∫ y, cMin c (g - s) y ∂Q := by
    rw [← integral_indicator_one hBm, ← integral_const_mul, ← integral_add hint hint']
    exact integral_mono (hint.add hint') (integrable_cMin hcm hci _) hpt
  have h2 := hg (Set.mem_univ (g - s))
  simp only [Set.mem_ofPred_eq, semiDiscreteDual] at h2
  have hsum : ∑ i, p i * (g - s) i = ∑ i, p i * g i - (∑ i ∈ I, p i) * t := by
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, hs, sum_mul_ite_mem]
  rw [hsum] at h2
  have h3 : Q.real B * t ≤ (∑ i ∈ I, p i) * t := by linarith
  exact le_of_mul_le_mul_right h3 ht

end Group

/-! ### Uniqueness of the optimal potential on a connected support -/

section Uniqueness

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒴] [TopologicalSpace 𝒴]
  {Q : Measure 𝒴} {c : ι → 𝒴 → ℝ} {p : ι → ℝ}

/-- **Uniqueness of the optimal potential up to an additive constant** (Proposition 4.2,
p. 945, last assertion, for a general cost): let all weights be positive and sum to one, let `Q`
be concentrated on an open preconnected set `A` on which every cost `c i` is continuous, and let
`Q` charge every nonempty open subset of `A`. Then any two maximizers `g`, `g'` of `Φ_p` satisfy
`g' = g + C` for a constant `C`. No assumption on ties or densities is needed. -/
theorem exists_const_of_isMaxOn_of_isPreconnected [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) {A : Set 𝒴} (hAo : IsOpen A) (hAc : IsPreconnected A)
    (hcA : ∀ i, ContinuousOn (c i) A) (hQA : Q Aᶜ = 0)
    (hpos : ∀ U, IsOpen U → U ⊆ A → U.Nonempty → 0 < Q U) {g g' : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p c Q) Set.univ g)
    (hg' : IsMaxOn (semiDiscreteDual p c Q) Set.univ g') :
    ∃ C : ℝ, ∀ i, g' i = g i + C := by
  classical
  set h : ι → ℝ := g' - g with hh
  obtain ⟨k, -, hk⟩ := exists_max_image univ h univ_nonempty
  set M := h k with hM
  set I : Finset ι := univ.filter fun i => h i = M with hIdef
  have hmemI : ∀ i, i ∈ I ↔ h i = M := fun i => by simp [I]
  have hI : I.Nonempty := ⟨k, (hmemI k).2 rfl⟩
  by_cases hJ : Iᶜ.Nonempty
  swap
  · refine ⟨M, fun i => ?_⟩
    have hi : i ∈ I := by
      by_contra hi
      exact hJ ⟨i, mem_compl.2 hi⟩
    have := (hmemI i).1 hi
    simp only [h, Pi.sub_apply] at this
    linarith
  exfalso
  obtain ⟨j₀, hj₀J, hj₀⟩ := exists_max_image Iᶜ h hJ
  set δ := M - h j₀ with hδdef
  have hδ : 0 < δ := by
    have h1 : h j₀ ≠ M := fun he => (mem_compl.1 hj₀J) ((hmemI j₀).2 he)
    have h2 : h j₀ ≤ M := hk j₀ (mem_univ _)
    rw [hδdef]
    exact sub_pos.2 (lt_of_le_of_ne h2 h1)
  set f : 𝒴 → ℝ := fun y => cMinOn c g I hI y - cMinOn c g Iᶜ hJ y with hf
  set f' : 𝒴 → ℝ := fun y => cMinOn c g' I hI y - cMinOn c g' Iᶜ hJ y with hf'
  have hff' : ∀ y, f' y ≤ f y - δ := by
    intro y
    have h1 : cMinOn c g' I hI y ≤ cMinOn c g I hI y - M := by
      obtain ⟨i, hi, hieq⟩ := exists_cMinOn_eq (c := c) g hI y
      have h3 := cMinOn_le (c := c) g' hI y hi
      have h4 := (hmemI i).1 hi
      have e : h i = g' i - g i := rfl
      linarith
    have h2 : cMinOn c g Iᶜ hJ y - M + δ ≤ cMinOn c g' Iᶜ hJ y := by
      refine le_cMinOn_iff.2 fun j hj => ?_
      have h3 := cMinOn_le (c := c) g hJ y hj
      have h4 : h j ≤ h j₀ := hj₀ j hj
      have e : h j = g' j - g j := rfl
      linarith
    simp only [hf, hf']
    linarith
  have hfm : Measurable f :=
    (measurable_cMinOn hcm g hI).sub (measurable_cMinOn hcm g hJ)
  have hfA : ContinuousOn f A :=
    (continuousOn_cMinOn hcA g hI).sub (continuousOn_cMinOn hcA g hJ)
  have ha := sum_le_measureReal_cMinOn_sub_lt hcm hci hg hI hJ (t := δ / 4) (by positivity)
  have hb := measureReal_cMinOn_sub_le_le_sum hcm hci hg' hI hJ (t := δ / 2) (by positivity)
  have hsub : {y | f y ≤ δ / 2} ⊆ {y | f' y ≤ -(δ / 2)} := fun y hy => by
    have := hff' y
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith
  have hab : Q.real {y | f y ≤ δ / 2} ≤ ∑ i ∈ I, p i :=
    (measureReal_mono hsub).trans hb
  have hPI : 0 < ∑ i ∈ I, p i := sum_pos (fun i _ => hp i) hI
  have hPJ : 0 < ∑ i ∈ Iᶜ, p i := sum_pos (fun i _ => hp i) hJ
  have hPIJ : ∑ i ∈ I, p i + ∑ i ∈ Iᶜ, p i = 1 := by rw [sum_add_sum_compl, hp1]
  -- the open set `A ∩ {δ/4 < f < δ/2}` is null, hence empty
  set U := A ∩ f ⁻¹' Set.Ioo (δ / 4) (δ / 2) with hU
  have hUnull : Q U = 0 := by
    have hlt : MeasurableSet {y | f y < δ / 4} := measurableSet_lt hfm measurable_const
    have hD : U ⊆ {y | f y ≤ δ / 2} \ {y | f y < δ / 4} := by
      rintro y ⟨-, hy1, hy2⟩
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      exact ⟨hy2.le, hy1.le⟩
    have hsub2 : {y | f y < δ / 4} ⊆ {y | f y ≤ δ / 2} := fun y hy => by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      linarith
    have hreal : Q.real ({y | f y ≤ δ / 2} \ {y | f y < δ / 4}) = 0 := by
      rw [measureReal_sdiff hsub2 hlt]
      have := measureReal_nonneg (μ := Q) (s := {y | f y ≤ δ / 2} \ {y | f y < δ / 4})
      rw [measureReal_sdiff hsub2 hlt] at this
      linarith
    exact measure_mono_null hD ((measureReal_eq_zero_iff).1 hreal)
  have hUempty : ¬ U.Nonempty := fun hne =>
    (hpos U (hfA.isOpen_inter_preimage hAo isOpen_Ioo) Set.inter_subset_left hne).ne' hUnull
  by_cases hlow : ∃ a ∈ A, f a ≤ δ / 4
  · obtain ⟨a, haA, hfa⟩ := hlow
    by_cases hhigh : ∃ b ∈ A, δ / 2 ≤ f b
    · obtain ⟨b, hbA, hfb⟩ := hhigh
      have hIcc := (hAc.image f hfA).Icc_subset (Set.mem_image_of_mem f haA)
        (Set.mem_image_of_mem f hbA)
      obtain ⟨y, hyA, hy⟩ := hIcc (show 3 * δ / 8 ∈ Set.Icc (f a) (f b) from
        ⟨by linarith, by linarith⟩)
      exact hUempty ⟨y, hyA, by
        simp only [Set.mem_preimage, Set.mem_Ioo, hy]
        constructor <;> linarith⟩
    · push Not at hhigh
      have hcompl : Q {y | f y ≤ δ / 2}ᶜ = 0 := by
        refine measure_mono_null (fun y hy => ?_) hQA
        intro hyA
        exact hy (le_of_lt (hhigh y hyA))
      have h1 : Q {y | f y ≤ δ / 2} = 1 :=
        (prob_compl_eq_zero_iff (measurableSet_le hfm measurable_const)).1 hcompl
      have h2 : Q.real {y | f y ≤ δ / 2} = 1 := by simp [measureReal_def, h1]
      linarith
  · push Not at hlow
    have h0 : Q {y | f y < δ / 4} = 0 := by
      refine measure_mono_null (t := Aᶜ) (fun y hy => ?_) hQA
      intro hyA
      have := hlow y hyA
      simp only [Set.mem_ofPred_eq] at hy
      linarith
    have : Q.real {y | f y < δ / 4} = 0 := by simp [measureReal_def, h0]
    linarith

/-- The optimal potential normalised by `g i₀ = 0` is unique, under the hypotheses of
`exists_const_of_isMaxOn_of_isPreconnected`; it exists by `exists_isMaxOn_semiDiscreteDual`. -/
theorem existsUnique_isMaxOn_of_isPreconnected [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) {A : Set 𝒴} (hAo : IsOpen A) (hAc : IsPreconnected A)
    (hcA : ∀ i, ContinuousOn (c i) A) (hQA : Q Aᶜ = 0)
    (hpos : ∀ U, IsOpen U → U ⊆ A → U.Nonempty → 0 < Q U) (i₀ : ι) :
    ∃! g : ι → ℝ, g i₀ = 0 ∧ IsMaxOn (semiDiscreteDual p c Q) Set.univ g := by
  obtain ⟨g, hg0, hg⟩ := exists_isMaxOn_semiDiscreteDual hcm hci hp hp1 i₀
  refine ⟨g, ⟨hg0, hg⟩, fun g' ⟨hg'0, hg'⟩ => ?_⟩
  obtain ⟨C, hC⟩ :=
    exists_const_of_isMaxOn_of_isPreconnected hcm hci hp hp1 hAo hAc hcA hQA hpos hg hg'
  have hC0 : C = 0 := by have := hC i₀; linarith
  funext i
  rw [hC i, hC0, add_zero]

end Uniqueness

/-! ### Condition (3) and the quadratic cost on a finite-dimensional space -/

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Condition (3) of del Barrio and Loubes (p. 932), relative to an additive Haar measure `μ`
and a convex set `S`: `Q = μ.withDensity f` for a measurable density `f`, `Q` is concentrated on
`S`, and `f > 0` on the interior of `S`. Condition (3) (*`Q` has a positive density in the
interior of its convex support*) is the case where `S` is the convex support of `Q`. -/
structure PosDensityOnConvex (μ Q : Measure E) (S : Set E) : Prop where
  convex : Convex ℝ S
  measure_compl : Q Sᶜ = 0
  exists_density : ∃ f : E → ℝ≥0∞, Measurable f ∧ Q = μ.withDensity f ∧ ∀ x ∈ interior S, 0 < f x

variable {μ Q : Measure E} {S : Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem PosDensityOnConvex.absolutelyContinuous (hQ : PosDensityOnConvex μ Q S) : Q ≪ μ := by
  obtain ⟨f, -, hf, -⟩ := hQ.exists_density
  rw [hf]
  exact withDensity_absolutelyContinuous μ f

/-- Under (3) `Q` is concentrated on the interior of `S`: the frontier of a convex set is
Haar-null. -/
theorem PosDensityOnConvex.measure_compl_interior [μ.IsAddHaarMeasure]
    (hQ : PosDensityOnConvex μ Q S) : Q (interior S)ᶜ = 0 := by
  refine measure_mono_null (t := Sᶜ ∪ frontier S) (fun x hx => ?_)
    (measure_union_null hQ.measure_compl
      (hQ.absolutelyContinuous (Convex.addHaar_frontier μ hQ.convex)))
  by_cases hxS : x ∈ S
  · exact Or.inr ⟨subset_closure hxS, hx⟩
  · exact Or.inl hxS

omit [FiniteDimensional ℝ E] in
/-- Under (3) every nonempty open subset of the interior of `S` has positive `Q`-mass. -/
theorem PosDensityOnConvex.pos_of_isOpen [μ.IsAddHaarMeasure] (hQ : PosDensityOnConvex μ Q S)
    {U : Set E} (hU : IsOpen U) (hUS : U ⊆ interior S) (hne : U.Nonempty) : 0 < Q U := by
  obtain ⟨f, hfm, hf, hpos⟩ := hQ.exists_density
  rw [hf, withDensity_apply _ hU.measurableSet, pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff hfm, Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet] at h0
  have hnull : μ U = 0 := by
    rw [ae_iff] at h0
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Classical.not_imp]
    exact ⟨hx, (hpos x (hUS hx)).ne'⟩
  exact (hU.measure_pos μ hne).ne' hnull

/-- A hyperplane `{y : ⟪v, y⟫ = s}`, `v ≠ 0`, is null for an additive Haar measure. -/
theorem addHaar_inner_eq (μ : Measure E) [μ.IsAddHaarMeasure] {v : E} (hv : v ≠ 0) (s : ℝ) :
    μ {y | inner ℝ v y = s} = 0 := by
  have hvv : inner ℝ v v ≠ 0 := inner_self_ne_zero.2 hv
  set y₀ : E := (s / inner ℝ v v) • v
  have hset : {y | inner ℝ v y = s} =
      (fun y => y + (-y₀)) ⁻¹' ((ℝ ∙ v)ᗮ : Submodule ℝ E) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, inner_neg_right,
      y₀, inner_smul_right, div_mul_cancel₀ s hvv]
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add_right]
  refine Measure.addHaar_submodule μ _ fun htop => hvv ?_
  have hv' : v ∈ (ℝ ∙ v)ᗮ := htop ▸ Submodule.mem_top
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv'

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
/-- For distinct atoms the quadratic cost `‖xᵢ − y‖²` has no ties under any `Q ≪ μ`: the level
sets of `‖xᵢ − y‖² − ‖xⱼ − y‖²` are hyperplanes (Proposition 4.2, p. 945, where `Q` has a
density). -/
theorem noTies_norm_sub_sq (μ : Measure E) [μ.IsAddHaarMeasure] (hQ : Q ≪ μ) {x : ι → E}
    (hx : Function.Injective x) : NoTies Q (fun i y => ‖x i - y‖ ^ 2) := by
  intro i j hij t
  have hv : x i - x j ≠ 0 := sub_ne_zero.2 (hx.ne hij)
  refine hQ (measure_mono_null (fun y hy => ?_)
    (addHaar_inner_eq μ hv ((‖x i‖ ^ 2 - ‖x j‖ ^ 2 - t) / 2)))
  simp only [Set.mem_ofPred_eq, norm_sub_sq_real, inner_sub_left] at hy ⊢
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A finite second moment makes the quadratic costs integrable. -/
theorem integrable_norm_sub_sq [IsFiniteMeasure Q] (h2 : Integrable (fun y => ‖y‖ ^ 2) Q)
    (x : E) : Integrable (fun y => ‖x - y‖ ^ 2) Q := by
  refine Integrable.mono' ((integrable_const (2 * ‖x‖ ^ 2)).add (h2.const_mul 2))
    ((continuous_const.sub continuous_id).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  show ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2
  have h1 := norm_sub_le x y
  have h3 : 0 ≤ ‖x - y‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]

variable {p : ι → ℝ}

/-- **Proposition 4.2, last assertion** (p. 945): for `P = ∑ᵢ pᵢ δ_{xᵢ}` with all `pᵢ > 0` and
`Q` satisfying (3) with a finite second moment, the optimal potential for the quadratic cost is
unique up to an additive constant (equivalently, the minimizer of `V` in (11) is unique up to a
constant). The atoms need not be distinct. -/
theorem exists_const_of_isMaxOn_sq (μ : Measure E) [μ.IsAddHaarMeasure] [IsProbabilityMeasure Q]
    (hQ : PosDensityOnConvex μ Q S) (h2 : Integrable (fun y => ‖y‖ ^ 2) Q) {x : ι → E}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {g g' : ι → ℝ}
    (hg : IsMaxOn (semiDiscreteDual p (fun i y => ‖x i - y‖ ^ 2) Q) Set.univ g)
    (hg' : IsMaxOn (semiDiscreteDual p (fun i y => ‖x i - y‖ ^ 2) Q) Set.univ g') :
    ∃ C : ℝ, ∀ i, g' i = g i + C :=
  exists_const_of_isMaxOn_of_isPreconnected
    (fun _ => ((continuous_const.sub continuous_id).norm.pow 2).measurable)
    (fun i => integrable_norm_sub_sq h2 (x i)) hp hp1 isOpen_interior
    (Convex.interior hQ.convex).isPreconnected
    (fun _ => ((continuous_const.sub continuous_id).norm.pow 2).continuousOn)
    hQ.measure_compl_interior (fun _ hU hUS hne => hQ.pos_of_isOpen hU hUS hne) hg hg'

/-- Under (3) and a finite second moment there is exactly one optimal potential for the
quadratic cost with `g i₀ = 0` (Proposition 4.2, p. 945, with the normalisation `g i₀ = 0` in
place of the paper's). -/
theorem existsUnique_isMaxOn_sq (μ : Measure E) [μ.IsAddHaarMeasure] [IsProbabilityMeasure Q]
    (hQ : PosDensityOnConvex μ Q S) (h2 : Integrable (fun y => ‖y‖ ^ 2) Q) {x : ι → E}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (i₀ : ι) :
    ∃! g : ι → ℝ, g i₀ = 0 ∧
      IsMaxOn (semiDiscreteDual p (fun i y => ‖x i - y‖ ^ 2) Q) Set.univ g :=
  existsUnique_isMaxOn_of_isPreconnected
    (fun _ => ((continuous_const.sub continuous_id).norm.pow 2).measurable)
    (fun i => integrable_norm_sub_sq h2 (x i)) hp hp1 isOpen_interior
    (Convex.interior hQ.convex).isPreconnected
    (fun _ => ((continuous_const.sub continuous_id).norm.pow 2).continuousOn)
    hQ.measure_compl_interior (fun _ hU hUS hne => hQ.pos_of_isOpen hU hUS hne) i₀

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ι}

/-- **Theorem 4.3** (p. 948) under the paper's hypotheses, with no uniqueness hypothesis: let
`P = ∑ᵢ pᵢ δ_{xᵢ}` with distinct atoms `xᵢ` of a finite-dimensional real inner product space
and all `pᵢ > 0`, let `Q` satisfy (3) and have a finite second moment, and let `X₀, X₁, …` be
i.i.d. with `P(X₀ = i) = pᵢ` (`Xⱼ = i` encodes the observation `xᵢ`). For an optimal potential
`g₀` (one exists by `exists_isMaxOn_semiDiscreteDual`; by `exists_const_of_isMaxOn_sq` it is
unique up to a constant, so `Var g₀(X₀)` does not depend on the choice),
`√n (W₂²(P̂ₙ, Q) − W₂²(P, Q)) ⇝ N(0, Var g₀(X₀))`, where `W₂²(q, Q)` is the semi-discrete
quadratic transport cost. The paper assumes a finite fourth moment of `Q`; a finite second
moment suffices. -/
theorem tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_sq (μ : Measure E)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure Q] (hQ : PosDensityOnConvex μ Q S)
    (h2 : Integrable (fun y => ‖y‖ ^ 2) Q) {x : ι → E} (hx : Function.Injective x)
    (hp : ∀ i, 0 < p i) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hlaw : ∀ i, P.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p (fun i y => ‖x i - y‖ ^ 2) Q) Set.univ g₀)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => g₀ (X 0 ω); P]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) (fun i y => ‖x i - y‖ ^ 2) -
          semiDiscreteCost Q p (fun i y => ‖x i - y‖ ^ 2)))
      atTop Y (fun _ => P) P' := by
  have hp1 : ∑ i, p i = 1 := by
    calc ∑ i, p i = ∑ i, P.real (X 0 ⁻¹' {i}) := sum_congr rfl fun i _ => (hlaw i).symm
      _ = P.real (X 0 ⁻¹' ↑(univ : Finset ι)) :=
          sum_measureReal_preimage_singleton _ fun i _ => hXm 0 (measurableSet_singleton i)
      _ = 1 := by simp
  exact tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub
    (fun _ => ((continuous_const.sub continuous_id).norm.pow 2).measurable)
    (fun i => integrable_norm_sub_sq h2 (x i)) (noTies_norm_sub_sq μ hQ.absolutelyContinuous hx)
    hp hXm hX hident hlaw hg₀ (fun g hg => exists_const_of_isMaxOn_sq μ hQ h2 hp hp1 hg₀ hg) hY

end Quadratic

/-! ### Examples -/

section Examples

/-- The uniform law on `[0, 1]` satisfies (3) with `S = [0, 1]`. -/
theorem posDensityOnConvex_uniformIcc01 :
    PosDensityOnConvex volume uniformIcc01 (Set.Icc 0 1) where
  convex := convex_Icc 0 1
  measure_compl := by
    rw [uniformIcc01, Measure.restrict_apply measurableSet_Icc.compl]
    simp
  exists_density := ⟨(Set.Icc (0 : ℝ) 1).indicator 1,
    measurable_one.indicator measurableSet_Icc,
    (withDensity_indicator_one measurableSet_Icc).symm, fun x hx => by
      rw [interior_Icc] at hx
      simp [Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx)]⟩

theorem integrable_sq_uniformIcc01 : Integrable (fun y : ℝ => ‖y‖ ^ 2) uniformIcc01 := by
  rw [uniformIcc01]
  exact (continuous_norm.pow 2).integrableOn_Icc

theorem twoPointCost_eq_norm_sub_sq :
    twoPointCost = fun (i : Fin 2) (y : ℝ) => ‖((i : ℕ) : ℝ) - y‖ ^ 2 := by
  funext i y
  rw [twoPointCost, Real.norm_eq_abs, sq_abs]
  ring

/-- **Non-vacuity of `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_sq`**: for
`P = p₀ δ₀ + (1 − p₀) δ₁`, `0 < p₀ < 1`, and `Q` uniform on `[0, 1]` (which satisfies (3)),
the theorem gives `√n (𝒯(p̂ₙ, Q) − 𝒯(p, Q)) ⇝ N(0, (2p₀ − 1)² p₀ (1 − p₀))`, nondegenerate for
`p₀ ≠ 1/2`; the uniqueness of the potential is not assumed but derived. -/
theorem tendstoInDistribution_twoPoint_of_posDensity {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin 2} (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hlaw : ∀ i, P.real (X 0 ⁻¹' {i}) = (![p₀, 1 - p₀] : Fin 2 → ℝ) i)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 ((2 * p₀ - 1) ^ 2 * (p₀ * (1 - p₀))).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost uniformIcc01 (empiricalFreq n fun j => X j ω) twoPointCost -
          semiDiscreteCost uniformIcc01 ![p₀, 1 - p₀] twoPointCost))
      atTop Y (fun _ => P) P' := by
  have hp : ∀ i, 0 < (![p₀, 1 - p₀] : Fin 2 → ℝ) i := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h0, by linarith⟩
  have hp1 : ∑ i, (![p₀, 1 - p₀] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
  obtain ⟨g₀, -, hg₀⟩ := exists_isMaxOn_semiDiscreteDual measurable_twoPointCost
    integrable_twoPointCost hp hp1 0
  -- the gradient of the optimal potential, from the mass condition
  have hdiff : g₀ 0 - g₀ 1 = 2 * p₀ - 1 := by
    have hm := measureReal_openCell_eq measurable_twoPointCost integrable_twoPointCost
      noTies_twoPointCost hg₀ 0
    rw [openCell_twoPointCost_zero, measureReal_unitUniform_Iio] at hm
    have := eq_of_max_zero_min_one_eq hm h0 h1
    simp only [Matrix.cons_val_zero] at this
    linarith
  have hvar : Var[fun ω => g₀ (X 0 ω); P] = (2 * p₀ - 1) ^ 2 * (p₀ * (1 - p₀)) := by
    rw [variance_comp_fin_two (hXm 0) (by simpa using hlaw 0) g₀, hdiff]
  rw [← hvar] at hY
  rw [twoPointCost_eq_norm_sub_sq] at hg₀ ⊢
  exact tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_sq volume
    posDensityOnConvex_uniformIcc01 integrable_sq_uniformIcc01
    (x := fun i : Fin 2 => ((i : ℕ) : ℝ)) (fun _ _ h => Fin.ext (Nat.cast_injective h))
    hp hXm hX hident hlaw hg₀ hY

/-- The law uniform on `[−1/2, 0] ∪ [1, 3/2]` (density `1` there), whose support is not
connected. -/
noncomputable def twoBlockLaw : Measure ℝ :=
  volume.restrict (Set.Icc (-1 / 2) 0 ∪ Set.Icc 1 (3 / 2))

theorem twoBlockLaw_Iio {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    twoBlockLaw.real (Set.Iio a) = 1 / 2 := by
  rw [twoBlockLaw, measureReal_restrict_apply measurableSet_Iio]
  have : Set.Iio a ∩ (Set.Icc (-1 / 2) 0 ∪ Set.Icc 1 (3 / 2)) = Set.Icc (-1 / 2 : ℝ) 0 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact h2
      · exact absurd h2.1 (by linarith)
    · intro h
      exact ⟨by linarith [h.2], Or.inl h⟩
  rw [this, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

theorem twoBlockLaw_Ioi {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    twoBlockLaw.real (Set.Ioi a) = 1 / 2 := by
  rw [twoBlockLaw, measureReal_restrict_apply measurableSet_Ioi]
  have : Set.Ioi a ∩ (Set.Icc (-1 / 2) 0 ∪ Set.Icc 1 (3 / 2)) = Set.Icc (1 : ℝ) (3 / 2) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2.2 (by linarith)
      · exact h2
    · intro h
      exact ⟨by linarith [h.1], Or.inr h⟩
  rw [this, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

instance : IsProbabilityMeasure twoBlockLaw := by
  constructor
  rw [twoBlockLaw, Measure.restrict_apply_univ,
    measure_union (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1])
      measurableSet_Icc, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by norm_num)
      (by norm_num)]
  norm_num

instance : NullSingletonClass twoBlockLaw := by
  unfold twoBlockLaw
  infer_instance

theorem openCell_twoPointCost_one (g : Fin 2 → ℝ) :
    openCell twoPointCost g 1 = Set.Ioi ((1 + g 0 - g 1) / 2) := by
  ext y
  simp only [openCell, Set.mem_ofPred_eq, Set.mem_Ioi, Fin.forall_fin_two, twoPointCost]
  simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, zero_ne_one, not_false_eq_true,
    forall_const, and_true, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  constructor <;> intro h <;> nlinarith [h]

theorem isMaxOn_twoBlock {g : Fin 2 → ℝ} (h0 : -1 < g 0 - g 1) (h1 : g 0 - g 1 < 1) :
    IsMaxOn (semiDiscreteDual ![1 / 2, 1 / 2] twoPointCost twoBlockLaw) Set.univ g := by
  have hci : ∀ i, Integrable (twoPointCost i) twoBlockLaw := fun i => by
    rw [twoBlockLaw]
    have hc : Continuous (twoPointCost i) := (continuous_id.sub continuous_const).pow 2
    exact IntegrableOn.union hc.integrableOn_Icc hc.integrableOn_Icc
  have hties : NoTies twoBlockLaw twoPointCost :=
    noTies_sq (x := fun i : Fin 2 => ((i : ℕ) : ℝ))
      fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h)
  rw [isMaxOn_semiDiscreteDual_iff measurable_twoPointCost hci hties
    (fun i => by fin_cases i <;> simp)]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [openCell_twoPointCost_zero, twoBlockLaw_Iio (by linarith) (by linarith)]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [openCell_twoPointCost_one, twoBlockLaw_Ioi (by linarith) (by linarith)]

/-- **The connectedness hypothesis cannot be dropped** (Remark 2.3, p. 932, in the semi-discrete
setting): for `Q` uniform on `[−1/2, 0] ∪ [1, 3/2]`, atoms `0, 1` with weights `1/2` and the
quadratic cost, `g = 0` and `g' = (1/2, 0)` are both optimal potentials, but `g' − g` is not
constant. -/
theorem not_exists_const_twoBlock :
    IsMaxOn (semiDiscreteDual ![1 / 2, 1 / 2] twoPointCost twoBlockLaw) Set.univ 0 ∧
      IsMaxOn (semiDiscreteDual ![1 / 2, 1 / 2] twoPointCost twoBlockLaw) Set.univ
        ![1 / 2, 0] ∧
      ¬ ∃ C : ℝ, ∀ i, (![1 / 2, 0] : Fin 2 → ℝ) i = (0 : Fin 2 → ℝ) i + C := by
  refine ⟨isMaxOn_twoBlock (by simp) (by simp), isMaxOn_twoBlock (by norm_num) (by norm_num),
    fun ⟨C, hC⟩ => ?_⟩
  have h0 := hC 0
  have h1 := hC 1
  simp at h0 h1
  linarith

end Examples

end EmpiricalProcess.DelBarrioLoubes
