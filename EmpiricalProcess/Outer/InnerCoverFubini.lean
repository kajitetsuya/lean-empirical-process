/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Outer.Transform
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Topology.Bases

/-!
# Inner covers, dominated families, and Fubini for Lipschitz sections

van der Vaart and Wellner (2023), §1.2, pp. 6–12, for maps into `[0, ∞]`.

## Maximal measurable minorants and Lemma 1.2.3 (i), second part, and (iii)

The book defines the maximal measurable minorant as `T_* = −(−T)*` (p. 7). Negation is not
available for `[0, ∞]`-valued maps, so `measurableMinorant μ T` is constructed directly, from the
complements of the measurable hulls of the level sets `{T ≤ q}`, `q` rational, and characterised
by the two properties dual to Lemma 1.2.1: `T_* ≤ T` everywhere (`measurableMinorant_le`) and
`V ≤ T_*` almost surely for every measurable `V` with `V ≤ T` almost surely
(`ae_le_measurableMinorant`, finite measure). The inner integral of a `[0, ∞]`-valued map is
Mathlib's lower integral `∫⁻`, and `∫⁻ T = ∫⁻ T_*` (`lintegral_measurableMinorant`, finite measure).

The inner probability (p. 6, "defined in a similar fashion") is
`innerMeasure μ B = sup {μ A : A ⊆ B, A measurable}`; `innerMeasure_eq_measure_univ_sub` gives the
book's equivalent form `P_*(B) = 1 − P*(Ω − B)` (with `μ univ` in place of `1`).

* **Lemma 1.2.3 (i)**, second part (p. 8), `P_*(B) = E (1_B)_*`:
  `innerMeasure_eq_lintegral_measurableMinorant_indicator`; with the lower integral,
  `innerMeasure_eq_lintegral_indicator`.
* **Lemma 1.2.3 (iii)** (p. 8), `(1_B)* + (1_{Ω−B})_* = 1` almost surely:
  `measurableCover_add_measurableMinorant_compl_ae_eq_one`.

## Lemma 1.2.4 (p. 9): a common measurable cover for a dominated family

`measurableCover_ae_le_of_absolutelyContinuous`: the cover `T*` computed for a finite measure
`P₀` is a measurable cover simultaneously for every measure `P ≪ P₀`. The proof differs from the
book's (which decomposes `Ω` along the densities of `P` and `P₀`): if `T ≤ U` off a `P`-null
measurable set `N`, then `W = ⊤` on `N` and `W = U` off `N` is a measurable everywhere-majorant of
`T`, so `T* ≤ W` `P₀`-a.s., hence `P`-a.s., and `W = U` `P`-a.s.
`exists_measurableCover_of_dominated` is the book's statement for a family `Ps` (the book's `𝒫`)
dominated by an s-finite measure `ν` (the book: σ-finite), using the finite measure
`ν.toFinite` equivalent to `ν`. This is no more general, since every s-finite measure is
equivalent to a finite one; the generalization is that the members of `Ps` need not be
probability measures.

## Lemma 1.2.7 (p. 11): Fubini's theorem for maps Lipschitz in the first coordinate

`outerLIntegral_prod_eq_lintegral_outerLIntegral`: on `(X × Ω₂, P₁ × P₂)` with `X` a separable
pseudo-emetric space carrying a σ-algebra containing the open sets, if
`T (x, y) ≤ T (x', y) + edist x x' * H y` whenever `edist x x' < δ` (fixed `δ > 0`), and
`E₂* H < ∞`, then `E*T = E₁ E₂* T`. The map `x ↦ E₂* T (x, ·)` is continuous
(`continuous_outerLIntegral_section`), hence measurable, so `E₁` is an ordinary integral; the
repeated outer integral `E₁* E₂* T` has the same value (`outerLIntegral_prod_eq_outer_outer`).

The proof follows the book's discretization over a countable measurable partition of `X` into
sets of small diameter, but uses ε-bounds instead of the book's limit: the partition consists of
the disjointed balls `B(u k, ρ)` around a dense sequence `u`, with the centres `u k` as the
discretization points, and the measurable majorant
`Σ_k 1_{A_k}(x) (T(u k, ·)^{2*}(y) + ρ H*(y))` gives `E*T ≤ ∫ E₂* T (x, ·) dP₁ + 2 ρ E₂*H P₁(X)`.
The centres `u k` need not lie in their cells `A k` (the book picks `a_{n,j} ∈ A_{n,j}`); only
`d(x, u k) < ρ` on `A k` is used. The radius `δ` of the Lipschitz condition is uniform in
`x, x', y`, as the book's proof (`|Tₙ − T| ≤ H/n` everywhere for large `n`) requires.
The reverse inequality is Lemma 1.2.6 (`outer_outer_le_outerLIntegral_prod`).

Encodings and deviations from the book's Lemma 1.2.7:
* `T` is `[0, ∞]`-valued (the book: real-valued); signed `T` is not covered. In exchange, the
  book's proviso "whenever the left side is finite" is not needed.
* The book's two-sided `|T(ω₁, ω₂) − T(ω₁', ω₂)| ≤ d(ω₁, ω₁') H(ω₂)` is encoded one-sidedly for
  all ordered pairs, which is equivalent for finite values and meaningful in `[0, ∞]`; "for every
  sufficiently small `d`" is encoded by a fixed radius `δ > 0` (a positive `ℝ≥0`).
* `X` may be a pseudo-emetric space and only `OpensMeasurableSpace X` is assumed (the book: a
  separable metric space with its Borel σ-field). `P₁` and `P₂` are finite measures (the book:
  probability measures).

Lemma 1.2.2 parts (ii), (iii), (v), (vii) and the signed forms of Lemmas 1.2.1, 1.2.3 and 1.2.4
are in `EmpiricalProcess.Outer.Signed`. Not formalized: Lemma 1.2.2 (iv) for signed `S`, a signed
Lemma 1.2.7, and the remark after Lemma 1.2.7 on countable discrete `Ω₁` (p. 12).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal

section Minorant

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T V : Ω → ℝ≥0∞}

/-- A maximal measurable minorant `T_*` (p. 7), built from the complements of the measurable hulls
of the level sets `{T ≤ q}`, `q` rational. The book defines `T_* = −(−T)*`, which is not available
for `[0, ∞]`-valued maps. For finite `μ` it is characterized up to null sets by
`measurableMinorant_le` and `ae_le_measurableMinorant`; for infinite `μ` no maximality is
claimed. -/
noncomputable def measurableMinorant (μ : Measure Ω) (T : Ω → ℝ≥0∞) : Ω → ℝ≥0∞ := fun ω =>
  ⨆ q : ℚ, (toMeasurable μ {ω | T ω ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)})ᶜ.indicator
    (fun _ => ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)) ω

theorem measurable_measurableMinorant (μ : Measure Ω) (T : Ω → ℝ≥0∞) :
    Measurable (measurableMinorant μ T) :=
  Measurable.iSup fun _ => measurable_const.indicator (measurableSet_toMeasurable _ _).compl

/-- `T_* ≤ T` everywhere (the dual of Lemma 1.2.1 (i)). -/
theorem measurableMinorant_le (μ : Measure Ω) (T : Ω → ℝ≥0∞) (ω : Ω) :
    measurableMinorant μ T ω ≤ T ω := by
  refine iSup_le fun q => ?_
  by_cases h : ω ∈ (toMeasurable μ {ω | T ω ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)})ᶜ
  · rw [indicator_of_mem h]
    have h' : ω ∉ {ω | T ω ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)} := fun h' =>
      h (subset_toMeasurable _ _ h')
    simp only [mem_ofPred_eq, not_le] at h'
    exact h'.le
  · rw [indicator_of_notMem h]
    exact zero_le

/-- `V ≤ T_*` almost surely for every measurable `V` with `V ≤ T` almost surely (the dual of
Lemma 1.2.1 (ii); finite measure). -/
theorem ae_le_measurableMinorant [IsFiniteMeasure μ] (hV : Measurable V) (h : V ≤ᵐ[μ] T) :
    V ≤ᵐ[μ] measurableMinorant μ T := by
  set N := toMeasurable μ {ω | T ω < V ω} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact measure_mono_null (fun ω hω => not_le.2 hω) (ae_iff.1 h)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ,
      ω ∈ toMeasurable μ {ω | T ω ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)} →
        ω ∈ {ω | V ω ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)} ∪ N := by
    intro q
    have hB : MeasurableSet ({ω | V ω ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)} ∪ N) :=
      (measurableSet_le hV measurable_const).union hNm
    have hsub : {ω | T ω ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)} ⊆
        {ω | V ω ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)} ∪ N := by
      intro ω hω
      by_cases hTV : T ω < V ω
      · exact Or.inr (subset_toMeasurable μ _ hTV)
      · exact Or.inl ((not_lt.1 hTV).trans hω)
    have := measure_toMeasurable_diff_eq_zero (μ := μ) hB hsub
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) this
    simp only [Classical.not_imp, mem_ofPred_eq] at hω
    exact ⟨hω.1, hω.2⟩
  have hall := ae_all_iff.2 hq
  have hNc : ∀ᵐ ω ∂μ, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hall, hNc] with ω hω hωN
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨q, -, hrq, hqV⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hr
  refine hrq.le.trans (le_iSup_of_le q ?_)
  have hmem : ω ∈ (toMeasurable μ {ω | T ω ≤ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)})ᶜ := by
    intro hm
    rcases hω q hm with h1 | h1
    · exact absurd (show V ω ≤ _ from h1) (not_le.2 hqV)
    · exact hωN h1
  rw [indicator_of_mem hmem]

/-- The inner (lower) integral is the integral of the maximal measurable minorant:
`E_* T = E T_*`, the dual of `E*T = E T*` (Lemma 1.2.1). -/
theorem lintegral_measurableMinorant [IsFiniteMeasure μ] (T : Ω → ℝ≥0∞) :
    ∫⁻ ω, measurableMinorant μ T ω ∂μ = ∫⁻ ω, T ω ∂μ := by
  refine le_antisymm (lintegral_mono fun ω => measurableMinorant_le μ T ω) ?_
  obtain ⟨g, hgm, hgT, hgeq⟩ := exists_measurable_le_lintegral_eq μ T
  rw [hgeq]
  exact lintegral_mono_ae (ae_le_measurableMinorant hgm (Eventually.of_forall hgT))

theorem measurableMinorant_ae_eq_of_measurable [IsFiniteMeasure μ] (hT : Measurable T) :
    measurableMinorant μ T =ᵐ[μ] T :=
  EventuallyLE.antisymm (Eventually.of_forall (measurableMinorant_le μ T))
    (ae_le_measurableMinorant hT (Eventually.of_forall fun _ => le_rfl))

/-- The inner probability `P_*(B) = sup {P(A) : A ⊆ B, A measurable}` (the definition the book
leaves implicit, p. 6). -/
noncomputable def innerMeasure (μ : Measure Ω) (B : Set Ω) : ℝ≥0∞ :=
  ⨆ (A : Set Ω) (_ : MeasurableSet A) (_ : A ⊆ B), μ A

theorem measure_le_innerMeasure {A B : Set Ω} (hA : MeasurableSet A) (hAB : A ⊆ B) :
    μ A ≤ innerMeasure μ B :=
  le_iSup_of_le A (le_iSup_of_le hA (le_iSup_of_le hAB le_rfl))

/-- The book's equivalent definition (p. 6): `P_*(B) = P(Ω) − P*(Ω − B)`. -/
theorem innerMeasure_eq_measure_univ_sub [IsFiniteMeasure μ] (B : Set Ω) :
    innerMeasure μ B = μ univ - μ Bᶜ := by
  refine le_antisymm (iSup_le fun A => iSup_le fun hA => iSup_le fun hAB => ?_) ?_
  · rw [← compl_compl A, measure_compl hA.compl (measure_ne_top μ _)]
    exact tsub_le_tsub_left (measure_mono (compl_subset_compl.2 hAB)) _
  · have hm : MeasurableSet (toMeasurable μ Bᶜ)ᶜ := (measurableSet_toMeasurable μ _).compl
    have hsub : (toMeasurable μ Bᶜ)ᶜ ⊆ B := by
      intro ω hω
      by_contra hB
      exact hω (subset_toMeasurable μ _ hB)
    calc μ univ - μ Bᶜ = μ (toMeasurable μ Bᶜ)ᶜ := by
          rw [measure_compl (measurableSet_toMeasurable μ _) (measure_ne_top μ _),
            measure_toMeasurable]
      _ ≤ innerMeasure μ B := measure_le_innerMeasure hm hsub

/-- **Lemma 1.2.3 (i)**, second part (p. 8): `P_*(B) = E (1_B)_*`. -/
theorem innerMeasure_eq_lintegral_measurableMinorant_indicator [IsFiniteMeasure μ]
    (B : Set Ω) :
    innerMeasure μ B =
      ∫⁻ ω, measurableMinorant μ (B.indicator fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
  set W := measurableMinorant μ (B.indicator fun _ => (1 : ℝ≥0∞)) with hW
  have hWm : Measurable W := measurable_measurableMinorant μ _
  refine le_antisymm (iSup_le fun A => iSup_le fun hA => iSup_le fun hAB => ?_) ?_
  · have h := ae_le_measurableMinorant (μ := μ) (V := A.indicator fun _ => (1 : ℝ≥0∞))
      (T := B.indicator fun _ => (1 : ℝ≥0∞)) (measurable_const.indicator hA)
      (Eventually.of_forall fun ω =>
        indicator_le_indicator_of_subset hAB (fun _ => zero_le) ω)
    calc μ A = ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
          rw [lintegral_indicator_const hA, one_mul]
      _ ≤ ∫⁻ ω, W ω ∂μ := lintegral_mono_ae h
  · set E := {ω | 0 < W ω} with hE
    have hEm : MeasurableSet E := measurableSet_lt measurable_const hWm
    have hEB : E ⊆ B := by
      intro ω hω
      by_contra hB
      have h := measurableMinorant_le μ (B.indicator fun _ => (1 : ℝ≥0∞)) ω
      rw [indicator_of_notMem hB] at h
      exact (ne_of_gt (show 0 < W ω from hω)) (le_antisymm h zero_le)
    have hWE : ∀ ω, W ω ≤ E.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω]
        exact (measurableMinorant_le μ _ ω).trans (indicator_le (fun _ _ => le_rfl) ω)
      · rw [indicator_of_notMem hω]
        simpa [hE] using hω
    calc ∫⁻ ω, W ω ∂μ ≤ ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := lintegral_mono hWE
      _ = μ E := by rw [lintegral_indicator_const hEm, one_mul]
      _ ≤ innerMeasure μ B := measure_le_innerMeasure hEm hEB

/-- **Lemma 1.2.3 (i)**, second part (p. 8), with the inner integral: `P_*(B) = E_* 1_B`, where
`E_*` is Mathlib's lower integral `∫⁻`. -/
theorem innerMeasure_eq_lintegral_indicator [IsFiniteMeasure μ] (B : Set Ω) :
    innerMeasure μ B = ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
  rw [innerMeasure_eq_lintegral_measurableMinorant_indicator, lintegral_measurableMinorant]

/-- The maximal measurable minorant of `1_{Ω − B}` is the indicator of the complement of the
measurable hull `B*`. -/
theorem measurableMinorant_indicator_compl_ae_eq [IsFiniteMeasure μ] (B : Set Ω) :
    measurableMinorant μ (Bᶜ.indicator fun _ => (1 : ℝ≥0∞)) =ᵐ[μ]
      (toMeasurable μ B)ᶜ.indicator fun _ => (1 : ℝ≥0∞) := by
  set W := measurableMinorant μ (Bᶜ.indicator fun _ => (1 : ℝ≥0∞)) with hW
  have hWm : Measurable W := measurable_measurableMinorant μ _
  have hge : ((toMeasurable μ B)ᶜ.indicator fun _ => (1 : ℝ≥0∞)) ≤ᵐ[μ] W :=
    ae_le_measurableMinorant
      (measurable_const.indicator (measurableSet_toMeasurable μ B).compl)
      (Eventually.of_forall fun ω => indicator_le_indicator_of_subset
        (compl_subset_compl.2 (subset_toMeasurable μ B)) (fun _ => zero_le) ω)
  refine EventuallyLE.antisymm ?_ hge
  set E := {ω | 0 < W ω} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hWm
  have hBE : B ⊆ Eᶜ := by
    intro ω hωB hωE
    have h := measurableMinorant_le μ (Bᶜ.indicator fun _ => (1 : ℝ≥0∞)) ω
    rw [indicator_of_notMem (notMem_compl_iff.2 hωB)] at h
    exact (ne_of_gt (show 0 < W ω from hωE)) (le_antisymm h zero_le)
  have hnull := measure_toMeasurable_diff_eq_zero (μ := μ) hEm.compl hBE
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  by_cases hB : ω ∈ toMeasurable μ B
  · have hωE : ω ∉ E := fun h => hω ⟨hB, fun h' => h' h⟩
    have : W ω = 0 := by simpa [hE] using hωE
    rw [this]
    exact zero_le
  · rw [indicator_of_mem (show ω ∈ (toMeasurable μ B)ᶜ from hB)]
    exact (measurableMinorant_le μ _ ω).trans (indicator_le (fun _ _ => le_rfl) ω)

/-- **Lemma 1.2.3 (iii)** (p. 8): `(1_B)* + (1_{Ω−B})_* = 1` almost surely. -/
theorem measurableCover_add_measurableMinorant_compl_ae_eq_one [IsFiniteMeasure μ]
    (B : Set Ω) :
    (fun ω => measurableCover μ (B.indicator fun _ => (1 : ℝ≥0∞)) ω +
      measurableMinorant μ (Bᶜ.indicator fun _ => (1 : ℝ≥0∞)) ω) =ᵐ[μ] fun _ => 1 := by
  filter_upwards [measurableCover_indicator_one_ae_eq (μ := μ) B,
    measurableMinorant_indicator_compl_ae_eq (μ := μ) B] with ω h1 h2
  rw [h1, h2]
  by_cases hB : ω ∈ toMeasurable μ B
  · rw [indicator_of_mem hB, indicator_of_notMem (notMem_compl_iff.2 hB), add_zero]
  · rw [indicator_of_notMem hB, indicator_of_mem (show ω ∈ (toMeasurable μ B)ᶜ from hB),
      zero_add]

end Minorant

section Dominated

variable {Ω : Type*} [MeasurableSpace Ω] {T U : Ω → ℝ≥0∞}

/-- **Lemma 1.2.4** (p. 9), core: the measurable cover `T*` for a finite measure `P₀` is a
measurable cover for every `P ≪ P₀`: `T* ≤ U` `P`-almost surely for every measurable `U` with
`T ≤ U` `P`-almost surely. (Property (i), `T ≤ T*`, is `le_measurableCover`.) -/
theorem measurableCover_ae_le_of_absolutelyContinuous {P₀ P : Measure Ω} [IsFiniteMeasure P₀]
    (hP : P ≪ P₀) (hU : Measurable U) (h : T ≤ᵐ[P] U) :
    measurableCover P₀ T ≤ᵐ[P] U := by
  classical
  set N := toMeasurable P {ω | U ω < T ω} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact measure_mono_null (fun ω hω => not_le.2 hω) (ae_iff.1 h)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  set W : Ω → ℝ≥0∞ := fun ω => if ω ∈ N then ⊤ else U ω with hW
  have hWm : Measurable W := Measurable.ite hNm measurable_const hU
  have hTW : ∀ ω, T ω ≤ W ω := by
    intro ω
    simp only [hW]
    split_ifs with hω
    · exact le_top
    · exact not_lt.1 fun h' => hω (subset_toMeasurable P _ h')
  have h0 : measurableCover P₀ T ≤ᵐ[P₀] W :=
    measurableCover_ae_le hWm (Eventually.of_forall hTW)
  filter_upwards [hP.ae_le h0, measure_eq_zero_iff_ae_notMem.1 hN0] with ω h1 h2
  simpa [hW, h2] using h1

/-- **Lemma 1.2.4** (p. 9): for a family `Ps` (the book's `𝒫`) of measures dominated by an
s-finite measure `ν` (the book: probability measures dominated by a σ-finite measure), there is
a measurable `T* : Ω → [0, ∞]` with (i) `T* ≥ T` and (ii) `T* ≤ U` `P`-a.s. for every measurable
`U` with `U ≥ T` `P`-a.s., for every `P ∈ Ps`. It is the cover for the finite measure
`ν.toFinite`. -/
theorem exists_measurableCover_of_dominated (Ps : Set (Measure Ω)) (ν : Measure Ω) [SFinite ν]
    (hdom : ∀ P ∈ Ps, P ≪ ν) (T : Ω → ℝ≥0∞) :
    ∃ Tstar : Ω → ℝ≥0∞, Measurable Tstar ∧ (∀ ω, T ω ≤ Tstar ω) ∧
      ∀ P ∈ Ps, ∀ U : Ω → ℝ≥0∞, Measurable U → T ≤ᵐ[P] U → Tstar ≤ᵐ[P] U :=
  ⟨measurableCover ν.toFinite T, measurable_measurableCover _ T, le_measurableCover _ T,
    fun P hP _ hU h => measurableCover_ae_le_of_absolutelyContinuous
      ((hdom P hP).trans (absolutelyContinuous_toFinite ν)) hU h⟩

end Dominated

section LipschitzFubini

variable {X Ω₂ : Type*} [PseudoEMetricSpace X] [MeasurableSpace Ω₂]

/-- A `[0, ∞]`-valued map on a pseudo-emetric space with `f x ≤ f x' + edist x x' * c` whenever
`edist x x' < δ`, for a finite `c`, is continuous. -/
theorem continuous_of_le_add_edist_mul {f : X → ℝ≥0∞} {c δ : ℝ≥0∞} (hc : c ≠ ⊤) (hδ : 0 < δ)
    (hf : ∀ x x', edist x x' < δ → f x ≤ f x' + edist x x' * c) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have he : Tendsto (fun x' => edist x' x * c) (𝓝 x) (𝓝 0) := by
    have h0 : Tendsto (fun x' => edist x' x) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 x)).edist (tendsto_const_nhds (x := x))
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hc)
  have hup : Tendsto (fun x' => f x + edist x' x * c) (𝓝 x) (𝓝 (f x)) := by
    simpa using (tendsto_const_nhds (x := f x)).add he
  have hlow : Tendsto (fun x' => f x - edist x' x * c) (𝓝 x) (𝓝 (f x)) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := f x)) he (Or.inr ENNReal.zero_ne_top)
  have hball : ∀ᶠ x' in 𝓝 x, edist x' x < δ := by
    filter_upwards [Metric.eball_mem_nhds x hδ] with x' hx'
    exact hx'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hball] with x' hx'
    have := hf x x' (by rwa [edist_comm])
    rw [edist_comm] at this
    exact tsub_le_iff_right.2 this
  · filter_upwards [hball] with x' hx'
    exact hf x' x hx'

variable {P₂ : Measure Ω₂} [IsFiniteMeasure P₂]
  {T : X × Ω₂ → ℝ≥0∞} {H : Ω₂ → ℝ≥0∞} {δ : ℝ≥0}

/-- The section outer integrals `x ↦ E₂* T (x, ·)` inherit the Lipschitz-type bound:
`E₂* T (x, ·) ≤ E₂* T (x', ·) + d(x, x') E₂* H`. -/
theorem outerLIntegral_section_le_add
    (hT : ∀ x x' y, edist x x' < δ → T (x, y) ≤ T (x', y) + edist x x' * H y)
    {x x' : X} (hxx' : edist x x' < δ) :
    outerLIntegral P₂ (fun y => T (x, y)) ≤
      outerLIntegral P₂ (fun y => T (x', y)) + edist x x' * outerLIntegral P₂ H :=
  calc outerLIntegral P₂ (fun y => T (x, y))
      ≤ outerLIntegral P₂ (fun y => T (x', y) + edist x x' * H y) :=
        outerLIntegral_mono fun y => hT x x' y hxx'
    _ ≤ outerLIntegral P₂ (fun y => T (x', y)) + outerLIntegral P₂ (fun y => edist x x' * H y) :=
        outerLIntegral_add_le _ _
    _ ≤ _ := add_le_add le_rfl (outerLIntegral_const_mul_le _ _)

/-- In the setting of **Lemma 1.2.7** (p. 11), `x ↦ E₂* T (x, ·)` is continuous (book: "Since the
map `ω₁ ↦ E₂ T^{2*}(ω₁, ·) = (E₂* T)(ω₁)` is continuous"). -/
theorem continuous_outerLIntegral_section (hδ : 0 < δ)
    (hT : ∀ x x' y, edist x x' < δ → T (x, y) ≤ T (x', y) + edist x x' * H y)
    (hH : outerLIntegral P₂ H ≠ ⊤) :
    Continuous fun x => outerLIntegral P₂ (fun y => T (x, y)) :=
  continuous_of_le_add_edist_mul hH (ENNReal.coe_pos.2 hδ) fun _ _ h =>
    outerLIntegral_section_le_add hT h

variable [MeasurableSpace X] [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X]
  {P₁ : Measure X} [IsFiniteMeasure P₁]

omit [IsFiniteMeasure P₁] in
/-- Discretization bound in the proof of **Lemma 1.2.7**: for every radius `0 < ρ ≤ δ`,
`E*T ≤ ∫ E₂* T (x, ·) dP₁(x) + ρ · (2 E₂* H) · P₁(X)`. -/
theorem outerLIntegral_prod_le_lintegral_add [Nonempty X]
    (hT : ∀ x x' y, edist x x' < δ → T (x, y) ≤ T (x', y) + edist x x' * H y)
    {ρ : ℝ≥0} (hρ : 0 < ρ) (hρδ : ρ ≤ δ) :
    outerLIntegral (P₁.prod P₂) T ≤ ∫⁻ x, outerLIntegral P₂ (fun y => T (x, y)) ∂P₁ +
      (ρ : ℝ≥0∞) * (2 * outerLIntegral P₂ H) * P₁ univ := by
  set g : X → ℝ≥0∞ := fun x => outerLIntegral P₂ (fun y => T (x, y)) with hg
  set c := outerLIntegral P₂ H with hc
  set u := TopologicalSpace.denseSeq X
  set A : ℕ → Set X := disjointed fun k => Metric.eball (u k) ρ with hA
  have hAm : ∀ k, MeasurableSet (A k) :=
    MeasurableSet.disjointed fun k => Metric.isOpen_eball.measurableSet
  have hAd : Pairwise (Disjoint on A) := disjoint_disjointed _
  have hAsub : ∀ k x, x ∈ A k → edist x (u k) < ρ := fun k x hx =>
    disjointed_subset (fun k => Metric.eball (u k) ρ) k hx
  have hAcov : ∀ x, ∃ k, x ∈ A k := by
    intro x
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
      EMetric.mem_closure_iff.1 (TopologicalSpace.denseRange_denseSeq X x) ρ
        (ENNReal.coe_pos.2 hρ)
    have hx : x ∈ ⋃ k, Metric.eball (u k) ρ := mem_iUnion.2 ⟨k, hk⟩
    rw [← iUnion_disjointed] at hx
    exact mem_iUnion.1 hx
  have hAuniv : (⋃ k, A k) = univ := eq_univ_of_forall fun x => mem_iUnion.2 (hAcov x)
  have hρδ' : ∀ k x, x ∈ A k → edist x (u k) < δ := fun k x hx =>
    lt_of_lt_of_le (hAsub k x hx) (ENNReal.coe_le_coe.2 hρδ)
  -- the measurable majorant built from the covers of the sections at the centres
  set Hs := measurableCover P₂ H
  set F : ℕ → Ω₂ → ℝ≥0∞ := fun k y =>
    measurableCover P₂ (fun y => T (u k, y)) y + (ρ : ℝ≥0∞) * Hs y with hF
  have hFm : ∀ k, Measurable (F k) := fun k =>
    (measurable_measurableCover _ _).add ((measurable_measurableCover _ _).const_mul _)
  set Uf : X × Ω₂ → ℝ≥0∞ := fun p =>
    ∑' k, (A k).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * F k p.2 with hUf
  have hmk : ∀ k, Measurable fun p : X × Ω₂ =>
      (A k).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * F k p.2 := fun k =>
    ((measurable_const.indicator (hAm k)).comp measurable_fst).mul
      ((hFm k).comp measurable_snd)
  have hUm : Measurable Uf := by
    simp only [hUf]
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun s => s.measurable_fun_sum fun k _ => hmk k
  have hTU : ∀ p, T p ≤ Uf p := by
    rintro ⟨x, y⟩
    obtain ⟨k, hk⟩ := hAcov x
    refine le_trans ?_ (ENNReal.le_tsum k)
    simp only [indicator_of_mem hk, one_mul, hF]
    calc T (x, y) ≤ T (u k, y) + edist x (u k) * H y := hT x (u k) y (hρδ' k x hk)
      _ ≤ measurableCover P₂ (fun y => T (u k, y)) y + (ρ : ℝ≥0∞) * Hs y :=
        add_le_add (le_measurableCover P₂ (fun y => T (u k, y)) y)
          (mul_le_mul' (hAsub k x hk).le (le_measurableCover P₂ H y))
  have hFint : ∀ k, ∫⁻ y, F k y ∂P₂ = g (u k) + ρ * c := by
    intro k
    rw [lintegral_add_left (measurable_measurableCover _ _),
      lintegral_const_mul _ (measurable_measurableCover _ _),
      ← outerLIntegral_eq_lintegral_measurableCover,
      ← outerLIntegral_eq_lintegral_measurableCover]
  have hUint : ∫⁻ p, Uf p ∂(P₁.prod P₂) = ∑' k, P₁ (A k) * (g (u k) + ρ * c) := by
    rw [hUf, lintegral_tsum fun k => (hmk k).aemeasurable]
    congr 1
    ext k
    rw [lintegral_prod_mul (measurable_const.indicator (hAm k)).aemeasurable
      (hFm k).aemeasurable, lintegral_indicator_const (hAm k), one_mul, hFint k]
  -- compare each discretized term with the integral of `g` over the cell
  have hg_lip : ∀ k x, x ∈ A k → g (u k) + ρ * c ≤ g x + ρ * (2 * c) := by
    intro k x hx
    have hux : edist (u k) x < δ := by rw [edist_comm]; exact hρδ' k x hx
    have h1 : g (u k) ≤ g x + edist (u k) x * c := outerLIntegral_section_le_add hT hux
    have h2 : edist (u k) x * c ≤ ρ * c := by
      rw [edist_comm]
      exact mul_le_mul' (hAsub k x hx).le le_rfl
    calc g (u k) + ρ * c ≤ g x + ρ * c + ρ * c := add_le_add (h1.trans (add_le_add le_rfl h2))
          le_rfl
      _ = g x + ρ * (2 * c) := by rw [add_assoc, ← two_mul, mul_left_comm]
  have hcell : ∀ k, P₁ (A k) * (g (u k) + ρ * c) ≤
      ∫⁻ x in A k, (g x + ρ * (2 * c)) ∂P₁ := by
    intro k
    rw [mul_comm, ← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_iff' (hAm k)).2
      (Eventually.of_forall fun x hx => hg_lip k x hx))
  calc outerLIntegral (P₁.prod P₂) T ≤ ∫⁻ p, Uf p ∂(P₁.prod P₂) :=
        outerLIntegral_le_lintegral hUm hTU
    _ = ∑' k, P₁ (A k) * (g (u k) + ρ * c) := hUint
    _ ≤ ∑' k, ∫⁻ x in A k, (g x + ρ * (2 * c)) ∂P₁ := ENNReal.tsum_le_tsum hcell
    _ = ∫⁻ x in ⋃ k, A k, (g x + ρ * (2 * c)) ∂P₁ := (lintegral_iUnion hAm hAd _).symm
    _ = ∫⁻ x, g x ∂P₁ + ρ * (2 * c) * P₁ univ := by
        rw [hAuniv, Measure.restrict_univ, lintegral_add_right _ measurable_const,
          lintegral_const]

/-- **Lemma 1.2.7** (p. 11), Fubini's theorem for maps Lipschitz in the first coordinate, for
`[0, ∞]`-valued maps: if `T (x, y) ≤ T (x', y) + d(x, x') H(y)` whenever `d(x, x') < δ` and
`E₂* H < ∞`, then `E*T = E₁ E₂* T` (no finiteness of `E*T` is needed). -/
theorem outerLIntegral_prod_eq_lintegral_outerLIntegral (hδ : 0 < δ)
    (hT : ∀ x x' y, edist x x' < δ → T (x, y) ≤ T (x', y) + edist x x' * H y)
    (hH : outerLIntegral P₂ H ≠ ⊤) :
    outerLIntegral (P₁.prod P₂) T = ∫⁻ x, outerLIntegral P₂ (fun y => T (x, y)) ∂P₁ := by
  refine le_antisymm ?_ ((lintegral_le_outerLIntegral P₁ _).trans
    (outer_outer_le_outerLIntegral_prod T))
  rcases isEmpty_or_nonempty X with hX | hX
  · exact (outerLIntegral_le_lintegral (U := fun _ => 0) measurable_const
      fun p => isEmptyElim p.1).trans (by simp)
  set K : ℝ≥0∞ := 2 * outerLIntegral P₂ H * P₁ univ with hK
  have hKfin : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hH)
    (measure_ne_top _ _)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set ρ : ℝ≥0 := min δ (ε / (K.toNNReal + 1)) with hρ
  have hρpos : 0 < ρ := lt_min hδ (div_pos hε (add_pos_of_nonneg_of_pos zero_le one_pos))
  have hρK : (ρ : ℝ≥0∞) * K ≤ ε := by
    rw [← ENNReal.coe_toNNReal hKfin, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    calc ρ * K.toNNReal ≤ ε / (K.toNNReal + 1) * (K.toNNReal + 1) :=
          mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) zero_le zero_le
      _ = ε := div_mul_cancel₀ _ (ne_of_gt (add_pos_of_nonneg_of_pos zero_le one_pos))
  calc outerLIntegral (P₁.prod P₂) T
      ≤ ∫⁻ x, outerLIntegral P₂ (fun y => T (x, y)) ∂P₁ +
          (ρ : ℝ≥0∞) * (2 * outerLIntegral P₂ H) * P₁ univ :=
        outerLIntegral_prod_le_lintegral_add hT hρpos (min_le_left _ _)
    _ ≤ _ := by
        rw [mul_assoc, ← mul_assoc 2] at *
        exact add_le_add le_rfl hρK

/-- **Lemma 1.2.7** (p. 11), with the repeated outer integral: `E*T = E₁* E₂* T`. -/
theorem outerLIntegral_prod_eq_outer_outer (hδ : 0 < δ)
    (hT : ∀ x x' y, edist x x' < δ → T (x, y) ≤ T (x', y) + edist x x' * H y)
    (hH : outerLIntegral P₂ H ≠ ⊤) :
    outerLIntegral (P₁.prod P₂) T =
      outerLIntegral P₁ (fun x => outerLIntegral P₂ (fun y => T (x, y))) := by
  rw [outerLIntegral_of_measurable (continuous_outerLIntegral_section hδ hT hH).measurable]
  exact outerLIntegral_prod_eq_lintegral_outerLIntegral hδ hT hH

end LipschitzFubini

end EmpiricalProcess
