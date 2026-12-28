/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess

/-!
# Example: the classical Donsker theorem through the VC route

For every probability measure `P` on `ℝ`, the indicators of the closed lower half-lines,
`halfLineClass = {1_{(-∞, t]} : t ∈ ℝ}`, form a `P`-Donsker class (`isDonsker_halfLineClass`).
At `1_{(-∞, t]}` the empirical process is `√n (𝔽ₙ(t) − F(t))`, `F` the distribution function of
`P`. The proof applies `isDonsker_of_vc`: van der Vaart and Wellner (2023), Theorem 2.5.2 and
Theorem 2.6.8 (pp. 192, 207), with the half-lines of Example 2.6.1.

`IsDonsker P 𝓕` is the book's definition (p. 130): `sup_{f ∈ 𝓕} |f(x) − Pf| < ∞` for every `x`,
and, for `X₀, X₁, …` the coordinates of `(ℝ^ℕ, P^ℕ)`, the process
`𝔾ₙ f = n^{-1/2} ∑ᵢ (f(Xᵢ) − Pf)` in `ℓ^∞(𝓕)` (Borel σ-field) converges weakly to a tight Borel
probability measure `ν`: `E* h(𝔾ₙ) → ∫ h dν` for every bounded continuous `h`, with outer
expectations `E*`. The predicate does not name the limit; `IsDonskerL2.exists_weakConv`
identifies its Gaussian marginals.

The hypotheses of `isDonsker_of_vc` and the lemmas below that discharge them:
* `[Nonempty 𝓕]`: the instance `nonempty_halfLineClass`;
* `hVC : IsVCClass (subgraph '' 𝓕)`: `isVCClass_subgraph_halfLineClass`;
* `h𝓕m`, measurable members: `measurable_of_mem_halfLineClass`;
* `hFm`, `hF`, `hF2`, the envelope `F = 1`: `measurable_envelope`, `abs_le_envelope`,
  `memLp_envelope`;
* `hsep : IsPointwiseSeparable P 𝓕 𝓖` with `𝓖` the rational half-lines:
  `isPointwiseSeparable_halfLineClass`.
-/

namespace EmpiricalProcessExamples.HalfLineDonsker

open EmpiricalProcess MeasureTheory Set Filter Topology

/-- The indicators `1_{(-∞, t]}` of the closed lower half-lines, `t ∈ ℝ`. -/
noncomputable def halfLineClass : Set (ℝ → ℝ) := range fun t : ℝ => (Iic t).indicator 1

/-- The countable subclass with rational thresholds, `{1_{(-∞, q]} : q ∈ ℚ}`. -/
noncomputable def ratHalfLineSubclass : Set (ℝ → ℝ) := range fun q : ℚ => (Iic (q : ℝ)).indicator 1

theorem ratHalfLineSubclass_subset : ratHalfLineSubclass ⊆ halfLineClass := by
  rintro _ ⟨q, rfl⟩
  exact ⟨q, rfl⟩

/-- The class is nonempty. -/
instance nonempty_halfLineClass : Nonempty halfLineClass :=
  ⟨⟨_, mem_range_self 0⟩⟩

/-! ### The VC-subgraph property -/

/-- `halfLineClass` is the class of indicators of the sets `(-∞, t]`. -/
theorem halfLineClass_eq_indicatorClass :
    halfLineClass = indicatorClass (range (Iic : ℝ → Set ℝ)) :=
  range_comp' (fun C : Set ℝ => C.indicator 1) Iic

/-- **Hypothesis `hVC`.** The half-lines form a VC-class (Example 2.6.1, `isVCClass_Iic`), and
indicators of a VC-class of sets form a VC-subgraph class (`isVCSubgraph_indicatorClass`). -/
theorem isVCClass_subgraph_halfLineClass : IsVCClass (subgraph '' halfLineClass) := by
  rw [halfLineClass_eq_indicatorClass]
  exact isVCSubgraph_indicatorClass isVCClass_Iic

/-! ### Measurability and the envelope -/

/-- **Hypothesis `h𝓕m`.** Every member is measurable. -/
theorem measurable_of_mem_halfLineClass : ∀ f ∈ halfLineClass, Measurable f := by
  rintro _ ⟨t, rfl⟩
  exact measurable_one.indicator measurableSet_Iic

/-- **Hypothesis `hFm`.** The envelope `F = 1` is measurable. -/
theorem measurable_envelope : Measurable fun _ : ℝ => (1 : ℝ) :=
  measurable_const

/-- **Hypothesis `hF`.** `F = 1` is an envelope: `|f| ≤ 1` for every member `f`. -/
theorem abs_le_envelope : ∀ f ∈ halfLineClass, ∀ z, |f z| ≤ 1 := by
  rintro _ ⟨t, rfl⟩ z
  by_cases hz : z ∈ Iic t <;> simp [hz]

/-- **Hypothesis `hF2`.** The envelope `F = 1` is in `L₂(P)`. -/
theorem memLp_envelope (P : Measure ℝ) [IsProbabilityMeasure P] :
    MemLp (fun _ : ℝ => (1 : ℝ)) 2 P :=
  memLp_const 1

/-! ### Pointwise separability -/

/-- Every real `t` is the limit of rationals `qₘ > t`. -/
theorem exists_rat_gt_tendsto (t : ℝ) :
    ∃ q : ℕ → ℚ, (∀ m, t < q m) ∧ Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) := by
  have h : ∀ m : ℕ, ∃ q : ℚ, t < q ∧ (q : ℝ) < t + 1 / ((m : ℝ) + 1) := fun m =>
    exists_rat_btwn (lt_add_of_pos_right t Nat.one_div_pos_of_nat)
  choose q hq1 hq2 using h
  refine ⟨q, hq1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m => (hq1 m).le) (fun m => (hq2 m).le)⟩
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t

/-- Right-continuity of `s ↦ 1_{(-∞, s]}(z)`: if `sₘ ≥ t` and `sₘ → t`, then
`1_{(-∞, sₘ]}(z) → 1_{(-∞, t]}(z)` at every point `z`. -/
theorem tendsto_indicator_Iic {t : ℝ} {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (hts : ∀ m, t ≤ s m) (z : ℝ) :
    Tendsto (fun m => (Iic (s m)).indicator (1 : ℝ → ℝ) z) atTop
      (𝓝 ((Iic t).indicator 1 z)) := by
  by_cases hz : z ≤ t
  · have h1 : ∀ m, (Iic (s m)).indicator (1 : ℝ → ℝ) z = 1 := fun m =>
      indicator_of_mem (mem_Iic.2 (hz.trans (hts m))) _
    simp only [h1, indicator_of_mem (mem_Iic.2 hz), Pi.one_apply]
    exact tendsto_const_nhds
  · rw [indicator_of_notMem (fun h => hz (mem_Iic.1 h))]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.1 hs).2 z (lt_of_not_ge hz)] with m hm
    exact (indicator_of_notMem (fun h => (not_le.2 hm) (mem_Iic.1 h)) _).symm

/-- **Hypothesis `hsep`.** `halfLineClass` is pointwise separable with the countable subclass
`ratHalfLineSubclass`: `1_{(-∞, t]}` is the limit of `1_{(-∞, qₘ]}` for rationals `qₘ > t` with
`qₘ → t`, at every point (right-continuity) and in `L₂(P)` (dominated convergence under the
envelope `1`).
The exceptional null sets are empty. -/
theorem isPointwiseSeparable_halfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsPointwiseSeparable P halfLineClass ratHalfLineSubclass := by
  refine isPointwiseSeparable_of_forall ratHalfLineSubclass_subset (countable_range _) ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨q, hq, hlim⟩ := exists_rat_gt_tendsto t
  have hpt := tendsto_indicator_Iic hlim fun m => (hq m).le
  refine ⟨fun m => (Iic (q m : ℝ)).indicator 1, fun m => ⟨q m, rfl⟩, ?_, hpt⟩
  exact tendsto_eLpNorm_sub_of_envelope measurable_of_mem_halfLineClass (F := fun _ => 1)
    abs_le_envelope (memLp_envelope P) (fun m => ⟨q m, rfl⟩) ⟨t, rfl⟩ hpt

/-! ### The Donsker theorem -/

/-- **The classical Donsker theorem** (van der Vaart and Wellner (2023), Theorem 2.5.2 and
Theorem 2.6.8, pp. 192, 207; Example 2.6.1): for every probability measure `P` on `ℝ`, the
indicators `{1_{(-∞, t]} : t ∈ ℝ}` form a `P`-Donsker class, i.e. `√n (𝔽ₙ − F)` converges
weakly in `ℓ^∞` to a tight limit. Proved by `isDonsker_of_vc`. -/
theorem isDonsker_halfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P halfLineClass :=
  isDonsker_of_vc isVCClass_subgraph_halfLineClass measurable_of_mem_halfLineClass
    (F := fun _ => 1) measurable_envelope abs_le_envelope (memLp_envelope P)
    (isPointwiseSeparable_halfLineClass P)

end EmpiricalProcessExamples.HalfLineDonsker
