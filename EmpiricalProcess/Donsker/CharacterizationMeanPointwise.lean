/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.CharacterizationMean
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeConverse

/-!
# Corollaries 2.3.12 and 2.3.13 without an envelope

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed.,
Corollary 2.3.12 (p. 178) and Corollary 2.3.13 (p. 179), with (2.1.8) (p. 139) and (2.3.8)
(p. 177).

The library's forms of both corollaries (`tfae_isDonsker_variance`,
`IsDonsker.tendsto_sq_mul_measure_lt_iSup_centered`) assume an integrable envelope of `𝓕` and
`f ∈ L₂(P)` for each member. The book assumes neither. This file removes both assumptions for
pointwise measurable classes (Example 2.3.4, p. 174). Pointwise measurability is the only
hypothesis left beyond the book's.

## Main results

* `centeredSup P 𝓕 z = sup_{f ∈ 𝓕} |f(z) − Pf|`, the function `‖f − Pf‖_𝓕` of Corollary 2.3.13.
* `IsDonsker.centeredSup_eq_of_pointwise`: for a pointwise measurable Donsker class,
  `‖f − Pf‖_𝓕 = ‖f − Pf‖_𝓖` for the countable subclass `𝓖`, without an envelope of `𝓕`. The
  means of the approximating sequences converge by dominated convergence, with the dominating
  function `‖f − Pf‖_𝓖 + C` (`tendsto_integral_of_centeredSup_le`); the constant `C` bounds the
  means `|Pg_m|` through the value of `g_m` at one point.
* `IsDonsker.tendsto_sq_mul_measure_lt_centeredSup`: **Corollary 2.3.13, first assertion**,
  `t² P(‖f − Pf‖_𝓕 > t) → 0`, for every pointwise measurable Donsker class.
* `IsDonsker.exists_envelope_tendsto_sq_mul_measure_lt`: **Corollary 2.3.13, second assertion**:
  if `|Pf| ≤ M` on `𝓕`, there is an envelope `F` with `t² P(F > t) → 0`.
* `IsDonsker.isPointwiseMeasurable_centeredClass`: the centered class `{f − Pf}` of a pointwise
  measurable Donsker class is pointwise measurable.
* `IsDonsker.variance_mean_equicontinuous_of_pointwise`: **Corollary 2.3.12, (i) ⇒ (iii)**.
* `tfae_isDonsker_variance_of_pointwise`: **Corollary 2.3.12** for pointwise measurable classes
  of measurable functions, with no envelope and no moment assumption.
* `not_isDonsker_atomlessSpikes_of_variance_mean`: the standing assumption of p. 130 must be
  read into (ii) and (iii) of Corollary 2.3.12; without it (ii) and (iii) hold for the pointwise
  measurable class `{c 1_{x₀} : c ∈ ℝ}` with `P{x₀} = 0`, which is not Donsker.
* `IsDonsker.addConstClass`: adding all constants to a Donsker class keeps it Donsker.
  Non-vacuity: `ratHalfLineAddConst_variance_mean`, the half-line indicators plus all
  constants, a Donsker class without a finite envelope.

## The standing assumption of p. 130

The book's Corollary 2.3.12 states that, for a class of measurable functions, `𝓕` is
`P`-Donsker if and only if `(𝓕, ρ_P)` is totally bounded and (2.1.8) holds, and if and only if
`(𝓕, ρ_P)` is totally bounded and (2.3.8) holds. On p. 130 the book makes
`sup_f |f(x) − Pf| < ∞` for every `x` a standing assumption before defining Donsker classes.
Corollary 2.3.12 does not restate it, and it must be read into (ii) and (iii): neither (2.1.8)
nor (2.3.8) with total boundedness implies it, so without it (ii) and (iii) do not imply (i).
For `x₀` with `P{x₀} = 0` the class `{c 1_{x₀} : c ∈ ℝ}` has `ρ_P ≡ 0` and
`𝔾ₙ(f − g) = 0` almost surely, but `sup_c |c 1_{x₀}(x₀)| = ∞`
(`not_isDonsker_atomlessSpikes_of_variance_mean`). Here pointwise finiteness is a conjunct of
(ii) and (iii). Members in `L₂(P)` are also a conjunct of (ii) and (iii), since `ρ_P` is a
semimetric only on `L₂(P)` (the book takes this for granted).

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) is assumed. The book works with outer
  probabilities and outer expectations for arbitrary classes of measurable functions.
* As in `Donsker.CharacterizationMean`, `ρ_P` enters through its square `Var_P(f − g)`, total
  boundedness is the existence of finite nets inside `𝓕`, and (2.1.8) and (2.3.8) are in the
  `ε`-`δ` form; the outer mean is the outer integral `outerLIntegral`.
* Corollary 2.3.13: on a pointwise measurable class `‖f − Pf‖_𝓕` is measurable, so `P*` is `P`.
  The envelope of the second assertion is `‖f − Pf‖_𝓕 + M`, made explicit.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-! ### The centered supremum -/

section CentredSup

/-- The centered supremum `‖f − Pf‖_𝓕(z) = sup_{f ∈ 𝓕} |f(z) − Pf|`, in `[0, ∞]` (Corollary 2.3.13,
p. 179). -/
noncomputable def centeredSup (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) (z : 𝒳) : ℝ≥0∞ :=
  ⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ

theorem centeredSup_eq_supNorm (P : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ)) (z : 𝒳) :
    centeredSup P 𝓕 z = supNorm fun f : 𝓕 => (f : 𝒳 → ℝ) z - ∫ y, (f : 𝒳 → ℝ) y ∂P := by
  rw [centeredSup, supNorm, iSup_subtype']

theorem centeredSup_mono (P : Measure 𝒳) {𝓖 𝓕 : Set (𝒳 → ℝ)} (h : 𝓖 ⊆ 𝓕) (z : 𝒳) :
    centeredSup P 𝓖 z ≤ centeredSup P 𝓕 z :=
  iSup₂_le fun g hg => le_iSup₂_of_le g (h hg) le_rfl

theorem enorm_sub_integral_le_centeredSup {𝓕 : Set (𝒳 → ℝ)} {f : 𝒳 → ℝ} (hf : f ∈ 𝓕)
    (z : 𝒳) : ‖f z - ∫ y, f y ∂P‖ₑ ≤ centeredSup P 𝓕 z :=
  le_iSup₂_of_le f hf le_rfl

theorem measurable_centeredSup {𝓖 : Set (𝒳 → ℝ)} (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) : Measurable (centeredSup P 𝓖) :=
  Measurable.biSup _ h𝓖c fun g hg => ((h𝓖m g hg).sub_const _).eNorm

/-- Pointwise finiteness (p. 130) is finiteness of the centered supremum. -/
theorem IsPointwiseCenteredBounded.centeredSup_ne_top {𝓕 : Set (𝒳 → ℝ)}
    (hB : IsPointwiseCenteredBounded P 𝓕) (z : 𝒳) : centeredSup P 𝓕 z ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (hB z).choose)) ?_
  refine iSup₂_le fun f hf => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((hB z).choose_spec (mem_range_self (⟨f, hf⟩ : 𝓕)))

theorem abs_sub_integral_le_toReal_centeredSup {𝓕 : Set (𝒳 → ℝ)} {f : 𝒳 → ℝ} (hf : f ∈ 𝓕)
    {z : 𝒳} (hz : centeredSup P 𝓕 z ≠ ⊤) :
    |f z - ∫ y, f y ∂P| ≤ (centeredSup P 𝓕 z).toReal := by
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_mono hz (enorm_sub_integral_le_centeredSup hf z)

/-- **Dominated convergence for the means without an envelope.** Let `𝓖` be a class of
measurable functions whose centered supremum `‖g − Pg‖_𝓖` is finite and `P`-integrable. If
`g_m ∈ 𝓖` converge pointwise to `f`, then `Pg_m → Pf`. The dominating function is
`‖g − Pg‖_𝓖 + C`, where `C` bounds `|Pg_m| ≤ |g_m(z₀)| + ‖g − Pg‖_𝓖(z₀)` at one point `z₀`. -/
theorem tendsto_integral_of_centeredSup_le [IsProbabilityMeasure P] {𝓖 : Set (𝒳 → ℝ)}
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (hVm : Measurable (centeredSup P 𝓖))
    (hVi : ∫⁻ z, centeredSup P 𝓖 z ∂P ≠ ⊤) (hVne : ∀ z, centeredSup P 𝓖 z ≠ ⊤)
    {f : 𝒳 → ℝ} {g : ℕ → 𝒳 → ℝ} (hg : ∀ m, g m ∈ 𝓖)
    (hgf : ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => ∫ y, g m y ∂P) atTop (𝓝 (∫ y, f y ∂P)) := by
  obtain ⟨z₀⟩ := P.nonempty_of_neZero
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
    (Metric.isBounded_range_of_tendsto (fun m => g m z₀) (hgf z₀))
  set V := centeredSup P 𝓖 with hV
  set C : ℝ := B + (V z₀).toReal with hC
  have hmean : ∀ m, |∫ y, g m y ∂P| ≤ C := fun m => by
    have h1 : |g m z₀| ≤ B := by
      rw [← Real.norm_eq_abs]; exact hB _ (mem_range_self m)
    have h2 := abs_sub_integral_le_toReal_centeredSup (hg m) (hVne z₀)
    calc |∫ y, g m y ∂P| = |g m z₀ - (g m z₀ - ∫ y, g m y ∂P)| := by rw [sub_sub_cancel]
      _ ≤ |g m z₀| + |g m z₀ - ∫ y, g m y ∂P| := abs_sub _ _
      _ ≤ C := add_le_add h1 h2
  refine tendsto_integral_of_dominated_convergence (fun z => (V z).toReal + C)
    (fun m => (h𝓖m _ (hg m)).aestronglyMeasurable)
    ((integrable_toReal_of_lintegral_ne_top hVm.aemeasurable hVi).add (integrable_const C))
    (fun m => ae_of_all _ fun z => ?_) (ae_of_all _ hgf)
  rw [Real.norm_eq_abs]
  calc |g m z| = |(g m z - ∫ y, g m y ∂P) + ∫ y, g m y ∂P| := by rw [sub_add_cancel]
    _ ≤ |g m z - ∫ y, g m y ∂P| + |∫ y, g m y ∂P| := abs_add_le _ _
    _ ≤ (V z).toReal + C :=
        add_le_add (abs_sub_integral_le_toReal_centeredSup (hg m) (hVne z)) (hmean m)

/-- If the means of the approximating sequences converge, the centered supremum over a pointwise
measurable class is that over its countable subclass (Example 2.3.4, p. 174, for the centered
process), under the integrability of the latter and no envelope of `𝓕`. -/
theorem centeredSup_eq_centeredSup_of_pointwise [IsProbabilityMeasure P] {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ m, g m ∈ 𝓖) ∧ ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (hVm : Measurable (centeredSup P 𝓖)) (hVi : ∫⁻ z, centeredSup P 𝓖 z ∂P ≠ ⊤)
    (hVne : ∀ z, centeredSup P 𝓖 z ≠ ⊤) :
    centeredSup P 𝓕 = centeredSup P 𝓖 := by
  funext z
  refine le_antisymm (iSup₂_le fun f hf => ?_) (centeredSup_mono P h𝓖𝓕 z)
  obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
  have hint := tendsto_integral_of_centeredSup_le h𝓖m hVm hVi hVne hg𝓖 hgf
  have hlim : Tendsto (fun m => ‖g m z - ∫ y, g m y ∂P‖ₑ) atTop
      (𝓝 ‖f z - ∫ y, f y ∂P‖ₑ) :=
    (continuous_eNorm.tendsto _).comp ((hgf z).sub hint)
  exact le_of_tendsto' hlim fun m => enorm_sub_integral_le_centeredSup (hg𝓖 m) z

end CentredSup

/-! ### Corollary 2.3.13 for Donsker classes without an envelope -/

section Corollary13

variable [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

/-- For a countable subclass `𝓖` of measurable functions of a `P`-Donsker class `𝓕`, the centered
supremum `‖f − Pf‖_𝓖` is measurable, finite, `P`-integrable and has a weak second moment
`t² P(‖f − Pf‖_𝓖 > t) → 0` (Lemma 2.3.9, p. 177, second assertion, with the Gaussian moment
bound of Proposition A.2.3, p. 605). No envelope is assumed. -/
theorem IsDonsker.centeredSup_countable (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    {𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) :
    Measurable (centeredSup P 𝓖) ∧ (∀ z, centeredSup P 𝓖 z ≠ ⊤) ∧
      ∫⁻ z, centeredSup P 𝓖 z ∂P ≠ ⊤ ∧
      Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < centeredSup P 𝓖 z})
        atTop (𝓝 0) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  obtain ⟨hB, ν, hν, htight, hw⟩ := hD
  have : IsProbabilityMeasure ν := hν
  have hν2 := lintegral_enorm_sq_ne_top_of_weakConv_empProcLInfOf hB hFm hf2 htight hw
  have hwm := tendsto_sq_mul_measure_lt_supNorm_centeredEval_of_empProcLInfOf hB h𝓖𝓕 h𝓖c
    (fun f hf => hFm f (h𝓖𝓕 hf)) hw hν2
  have hVm : Measurable (centeredSup P 𝓖) :=
    measurable_centeredSup h𝓖c fun g hg => hFm g (h𝓖𝓕 hg)
  have hwmP : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < centeredSup P 𝓖 z})
      atTop (𝓝 0) := by
    refine hwm.congr fun t => ?_
    congr 1
    rw [show P {z | (t : ℝ≥0∞) < centeredSup P 𝓖 z} =
        ((canonLaw P).map (canonSample 0)) {z | (t : ℝ≥0∞) < centeredSup P 𝓖 z} by
          rw [map_canonSample],
      Measure.map_apply (measurable_canonSample 0) (measurableSet_lt measurable_const hVm)]
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, centeredSup_eq_supNorm]
    rfl
  exact ⟨hVm, fun z => ne_top_of_le_ne_top (hB.centeredSup_ne_top z) (centeredSup_mono P h𝓖𝓕 z),
    lintegral_ne_top_of_tendsto_sq_mul_measure_lt hVm hwmP, hwmP⟩

/-- **The centered supremum of a pointwise measurable Donsker class** (Example 2.3.4, p. 174, and
Corollary 2.3.13, p. 179): if `𝓕` is pointwise measurable with countable subclass `𝓖` and
`P`-Donsker, then `‖f − Pf‖_𝓕 = ‖f − Pf‖_𝓖`. No envelope is assumed: the means converge along the
approximating sequences by `tendsto_integral_of_centeredSup_le`. -/
theorem IsDonsker.centeredSup_eq_of_pointwise (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) {𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ m, g m ∈ 𝓖) ∧ ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) :
    centeredSup P 𝓕 = centeredSup P 𝓖 := by
  obtain ⟨hVm, hVne, hVi, -⟩ := hD.centeredSup_countable hFm h𝓖𝓕 h𝓖c
  exact centeredSup_eq_centeredSup_of_pointwise h𝓖𝓕 (fun g hg => hFm g (h𝓖𝓕 hg)) happrox hVm hVi
      hVne

/-- **Corollary 2.3.13, first assertion** (p. 179), without an envelope: every pointwise measurable
(Example 2.3.4, p. 174) `P`-Donsker class satisfies `P(‖f − Pf‖_𝓕 > t) = o(t⁻²)`; moreover
`‖f − Pf‖_𝓕` is measurable and integrable. The book's statement uses `P*` and needs no
measurability of the class; members in `L₂(P)` are derived (`IsDonsker.memLp_two`). -/
theorem IsDonsker.tendsto_sq_mul_measure_lt_centeredSup (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) :
    Measurable (centeredSup P 𝓕) ∧ ∫⁻ z, centeredSup P 𝓕 z ∂P ≠ ⊤ ∧
      Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < centeredSup P 𝓕 z})
        atTop (𝓝 0) := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  rw [hD.centeredSup_eq_of_pointwise hFm h𝓖𝓕 h𝓖c happrox]
  obtain ⟨hVm, -, hVi, hwm⟩ := hD.centeredSup_countable hFm h𝓖𝓕 h𝓖c
  exact ⟨hVm, hVi, hwm⟩

/-- **Corollary 2.3.13, second assertion** (p. 179: "if `‖Pf‖_𝓕 < ∞`, then `𝓕` possesses an
envelope function `F` with `P(F > x) = o(x⁻²)`"), for a pointwise measurable (Example 2.3.4,
p. 174) `P`-Donsker class with `|Pf| ≤ M` on `𝓕`, and no envelope assumed. The envelope is
`F = ‖f − Pf‖_𝓕 + M`, and it is integrable. -/
theorem IsDonsker.exists_envelope_tendsto_sq_mul_measure_lt (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    ∃ F : 𝒳 → ℝ, Integrable F P ∧ (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) ∧
      Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < ENNReal.ofReal (F z)})
        atTop (𝓝 0) := by
  obtain ⟨hWm, hWi, hwm⟩ := hD.tendsto_sq_mul_measure_lt_centeredSup hpm
  have hWne : ∀ z, centeredSup P 𝓕 z ≠ ⊤ := hD.1.centeredSup_ne_top
  set W := centeredSup P 𝓕 with hWdef
  set r : ℝ := max M 0 with hrdef
  have hr0 : 0 ≤ r := le_max_right _ _
  refine ⟨fun z => (W z).toReal + r,
    (integrable_toReal_of_lintegral_ne_top hWm.aemeasurable hWi).add (integrable_const r),
    fun f hf z => ?_, ?_⟩
  · have h1 := abs_sub_integral_le_toReal_centeredSup hf (hWne z)
    calc |f z| = |(f z - ∫ y, f y ∂P) + ∫ y, f y ∂P| := by rw [sub_add_cancel]
      _ ≤ |f z - ∫ y, f y ∂P| + |∫ y, f y ∂P| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 ((hM f hf).trans (le_max_left _ _))
  · have h2 := tendsto_sq_mul_measure_lt_two_mul (μ := P) (V := W) hwm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (2 * r).toNNReal] with t ht
    refine mul_le_mul_right (measure_mono fun z hz => ?_) _
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have ht' : 2 * r ≤ (t : ℝ) := Real.toNNReal_le_iff_le_coe.1 ht
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at hz
    by_contra hle
    rw [not_lt] at hle
    have hW2 : 2 * (W z).toReal ≤ t := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top hle
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofNat] at this
    linarith [hz.1]

/-- The centered class `{f − Pf : f ∈ 𝓕}` of a pointwise measurable (Example 2.3.4, p. 174)
`P`-Donsker class is pointwise measurable, without an envelope of `𝓕`: the means converge along
the approximating sequences (`tendsto_integral_of_centeredSup_le`). -/
theorem IsDonsker.isPointwiseMeasurable_centeredClass (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) : IsPointwiseMeasurable (centeredClass P 𝓕) := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  obtain ⟨hVm, hVne, hVi, -⟩ := hD.centeredSup_countable hFm h𝓖𝓕 h𝓖c
  refine ⟨?_, centeredFun P '' 𝓖, image_mono h𝓖𝓕, h𝓖c.image _, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (hFm f hf).sub_const _
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha𝓖, hlim⟩ := happrox f hf
    refine ⟨fun m => centeredFun P (a m), fun m => mem_image_of_mem _ (ha𝓖 m), fun x => ?_⟩
    exact (hlim x).sub (tendsto_integral_of_centeredSup_le (fun g hg => hFm g (h𝓖𝓕 hg)) hVm hVi
      hVne ha𝓖 hlim)

/-- The centered class of a pointwise measurable `P`-Donsker class has the integrable envelope
`‖f − Pf‖_𝓕`. -/
theorem IsDonsker.abs_centeredFun_le_centeredSup (hD : IsDonsker P 𝓕) :
    ∀ h ∈ centeredClass P 𝓕, ∀ z, |h z| ≤ (centeredSup P 𝓕 z).toReal := by
  rintro _ ⟨f, hf, rfl⟩ z
  exact abs_sub_integral_le_toReal_centeredSup hf (hD.1.centeredSup_ne_top z)

end Corollary13

/-! ### Corollary 2.3.12 without an envelope -/

section Corollary12

variable [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

/-- **Corollary 2.3.12, (i) ⇒ (iii)** (p. 178), with (2.3.8) (p. 177) in the variance form, for
every pointwise measurable (Example 2.3.4, p. 174) `P`-Donsker class: for every `ε > 0` there is
`δ > 0` with `E* sup_{f, g ∈ 𝓕, Var_P(f − g) < δ} |𝔾ₙ(f − g)| ≤ ε` for all large `n`.

Compared with `IsDonsker.variance_mean_equicontinuous`, no envelope and no `f ∈ L₂(P)` is
assumed. The proof is the same (Lemma 2.3.11 for the centered class), with the integrable
envelope `‖f − Pf‖_𝓕` of the centered class from Corollary 2.3.13
(`IsDonsker.tendsto_sq_mul_measure_lt_centeredSup`). -/
theorem IsDonsker.variance_mean_equicontinuous_of_pointwise (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      outerLIntegral (canonLaw P)
        (fun ω => varianceModulus P 𝓕 δ (fun i : Fin n => canonSample i ω)) ≤
          ENNReal.ofReal ε := by
  intro ε hε
  have hFm := hpm.1
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  have hDc := hD.isDonskerL2_centeredClass hFm hf2
  have hpmc := hD.isPointwiseMeasurable_centeredClass hpm
  obtain ⟨hWm, hWi, -⟩ := hD.tendsto_sq_mul_measure_lt_centeredSup hpm
  have hGci : Integrable (fun z => (centeredSup P 𝓕 z).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hWm.aemeasurable hWi
  have hGc := hD.abs_centeredFun_le_centeredSup
  obtain ⟨hcm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpmc
  obtain ⟨δ, hδ, hev⟩ := hDc.exists_eventually_lintegral_empProcSup_pairDiff_le
    (hD.isPointwiseMeasurable_centeredClass hpm) hGci hGc h𝓖𝓕 h𝓖c hε
  refine ⟨δ ^ 2, by positivity, hev.mono fun n hn => ?_⟩
  have hmean : ∀ h ∈ centeredClass P 𝓕, Integrable h P ∧ ∫ x, h x ∂P = 0 := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨integrable_centeredFun ((hf2 f hf).integrable one_le_two),
      integral_centeredFun ((hf2 f hf).integrable one_le_two)⟩
  have hpair : ∀ 𝓗 ⊆ centeredClass P 𝓕, ∀ h ∈ pairDiff 𝓗 P δ, ∫ x, h x ∂P = 0 := by
    rintro 𝓗 h𝓗 _ ⟨a, ha, b, hb, -, rfl⟩
    simp only [Pi.sub_apply]
    rw [integral_sub (hmean a (h𝓗 ha)).1 (hmean b (h𝓗 hb)).1, (hmean a (h𝓗 ha)).2,
      (hmean b (h𝓗 hb)).2, sub_zero]
  have hbound : ∀ y : Fin n → 𝒳,
      varianceModulus P 𝓕 (δ ^ 2) y ≤ empProcSup P (pairDiff 𝓖 P δ) y := by
    intro y
    rw [empProcSup_eq_supAbs_of_integral_eq_zero (hpair 𝓖 h𝓖𝓕) y,
      ← supAbs_pairDiff_eq_of_net hcm hDc.1 hDc.2.1 h𝓖𝓕 happrox δ
        (fun _ => (Real.sqrt n)⁻¹) y (fun _ => rfl),
      ← empProcSup_eq_supAbs_of_integral_eq_zero (hpair _ subset_rfl) y]
    refine iSup₂_le fun f hf => iSup₂_le fun g hg => iSup_le fun hv => ?_
    have hm := (memLp_centeredFun (hf2 f hf)).sub (memLp_centeredFun (hf2 g hg))
    have hL2 : eLpNorm (centeredFun P f - centeredFun P g) 2 P < ENNReal.ofReal δ := by
      refine eLpNorm_two_lt_of_integral_sq_lt_sq hm hδ ?_
      rw [integral_sq_centeredFun_sub (hf2 f hf) (hf2 g hg)]
      exact hv
    refine le_iSup₂_of_le (f := fun h _ => ENNReal.ofReal |empProc P h y|)
      (centeredFun P f - centeredFun P g)
      ⟨_, mem_image_of_mem _ hf, _, mem_image_of_mem _ hg, hL2, rfl⟩ ?_
    rw [empProc_centeredFun_sub ((hf2 f hf).integrable one_le_two)
      ((hf2 g hg).integrable one_le_two)]
  have hmeas : Measurable fun ω : ℕ → 𝒳 =>
      empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => canonSample i ω) := by
    refine (measurable_empProcSup (P := P) (countable_pairDiff h𝓖c δ) ?_ n).comp
      (measurable_pi_iff.2 fun i => measurable_canonSample i)
    rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact (hcm a (h𝓖𝓕 ha)).sub (hcm b (h𝓖𝓕 hb))
  exact (outerLIntegral_le_lintegral hmeas fun ω => hbound _).trans hn

/-- **Corollary 2.3.12** (p. 178) for a pointwise measurable class (Example 2.3.4, p. 174) of
measurable functions, with no envelope and no moment assumption. The following are equivalent:
(i) `𝓕` is `P`-Donsker (`IsDonsker`, p. 130);
(ii) `sup_f |f(x) − Pf| < ∞` for every `x`, `𝓕 ⊆ L₂(P)`, `(𝓕, ρ_P)` is totally bounded and
`𝔾ₙ` is asymptotically `ρ_P`-equicontinuous in outer probability (2.1.8);
(iii) the same with asymptotic `ρ_P`-equicontinuity in outer mean (2.3.8).
The semimetric enters through its square `Var_P(f − g)`.

Deviations: pointwise measurability is assumed. Pointwise finiteness and `𝓕 ⊆ L₂(P)` are
conjuncts of (ii) and (iii). Pointwise finiteness is the standing assumption of p. 130, which
the corollary does not restate; without it (ii) and (iii) do not imply (i)
(`not_isDonsker_atomlessSpikes_of_variance_mean`). -/
theorem tfae_isDonsker_variance_of_pointwise (hpm : IsPointwiseMeasurable 𝓕) :
    [IsDonsker P 𝓕,
      IsPointwiseCenteredBounded P 𝓕 ∧ (∀ f ∈ 𝓕, MemLp f 2 P) ∧
        (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
          ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε) ∧
        (∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
          canonLaw P {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, Var[f - g; P] < δ ∧
            x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η),
      IsPointwiseCenteredBounded P 𝓕 ∧ (∀ f ∈ 𝓕, MemLp f 2 P) ∧
        (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
          ∀ f ∈ 𝓕, ∃ g ∈ S, Var[f - g; P] < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
          outerLIntegral (canonLaw P)
            (fun ω => varianceModulus P 𝓕 δ (fun i : Fin n => canonSample i ω)) ≤
              ENNReal.ofReal ε)].TFAE := by
  tfae_have 1 → 3 := fun hD => by
    have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hpm.1 f hf)
    exact ⟨hD.1, hf2, (hD.variance_net_and_equicontinuous hpm.1 hf2).1,
      hD.variance_mean_equicontinuous_of_pointwise hpm⟩
  tfae_have 3 → 2 := fun ⟨hB, hf2, hnet, hmean⟩ =>
    ⟨hB, hf2, hnet, variance_equicontinuous_of_mean hmean⟩
  tfae_have 2 → 1 := fun ⟨hB, hf2, hnet, haec⟩ =>
    isDonsker_of_variance_net_and_equicontinuous hB hpm.1 hf2 hnet haec
  tfae_finish

end Corollary12

/-! ### The book's Corollary 2.3.12 without pointwise finiteness -/

section BookError

variable [IsProbabilityMeasure P] [MeasurableSingletonClass 𝒳]

/-- **The standing assumption of p. 130 is needed in Corollary 2.3.12** (p. 178): without it
(ii) and (iii) do not imply (i). For a point `x₀` with `P{x₀} = 0`, the
pointwise measurable class `{c 1_{x₀} : c ∈ ℝ}` of measurable functions in `L₂(P)` is totally
bounded for `ρ_P` (every `Var_P(f − g)` vanishes) and asymptotically `ρ_P`-equicontinuous in
outer mean (2.3.8), hence in outer probability (2.1.8) (`variance_equicontinuous_of_mean`), but
it is not `P`-Donsker: the book's definition (p. 130) requires `sup_f |f(x) − Pf| < ∞` for
every `x`, which fails at `x₀` (`not_isDonsker_atomlessSpikes`). -/
theorem not_isDonsker_atomlessSpikes_of_variance_mean {x₀ : 𝒳} (hx₀ : P {x₀} = 0) :
    IsPointwiseMeasurable (atomlessSpikes x₀) ∧ (∀ f ∈ atomlessSpikes x₀, MemLp f 2 P) ∧
      (∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ atomlessSpikes x₀ ∧
        ∀ f ∈ atomlessSpikes x₀, ∃ g ∈ S, Var[f - g; P] < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        outerLIntegral (canonLaw P) (fun ω => varianceModulus P (atomlessSpikes x₀) δ
          (fun i : Fin n => canonSample i ω)) ≤ ENNReal.ofReal ε) ∧
      ¬ IsDonsker P (atomlessSpikes x₀) := by
  have hs : MeasurableSet ({x₀} : Set 𝒳) := measurableSet_singleton x₀
  have hae : ∀ c : ℝ, ({x₀} : Set 𝒳).indicator (fun _ => c) =ᵐ[P] 0 := fun c => by
    refine (ae_iff.2 ?_ : ∀ᵐ z ∂P, z ≠ x₀).mono fun z hz => ?_
    · simpa using hx₀
    · simp [Set.indicator_of_notMem (show z ∉ ({x₀} : Set 𝒳) from hz)]
  have hdiff : ∀ c c' : ℝ, ({x₀} : Set 𝒳).indicator (fun _ => c) -
      ({x₀} : Set 𝒳).indicator (fun _ => c') =ᵐ[P] 0 := fun c c' =>
    ((hae c).sub (hae c')).trans (EventuallyEq.of_eq (sub_zero _))
  refine ⟨⟨?_, range fun q : ℚ => ({x₀} : Set 𝒳).indicator (fun _ => (q : ℝ)), ?_,
    countable_range _, ?_⟩, ?_, fun ε hε => ⟨{0}, ?_, ?_⟩, fun ε hε => ⟨1, one_pos, ?_⟩,
    not_isDonsker_atomlessSpikes hx₀⟩
  · rintro _ ⟨c, rfl⟩
    exact measurable_const.indicator hs
  · rintro _ ⟨q, rfl⟩
    exact ⟨(q : ℝ), rfl⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast c)
    choose q hq using hu
    refine ⟨fun m => ({x₀} : Set 𝒳).indicator (fun _ => (q m : ℝ)), fun m => ⟨q m, rfl⟩,
      fun x => ?_⟩
    by_cases hx : x ∈ ({x₀} : Set 𝒳)
    · simp only [Set.indicator_of_mem hx]
      rw [show (fun m => (q m : ℝ)) = u from funext hq]
      exact hlim
    · simp only [Set.indicator_of_notMem hx]
      exact tendsto_const_nhds
  · rintro _ ⟨c, rfl⟩
    exact (memLp_const c).indicator hs.nullMeasurableSet
  · intro f hf
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, by ext; simp⟩
  · rintro _ ⟨c, rfl⟩
    refine ⟨0, Finset.mem_singleton_self _, ?_⟩
    have h0 : ({x₀} : Set 𝒳).indicator (fun _ => c) - 0 =ᵐ[P] 0 :=
      ((hae c).sub (EventuallyEq.refl _ (0 : 𝒳 → ℝ))).trans (EventuallyEq.of_eq (sub_zero _))
    rw [variance_congr h0, variance_zero]
    exact hε
  · refine Eventually.of_forall fun n => ?_
    set N : Set (ℕ → 𝒳) := ⋃ i : Fin n, {ω | ω i = x₀} with hNdef
    have hN : MeasurableSet N :=
      MeasurableSet.iUnion fun i => (show MeasurableSet ((fun ω : ℕ → 𝒳 => ω i) ⁻¹' {x₀}) from
        measurable_pi_apply _ hs)
    have hnull : canonLaw P N = 0 :=
      measure_iUnion_null fun i => le_antisymm (by
        calc canonLaw P {ω : ℕ → 𝒳 | ω i = x₀}
            = canonLaw P ((fun ω : ℕ → 𝒳 => ω i) ⁻¹' {x₀}) := rfl
          _ ≤ ((canonLaw P).map fun ω : ℕ → 𝒳 => ω i) {x₀} :=
              Measure.le_map_apply (measurable_pi_apply _).aemeasurable _
          _ = 0 := by rw [show ((canonLaw P).map fun ω : ℕ → 𝒳 => ω i) = P from
                map_canonSample P i, hx₀]) zero_le
    refine (outerLIntegral_le_lintegral (U := N.indicator fun _ => ⊤)
      (measurable_const.indicator hN) fun ω => ?_).trans ?_
    · by_cases hω : ω ∈ N
      · rw [Set.indicator_of_mem hω]
        exact le_top
      · rw [Set.indicator_of_notMem hω]
        have hne : ∀ i : Fin n, ω i ≠ x₀ := fun i h => hω (Set.mem_iUnion.2 ⟨i, h⟩)
        refine iSup₂_le fun f hf => iSup₂_le fun g hg => iSup_le fun _ => ?_
        obtain ⟨c, rfl⟩ := hf
        obtain ⟨c', rfl⟩ := hg
        have hint : ∫ z, (({x₀} : Set 𝒳).indicator (fun _ => c) -
            ({x₀} : Set 𝒳).indicator (fun _ => c')) z ∂P = 0 :=
          integral_eq_zero_of_ae (hdiff c c')
        have h0 : empProc P (({x₀} : Set 𝒳).indicator (fun _ => c) -
            ({x₀} : Set 𝒳).indicator (fun _ => c')) (fun i : Fin n => canonSample i ω) = 0 := by
          simp only [empProc, hint, sub_zero]
          rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
          simp [canonSample, Set.indicator_of_notMem (show ω i ∉ ({x₀} : Set 𝒳) from hne i)]
        rw [h0, abs_zero, ENNReal.ofReal_zero]
    · rw [lintegral_indicator_const hN, hnull, mul_zero]
      exact zero_le

end BookError

/-! ### Adding constants, and non-vacuity -/

section AddConst

/-- The class `{f + c : f ∈ 𝓕, c ∈ ℝ}`. -/
def addConstClass (𝓕 : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  {h | ∃ f ∈ 𝓕, ∃ c : ℝ, h = fun z => f z + c}

omit [MeasurableSpace 𝒳] in
theorem subset_addConstClass (𝓕 : Set (𝒳 → ℝ)) : 𝓕 ⊆ addConstClass 𝓕 :=
  fun f hf => ⟨f, hf, 0, by simp⟩

/-- Adding all constants keeps a class pointwise measurable (Example 2.3.4, p. 174): the
countable subclass is `{g + q : g ∈ 𝓖, q ∈ ℚ}`. -/
theorem IsPointwiseMeasurable.addConstClass {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕) :
    IsPointwiseMeasurable (addConstClass 𝓕) := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  refine ⟨?_, ⋃ q : ℚ, (fun g : 𝒳 → ℝ => fun z => g z + (q : ℝ)) '' 𝓖, ?_,
    countable_iUnion fun q => h𝓖c.image _, ?_⟩
  · rintro _ ⟨f, hf, c, rfl⟩
    exact (hFm f hf).add_const c
  · intro h hh
    obtain ⟨q, g, hg, rfl⟩ := Set.mem_iUnion.1 hh
    exact ⟨g, h𝓖𝓕 hg, q, rfl⟩
  · rintro _ ⟨f, hf, c, rfl⟩
    obtain ⟨g, hg, hlim⟩ := happrox f hf
    obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast c)
    choose q hq using hu
    refine ⟨fun m z => g m z + (q m : ℝ), fun m => Set.mem_iUnion.2 ⟨q m, g m, hg m, rfl⟩,
      fun x => (hlim x).add ?_⟩
    rw [show (fun m => (q m : ℝ)) = u from funext hq]
    exact hulim

omit [MeasurableSpace 𝒳] in
/-- A class containing all translates of a member has no finite envelope. -/
theorem not_exists_envelope_addConstClass {𝓕 : Set (𝒳 → ℝ)} (hne : 𝓕.Nonempty) [Nonempty 𝒳] :
    ¬ ∃ G : 𝒳 → ℝ, ∀ h ∈ addConstClass 𝓕, ∀ z, |h z| ≤ G z := by
  rintro ⟨G, hG⟩
  obtain ⟨f, hf⟩ := hne
  obtain ⟨z⟩ := ‹Nonempty 𝒳›
  have := hG _ ⟨f, hf, G z - f z + 1, rfl⟩ z
  have h2 : f z + (G z - f z + 1) = G z + 1 := by ring
  simp only [h2] at this
  linarith [le_abs_self (G z + 1)]

variable [IsProbabilityMeasure P]

/-- **Adding all constants keeps a class `P`-Donsker**: `𝔾ₙ` and `ρ_P` do not see constants, so
the characterization on p. 139 (`isDonsker_iff_variance_net_and_equicontinuous`) transfers. -/
theorem IsDonsker.addConstClass {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) : IsDonsker P (addConstClass 𝓕) := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  obtain ⟨hnet, haec⟩ := hD.variance_net_and_equicontinuous hFm hf2
  have hB := hD.1
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (hf2 f hf).integrable one_le_two
  have hshift : ∀ f g : 𝒳 → ℝ, ∀ c c' : ℝ,
      (fun z => f z + c) - (fun z => g z + c') = fun z => (f - g) z + (c - c') := by
    intro f g c c'
    funext z
    simp only [Pi.sub_apply]
    ring
  have hvar : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∀ a : ℝ, Var[fun z => (f - g) z + a; P] = Var[f - g; P] :=
    fun f hf g hg a => variance_add_const ((hFm f hf).sub (hFm g hg)).aestronglyMeasurable a
  have hemp : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∀ a : ℝ, ∀ {n : ℕ} (y : Fin n → 𝒳),
      empProc P (fun z => (f - g) z + a) y = empProc P (f - g) y := by
    intro f hf g hg a n y
    unfold empProc
    rw [integral_add ((hint f hf).sub (hint g hg)) (integrable_const a)]
    simp
  refine isDonsker_of_variance_net_and_equicontinuous ?_ ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨M, hM⟩ := hB x
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨h, hh⟩, rfl⟩
    obtain ⟨f, hf, c, rfl⟩ := hh
    have hi : ∫ z, (f z + c) ∂P = ∫ z, f z ∂P + c := by
      rw [integral_add (hint f hf) (integrable_const c)]
      simp
    show |f x + c - ∫ z, (f z + c) ∂P| ≤ M
    rw [hi, show f x + c - (∫ z, f z ∂P + c) = f x - ∫ z, f z ∂P by ring]
    exact hM ⟨⟨f, hf⟩, rfl⟩
  · rintro _ ⟨f, hf, c, rfl⟩
    exact (hFm f hf).add_const c
  · rintro _ ⟨f, hf, c, rfl⟩
    exact (hf2 f hf).add (memLp_const c)
  · intro ε hε
    obtain ⟨S, hS, hSf⟩ := hnet ε hε
    refine ⟨S, hS.trans (subset_addConstClass 𝓕), ?_⟩
    rintro _ ⟨f, hf, c, rfl⟩
    obtain ⟨g, hgS, hg⟩ := hSf f hf
    refine ⟨g, hgS, ?_⟩
    have hgg : (fun z => f z + c) - g = (fun z => f z + c) - (fun z => g z + 0) := by
      funext z; simp
    rw [hgg, hshift f g c 0, hvar f hf g (hS hgS)]
    exact hg
  · intro x hx η hη
    obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
    refine ⟨δ, hδ, hev.mono fun n hn => (measure_mono ?_).trans hn⟩
    rintro ω ⟨_, ⟨f, hf, c, rfl⟩, _, ⟨g, hg, c', rfl⟩, hv, hlt⟩
    rw [hshift f g c c'] at hv hlt
    rw [hvar f hf g hg] at hv
    rw [hemp f hf g hg] at hlt
    exact ⟨f, hf, g, hg, hv, hlt⟩

end AddConst

/-- **Non-vacuity of `tfae_isDonsker_variance_of_pointwise` beyond `tfae_isDonsker_variance`**:
for every law `P` on `ℝ`, the half-line indicators `1_{[q, ∞)}`, `q ∈ ℚ`, plus all constants form
a pointwise measurable `P`-Donsker class with no finite envelope (so the envelope hypothesis of
`tfae_isDonsker_variance` fails), and it is asymptotically `ρ_P`-equicontinuous in mean (2.3.8)
by `IsDonsker.variance_mean_equicontinuous_of_pointwise`. -/
theorem ratHalfLineAddConst_variance_mean (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsPointwiseMeasurable (addConstClass ratHalfLineClass) ∧
      IsDonsker P (addConstClass ratHalfLineClass) ∧
      (¬ ∃ G : ℝ → ℝ, ∀ h ∈ addConstClass ratHalfLineClass, ∀ z, |h z| ≤ G z) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        outerLIntegral (canonLaw P) (fun ω => varianceModulus P (addConstClass ratHalfLineClass)
          δ (fun i : Fin n => canonSample i ω)) ≤ ENNReal.ofReal ε := by
  obtain ⟨hpm, hD⟩ := isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P
  have hpm' := hpm.addConstClass
  have hD' := hD.addConstClass hpm.1
  exact ⟨hpm', hD', not_exists_envelope_addConstClass ⟨_, mem_range_self (0 : ℚ)⟩,
    hD'.variance_mean_equicontinuous_of_pointwise hpm'⟩

end EmpiricalProcess
