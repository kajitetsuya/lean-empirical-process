/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SurvivalDonsker
import EmpiricalProcess.Statistics.KendallProcess
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Donsker.Characterization

/-!
# Kendall's process on `ℝ^d`

van der Vaart and Wellner (2023), §3.13.4.2, Corollary 3.13.20 (p. 581), on `ℝ^ι` for every
finite `ι` (so `ℝ^d`, `d = #ι`), with the two ingredients that the abstract form
(`EmpiricalProcess.Statistics.KendallProcess`) takes as hypotheses derived here:

* the limit theory of the standardized empirical distribution function `√n(𝔽ₙ − F)`, as
  asymptotic concentration on compacta of continuous paths (`htight` there), from the
  multivariate Donsker theorem with continuous limit paths
  (`exists_weakConv_orthant_continuous`), under atomless coordinate marginals of `P`;
* the Donsker property of the influence functions
  `f_θ(x) = 1{F(x) ≤ θ} − k₀(θ) κ(θ)[x, ∞)`, `θ ∈ [a, b]` (`hGν` there): `f_θ` is a bounded
  linear combination of a level-set indicator and a multivariate survival function, both
  universally Donsker classes (`isDonsker_kendallInfluence`).

## Main results

* `exists_isCompact_continuous_empProcOrthantPath`: tightness of `√n(𝔽ₙ − F)` in the space
  `MeasurableOrthantPaths ι` on compacta of continuous paths.
* `isDonsker_levelSetIndicatorClass`, `isDonsker_levelSetIndicatorClass_union_survivalClass`,
  `isDonsker_kendallInfluence`: the Donsker property of `{f_θ : θ ∈ [a, b]}`.
* `tendsto_measure_sup_kendall_sub_empProc_edf_pi`: **Corollary 3.13.20, asymptotic
  linearity**: `√n(𝕂ₙ − K₀) = 𝔾ₙ f_θ + o_P(1)` uniformly on `[a, b]`.
* `weakConv_kendall_edf_pi`: **Corollary 3.13.20**: `√n(𝕂ₙ − K₀)` and `(𝔾ₙ f_θ)` converge in
  `ℓ^∞[a, b]` to the same tight law `ν`, whose increments are Gaussian:
  `z(θ) − z(θ') ∼ N(0, Var_P(f_θ − f_θ'))` under `ν`.
* `weakConv_kendall_edf_tent`: **non-vacuity for `d = 2`**: `X = (U, tent(U))` with `U`
  uniform on `[0, 1]` and `tent(u) = min(2u, 2 − 2u)`; all hypotheses are verified, including
  the joint law `(F(X), X)` (`tentLaw_map_eq_compProd`: `F(X) = min(U, 1 − U)` with density
  `2 · 1_{[0, 1/2]}`, conditional law `(δ_{(s, 2s)} + δ_{(1 − s, 2s)})/2`), and the limit is
  not degenerate: `Var_P(f_θ − f_θ') > 0` for `1/8 ≤ θ < θ' ≤ 3/8`, so the Gaussian increments
  of `ν` have positive variance.

## Hypotheses beyond the book

* **Atomless coordinate marginals** of `P` (`hatom`), equivalent to continuity of `F` on
  `ℝ^d`. They make the limit paths continuous, which the book uses implicitly (through the
  continuity of `h₀` in the discussion before the corollary). They are not implied by
  (i)–(ii): for `d = 2` and `X = (0, U)`, `U` uniform, `F(X) = U` satisfies (i)–(ii) while
  the first marginal is a point mass. In that example Kendall's process coincides with that
  of the one-dimensional sample `U₁, U₂, …`, whose limit is zero, so the conclusion still
  holds (not formalized): this is a hypothesis of the method, not a counterexample to the
  corollary.
* The sample is the canonical i.i.d. sequence on `((ℝ^ι)^∞, P^∞)`.

Weaker than the book: `[a, b]` is arbitrary (the book: `[a, b] ⊂ (0, 1)`), and `k₀` need only
be continuous at the points of `[a, b]`.

## Not formalized

`ν` is the weak limit of `(𝔾ₙ f_θ)`; here only its one-dimensional increments are shown to be
Gaussian. The full Gaussian-process description (all finite-dimensional laws, uniqueness) is
`weakConv_kendall_edf_pi_gaussian` in `EmpiricalProcess.Statistics.KendallProcessGaussian`.
The corollary without continuity of `F`, under the condition that the conditional laws at the
levels in `[a, b]` do not charge the hyperplanes of atoms of the coordinate marginals, is
`weakConv_kendall_edf_pi_gaussian_of_atoms` in `EmpiricalProcess.Statistics.KendallProcessAtoms`;
the case where they do is not settled.

## Remark

The book writes `f_θ : [0, 1]^d → ℝ`; since `X₁` takes values in `ℝ^d`, the domain `ℝ^d` is
meant, and is used here.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Local parameters: measurable paths over the orthants -/

section Paths

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The bounded functions on the orthant indicators whose paths `y ↦ z(1{· ≤ y})` on `ℝ^ι` are
measurable, with the supremum distance: the space of local parameters of Kendall's process. -/
def MeasurableOrthantPaths : Type _ :=
  {z : LInf (orthantClass ι) // Measurable fun y => z (orthantIndicator y)}

noncomputable instance : MetricSpace (MeasurableOrthantPaths ι) :=
  inferInstanceAs (MetricSpace {z : LInf (orthantClass ι) //
    Measurable fun y => z (orthantIndicator y)})

/-- Evaluation of a path at `y ∈ ℝ^ι`. -/
noncomputable def MeasurableOrthantPaths.eval (h : MeasurableOrthantPaths ι) (y : ι → ℝ) : ℝ :=
  h.1 (orthantIndicator y)

omit [Fintype ι] in
theorem MeasurableOrthantPaths.dist_eq (h h' : MeasurableOrthantPaths ι) :
    dist h h' = dist h.1 h'.1 := rfl

omit [Fintype ι] in
theorem MeasurableOrthantPaths.measurable_eval (h : MeasurableOrthantPaths ι) :
    Measurable h.eval := h.2

omit [Fintype ι] in
theorem MeasurableOrthantPaths.abs_eval_sub_le (h h' : MeasurableOrthantPaths ι) (y : ι → ℝ) :
    |h.eval y - h'.eval y| ≤ dist h h' := by
  rw [MeasurableOrthantPaths.dist_eq, dist_eq_norm]
  exact abs_apply_sub_le h.1 h'.1 _

omit [Fintype ι] in
theorem MeasurableOrthantPaths.abs_eval_le (h : MeasurableOrthantPaths ι) (y : ι → ℝ) :
    |h.eval y| ≤ ‖h.1‖ := by
  rw [← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero h.1 _

/-- The empirical process on the orthants has measurable paths:
`y ↦ 𝔾ₙ 1{· ≤ y} = √n(𝔽ₙ(y) − P(−∞, y])`. -/
theorem measurable_empProc_orthantIndicator (P : Measure (ι → ℝ)) [IsFiniteMeasure P] {n : ℕ}
    (x : Fin n → ι → ℝ) :
    Measurable fun y : ι → ℝ =>
      empProc P ((orthantIndicator y : orthantClass ι) : (ι → ℝ) → ℝ) x := by
  have hP : Measurable fun y : ι → ℝ => P.real (Iic y) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi P
  have heq : (fun y : ι → ℝ => empProc P ((orthantIndicator y : orthantClass ι) : (ι → ℝ) → ℝ)
      x) = fun y => (Real.sqrt n)⁻¹ * ∑ i, ((Ici (x i)).indicator 1 y - P.real (Iic y)) := by
    funext y
    simp only [empProc, orthantIndicator]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_one measurableSet_Iic]
    rfl
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_one.indicator (measurableSet_Ici (a := x i))).sub hP)

/-- The empirical process on the orthants as a local parameter. -/
noncomputable def empProcOrthantPath (P : Measure (ι → ℝ)) [IsFiniteMeasure P] {n : ℕ}
    (x : Fin n → ι → ℝ) : MeasurableOrthantPaths ι :=
  ⟨empProcLInf P (integrable_const (1 : ℝ)) abs_le_one_of_mem_orthantClass x,
    measurable_empProc_orthantIndicator P x⟩

theorem empProcOrthantPath_eval (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {n : ℕ}
    (x : Fin n → ι → ℝ) (y : ι → ℝ) :
    (empProcOrthantPath P x).eval y = Real.sqrt n * (empDistrib x y - P.real (Iic y)) := by
  show empProc P ((Iic y).indicator 1) x = _
  rw [empProc_eq_sqrt_mul, integral_indicator_one measurableSet_Iic]
  rfl

/-- **Tightness of the local parameters** `√n(𝔽ₙ − F)` on compacta of continuous paths (the
hypothesis `htight` of `tendsto_measure_sup_kendall_sub_empProc_edf`), when the coordinate
marginals of `P` have no atoms. From `exists_weakConv_orthant_continuous`. -/
theorem exists_isCompact_continuous_empProcOrthantPath (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] (hatom : ∀ j t, P {x | x j = t} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ∈ {K : Set (MeasurableOrthantPaths ι) | IsCompact K ∧ ∀ h ∈ K, Continuous h.eval},
      ∀ δ : ℝ, 0 < δ → limsup (fun n => canonLaw P
        {ω | empProcOrthantPath P (fun i : Fin n => canonSample i ω) ∉ Metric.thickening δ K})
          atTop ≤ ENNReal.ofReal ε := by
  obtain ⟨-, -, -, -, -, hK⟩ := exists_weakConv_orthant_continuous P hatom
  obtain ⟨K, hKc, hKcont, hKlim⟩ := hK ε hε
  set v : MeasurableOrthantPaths ι → LInf (orthantClass ι) := fun h => h.1 with hv
  have hind : Topology.IsInducing v := (show Isometry v from fun _ _ => rfl).isUniformInducing.isInducing
  refine ⟨v ⁻¹' K, ⟨?_, fun h hh => hKcont _ hh⟩, fun δ hδ => ?_⟩
  · refine hind.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset fun z hz => ⟨⟨z, (hKcont z hz).measurable⟩, rfl⟩]
    exact hKc
  · refine (limsup_mono_ennreal fun n => measure_mono fun ω hω => ?_).trans (hKlim δ hδ)
    intro hin
    obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.1 hin
    exact hω (Metric.mem_thickening_iff.2
      ⟨⟨z, (hKcont z hz).measurable⟩, hz, hdz⟩)

end Paths

/-! ### The Donsker property of the influence functions -/

section Influence

variable {ι : Type*} [Fintype ι]

/-- The level-set indicators `x ↦ 1{η₀(x) ≤ θ}`, `θ ∈ ℝ`. -/
noncomputable def levelSetIndicatorClass {𝒳 : Type*} (η₀ : 𝒳 → ℝ) : Set (𝒳 → ℝ) :=
  range fun θ : ℝ => fun x => (Iic θ).indicator (1 : ℝ → ℝ) (η₀ x)

theorem levelSetIndicator_eq {𝒳 : Type*} (η₀ : 𝒳 → ℝ) (θ : ℝ) :
    (fun x => (Iic θ).indicator (1 : ℝ → ℝ) (η₀ x)) = (η₀ ⁻¹' Iic θ).indicator 1 := by
  funext x
  by_cases h : η₀ x ≤ θ
  · rw [indicator_of_mem (show η₀ x ∈ Iic θ from h),
      indicator_of_mem (show x ∈ η₀ ⁻¹' Iic θ from h)]; rfl
  · rw [indicator_of_notMem (show η₀ x ∉ Iic θ from h),
      indicator_of_notMem (show x ∉ η₀ ⁻¹' Iic θ from h)]

/-- The level-set indicators are limits at every point and in `L₂(P)` of the rational ones. -/
theorem exists_seq_levelSetIndicator_tendsto {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsFiniteMeasure P] {η₀ : 𝒳 → ℝ} (hη₀ : Measurable η₀) (θ : ℝ) :
    ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ range fun q : ℚ => fun x =>
        (Iic (q : ℝ)).indicator (1 : ℝ → ℝ) (η₀ x)) ∧
      Tendsto (fun m => eLpNorm (g m - fun x => (Iic θ).indicator (1 : ℝ → ℝ) (η₀ x)) 2 P)
        atTop (𝓝 0) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 ((Iic θ).indicator (1 : ℝ → ℝ) (η₀ z))) := by
  obtain ⟨q, hq, hlim⟩ := exists_seq_rat_gt_tendsto θ
  have hpt : ∀ z, Tendsto (fun m => (Iic (q m : ℝ)).indicator (1 : ℝ → ℝ) (η₀ z)) atTop
      (𝓝 ((Iic θ).indicator (1 : ℝ → ℝ) (η₀ z))) := by
    intro z
    by_cases h : η₀ z ≤ θ
    · refine tendsto_const_nhds.congr fun m => ?_
      rw [indicator_of_mem (show η₀ z ∈ Iic θ from h),
        indicator_of_mem (show η₀ z ∈ Iic (q m : ℝ) from h.trans (hq m).le)]
    · rw [indicator_of_notMem (show η₀ z ∉ Iic θ from h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually (gt_mem_nhds (not_le.1 h))] with m hm
      rw [indicator_of_notMem (show η₀ z ∉ Iic (q m : ℝ) from not_le.2 hm)]
  have hm : ∀ t : ℝ, Measurable fun x => (Iic t).indicator (1 : ℝ → ℝ) (η₀ x) := fun t =>
    (measurable_one.indicator measurableSet_Iic).comp hη₀
  have hb : ∀ t : ℝ, ∀ x, |(Iic t).indicator (1 : ℝ → ℝ) (η₀ x)| ≤ 1 := fun t x =>
    abs_indicator_one_le_one _ _
  refine ⟨fun m x => (Iic (q m : ℝ)).indicator (1 : ℝ → ℝ) (η₀ x), fun m => ⟨q m, rfl⟩, ?_,
    hpt⟩
  refine tendsto_eLpNorm_two_sub_of_abs_le (H := fun _ => 2) (memLp_const 2) (fun m => hm _)
    (hm θ) (fun m x => ?_) hpt
  have := hb (q m) x
  have := hb θ x
  exact (abs_sub _ _).trans (by linarith)

/-- **The level-set indicators form a universal Donsker class**: for a measurable
`η₀ : 𝒳 → ℝ`, `{1{η₀ ≤ θ} : θ ∈ ℝ}` is `P`-Donsker for every `P` (the indicators of the
VC-class of preimages of half-lines, pointwise separable with the rational levels). -/
theorem isDonsker_levelSetIndicatorClass {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {η₀ : 𝒳 → ℝ} (hη₀ : Measurable η₀) :
    IsDonsker P (levelSetIndicatorClass η₀) := by
  have hne : Nonempty ↥(levelSetIndicatorClass η₀) := ⟨⟨_, ⟨0, rfl⟩⟩⟩
  have hsep : IsPointwiseSeparable P (levelSetIndicatorClass η₀)
      (range fun q : ℚ => fun x => (Iic (q : ℝ)).indicator (1 : ℝ → ℝ) (η₀ x)) := by
    refine isPointwiseSeparable_of_forall ?_ (countable_range _) ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨q, rfl⟩
    rintro f ⟨θ, rfl⟩
    exact exists_seq_levelSetIndicator_tendsto P hη₀ θ
  refine isDonsker_of_tendsto_sconv_indicator (isVCClass_Iic.preimage η₀) ?_ ?_ hsep
  · rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
    exact hη₀ measurableSet_Iic
  · rintro f ⟨θ, rfl⟩
    refine ⟨fun _ => fun x => (Iic θ).indicator (1 : ℝ → ℝ) (η₀ x), fun _ => ?_,
      fun _ => tendsto_const_nhds⟩
    exact subset_sconv _ ⟨η₀ ⁻¹' Iic θ, ⟨Iic θ, ⟨θ, rfl⟩, rfl⟩, (levelSetIndicator_eq η₀ θ).symm⟩

/-- **The level-set indicators and the survival functions form a universal Donsker class**
`𝓐 ∪ 𝓑`, `𝓐 = {1{η₀ ≤ θ} : θ ∈ ℝ}` for a measurable `η₀ : ℝ^ι → ℝ`, `𝓑` the survival functions
of measures of mass at most one (`IsDonsker.union` with the envelope `1`). -/
theorem isDonsker_levelSetIndicatorClass_union_survivalClass (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] {η₀ : (ι → ℝ) → ℝ} (hη₀ : Measurable η₀) :
    IsDonsker P (levelSetIndicatorClass η₀ ∪ survivalClass ι) := by
  classical
  have hne : Nonempty ↥(levelSetIndicatorClass η₀ ∪ survivalClass ι) :=
    ⟨⟨_, Or.inl ⟨0, rfl⟩⟩⟩
  have hfacts : ∀ f ∈ levelSetIndicatorClass η₀ ∪ survivalClass ι,
      Measurable f ∧ ∀ z, |f z| ≤ 1 := by
    rintro f (⟨θ, rfl⟩ | hf)
    · exact ⟨(measurable_one.indicator measurableSet_Iic).comp hη₀,
        fun z => abs_indicator_one_le_one _ _⟩
    · exact ⟨measurable_of_mem_survivalClass hf, fun z => abs_le.2
        ⟨by linarith [(survivalClass_bounds hf z).1], (survivalClass_bounds hf z).2⟩⟩
  exact (isDonsker_levelSetIndicatorClass P hη₀).union (isDonsker_survivalClass P)
    (fun f hf => (hfacts f hf).1)
    (fun f hf => MemLp.of_bound (hfacts f hf).1.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (hfacts f hf).2 z))
    (integrable_const (1 : ℝ)) (fun f hf z => (hfacts f hf).2 z)

/-- **The influence functions of Kendall's process form a `P`-Donsker class**: for a measurable
`η₀`, a function `k₀` bounded on `[a, b]` and a Markov kernel `κ`, the class
`{f_θ : θ ∈ [a, b]}`, `f_θ(x) = 1{η₀(x) ≤ θ} − k₀(θ) κ(θ)[x, ∞)`, is `P`-Donsker. This is the
Donsker property used without comment in the proof of Corollary 3.13.20 of van der Vaart and
Wellner (2023), p. 581: `f_θ` is a bounded linear combination of a level-set indicator and a
survival function (`isDonsker_levelSetIndicatorClass_union_survivalClass`). -/
theorem isDonsker_kendallInfluence (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {η₀ : (ι → ℝ) → ℝ} (hη₀ : Measurable η₀) {k₀ : ℝ → ℝ} {a b : ℝ} {M : ℝ}
    (hM : ∀ θ ∈ Icc a b, |k₀ θ| ≤ M) (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ] :
    IsDonsker P (range fun θ : Icc a b => fun x =>
      (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (η₀ x) - k₀ θ * (κ θ).real (Ici x)) := by
  set 𝓒 := range fun θ : Icc a b => fun x =>
    (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (η₀ x) - k₀ θ * (κ θ).real (Ici x) with h𝓒
  set 𝓗 := levelSetIndicatorClass η₀ ∪ survivalClass ι with h𝓗
  have hD := isDonsker_levelSetIndicatorClass_union_survivalClass P hη₀ (ι := ι)
  choose θ hθ using fun c : 𝓒 => c.2
  have hA : ∀ c : 𝓒, (fun x => (Iic (θ c : ℝ)).indicator (1 : ℝ → ℝ) (η₀ x)) ∈ 𝓗 :=
    fun c => Or.inl ⟨_, rfl⟩
  have hB' : ∀ c : 𝓒, (fun x : ι → ℝ => (κ (θ c)).real (Ici x)) ∈ survivalClass ι :=
    fun c => ⟨κ (θ c), inferInstance, by simp, rfl⟩
  have hB : ∀ c : 𝓒, (fun x : ι → ℝ => (κ (θ c)).real (Ici x)) ∈ 𝓗 := fun c => Or.inr (hB' c)
  let h : 𝓒 → Fin 2 → 𝓗 := fun c j => if j = 0 then ⟨_, hA c⟩ else ⟨_, hB c⟩
  let a' : 𝓒 → Fin 2 → ℝ := fun c j => if j = 0 then 1 else -k₀ (θ c)
  have hint : ∀ c j, Integrable ((h c j : 𝓗) : (ι → ℝ) → ℝ) P := by
    intro c j
    by_cases hj : j = 0
    · simp only [h, hj, ite_true]
      exact Integrable.of_bound ((measurable_one.indicator measurableSet_Iic).comp
        hη₀).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact abs_indicator_one_le_one _ _)
    · simp only [h, hj, ite_false]
      exact Integrable.of_bound (measurable_measureReal_Ici_pi _).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [(survivalClass_bounds (hB' c) x).1],
            (survivalClass_bounds (hB' c) x).2⟩)
  refine hD.linearImage a' h (fun _ => 0) (M := max 1 M) (fun c j => ?_) hint fun c x => ?_
  · by_cases hj : j = 0
    · simp [a', hj]
    · simp only [a', hj, ite_false, abs_neg]
      exact (hM _ (θ c).2).trans (le_max_right _ _)
  · rw [Fin.sum_univ_two]
    simp only [h, a', Fin.one_eq_zero_iff, ite_true, OfNat.ofNat_ne_one, ite_false, zero_add,
      one_mul]
    rw [← hθ c]
    ring

end Influence

/-! ### Corollary 3.13.20 on `ℝ^ι` -/

section Corollary

variable {ι : Type*} [Fintype ι]

/-- A function continuous at every point of `[a, b]` is bounded on `[a, b]`. -/
theorem exists_abs_le_of_continuousAt_Icc {k₀ : ℝ → ℝ} {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) : ∃ M, ∀ θ ∈ Icc a b, |k₀ θ| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun s hs => (hk₀K s hs).continuousWithinAt)
  exact ⟨M, fun θ hθ => by simpa [Real.norm_eq_abs] using hM θ hθ⟩

/-- **Corollary 3.13.20, asymptotic linearity, on `ℝ^ι`** (van der Vaart and Wellner (2023),
p. 581), with the limit theory of `√n(𝔽ₙ − F)` derived rather than assumed: for an i.i.d.
sample `X₁, X₂, …` (the coordinate projections of `((ℝ^ι)^∞, P^∞)`) from a law `P` on `ℝ^ι`
whose coordinate marginals have no atoms, with `η₀(z) = F(z) = P(X₁ ≤ z)` and the empirical
distribution function `𝔽ₙ`, uniformly in `θ ∈ [a, b]`,
`√n(𝕂ₙ(θ) − K₀(θ)) = 𝔾ₙ f_θ + o_P(1)`, `f_θ(x) = 1{F(x) ≤ θ} − k₀(θ) κ(θ)[x, ∞)`.

Hypotheses: (i) `F(X₁)` has a Lebesgue density `k₀` continuous at the points of `[a, b]`;
(ii) the conditional law `κ` of `X₁` given `F(X₁) = s` (`hlaw`) is weakly continuous at every
`s ∈ [a, b]`; and the coordinate marginals of `P` are atomless (`hatom`). The book's `[a, b] ⊂
(0, 1)` and continuity of `k₀` on a neighbourhood are not needed.

This is `tendsto_measure_sup_kendall_sub_empProc_edf` with its hypothesis `htight` discharged:
the local parameters are the standardized empirical distribution functions in
`MeasurableOrthantPaths ι`, asymptotically concentrated on compacta of continuous paths by the
multivariate Donsker theorem (`exists_isCompact_continuous_empProcOrthantPath`). The book takes
this from the multivariate Donsker theorem and assumes the continuity of the limit implicitly;
atomless marginals (equivalent to continuity of `F`) are a sufficient condition for it, not
implied by (i)–(ii): for `d = 2`,
`X = (0, U)` with `U` uniform, `F(X) = U` satisfies (i)–(ii) while `F` jumps across `x₁ = 0`. -/
theorem tendsto_measure_sup_kendall_sub_empProc_edf_pi (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P] (hatom : ∀ j t, P {x | x j = t} = 0)
    {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw P {ω | ∃ θ ∈ Icc a b, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ i : Fin n, (Iic θ).indicator (1 : ℝ → ℝ)
        (empDistrib (fun j : Fin n => canonSample j ω) (canonSample i ω)) -
          ∫ z, (Iic θ).indicator (1 : ℝ → ℝ) (P.real (Iic z)) ∂P) -
      empProc P (fun z => (Iic θ).indicator (1 : ℝ → ℝ) (P.real (Iic z)) -
        k₀ θ * (κ θ).real (Ici z)) (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  have hP := map_canonSample P 0
  have h := tendsto_measure_sup_kendall_sub_empProc_edf (μ := canonLaw P) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
    measurableSet_setOf_fst_le_snd_pi hk₀m hk₀0 hk₀K κ (by rw [hP]; exact hlaw) hκ
    (H := MeasurableOrthantPaths ι) (ev := fun h y => h.eval y) (fun h => h.measurable_eval)
    (fun h h' z => h.abs_eval_sub_le h' z) (fun h => ⟨_, h.abs_eval_le⟩)
    (𝒦 := {K | IsCompact K ∧ ∀ h ∈ K, Continuous h.eval}) (fun K hK => hK.1)
    (fun h hh => by obtain ⟨K, hK, hhK⟩ := hh; exact hK.2 h hhK)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact empProcOrthantPath_eval P _ z)
    (fun ε hε => exists_isCompact_continuous_empProcOrthantPath P hatom hε) hx
  simpa only [hP] using h

/-- **Corollary 3.13.20 on `ℝ^ι`** (van der Vaart and Wellner (2023), p. 581), with all
hypotheses beyond (i)–(ii) derived except atomless coordinate marginals: for an i.i.d. sample
from a law `P` on `ℝ^ι` whose coordinate marginals have no atoms, under (i) a density `k₀` of
`F(X₁)` continuous at the points of `[a, b]` and (ii) a version `κ` of the conditional law of
`X₁` given `F(X₁) = s` weakly continuous at every `s ∈ [a, b]`, there is a tight Borel
probability measure `ν` on `ℓ^∞[a, b]` such that

* `(𝔾ₙ f_θ : θ ∈ [a, b]) ⇝ ν`, with `f_θ(x) = 1{F(x) ≤ θ} − k₀(θ) κ(θ)[x, ∞)`;
* the increments of `ν` are Gaussian: `z(θ) − z(θ') ∼ N(0, Var_P(f_θ − f_θ'))`
  (`map_sub_eq_gaussianReal_of_weakConv` pulled back to `ℓ^∞[a, b]`); the full
  Gaussian-process description of `ν` is `weakConv_kendall_edf_pi_gaussian`;
* Kendall's process `√n(𝕂ₙ − K₀) ⇝ ν` in `ℓ^∞[a, b]`.

The Donsker property of `{f_θ}`, used without comment in the book, is proved
(`isDonsker_kendallInfluence`: `f_θ` is a bounded combination of a level-set indicator and a
multivariate survival function, and both classes are universally Donsker); the limit theory of
`√n(𝔽ₙ − F)` is the multivariate Donsker theorem with continuous limit paths
(`exists_isCompact_continuous_empProcOrthantPath`), which uses the atomless marginals (see
`tendsto_measure_sup_kendall_sub_empProc_edf_pi`). Deviations from the book: `[a, b]` is
arbitrary and `k₀` need only be continuous at the points of `[a, b]`; the sample is the
canonical i.i.d. sequence. Non-vacuity: `weakConv_kendall_edf_tent` (`d = 2`). -/
theorem weakConv_kendall_edf_pi (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hatom : ∀ j t, P {x | x j = t} = 0)
    {k₀ : ℝ → ℝ} (hk₀m : Measurable k₀) (hk₀0 : ∀ s, 0 ≤ k₀ s) {a b : ℝ}
    (hk₀K : ∀ s ∈ Icc a b, ContinuousAt k₀ s) (κ : Kernel ℝ (ι → ℝ)) [IsMarkovKernel κ]
    (hlaw : P.map (fun z ↦ (P.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (k₀ s)) ⊗ₘ κ)
    (hκ : ∀ s ∈ Icc a b, IsWeaklyContinuousAt κ s) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ G : ℕ → (ℕ → ι → ℝ) → LInf (Icc a b),
        (∀ n ω (θ : Icc a b), G n ω θ = empProc P
          (fun z => (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) -
            k₀ θ * (κ θ).real (Ici z)) (fun i : Fin n => canonSample i ω)) →
        WeakConv (fun _ : ℕ => canonLaw P) G atTop ν) ∧
      (∀ θ θ' : Icc a b, ν.map (fun z => z θ - z θ') = gaussianReal 0
        (Var[(fun z => (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) -
            k₀ θ * (κ θ).real (Ici z)) -
          (fun z => (Iic (θ' : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) -
            k₀ θ' * (κ θ').real (Ici z)); P]).toNNReal) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => kendallProcess P
        (fun z => P.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω)) (Icc a b)
        (fun i : Fin n => canonSample i ω)) atTop ν := by
  have hP := map_canonSample P 0
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuousAt_Icc hk₀K
  have hη₀ : Measurable fun z : ι → ℝ => P.real (Iic z) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi P
  obtain ⟨hB, ν', hν', htν', hw'⟩ := isDonsker_kendallInfluence P hη₀ hM κ
  let φ : Icc a b → ↥(range fun θ : Icc a b => fun z : ι → ℝ =>
      (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) - k₀ θ * (κ θ).real (Ici z)) :=
    fun θ => ⟨_, θ, rfl⟩
  have hcont := continuous_lInfPrecomp φ
  have : IsProbabilityMeasure (ν'.map (lInfPrecomp φ)) := inferInstance
  have hw := hw'.map hcont
  have hGν : ∀ G : ℕ → (ℕ → ι → ℝ) → LInf (Icc a b),
      (∀ n ω (θ : Icc a b), G n ω θ = empProc P
        (fun z => (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) -
          k₀ θ * (κ θ).real (Ici z)) (fun i : Fin n => canonSample i ω)) →
      WeakConv (fun _ : ℕ => canonLaw P) G atTop (ν'.map (lInfPrecomp φ)) := by
    intro G hG
    have heq : G = fun n ω => lInfPrecomp φ
        (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) := by
      funext n ω
      ext θ
      rw [hG]
      rfl
    rw [heq]
    exact hw
  have hfm : ∀ θ : Icc a b, Measurable fun z : ι → ℝ =>
      (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) - k₀ θ * (κ θ).real (Ici z) :=
    fun θ => ((measurable_one.indicator measurableSet_Iic).comp hη₀).sub
      (measurable_const.mul (measurable_measureReal_Ici_pi _))
  have hf2 : ∀ θ : Icc a b, MemLp (fun z : ι → ℝ =>
      (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) - k₀ θ * (κ θ).real (Ici z)) 2 P :=
    fun θ => MemLp.of_bound (hfm θ).aestronglyMeasurable (1 + |k₀ θ|)
      (Eventually.of_forall fun z => by
        have h1 := abs_indicator_one_le_one (Iic (θ : ℝ)) (P.real (Iic z))
        have h2 : |(κ θ).real (Ici z)| ≤ 1 := by
          rw [abs_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (subset_univ _)).trans (by simp)
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        nlinarith [abs_nonneg (k₀ θ), abs_nonneg ((κ θ).real (Ici z))])
  have hgauss : ∀ θ θ' : Icc a b, (ν'.map (lInfPrecomp φ)).map (fun z => z θ - z θ') =
      gaussianReal 0
        (Var[(fun z => (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) -
            k₀ θ * (κ θ).real (Ici z)) -
          (fun z => (Iic (θ' : ℝ)).indicator (1 : ℝ → ℝ) (P.real (Iic z)) -
            k₀ θ' * (κ θ').real (Ici z)); P]).toNNReal := by
    intro θ θ'
    have hd : Measurable fun z : LInf (Icc a b) => z θ - z θ' :=
      ((continuous_apply_linf θ).sub (continuous_apply_linf θ')).measurable
    rw [Measure.map_map hd hcont.measurable]
    exact map_sub_eq_gaussianReal_of_weakConv hB hw' (f := φ θ) (g := φ θ') (hfm θ) (hfm θ')
      (hf2 θ) (hf2 θ')
  refine ⟨ν'.map (lInfPrecomp φ), inferInstance, isTight_map_of_continuous htν' hcont,
    hGν, hgauss, ?_⟩
  have h := weakConv_kendall_edf (μ := canonLaw P) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
    measurableSet_setOf_fst_le_snd_pi hk₀m hk₀0 hk₀K κ (by rw [hP]; exact hlaw) hκ
    (H := MeasurableOrthantPaths ι) (ev := fun h y => h.eval y) (fun h => h.measurable_eval)
    (fun h h' z => h.abs_eval_sub_le h' z) (fun h => ⟨_, h.abs_eval_le⟩)
    (𝒦 := {K | IsCompact K ∧ ∀ h ∈ K, Continuous h.eval}) (fun K hK => hK.1)
    (fun h hh => by obtain ⟨K, hK, hhK⟩ := hh; exact hK.2 h hhK)
    (hh := fun n ω => empProcOrthantPath P (fun i : Fin n => canonSample i ω))
    (fun n ω z => by rw [hP]; exact empProcOrthantPath_eval P _ z)
    (fun ε hε => exists_isCompact_continuous_empProcOrthantPath P hatom hε)
    (G := fun n ω => lInfPrecomp φ (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)))
    (fun n ω θ => by rw [hP]; rfl) hw
  convert h using 4 <;> first | exact hP.symm | rw [hP]

end Corollary

/-! ### Non-vacuity, `d = 2`: a law on the graph of the tent map -/

section Tent

/-- The tent map `v ↦ min(2v, 2 − 2v)` (`= 1 − |2v − 1|`). -/
noncomputable def tentMap (v : ℝ) : ℝ := min (2 * v) (2 - 2 * v)

/-- The graph `u ↦ (u, tent(u))` of the tent map in `ℝ²`. -/
noncomputable def tentCurve (u : ℝ) : Fin 2 → ℝ := ![u, tentMap u]

theorem continuous_tentMap : Continuous tentMap :=
  (continuous_const.mul continuous_id).min (continuous_const.sub (continuous_const.mul
    continuous_id))

theorem continuous_tentCurve : Continuous tentCurve := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_id
  · exact continuous_tentMap

theorem measurable_tentCurve : Measurable tentCurve := continuous_tentCurve.measurable

theorem tentCurve_zero (u : ℝ) : tentCurve u 0 = u := rfl

theorem tentCurve_one (u : ℝ) : tentCurve u 1 = tentMap u := rfl

theorem le_tentCurve_iff (x : Fin 2 → ℝ) (u : ℝ) :
    x ≤ tentCurve u ↔ x 0 ≤ u ∧ x 1 ≤ tentMap u := by
  simp [Pi.le_def, Fin.forall_fin_two, tentCurve_zero, tentCurve_one]

theorem tentMap_of_le {v : ℝ} (hv : v ≤ 1 / 2) : tentMap v = 2 * v :=
  min_eq_left (by linarith)

/-- **The law of `(U, tent(U))`** for `U` uniform on `[0, 1]`. -/
noncomputable def tentLaw : Measure (Fin 2 → ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).map tentCurve

instance isProbabilityMeasure_tentLaw : IsProbabilityMeasure tentLaw := by
  have := isProbabilityMeasure_restrict_Icc_zero_one
  unfold tentLaw
  infer_instance

/-- The coordinate marginals of `tentLaw` (both uniform on `[0, 1]`) have no atoms. -/
theorem tentLaw_coord_eq (j : Fin 2) (t : ℝ) : tentLaw {x | x j = t} = 0 := by
  have hm : MeasurableSet {x : Fin 2 → ℝ | x j = t} :=
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hsub : tentCurve ⁻¹' {x | x j = t} ⊆ ({t, t / 2, 1 - t / 2} : Set ℝ) := by
    intro u hu
    simp only [mem_preimage, mem_ofPred_eq] at hu
    fin_cases j
    · exact Or.inl hu
    · simp only [Fin.mk_one, tentCurve_one, tentMap] at hu
      rcases min_choice (2 * u) (2 - 2 * u) with h | h <;> rw [h] at hu
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by simp only [mem_singleton_iff]; linarith))
  rw [tentLaw, Measure.map_apply measurable_tentCurve hm]
  refine le_antisymm ?_ zero_le
  calc (volume.restrict (Icc (0 : ℝ) 1)) (tentCurve ⁻¹' {x | x j = t})
      ≤ volume (tentCurve ⁻¹' {x | x j = t}) := Measure.restrict_apply_le _ _
    _ ≤ volume ({t, t / 2, 1 - t / 2} : Set ℝ) := measure_mono hsub
    _ = 0 := (Set.toFinite _).measure_zero _

/-- **The distribution function of `tentLaw` on its support**:
`F(u, tent(u)) = min(u, 1 − u)` for `u ∈ [0, 1]`. -/
theorem tentLaw_Iic_tentCurve {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    tentLaw (Iic (tentCurve u)) = ENNReal.ofReal (min u (1 - u)) := by
  set m := min u (1 - u) with hm
  have hm0 : 0 ≤ m := le_min hu.1 (by linarith [hu.2])
  have hS : MeasurableSet (tentCurve ⁻¹' Iic (tentCurve u)) :=
    measurable_tentCurve measurableSet_Iic
  have hmem : ∀ v, v ∈ tentCurve ⁻¹' Iic (tentCurve u) ∩ Icc 0 1 ↔
      (v ≤ u ∧ tentMap v ≤ tentMap u) ∧ 0 ≤ v ∧ v ≤ 1 := fun v => by
    simp only [mem_inter_iff, mem_preimage, mem_Iic, le_tentCurve_iff, tentCurve_zero,
      tentCurve_one, mem_Icc]
  have h1 : Icc 0 m ⊆ tentCurve ⁻¹' Iic (tentCurve u) ∩ Icc 0 1 := by
    intro v hv
    have hvu : v ≤ u := hv.2.trans (min_le_left _ _)
    have hv1 : v ≤ 1 - u := hv.2.trans (min_le_right _ _)
    rw [hmem]
    refine ⟨⟨hvu, ?_⟩, hv.1, by linarith [hu.1]⟩
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_left _ _).trans (by linarith))
  have h2 : tentCurve ⁻¹' Iic (tentCurve u) ∩ Icc 0 1 ⊆ Icc 0 m ∪ {u} := by
    intro v hv
    rw [hmem] at hv
    obtain ⟨⟨hvu, htv⟩, hv0, hv1⟩ := hv
    by_cases h : v ≤ 1 - u
    · exact Or.inl ⟨hv0, le_min hvu h⟩
    · push Not at h
      have htu : tentMap u ≤ 2 - 2 * u := min_le_right _ _
      rcases min_le_iff.1 (htv.trans htu) with h' | h'
      · linarith
      · exact Or.inr (by simp only [mem_singleton_iff]; linarith)
  rw [tentLaw, Measure.map_apply measurable_tentCurve measurableSet_Iic,
    Measure.restrict_apply hS]
  refine le_antisymm ((measure_mono h2).trans ((measure_union_le _ _).trans ?_)) ?_
  · rw [Real.volume_Icc, measure_singleton, add_zero, sub_zero]
  · refine le_of_eq_of_le ?_ (measure_mono h1)
    rw [Real.volume_Icc, sub_zero]

theorem tentLaw_real_Iic_tentCurve {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    tentLaw.real (Iic (tentCurve u)) = min u (1 - u) := by
  rw [measureReal_def, tentLaw_Iic_tentCurve hu,
    ENNReal.toReal_ofReal (le_min hu.1 (by linarith [hu.2]))]

/-- The density `2 · 1_{[0, 1/2]}` of `F(X) = min(U, 1 − U)`. -/
noncomputable def tentDensity (s : ℝ) : ℝ := (Icc (0 : ℝ) (1 / 2)).indicator (fun _ => 2) s

/-- **The conditional law of `X = (U, tent(U))` given `F(X) = s`**:
`(δ_{(s, tent(s))} + δ_{(1 − s, tent(1 − s))})/2`. -/
noncomputable def tentKernel : Kernel ℝ (Fin 2 → ℝ) where
  toFun s := (2⁻¹ : ℝ≥0∞) • (Measure.dirac (tentCurve s) + Measure.dirac (tentCurve (1 - s)))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    exact measurable_const.mul (((measurable_one.indicator hA).comp measurable_tentCurve).add
      ((measurable_one.indicator hA).comp (measurable_tentCurve.comp
        (measurable_const.sub measurable_id))))

theorem tentKernel_apply (s : ℝ) : tentKernel s =
    (2⁻¹ : ℝ≥0∞) • (Measure.dirac (tentCurve s) + Measure.dirac (tentCurve (1 - s))) := rfl

instance : IsMarkovKernel tentKernel :=
  ⟨fun s => ⟨by
    rw [tentKernel_apply, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
      one_add_one_eq_two, smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩⟩

theorem tentKernel_apply_measurableSet (s : ℝ) {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A) :
    tentKernel s A = 2⁻¹ * (A.indicator 1 (tentCurve s) + A.indicator 1 (tentCurve (1 - s))) := by
  rw [tentKernel_apply, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ hA, smul_eq_mul]

/-- **Weak continuity of `tentKernel`**: `∫ φ dκ(s) = (φ(s, tent(s)) + φ(1 − s, tent(1 − s)))/2`
is continuous in `s`. -/
theorem isWeaklyContinuous_tentKernel : IsWeaklyContinuous tentKernel := by
  intro s φ
  have heq : (fun s => ∫ y, φ y ∂tentKernel s) =
      fun s => (2⁻¹ : ℝ≥0∞).toReal * (φ (tentCurve s) + φ (tentCurve (1 - s))) := by
    funext s
    rw [tentKernel_apply, integral_smul_measure, integral_add_measure (φ.integrable _)
      (φ.integrable _), integral_dirac, integral_dirac, smul_eq_mul]
  rw [heq]
  exact (continuous_const.mul ((φ.continuous.comp continuous_tentCurve).add
    (φ.continuous.comp (continuous_tentCurve.comp
      (continuous_const.sub continuous_id))))).continuousAt

/-- **The joint law of `(F(X), X)`** for `X = (U, tent(U))`: `F(X) = min(U, 1 − U)` has density
`tentDensity` and conditional law `tentKernel`. -/
theorem tentLaw_map_eq_compProd :
    tentLaw.map (fun z ↦ (tentLaw.real (Iic z), z)) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (tentDensity s)) ⊗ₘ tentKernel := by
  have hF : Measurable fun z : Fin 2 → ℝ => tentLaw.real (Iic z) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi tentLaw
  have hg : Measurable fun z : Fin 2 → ℝ => (tentLaw.real (Iic z), z) := hF.prodMk measurable_id
  set Φ : ℝ → ℝ × (Fin 2 → ℝ) := fun u => (min u (1 - u), tentCurve u) with hΦ
  have hΦm : Measurable Φ :=
    (measurable_id.min (measurable_const.sub measurable_id)).prodMk measurable_tentCurve
  have hL : tentLaw.map (fun z ↦ (tentLaw.real (Iic z), z)) =
      (volume.restrict (Icc (0 : ℝ) 1)).map Φ := by
    calc tentLaw.map (fun z ↦ (tentLaw.real (Iic z), z))
        = ((volume.restrict (Icc (0 : ℝ) 1)).map tentCurve).map
            (fun z ↦ (tentLaw.real (Iic z), z)) := rfl
      _ = (volume.restrict (Icc (0 : ℝ) 1)).map
            ((fun z ↦ (tentLaw.real (Iic z), z)) ∘ tentCurve) :=
          Measure.map_map hg measurable_tentCurve
      _ = _ := ?_
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp only [Function.comp_apply, hΦ]
    rw [tentLaw_real_Iic_tentCurve hu]
  rw [hL]
  ext A hA
  -- both sides as integrals over `[0, 1/2]`
  set f₁ : ℝ → ℝ≥0∞ := fun s => A.indicator 1 (s, tentCurve s) with hf₁
  set f₂ : ℝ → ℝ≥0∞ := fun s => A.indicator 1 (s, tentCurve (1 - s)) with hf₂
  have hpm : Measurable fun p : ℝ × (Fin 2 → ℝ) =>
      A.indicator (1 : ℝ × (Fin 2 → ℝ) → ℝ≥0∞) p :=
    measurable_one.indicator hA
  have hf₁m : Measurable f₁ := hpm.comp (measurable_id.prodMk measurable_tentCurve)
  have hf₂m : Measurable f₂ := hpm.comp (measurable_id.prodMk
    (measurable_tentCurve.comp (measurable_const.sub measurable_id)))
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  -- the left side
  have hLHS : ((volume.restrict (Icc (0 : ℝ) 1)).map Φ) A =
      (∫⁻ s in Icc 0 (1 / 2), f₁ s) + ∫⁻ s in Icc 0 (1 / 2), f₂ s := by
    rw [Measure.map_apply hΦm hA, ← lintegral_indicator_one (hΦm hA)]
    have hsplit : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Ioc (1 / 2) 1 :=
      (Icc_union_Ioc_eq_Icc hhalf (by norm_num)).symm
    have hkey : ∀ v, ((fun u => (min u (1 - u), tentCurve u)) ⁻¹' A).indicator
        (1 : ℝ → ℝ≥0∞) v = A.indicator 1 (min v (1 - v), tentCurve v) := fun v => by
      by_cases h : (min v (1 - v), tentCurve v) ∈ A
      · rw [indicator_of_mem (show v ∈ (fun u => (min u (1 - u), tentCurve u)) ⁻¹' A from h),
          indicator_of_mem h]
        rfl
      · rw [indicator_of_notMem (show v ∉ (fun u => (min u (1 - u), tentCurve u)) ⁻¹' A from h),
          indicator_of_notMem h]
    rw [hsplit, lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.1])]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have : min u (1 - u) = u := min_eq_left (by linarith [hu.2])
      rw [hkey, this]
    · have hpre : (fun u : ℝ => 1 - u) ⁻¹' Ico 0 (1 / 2) = Ioc (1 / 2) 1 := by
        ext u
        simp only [mem_preimage, mem_Ico, mem_Ioc]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      have hsub := (Measure.measurePreserving_sub_left volume
        (1 : ℝ)).setLIntegral_comp_preimage_emb (measurableEmbedding_subLeft 1) f₂ (Ico 0 (1 / 2))
      rw [hpre] at hsub
      rw [← setLIntegral_congr (Ico_ae_eq_Icc (μ := volume)), ← hsub]
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have : min u (1 - u) = 1 - u := min_eq_right (by linarith [hu.1])
      rw [hkey, this]
      simp only [hf₂, sub_sub_cancel]
  -- the right side
  have hRHS : ((volume.withDensity fun s ↦ ENNReal.ofReal (tentDensity s)) ⊗ₘ tentKernel) A =
      (∫⁻ s in Icc 0 (1 / 2), f₁ s) + ∫⁻ s in Icc 0 (1 / 2), f₂ s := by
    have hd : (fun s ↦ ENNReal.ofReal (tentDensity s)) =
        (Icc (0 : ℝ) (1 / 2)).indicator fun _ => (2 : ℝ≥0∞) := by
      funext s
      by_cases hs : s ∈ Icc (0 : ℝ) (1 / 2)
      · rw [tentDensity, indicator_of_mem hs, indicator_of_mem hs, ENNReal.ofReal_ofNat]
      · rw [tentDensity, indicator_of_notMem hs, indicator_of_notMem hs, ENNReal.ofReal_zero]
    rw [Measure.compProd_apply hA, hd, lintegral_withDensity_eq_lintegral_mul _
      (measurable_const.indicator measurableSet_Icc) (Kernel.measurable_kernel_prodMk_left hA)]
    have hpt : ∀ s, (((Icc (0 : ℝ) (1 / 2)).indicator fun _ => (2 : ℝ≥0∞)) *
        fun s => tentKernel s (Prod.mk s ⁻¹' A)) s =
        (Icc (0 : ℝ) (1 / 2)).indicator (fun s => f₁ s + f₂ s) s := by
      intro s
      rw [Pi.mul_apply, tentKernel_apply_measurableSet s (measurable_prodMk_left hA)]
      by_cases hs : s ∈ Icc (0 : ℝ) (1 / 2)
      · rw [indicator_of_mem hs, indicator_of_mem hs, ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        rfl
      · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]
    simp_rw [hpt]
    rw [lintegral_indicator measurableSet_Icc, lintegral_add_left hf₁m]
  rw [hLHS, hRHS]

theorem continuousAt_tentDensity {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContinuousAt tentDensity s := by
  refine (continuousAt_const (y := (2 : ℝ))).congr ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  rw [tentDensity, indicator_of_mem (Ioo_subset_Icc_self hu)]

/-- **The influence functions of the tent law** on the support: for `θ ∈ [1/8, 3/8]`,
`f_θ(u, tent(u)) = −1` for `u ∈ [0, θ]` and `= 0` for `u ∈ (θ, 1/2]`. -/
theorem kendallInfluence_tentCurve {θ : ℝ} (hθ : θ ∈ Icc (1 / 8 : ℝ) (3 / 8)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    (Iic θ).indicator (1 : ℝ → ℝ) (tentLaw.real (Iic (tentCurve u))) -
        tentDensity θ * (tentKernel θ).real (Ici (tentCurve u)) =
      if u ≤ θ then -1 else 0 := by
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
  rw [tentLaw_real_Iic_tentCurve hu1, min_eq_left (by linarith [hu.2]),
    tentDensity, indicator_of_mem (show θ ∈ Icc (0 : ℝ) (1 / 2) from
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩), measureReal_def,
    tentKernel_apply_measurableSet θ measurableSet_Ici]
  have ht1 : tentMap θ = 2 * θ := tentMap_of_le (by linarith [hθ.2])
  have ht2 : tentMap (1 - θ) = 2 * θ := by
    rw [tentMap, min_eq_right (by linarith [hθ.2])]
    ring
  have htu : tentMap u = 2 * u := tentMap_of_le hu.2
  have hmem1 : tentCurve θ ∈ Ici (tentCurve u) ↔ u ≤ θ := by
    rw [mem_Ici, le_tentCurve_iff, tentCurve_zero, tentCurve_one, htu, ht1]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith⟩
  have hmem2 : tentCurve (1 - θ) ∈ Ici (tentCurve u) ↔ u ≤ θ := by
    rw [mem_Ici, le_tentCurve_iff, tentCurve_zero, tentCurve_one, htu, ht2]
    constructor
    · exact fun h => by linarith [h.2]
    · exact fun h => ⟨by linarith [hθ.2, hu.2], by linarith⟩
  by_cases h : u ≤ θ
  · rw [indicator_of_mem (show u ∈ Iic θ from h),
      indicator_of_mem (hmem1.2 h), indicator_of_mem (hmem2.2 h)]
    simp only [Pi.one_apply, one_add_one_eq_two]
    rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    simp only [h, ↓reduceIte]
    norm_num
  · rw [indicator_of_notMem (show u ∉ Iic θ from h),
      indicator_of_notMem (fun h' => h (hmem1.1 h')),
      indicator_of_notMem (fun h' => h (hmem2.1 h'))]
    simp [h]

/-- A set containing the points `(u, tent(u))`, `u ∈ (c, d]`, for `0 ≤ c < d ≤ 1`, has positive
`tentLaw`-probability. -/
theorem tentLaw_pos_of_mapsTo {S : Set (Fin 2 → ℝ)} {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    (hd : d ≤ 1) (h : ∀ u ∈ Ioc c d, tentCurve u ∈ S) : 0 < tentLaw S := by
  refine lt_of_lt_of_le ?_ (Measure.le_map_apply measurable_tentCurve.aemeasurable _)
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioc c d) fun u hu => h u hu)
  rw [Measure.restrict_apply' measurableSet_Icc,
    inter_eq_left.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc hc hd)), Real.volume_Ioc]
  exact ENNReal.ofReal_pos.2 (by linarith)

/-- **Non-vacuity of Corollary 3.13.20 on `ℝ²`** (`weakConv_kendall_edf_pi`): for
`X = (U, tent(U))`, `U` uniform on `[0, 1]` (both coordinates uniform, hence atomless;
`F(X) = min(U, 1 − U)` with density `2 · 1_{[0, 1/2]}`, continuous on `[1/8, 3/8]`; conditional
law `(δ_{(s, 2s)} + δ_{(1 − s, 2s)})/2`, weakly continuous), Kendall's process and `(𝔾ₙ f_θ)`
converge in `ℓ^∞[1/8, 3/8]` to a tight law `ν` with Gaussian increments
`z(θ) − z(θ') ∼ N(0, Var_P(f_θ − f_θ'))`, and the limit is not degenerate:
`Var_P(f_θ − f_θ') > 0` for `1/8 ≤ θ < θ' ≤ 3/8` (on the support, `f_θ − f_θ'` is `1` for
`θ < u ≤ θ'` and `0` for `u ≤ θ`). (For `d = 1` the limit is zero.) -/
theorem weakConv_kendall_edf_tent :
    (∃ ν : Measure (LInf (Icc (1 / 8 : ℝ) (3 / 8))), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (1 / 8 : ℝ) (3 / 8))), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ G : ℕ → (ℕ → Fin 2 → ℝ) → LInf (Icc (1 / 8 : ℝ) (3 / 8)),
        (∀ n ω (θ : Icc (1 / 8 : ℝ) (3 / 8)), G n ω θ = empProc tentLaw
          (fun z => (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (tentLaw.real (Iic z)) -
            tentDensity θ * (tentKernel θ).real (Ici z)) (fun i : Fin n => canonSample i ω)) →
        WeakConv (fun _ : ℕ => canonLaw tentLaw) G atTop ν) ∧
      (∀ θ θ' : Icc (1 / 8 : ℝ) (3 / 8), ν.map (fun z => z θ - z θ') = gaussianReal 0
        (Var[(fun z => (Iic (θ : ℝ)).indicator (1 : ℝ → ℝ) (tentLaw.real (Iic z)) -
            tentDensity θ * (tentKernel θ).real (Ici z)) -
          (fun z => (Iic (θ' : ℝ)).indicator (1 : ℝ → ℝ) (tentLaw.real (Iic z)) -
            tentDensity θ' * (tentKernel θ').real (Ici z)); tentLaw]).toNNReal) ∧
      WeakConv (fun _ : ℕ => canonLaw tentLaw) (fun n ω => kendallProcess tentLaw
        (fun z => tentLaw.real (Iic z)) (empDistrib (fun i : Fin n => canonSample i ω))
        (Icc (1 / 8 : ℝ) (3 / 8)) (fun i : Fin n => canonSample i ω)) atTop ν) ∧
    ∀ θ ∈ Icc (1 / 8 : ℝ) (3 / 8), ∀ θ' ∈ Icc (1 / 8 : ℝ) (3 / 8), θ < θ' →
      0 < Var[(fun z => (Iic θ).indicator (1 : ℝ → ℝ) (tentLaw.real (Iic z)) -
            tentDensity θ * (tentKernel θ).real (Ici z)) -
          (fun z => (Iic θ').indicator (1 : ℝ → ℝ) (tentLaw.real (Iic z)) -
            tentDensity θ' * (tentKernel θ').real (Ici z)); tentLaw] := by
  refine ⟨weakConv_kendall_edf_pi tentLaw tentLaw_coord_eq
    (measurable_const.indicator measurableSet_Icc)
    (fun s => indicator_nonneg (fun _ _ => zero_le_two) s)
    (fun s hs => continuousAt_tentDensity ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    tentKernel tentLaw_map_eq_compProd (fun s _ => isWeaklyContinuous_tentKernel s),
    fun θ hθ θ' hθ' hlt => ?_⟩
  set f : ℝ → (Fin 2 → ℝ) → ℝ := fun t z => (Iic t).indicator (1 : ℝ → ℝ) (tentLaw.real (Iic z)) -
    tentDensity t * (tentKernel t).real (Ici z) with hf
  set h : (Fin 2 → ℝ) → ℝ := f θ - f θ' with hh
  have hF : Measurable fun z : Fin 2 → ℝ => tentLaw.real (Iic z) :=
    measurable_measureReal_Iic_of_le measurableSet_setOf_fst_le_snd_pi tentLaw
  have hfm : ∀ t, Measurable (f t) := fun t =>
    ((measurable_one.indicator measurableSet_Iic).comp hF).sub
      (measurable_const.mul (measurable_measureReal_Ici_pi _))
  have hpt : ∀ u ∈ Icc (0 : ℝ) (1 / 2), h (tentCurve u) =
      (if u ≤ θ then -1 else 0) - (if u ≤ θ' then -1 else 0) := fun u hu => by
    simp only [hh, Pi.sub_apply, hf]
    rw [kendallInfluence_tentCurve hθ hu, kendallInfluence_tentCurve hθ' hu]
  have h1 : 0 < tentLaw {z | h z = 1} := by
    refine tentLaw_pos_of_mapsTo (c := θ) (d := θ') (by linarith [hθ.1]) hlt
      (by linarith [hθ'.2]) fun u hu => ?_
    show h (tentCurve u) = 1
    rw [hpt u ⟨by linarith [hu.1, hθ.1], by linarith [hu.2, hθ'.2]⟩]
    simp only [not_le.2 hu.1, hu.2, ↓reduceIte]
    norm_num
  have h0 : 0 < tentLaw {z | h z = 0} := by
    refine tentLaw_pos_of_mapsTo (c := 0) (d := θ) le_rfl (by linarith [hθ.1])
      (by linarith [hθ.2])
      fun u hu => ?_
    show h (tentCurve u) = 0
    rw [hpt u ⟨hu.1.le, by linarith [hu.2, hθ.2]⟩]
    simp only [hu.2, hu.2.trans hlt.le, ↓reduceIte]
    norm_num
  have hm : AEMeasurable h tentLaw := ((hfm θ).sub (hfm θ')).aemeasurable
  have hb : ∀ t z, |f t z| ≤ 3 := fun t z => by
    have h1 := abs_indicator_one_le_one (Iic t) (tentLaw.real (Iic z))
    have h2 : (tentKernel t).real (Ici z) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans (by simp)
    have h3 : 0 ≤ (tentKernel t).real (Ici z) := measureReal_nonneg
    have h4 : 0 ≤ tentDensity t := indicator_nonneg (fun _ _ => zero_le_two) t
    have h5 : tentDensity t ≤ 2 := by
      unfold tentDensity
      by_cases ht : t ∈ Icc (0 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]; norm_num
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith
  have h2 : MemLp h 2 tentLaw :=
    MemLp.of_bound hm.aestronglyMeasurable 6 (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, hh, Pi.sub_apply]
      exact (abs_sub _ _).trans (by linarith [hb θ z, hb θ' z]))
  refine lt_of_le_of_ne (variance_nonneg _ _) fun hv => ?_
  have hev : evariance h tentLaw = 0 := by
    rw [← h2.ofReal_variance_eq, ← hv, ENNReal.ofReal_zero]
  have hnull : tentLaw {z | ¬ h z = tentLaw[h]} = 0 :=
    ae_iff.1 ((evariance_eq_zero_iff hm).1 hev)
  by_cases hc : tentLaw[h] = 1
  · refine h0.ne' (measure_mono_null (fun z hz => ?_) hnull)
    simp only [mem_ofPred_eq] at hz ⊢
    rw [hz, hc]
    norm_num
  · refine h1.ne' (measure_mono_null (fun z hz => ?_) hnull)
    simp only [mem_ofPred_eq] at hz ⊢
    rw [hz]
    exact fun h' => hc h'.symm

end Tent

end EmpiricalProcess
