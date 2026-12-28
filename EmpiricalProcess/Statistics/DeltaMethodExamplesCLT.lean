/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ProductLimit
import EmpiricalProcess.Statistics.TrimmedMean
import EmpiricalProcess.Donsker.Sequential
import EmpiricalProcess.Weak.Marginals
import EmpiricalProcess.VC.Hulls
import EmpiricalProcess.VC.Examples

/-!
# Delta-method examples with the empirical input discharged

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
Examples 3.10.19 (Wilcoxon, pp. 528–529), 3.10.20 (Nelson–Aalen, pp. 529–530), 3.10.33
(Kaplan–Meier, p. 540) and 3.10.35 (multivariate trimming and the trimmed mean, pp. 542–543).
The delta-method theorems `weakConv_wilcoxon`, `weakConv_nelsonAalen`
(`Statistics/StieltjesExamples.lean`), `weakConv_kaplanMeier` (`Statistics/KaplanMeier.lean`),
`weakConv_trimMap` (`Statistics/TrimmingMap.lean`) and `weakConv_trimmedMean`
(`Statistics/TrimmedMean.lean`) take the weak convergence of the input process, the tightness
(or separability) of its limit and the path property as hypotheses. Here these hypotheses are
proved from the library's Donsker theorems (Theorem 2.5.2, p. 192, with the `P F² < ∞` case of
Theorem 2.6.8, p. 207: `isDonskerL2_of_vc`), so that the only remaining hypotheses are on the
laws.

## Main declarations

* Tools: `exists_rep_of_tight` (a tight law concentrated on a closed set is the law of a
  measurable, separable map with all values in the set: the input form of
  `HadamardDiff.deltaMethod'`, Lemma 1.3.2, p. 16). The consistency lemma
  `tendsto_measure_le_norm_sub_of_weakConv` (`r_n (X_n − θ) ⇝ L`, `r_n → ∞` give
  `μ_n*(‖X_n − θ‖ ≥ c) → 0`) is in `Statistics/DeltaMethod.lean`.
* Censored data (Examples 3.10.20 and 3.10.33). Observations `(Z_i, Δ_i)` with any law `P` on
  `ℝ × Bool`; `H^{uc}(t) = P(Z ≤ t, Δ = 1)` (`censSubdist`), `H̄(t) = P(Z ≥ t)` (`censAtRisk`),
  stopped at `τ` (`stopLInf`, `censPair`); the empirical pair is built from the library's
  `empSubdistLInf`, `empAtRiskLInf` (`censEmpPair`). `isDonskerL2_censClass`: the class
  `{1{z ≤ t, δ = 1}} ∪ {1{z ≥ t}}` is Donsker (VC, pointwise measurable).
  `weakConv_censEmpPair`: `√n((H_n^{uc}, H̄_n) − (H^{uc}, H̄)) ⇝ L` in `ℓ^∞(ℝ)²`, `L` the image of
  the Brownian-bridge limit `ν` (Gaussian marginals) under the reindexing `censReindex τ`, tight
  and concentrated on pairs of bounded regulated functions. `weakConv_nelsonAalen_censored` and
  `weakConv_kaplanMeier_censored`: the end-to-end limit theorems under `H̄(τ) > 0` only; for
  Kaplan–Meier, the domain condition (`Λ̂_n` of uniformly bounded variation with probability
  tending to one, p. 540) is proved (`mem_kaplanMeierDom_of`, bound `8/H̄(τ)`).
* Half-spaces (Example 3.10.35). `isVCClass_range_trimHalfSpace` (the closed half-spaces of a
  finite-dimensional inner product space form a VC class, through Lemma 2.6.16, p. 212),
  `isPointwiseMeasurable_halfSpaceClass`, `isDonskerL2_halfSpaceClass`, `weakConv_halfSpaceEmp`
  (`√n(ℙ_n − P) ⇝ ν ∘ Ψ⁻¹` in `ℓ^∞(S^{d−1} × ℝ)` with `L₂(P)`-uniformly continuous paths,
  Addendum 1.5.8, p. 36), `TrimmingHyp.mem_trimTangent_of_l2` and
  `ae_mem_trimTangent_of_halfSpaceEmp` (the path property), `weakConv_trimMap_empirical` and
  `weakConv_trimmedMean_empirical` (end to end, under `TrimmingHyp` only).
* Two samples (Example 3.10.19). `isDonskerL2_wilcoxonClass`, `exists_weakConv_wilcoxonClass`
  (`{1{x ≤ t}} ∪ {0}`),
  `tendsto_wilcoxonRate`, `sumSplit_wilcoxon`, and `weakConv_wilcoxon_empirical`: for independent
  samples with `m, n → ∞`, `m/N → λ`, `√(mn/N)((𝔽_m, 𝔾_n) − (F, G)) ⇝ L` (tight, paths in the
  tangent set) and the Wilcoxon statistic `∫ 𝔽_m d𝔾_n` satisfies the delta method, with no
  hypothesis on `P`, `Q`. The joint convergence goes through the library's theorem on sums of
  independent processes (`exists_weakConv_add_prod`, §3.8, p. 506), with the two samples
  placed on the two copies of `ℝ` in `ℓ^∞(ℝ ⊕ ℝ)` (`wilcoxonIdxL`, `wilcoxonIdxR`, `sumSplit`).
  The finite-dimensional laws of the joint limit (independent scaled Brownian bridges) are
  identified in `Statistics/WilcoxonLimit.lean` (`map_coordVec_prod_of_weakConv_wilcoxon`).
* Non-vacuity: Kaplan–Meier for `δ_{(0, 1)}` with `τ = 0`; trimming and the trimmed mean for the
  uniform law on `[−1/2, 1/2]` (`trimExample_hyp`); Wilcoxon with `m = n`.

## Deviations and generality

* Censored data: `P` is any law of `(Z, Δ)` on `ℝ × Bool`; the book's model `Z = X ∧ C`,
  `Δ = 1{X ≤ C}` with independent `X`, `C` is not needed for the limit theorems (it is needed
  only to identify `Λ` with the cumulative hazard of `X`: `nelsonAalenMap_censPair_censLaw` in
  `Statistics/KaplanMeierSurvival.lean`). Functions
  live on `ℝ`; the book's `[0, τ]` corresponds to stopping the input pair at `τ`
  (`(A(· ∧ τ), B(· ∧ τ))`). The limit is identified as the image of the `P`-Brownian bridge
  on `censClass` (Gaussian marginals with covariance `cov(f(Z, Δ), g(Z, Δ))`); its paths are
  shown to be regulated (the tangent set `regLInf × stepClosure` of Example 3.10.20) by the
  portmanteau theorem, without identifying them as cadlag.
* `empMeasureOr`: the empirical measure with the convention `ℙ_0 = P` (the library's
  `empiricalMeasure` of the empty sample is the zero measure, while `weakConv_trimMap` needs
  probability measures). The value at `n = 0` is irrelevant: weak convergence is along `atTop`.
* `[Nontrivial E]` is kept in the half-space theorems: for `E = 0` the sphere is empty, the class
  of half-spaces is empty, and the library's Donsker theorem asks for a nonempty class; the
  trimmed mean needs `Nontrivial E` anyway.
* Half-spaces: `E` is any nontrivial finite-dimensional real inner product space and `P` any
  Borel probability measure. The path property is derived from `L₂(P)`-uniform continuity of
  the Donsker limit, which the library provides, rather than from `ρ_P`-uniform continuity
  (`TrimmingHyp.mem_trimTangent_of_rho`); both give continuity at the half-spaces `H_P(u)`.
* Wilcoxon: `λ ∈ [0, 1]` is allowed; `m, n` are arbitrary sequences tending to infinity.

## Not formalized

* The identification of the limits as specific Gaussian processes in the forms of the book:
  `Z = 𝔹 ∘ C` for Nelson–Aalen; Kaplan–Meier and trimming limits as processes.
  (`Statistics/DeltaMethodExamplesCov.lean` identifies the Wilcoxon limit as
  `N(0, (1 − λ) var G(X−) + λ var F(Y))`, `weakConv_wilcoxon_gaussian`, and the
  finite-dimensional laws of the Nelson–Aalen limit as centered normal with the covariance of
  explicit influence functions, `weakConv_nelsonAalen_censored_marginals`. The covariance of
  Example 3.10.33 is settled at the finite-dimensional level: the Kaplan–Meier limit has the
  Greenwood marginals `weakConv_kaplanMeier_censored_marginals`, in
  `Statistics/KaplanMeierLimit.lean`. For Example 3.10.35,
  `Statistics/DeltaMethodExamplesStopped.lean` gives the finite-dimensional laws of the trimming
  limit, `N(0, (cov(ψ_{u_j}, ψ_{u_l}))_{jl})` with explicit influence functions and the book's
  closed-form covariance (`weakConv_trimMap_empirical_marginals`,
  `TrimmingHyp.covariance_trimInfl`), and the
  trimmed-mean limit `N(0, Cov(IF(X)))`, `IF(x) = T'_P(δ_x − P)`
  (`weakConv_trimmedMean_empirical_gaussian`, `TrimmingHyp.trimMeanInfl_eq`). The
  double-integral covariance reduction and its empirical Gaussian consumer are in
  `Statistics/TrimmedMeanCovariance.lean` and `Statistics/TrimmedMeanCovarianceLimit.lean`,
  with an explicit nonzero uniform example in `Statistics/TrimmedMeanCovarianceExample.lean`.
  `Statistics/DeltaMethodLimitProcess.lean` shows that the Nelson–Aalen, Kaplan–Meier and
  trimming limit laws are tight with centered Gaussian coordinate processes with these
  covariances (the `_gaussianProcess` theorems there), hence the unique such tight laws on
  `ℓ^∞` (`eq_of_isCenteredGaussianProcess_coord`), and that the finite-dimensional laws of
  the Nelson–Aalen limit are those of `B ∘ C` for every pre-Brownian motion `B`
  (`map_coordVec_eq_brownian_naVar`; for Kaplan–Meier, `S · (B ∘ C̃)`,
  `map_coordVec_eq_brownian_greenwood`); equality with the law of `B ∘ C` on `ℓ^∞` for a
  Brownian motion `B` with continuous paths is `nelsonAalen_limit_eq_map_brownian`
  (`kaplanMeier_limit_eq_map_brownian` for Kaplan–Meier) in
  `Statistics/DeltaMethodTimeChange.lean`.)

Related results elsewhere: the identification of `φ(−Λ)` with the survival function under
independent censoring is `kaplanMeierMap_censPair_censLaw`, and the Kaplan–Meier limit theorem
with centring `1 − F` and the Greenwood covariance in `F`, `G` is
`weakConv_kaplanMeier_censLaw_marginals` (`Statistics/KaplanMeierSurvival.lean`). That
`kaplanMeierMap` of the stopped empirical pair is the classical stopped Kaplan–Meier estimator
`φ(−Λ̂_n)(· ∧ τ) = ∏ (1 − d(s)/r(s))`, with ties, is `kaplanMeierMap_censEmpPair` and
`kaplanMeierMap_censEmpPair_eq_stop` in `Statistics/DeltaMethodExamplesStopped.lean`; for
`nelsonAalenMap` the identity with `Λ̂_n(· ∧ τ)` is `nelsonAalenMap_censEmpPair` in
`Statistics/DeltaMethodExamplesCov.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Function ProbabilityTheory
open TopologicalSpace (IsSeparable)
open scoped ENNReal BoundedContinuousFunction

/-! ### General tools -/

section Tools

variable {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]

/-- **A tight law concentrated on a closed set, as the law of a map with values in the set.**
If `L` is a tight Borel probability measure with `L(D₀) = 1` for a closed `D₀`, then
`X₀ = id` on `D₀` (a constant point of `D₀` off it) is Borel measurable, takes all its values
in `D₀`, equals the identity `L`-almost surely, is separable (Lemma 1.3.2, p. 16) and has law
`L`. This turns the conclusion of a Donsker theorem into the input form of
`HadamardDiff.deltaMethod'` (`X₀` on `(Ω₀, μ₀) = (D, L)`). -/
theorem exists_rep_of_tight {L : Measure D} [IsProbabilityMeasure L]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    {D₀ : Set D} (hD₀ : IsClosed D₀) (hpath : ∀ᵐ x ∂L, x ∈ D₀) :
    ∃ X₀ : D → D, Measurable X₀ ∧ (∀ x, X₀ x ∈ D₀) ∧ X₀ =ᵐ[L] id ∧
      (∃ S : Set D, IsSeparable S ∧ L (X₀ ⁻¹' Sᶜ) = 0) ∧ L.map X₀ = L := by
  classical
  obtain ⟨d₀, hd₀⟩ : D₀.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    rw [ae_iff] at hpath
    simp only [mem_empty_iff_false, not_false_eq_true, ofPred_true, measure_univ] at hpath
    exact one_ne_zero hpath
  set X₀ : D → D := D₀.piecewise id fun _ => d₀ with hX₀
  have hmem : ∀ x, X₀ x ∈ D₀ := fun x => by
    by_cases hx : x ∈ D₀
    · rw [hX₀, piecewise_eq_of_mem _ _ _ hx]; exact hx
    · rw [hX₀, piecewise_eq_of_notMem _ _ _ hx]; exact hd₀
  have hae : X₀ =ᵐ[L] id := hpath.mono fun x hx => by
    rw [hX₀, piecewise_eq_of_mem _ _ _ hx]
  obtain ⟨S, -, hS, hLS⟩ :=
    exists_isSeparable_of_totallyBounded L (exists_totallyBounded_of_isTight L htight)
  refine ⟨X₀, measurable_id.piecewise hD₀.measurableSet measurable_const, hmem, hae,
    ⟨S, hS, ?_⟩, ?_⟩
  · have hD : L D₀ᶜ = 0 := ae_iff.1 hpath
    refine le_antisymm ((measure_mono fun x hx => ?_).trans
      ((measure_union_le Sᶜ D₀ᶜ).trans (by rw [hLS, hD, add_zero]))) zero_le
    by_cases h : x ∈ D₀
    · have : X₀ x = x := by rw [hX₀, piecewise_eq_of_mem _ _ _ h]; rfl
      rw [mem_preimage, this] at hx
      exact Or.inl hx
    · exact Or.inr h
  · rw [Measure.map_congr hae, Measure.map_id]

end Tools

/-! ### Censored data: the input of Examples 3.10.20 and 3.10.33 -/

section Censored

/-- `{(z, δ) : z ≤ t, δ = 1}` (an uncensored observation at or before `t`). -/
def censUncSet (t : ℝ) : Set (ℝ × Bool) := Iic t ×ˢ {true}

/-- `{(z, δ) : z ≥ t}` (an observation at risk at `t`). -/
def censRiskSet (t : ℝ) : Set (ℝ × Bool) := Ici t ×ˢ univ

theorem measurableSet_censUncSet (t : ℝ) : MeasurableSet (censUncSet t) :=
  measurableSet_Iic.prod (measurableSet_singleton true)

theorem measurableSet_censRiskSet (t : ℝ) : MeasurableSet (censRiskSet t) :=
  measurableSet_Ici.prod MeasurableSet.univ

theorem indicator_censUncSet (t : ℝ) (x : ℝ × Bool) :
    (censUncSet t).indicator (1 : ℝ × Bool → ℝ) x = if x.1 ≤ t ∧ x.2 = true then 1 else 0 := by
  simp [censUncSet, indicator, mem_prod]

theorem indicator_censRiskSet (t : ℝ) (x : ℝ × Bool) :
    (censRiskSet t).indicator (1 : ℝ × Bool → ℝ) x = if t ≤ x.1 then 1 else 0 := by
  simp [censRiskSet, indicator, mem_prod]

/-- The class `{1{z ≤ t, δ = 1} : t ∈ ℝ}`. -/
noncomputable def censUncClass : Set (ℝ × Bool → ℝ) := indicatorClass (range censUncSet)

/-- The class `{1{z ≥ t} : t ∈ ℝ}`. -/
noncomputable def censRiskClass : Set (ℝ × Bool → ℝ) := indicatorClass (range censRiskSet)

/-- The class indexing the pair `(H^{uc}, H̄)`: `{1{z ≤ t, δ = 1}} ∪ {1{z ≥ t}}`. -/
noncomputable def censClass : Set (ℝ × Bool → ℝ) := censUncClass ∪ censRiskClass

/-- `1{z ≤ t, δ = 1}` as a member of `censClass`. -/
noncomputable def censUncFn (t : ℝ) : censClass :=
  ⟨(censUncSet t).indicator 1, Or.inl ⟨_, ⟨t, rfl⟩, rfl⟩⟩

/-- `1{z ≥ t}` as a member of `censClass`. -/
noncomputable def censRiskFn (t : ℝ) : censClass :=
  ⟨(censRiskSet t).indicator 1, Or.inr ⟨_, ⟨t, rfl⟩, rfl⟩⟩

@[simp] theorem coe_censUncFn (t : ℝ) :
    ((censUncFn t : censClass) : ℝ × Bool → ℝ) = (censUncSet t).indicator 1 := rfl

@[simp] theorem coe_censRiskFn (t : ℝ) :
    ((censRiskFn t : censClass) : ℝ × Bool → ℝ) = (censRiskSet t).indicator 1 := rfl

instance : Nonempty censClass := ⟨censUncFn 0⟩

theorem abs_indicator_one_le' {α : Type*} (C : Set α) (x : α) :
    |C.indicator (1 : α → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ C <;> simp [h]

theorem measurable_of_mem_censClass {f : ℝ × Bool → ℝ} (hf : f ∈ censClass) : Measurable f := by
  rcases hf with ⟨_, ⟨t, rfl⟩, rfl⟩ | ⟨_, ⟨t, rfl⟩, rfl⟩
  · exact measurable_one.indicator (measurableSet_censUncSet t)
  · exact measurable_one.indicator (measurableSet_censRiskSet t)

theorem abs_le_one_of_mem_censClass {f : ℝ × Bool → ℝ} (hf : f ∈ censClass) (x : ℝ × Bool) :
    |f x| ≤ (fun _ => (1 : ℝ)) x := by
  rcases hf with ⟨_, ⟨t, rfl⟩, rfl⟩ | ⟨_, ⟨t, rfl⟩, rfl⟩ <;> exact abs_indicator_one_le' _ x

theorem isVCClass_range_censUncSet : IsVCClass (range censUncSet) :=
  ((isVCClass_Iic (α := ℝ)).prod (isVCClass_singleton ({true} : Set Bool))).mono (by
    rintro _ ⟨t, rfl⟩
    exact ⟨Iic t, ⟨t, rfl⟩, {true}, rfl, rfl⟩)

theorem isVCClass_range_censRiskSet : IsVCClass (range censRiskSet) := by
  have hc : IsVCClass (range (Ici : ℝ → Set ℝ)) := isVCClass_of_isChain (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    · exact Or.inr (Ici_subset_Ici.2 h)
    · exact Or.inl (Ici_subset_Ici.2 h))
  exact (hc.prod (isVCClass_singleton (univ : Set Bool))).mono (by
    rintro _ ⟨t, rfl⟩
    exact ⟨Ici t, ⟨t, rfl⟩, univ, rfl, rfl⟩)

/-- Pointwise measurability of `{1{z ≤ t, δ = 1}}`: rational `t`, approached from the right. -/
theorem isPointwiseMeasurable_censUncClass : IsPointwiseMeasurable censUncClass := by
  refine ⟨fun f hf => measurable_of_mem_censClass (Or.inl hf),
    (fun t => (censUncSet t).indicator 1) '' range ((↑) : ℚ → ℝ), ?_,
    (countable_range _).image _, ?_⟩
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨_, ⟨q, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have : ∀ m : ℕ, ∃ r : ℚ, t < r ∧ (r : ℝ) < t + 1 / (m + 1) := fun m =>
      exists_rat_btwn (lt_add_of_pos_right t (by positivity))
    choose q hq using this
    have hqt : Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add t)
        (fun m => (hq m).1.le) (fun m => (hq m).2.le)
    refine ⟨fun m => (censUncSet (q m)).indicator 1, fun m => ⟨_, ⟨q m, rfl⟩, rfl⟩,
      fun x => ?_⟩
    simp only [indicator_censUncSet]
    by_cases hx : x.1 ≤ t
    · refine tendsto_const_nhds.congr fun m => ?_
      simp [hx, hx.trans (hq m).1.le]
    · push Not at hx
      refine tendsto_const_nhds.congr' ((hqt.eventually (gt_mem_nhds hx)).mono fun m hm => ?_)
      simp [not_le.2 hx, not_le.2 hm]

/-- Pointwise measurability of `{1{z ≥ t}}`: rational `t`, approached from the left. -/
theorem isPointwiseMeasurable_censRiskClass : IsPointwiseMeasurable censRiskClass := by
  refine ⟨fun f hf => measurable_of_mem_censClass (Or.inr hf),
    (fun t => (censRiskSet t).indicator 1) '' range ((↑) : ℚ → ℝ), ?_,
    (countable_range _).image _, ?_⟩
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨_, ⟨q, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have : ∀ m : ℕ, ∃ r : ℚ, t - 1 / (m + 1) < r ∧ (r : ℝ) < t := fun m =>
      exists_rat_btwn (sub_lt_self t (by positivity))
    choose q hq using this
    have hqt : Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub t)
        tendsto_const_nhds (fun m => (hq m).1.le) (fun m => (hq m).2.le)
    refine ⟨fun m => (censRiskSet (q m)).indicator 1, fun m => ⟨_, ⟨q m, rfl⟩, rfl⟩,
      fun x => ?_⟩
    simp only [indicator_censRiskSet]
    by_cases hx : t ≤ x.1
    · refine tendsto_const_nhds.congr fun m => ?_
      simp [hx, (hq m).2.le.trans hx]
    · push Not at hx
      refine tendsto_const_nhds.congr' ((hqt.eventually (lt_mem_nhds hx)).mono fun m hm => ?_)
      simp [not_le.2 hx, not_le.2 hm]

variable (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P]

/-- **`{1{z ≤ t, δ = 1}} ∪ {1{z ≥ t}}` is `P`-Donsker** (`L₂(P)` form), for every law `P` of
`(Z, Δ)`: each part is the class of indicators of a VC class (a product of a chain of
half-lines with a fixed set), pointwise measurable, with envelope `1` (Theorem 2.5.2 with the
`P F² < ∞` case of Theorem 2.6.8, `isDonskerL2_of_vc`), and unions of Donsker classes are
Donsker (`IsDonskerL2.union`). -/
theorem isDonskerL2_censClass : IsDonskerL2 P censClass := by
  have hm : MemLp (fun _ : ℝ × Bool => (1 : ℝ)) 2 P := memLp_const 1
  have hU : IsDonskerL2 P censUncClass := by
    obtain ⟨𝓖, hsep⟩ := IsPointwiseMeasurable.exists_isPointwiseSeparable (P := P)
      isPointwiseMeasurable_censUncClass
      (fun f hf => abs_le_one_of_mem_censClass (Or.inl hf)) hm
    exact isDonskerL2_of_vc (isVCSubgraph_indicatorClass isVCClass_range_censUncSet)
      (fun f hf => measurable_of_mem_censClass (Or.inl hf)) measurable_const
      (fun f hf => abs_le_one_of_mem_censClass (Or.inl hf)) hm hsep
  have hR : IsDonskerL2 P censRiskClass := by
    obtain ⟨𝓖, hsep⟩ := IsPointwiseMeasurable.exists_isPointwiseSeparable (P := P)
      isPointwiseMeasurable_censRiskClass
      (fun f hf => abs_le_one_of_mem_censClass (Or.inr hf)) hm
    exact isDonskerL2_of_vc (isVCSubgraph_indicatorClass isVCClass_range_censRiskSet)
      (fun f hf => measurable_of_mem_censClass (Or.inr hf)) measurable_const
      (fun f hf => abs_le_one_of_mem_censClass (Or.inr hf)) hm hsep
  exact hU.union hR

/-! #### The pair `(H^{uc}, H̄)`, its empirical version and stopping -/

/-- Stopping at `τ`: `A ↦ A(· ∧ τ)`. -/
noncomputable def stopLInf (τ : ℝ) : LInf ℝ → LInf ℝ := lInfPrecomp fun t => min t τ

theorem stopLInf_apply (τ : ℝ) (A : LInf ℝ) (t : ℝ) : stopLInf τ A t = A (min t τ) := rfl

/-- The subdistribution function of the uncensored observations, `H^{uc}(t) = P(Z ≤ t, Δ = 1)`. -/
noncomputable def censSubdist (P : Measure (ℝ × Bool)) : LInf ℝ :=
  linfOfFun fun t => P.real (censUncSet t)

/-- The at-risk function `H̄(t) = P(Z ≥ t)`. -/
noncomputable def censAtRisk (P : Measure (ℝ × Bool)) : LInf ℝ :=
  linfOfFun fun t => P.real (censRiskSet t)

/-- The population pair `(H^{uc}, H̄)` stopped at `τ`. -/
noncomputable def censPair (P : Measure (ℝ × Bool)) (τ : ℝ) : LInf ℝ × LInf ℝ :=
  (stopLInf τ (censSubdist P), stopLInf τ (censAtRisk P))

/-- The empirical pair `(H_n^{uc}, H̄_n)` of the first `n` observations `(Z_i, Δ_i) = ω i`,
stopped at `τ` (`empSubdistLInf`, `empAtRiskLInf`, with `d_i = 1` for `Δ_i = 1`). -/
noncomputable def censEmpPair (τ : ℝ) (n : ℕ) (ω : ℕ → ℝ × Bool) : LInf ℝ × LInf ℝ :=
  (stopLInf τ (empSubdistLInf (fun i : Fin n => (ω i).1) fun i => if (ω i).2 then 1 else 0),
    stopLInf τ (empAtRiskLInf fun i : Fin n => (ω i).1))

/-- The reindexing `ℓ^∞(censClass) → ℓ^∞(ℝ)²`, `z ↦ (t ↦ z(1{z ≤ t ∧ τ, δ = 1}),
t ↦ z(1{z ≥ t ∧ τ}))`. -/
noncomputable def censReindex (τ : ℝ) (z : LInf censClass) : LInf ℝ × LInf ℝ :=
  (lInfPrecomp (fun t => censUncFn (min t τ)) z, lInfPrecomp (fun t => censRiskFn (min t τ)) z)

theorem continuous_censReindex (τ : ℝ) : Continuous (censReindex τ) :=
  (continuous_lInfPrecomp _).prodMk (continuous_lInfPrecomp _)

theorem coe_censSubdist (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P] :
    ⇑(censSubdist P) = fun t => P.real (censUncSet t) :=
  funext (linfOfFun_apply (M := 1) fun t => by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

theorem coe_censAtRisk (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P] :
    ⇑(censAtRisk P) = fun t => P.real (censRiskSet t) :=
  funext (linfOfFun_apply (M := 1) fun t => by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

theorem censUncSet_mono {s t : ℝ} (h : s ≤ t) : censUncSet s ⊆ censUncSet t :=
  prod_mono (Iic_subset_Iic.2 h) subset_rfl

theorem censRiskSet_anti {s t : ℝ} (h : s ≤ t) : censRiskSet t ⊆ censRiskSet s :=
  prod_mono (Ici_subset_Ici.2 h) subset_rfl

/-- The empirical process at the reindexed class is `√n` times the centered empirical pair. -/
theorem censReindex_empProcLInfOf (hB : IsPointwiseCenteredBounded P censClass) (τ : ℝ) (n : ℕ)
    (ω : ℕ → ℝ × Bool) :
    censReindex τ (empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) =
      Real.sqrt n • (censEmpPair τ n ω - censPair P τ) := by
  classical
  refine Prod.ext (lp.ext (funext fun t => ?_)) (lp.ext (funext fun t => ?_))
  · simp only [censReindex, lInfPrecomp_apply, empProcLInfOf_apply, Prod.smul_fst,
      Prod.fst_sub, censEmpPair, censPair, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, stopLInf_apply, coe_empSubdistLInf, coe_censSubdist P]
    rw [empProc_eq_sqrt_mul, coe_censUncFn, integral_indicator_one (measurableSet_censUncSet _)]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [indicator_censUncSet]
    simp only [canonSample]
    by_cases h1 : (ω i).1 ≤ min t τ <;> by_cases h2 : (ω i).2 = true <;> simp [h1, h2]
  · simp only [censReindex, lInfPrecomp_apply, empProcLInfOf_apply, Prod.smul_snd,
      Prod.snd_sub, censEmpPair, censPair, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, stopLInf_apply, coe_empAtRiskLInf, coe_censAtRisk P]
    rw [empProc_eq_sqrt_mul, coe_censRiskFn, integral_indicator_one (measurableSet_censRiskSet _)]
    congr 3
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [indicator_censRiskSet]
    rfl

/-! #### Regulated paths -/

theorem mem_regLInf_of_monotone {A : LInf ℝ} (h : Monotone ⇑A) : A ∈ regLInf :=
  BoundedVariationOn.isRegulated ((h.monotoneOn univ).boundedVariationOn (C := ‖A‖)
    fun x _ => abs_apply_le_norm A x)

theorem mem_regLInf_of_antitone {A : LInf ℝ} (h : Antitone ⇑A) : A ∈ regLInf :=
  BoundedVariationOn.isRegulated (boundedVariationOn_of_antitone h (abs_apply_le_norm A))

theorem monotone_stopLInf {A : LInf ℝ} (h : Monotone ⇑A) (τ : ℝ) :
    Monotone ⇑(stopLInf τ A) := fun _ _ hab => h (min_le_min_right τ hab)

theorem antitone_stopLInf {A : LInf ℝ} (h : Antitone ⇑A) (τ : ℝ) :
    Antitone ⇑(stopLInf τ A) := fun _ _ hab => h (min_le_min_right τ hab)

theorem monotone_censSubdist : Monotone ⇑(censSubdist P) := by
  rw [coe_censSubdist]; exact fun _ _ hab => measureReal_mono (censUncSet_mono hab)

theorem antitone_censAtRisk : Antitone ⇑(censAtRisk P) := by
  rw [coe_censAtRisk]; exact fun _ _ hab => measureReal_mono (censRiskSet_anti hab)

theorem monotone_empSubdistLInf {n : ℕ} (Z : Fin n → ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Monotone ⇑(empSubdistLInf Z d) := by
  rw [coe_empSubdistLInf]
  refine fun a b hab => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (by positivity)
  by_cases ha : Z i ≤ a
  · simp [ha, ha.trans hab]
  · by_cases hb : Z i ≤ b <;> simp [ha, hb, hd i]

theorem empSubdistLInf_mem_Icc {n : ℕ} (Z : Fin n → ℝ) {d : Fin n → ℝ}
    (hd : ∀ i, d i ∈ Icc (0 : ℝ) 1) (t : ℝ) : empSubdistLInf Z d t ∈ Icc (0 : ℝ) 1 := by
  rw [coe_empSubdistLInf]
  have h1 : ∀ i, (if Z i ≤ t then d i else 0) ∈ Icc (0 : ℝ) 1 := fun i => by
    split_ifs
    · exact hd i
    · exact ⟨le_rfl, zero_le_one⟩
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (h1 i).1), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hle : ∑ i, (if Z i ≤ t then d i else 0) ≤ n := by
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h1 i).2
      _ = n := by simp
  rw [inv_mul_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), mul_one]
  exact hle

theorem antitone_empAtRiskLInf {n : ℕ} (Z : Fin n → ℝ) : Antitone ⇑(empAtRiskLInf Z) := by
  classical
  rw [coe_empAtRiskLInf]
  refine fun a b hab => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hab.trans hi.2⟩

theorem censIndicator_mem_Icc (b : Bool) : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp

theorem censEmpPair_mem (τ : ℝ) (n : ℕ) (ω : ℕ → ℝ × Bool) :
    censEmpPair τ n ω ∈ (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ)) :=
  ⟨mem_regLInf_of_monotone (monotone_stopLInf (monotone_empSubdistLInf _
      fun _ => (censIndicator_mem_Icc _).1) τ),
    mem_regLInf_of_antitone (antitone_stopLInf (antitone_empAtRiskLInf _) τ)⟩

theorem censPair_mem (τ : ℝ) :
    censPair P τ ∈ (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ)) :=
  ⟨mem_regLInf_of_monotone (monotone_stopLInf (monotone_censSubdist P) τ),
    mem_regLInf_of_antitone (antitone_stopLInf (antitone_censAtRisk P) τ)⟩

/-- **The empirical central limit theorem for `(H_n^{uc}, H̄_n)`** (the input of
Examples 3.10.20 and 3.10.33, p. 530 and p. 540): for i.i.d. observations `(Z_i, Δ_i)` with any
law `P` on `ℝ × {0, 1}` (the canonical sample under `canonLaw P`) and any `τ`,
`√n((H_n^{uc}, H̄_n) − (H^{uc}, H̄))`, stopped at `τ`, converges weakly in `ℓ^∞(ℝ) × ℓ^∞(ℝ)`
to `L = ν ∘ Ψ⁻¹`, where `ν` is the limit of the empirical process in `ℓ^∞(censClass)` (a tight
Borel law with centered Gaussian marginals of covariance `cov(f(Z, Δ), g(Z, Δ))`, i.e. the
`P`-Brownian bridge) and `Ψ = censReindex τ`. `L` is a tight Borel probability measure
concentrated on the closed set of pairs of bounded regulated functions. Any Borel σ-field on the
product is allowed. -/
theorem weakConv_censEmpPair [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (τ : ℝ) :
    ∃ ν : Measure (LInf censClass), IsProbabilityMeasure ν ∧
      (∀ k (φ : Fin k → censClass) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
          (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : ℝ × Bool → ℝ)))) ∧
      IsProbabilityMeasure (ν.map (censReindex τ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν.map (censReindex τ) K) ∧
      (∀ᵐ x ∂(ν.map (censReindex τ)),
        x ∈ (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ)) atTop
        (ν.map (censReindex τ)) := by
  have hGi : Integrable (fun _ : ℝ × Bool => (1 : ℝ)) P := integrable_const 1
  have hG : ∀ f ∈ censClass, ∀ z, |f z| ≤ (fun _ : ℝ × Bool => (1 : ℝ)) z :=
    fun f hf => abs_le_one_of_mem_censClass hf
  obtain ⟨ν, hν, htight, hw, hmarg⟩ := (isDonskerL2_censClass P).exists_weakConv
    (fun f hf => measurable_of_mem_censClass hf) hGi hG
  have hB := isPointwiseCenteredBounded_of_envelope hGi hG
  have hΨ := continuous_censReindex τ
  have hconv : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ)) atTop
      (ν.map (censReindex τ)) := by
    have h := hw.map hΨ
    have heq : (fun (n : ℕ) (ω : ℕ → ℝ × Bool) =>
        censReindex τ (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω))) =
        fun (n : ℕ) ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ) := by
      funext n ω
      rw [← censReindex_empProcLInfOf P hB]
      congr 1
    rwa [heq] at h
  have hL : IsProbabilityMeasure (ν.map (censReindex τ)) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 hν
  have hC : IsClosed ((regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))) :=
    isClosed_regLInf.prod isClosed_regLInf
  have hS1 : ν.map (censReindex τ) ((regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))) = 1 := by
    refine le_antisymm prob_le_one ?_
    have h := hconv.limsup_measure_le_of_isClosed hC
    have e : ∀ n : ℕ, (canonLaw P) {ω | Real.sqrt n • (censEmpPair τ n ω - censPair P τ) ∈
        (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))} = 1 := fun n => by
      have : {ω | Real.sqrt n • (censEmpPair τ n ω - censPair P τ) ∈
          (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))} = univ := by
        refine eq_univ_of_forall fun ω => ?_
        obtain ⟨h1, h2⟩ := censEmpPair_mem τ n ω
        obtain ⟨h1', h2'⟩ := censPair_mem P τ
        exact ⟨regLInf.smul_mem _ (regLInf.sub_mem h1 h1'),
          regLInf.smul_mem _ (regLInf.sub_mem h2 h2')⟩
      rw [this, measure_univ]
    simp only [e, limsup_const] at h
    exact h
  refine ⟨ν, hν, hmarg, hL, isTight_map_of_continuous htight hΨ, ?_, hconv⟩
  rw [ae_iff, ← compl_def, prob_compl_eq_one_sub hC.measurableSet, hS1, tsub_self]

/-! #### The at-risk function at the point -/

/-- `H̄(t) = P(Z ≥ t)` is left-continuous. -/
theorem tendsto_censAtRisk_nhdsLT (s : ℝ) :
    Tendsto (fun u => P.real (censRiskSet u)) (𝓝[<] s) (𝓝 (P.real (censRiskSet s))) := by
  have hanti : Antitone fun u => P.real (censRiskSet u) :=
    fun _ _ hab => measureReal_mono (censRiskSet_anti hab)
  have h1 := hanti.tendsto_nhdsLT s
  set u : ℕ → ℝ := fun m => s - 1 / (m + 1) with hu_def
  have hu0 : Tendsto u atTop (𝓝 s) := by
    rw [hu_def]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub s
  have hu : Tendsto u atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hu0, Eventually.of_forall fun m =>
      sub_lt_self s (show 0 < 1 / ((m : ℝ) + 1) by positivity)⟩
  have h2 : Tendsto (fun m => P.real (censRiskSet (u m))) atTop
      (𝓝 (P.real (censRiskSet s))) := by
    have hm : Antitone fun m => censRiskSet (u m) := fun a b hab => censRiskSet_anti (by
      simp only [hu_def]
      gcongr)
    have h := tendsto_measure_iInter_atTop (μ := P)
      (fun m => (measurableSet_censRiskSet (u m)).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
    have e : (⋂ m, censRiskSet (u m)) = censRiskSet s := by
      ext x
      simp only [mem_iInter, censRiskSet, mem_prod, mem_Ici, mem_univ, and_true]
      constructor
      · intro h
        by_contra hx
        push Not at hx
        obtain ⟨m, hm⟩ := (hu0.eventually (lt_mem_nhds hx)).exists
        exact absurd (h m) (not_le.2 hm)
      · intro h m
        exact (sub_le_self s (by positivity)).trans h
    rw [e] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  rwa [tendsto_nhds_unique (h1.comp hu) h2] at h1

theorem stopLInf_censAtRisk_apply (τ t : ℝ) :
    stopLInf τ (censAtRisk P) t = P.real (censRiskSet (min t τ)) := by
  rw [stopLInf_apply, coe_censAtRisk]

/-- The stopped at-risk function is left-continuous. -/
theorem tendsto_stopLInf_censAtRisk_nhdsLT (τ x : ℝ) :
    Tendsto (⇑(stopLInf τ (censAtRisk P))) (𝓝[<] x) (𝓝 (stopLInf τ (censAtRisk P) x)) := by
  have hc : ⇑(stopLInf τ (censAtRisk P)) = fun t => P.real (censRiskSet (min t τ)) :=
    funext (stopLInf_censAtRisk_apply P τ)
  rw [hc]
  by_cases hx : x ≤ τ
  · simp only [min_eq_left hx]
    refine (tendsto_censAtRisk_nhdsLT P x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < x)
    rw [min_eq_left (ht.le.trans hx)]
  · push Not at hx
    simp only [min_eq_right hx.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hx)] with t ht
    rw [min_eq_right ht.le]

theorem le_stopLInf_censAtRisk (τ x : ℝ) :
    P.real (censRiskSet τ) ≤ stopLInf τ (censAtRisk P) x := by
  rw [stopLInf_censAtRisk_apply]
  exact measureReal_mono (censRiskSet_anti (min_le_right x τ))

/-- For every law `P`, `H̄(τ) = P(Z ≥ τ) > 0` for some `τ` (the sets `{Z ≥ −k}` exhaust the
space). -/
theorem exists_pos_censRiskSet : ∃ τ : ℝ, 0 < P.real (censRiskSet τ) := by
  by_contra h
  push Not at h
  have h0 : ∀ k : ℕ, P (censRiskSet (-(k : ℝ))) = 0 := fun k =>
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1
      (le_antisymm (h _) measureReal_nonneg)
  have hU : (⋃ k : ℕ, censRiskSet (-(k : ℝ))) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (-x.1)
    exact ⟨k, ⟨by simp only [mem_Ici]; linarith, mem_univ _⟩⟩
  have := measure_iUnion_null h0
  rw [hU, measure_univ] at this
  exact one_ne_zero this

variable {P} {τ : ℝ}

theorem censPair_hB (x : ℝ) : P.real (censRiskSet τ) ≤ |(censPair P τ).2 x| :=
  (le_stopLInf_censAtRisk P τ x).trans (le_abs_self _)

theorem censPair_hBi (hτ : 0 < P.real (censRiskSet τ)) :
    BoundedVariationOn (fun x => ((censPair P τ).2 x)⁻¹) univ := by
  have hpos : ∀ x, 0 < (censPair P τ).2 x := fun x => hτ.trans_le (le_stopLInf_censAtRisk P τ x)
  refine MonotoneOn.boundedVariationOn (C := (P.real (censRiskSet τ))⁻¹)
    (fun a _ b _ hab => inv_anti₀ (hpos b)
      (antitone_stopLInf (antitone_censAtRisk P) τ hab)) fun x _ => ?_
  rw [abs_inv, abs_of_pos (hpos x)]
  exact inv_anti₀ hτ (le_stopLInf_censAtRisk P τ x)

theorem censPair_hBc (hτ : 0 < P.real (censRiskSet τ)) (x : ℝ) :
    sideLim (!true) (fun x => ((censPair P τ).2 x)⁻¹) x = ((censPair P τ).2 x)⁻¹ := by
  rw [Bool.not_true, sideLim_false]
  exact leftLim_eq_of_tendsto ((tendsto_stopLInf_censAtRisk_nhdsLT P τ x).inv₀
    (hτ.trans_le (le_stopLInf_censAtRisk P τ x)).ne')

theorem censEmpPair_mem_nelsonAalenDom (n : ℕ) (ω : ℕ → ℝ × Bool) :
    censEmpPair τ n ω ∈ nelsonAalenDom 1 := by
  have hmono := monotone_stopLInf (monotone_empSubdistLInf (fun i : Fin n => (ω i).1)
    fun i => (censIndicator_mem_Icc (ω i).2).1) τ
  refine ⟨?_, (antitone_stopLInf (antitone_empAtRiskLInf _) τ).measurable⟩
  have h := eVariationOn_univ_le_of_monotone hmono
    (fun t => (empSubdistLInf_mem_Icc _ (fun i => censIndicator_mem_Icc _) _).1)
    (fun t => (empSubdistLInf_mem_Icc _ (fun i => censIndicator_mem_Icc _) _).2)
  exact h.trans_eq (by rw [sub_zero])

/-- A pair `(A, B)` with `A` nondecreasing with values in `[0, 1]` and `B` measurable with
`|B| ≥ c > 0` lies in the Kaplan–Meier domain `kaplanMeierDom 1 (4/c)`: `∫ |dΛ(A, B)| ≤ 4/c`
(`eVariationOn_stieltjesInt_Iic_le`). -/
theorem mem_kaplanMeierDom_of {p : LInf ℝ × LInf ℝ} (hA : Monotone ⇑p.1)
    (hA0 : ∀ t, 0 ≤ p.1 t) (hA1 : ∀ t, p.1 t ≤ 1) (hBm : Measurable ⇑p.2) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x, c ≤ |p.2 x|) : p ∈ kaplanMeierDom 1 (4 * c⁻¹) := by
  have hTV : eVariationOn (⇑p.1) univ ≤ ENNReal.ofReal 1 := by
    simpa using eVariationOn_univ_le_of_monotone hA hA0 hA1
  have hBV : BoundedVariationOn (⇑p.1) univ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTV
  refine ⟨⟨hTV, hBm⟩, ?_⟩
  show eVariationOn (⇑(-nelsonAalenMap p)) univ ≤ ENNReal.ofReal (4 * c⁻¹)
  rw [FunLike.coe_neg, eVariationOn_neg, coe_nelsonAalenMap_of_inv hc hB]
  refine (eVariationOn_stieltjesInt_Iic_le hBV hBm.inv
    (f := fun x => (p.2 x)⁻¹) (c := c⁻¹) fun x => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [abs_inv]; exact inv_anti₀ hc (hB x)
  · have h1 : (eVariationOn (⇑p.1) univ).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one hTV
    have h2 : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
    nlinarith

/-- **Example 3.10.20 (Nelson–Aalen), end to end**: for i.i.d. censored observations `(Z_i, Δ_i)`
with law `P` and a `τ` with `H̄(τ) = P(Z ≥ τ) > 0`, the Nelson–Aalen estimator
`Λ̂_n = Λ(H_n^{uc}, H̄_n)` of the pair stopped at `τ` satisfies
`√n(Λ̂_n − Λ) ⇝ Λ'_{(H^{uc}, H̄)}(Z)` in `ℓ^∞(ℝ)`, where `Z ∼ L` is the limit of
`√n((H_n^{uc}, H̄_n) − (H^{uc}, H̄))` of `weakConv_censEmpPair` (also returned, with its
tightness, its regulated paths and its identification as the image of the `P`-Brownian bridge).
No hypothesis on `P` beyond `H̄(τ) > 0` is needed. This is weaker than the book's `H(τ) < 1`
for the distribution function `H` of `Z` (`P(Z > τ) > 0` implies `P(Z ≥ τ) > 0`), and some `τ`
always satisfies it (`exists_pos_censRiskSet`). -/
theorem weakConv_nelsonAalen_censored [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P]
    (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ),
      (∃ ν : Measure (LInf censClass), IsProbabilityMeasure ν ∧
        (∀ k (φ : Fin k → censClass) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : ℝ × Bool → ℝ)))) ∧
        L = ν.map (censReindex τ)) ∧
      IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      (∀ᵐ x ∂L, x ∈ (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (nelsonAalenMap (censEmpPair τ n ω) - nelsonAalenMap (censPair P τ))) atTop
        (L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2)) := by
  obtain ⟨ν, hν, hmarg, hL, htight, hpath, hconv⟩ := weakConv_censEmpPair P τ
  set L := ν.map (censReindex τ)
  obtain ⟨X₀, hX₀m, hX₀D, hae, hsep, hmap⟩ :=
    exists_rep_of_tight htight (isClosed_regLInf.prod isClosed_regLInf) hpath
  refine ⟨L, ⟨ν, hν, hmarg, rfl⟩, hL, htight, hpath, hconv, ?_⟩
  have h := weakConv_nelsonAalen (lc := true) (A := (censPair P τ).1) (B := (censPair P τ).2)
    hτ censPair_hB (censPair_hBi hτ) (censPair_hBc hτ) (M := 1)
    (μ := fun _ : ℕ => canonLaw P) tendsto_sqrt_natCast_atTop_atTop (X := censEmpPair τ)
    (Eventually.of_forall fun n ω => censEmpPair_mem_nelsonAalenDom n ω) (μ₀ := L) hX₀m
    (fun x => by rw [stepClosure_eq_regLInf]; exact hX₀D x) hsep (by rw [hmap]; exact hconv)
  have e : L.map (fun x => nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 (X₀ x)) =
      L.map (nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2) :=
    Measure.map_congr (hae.mono fun x hx => by simp only [hx, id_eq])
  rw [← e]
  exact h

/-- **Example 3.10.33 (Kaplan–Meier), end to end**: under the hypotheses of
`weakConv_nelsonAalen_censored`, the Kaplan–Meier estimator `φ(−Λ̂_n)` of the pair stopped at
`τ` satisfies `√n(φ(−Λ̂_n) − φ(−Λ)) ⇝ φ'_{−Λ}(−Λ'(Z))` in `ℓ^∞(ℝ)`, `Z ∼ L`. The book's
hypothesis that `Λ̂_n` be of uniformly bounded variation with probability tending to one is
proved here (with bound `8/H̄(τ)`): `H̄_n ≥ H̄(τ)/2` on `(−∞, τ]` outside events of outer
probability tending to zero, by the consistency that follows from the weak convergence of the
input (`tendsto_measure_le_norm_sub_of_weakConv`). -/
theorem weakConv_kaplanMeier_censored [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P]
    (hτ : 0 < P.real (censRiskSet τ)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ),
      (∃ ν : Measure (LInf censClass), IsProbabilityMeasure ν ∧
        (∀ k (φ : Fin k → censClass) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : ℝ × Bool → ℝ)))) ∧
        L = ν.map (censReindex τ)) ∧
      IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      (∀ᵐ x ∂L, x ∈ (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n • (censEmpPair τ n ω - censPair P τ)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => Real.sqrt n •
          (kaplanMeierMap (censEmpPair τ n ω) - kaplanMeierMap (censPair P τ))) atTop
        (L.map fun h => prodIntDeriv (-nelsonAalenMap (censPair P τ))
          (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h)) := by
  obtain ⟨ν, hν, hmarg, hL, htight, hpath, hconv⟩ := weakConv_censEmpPair P τ
  set L := ν.map (censReindex τ)
  obtain ⟨X₀, hX₀m, hX₀D, hae, hsep, hmap⟩ :=
    exists_rep_of_tight htight (isClosed_regLInf.prod isClosed_regLInf) hpath
  refine ⟨L, ⟨ν, hν, hmarg, rfl⟩, hL, htight, hpath, hconv, ?_⟩
  set δ := P.real (censRiskSet τ) with hδ
  have hδ2 : 0 < δ / 2 := by positivity
  have hθ : censPair P τ ∈ kaplanMeierDom 1 (4 * (δ / 2)⁻¹) :=
    mem_kaplanMeierDom_of (monotone_stopLInf (monotone_censSubdist P) τ)
      (fun t => by rw [censPair, stopLInf_apply, coe_censSubdist]; exact measureReal_nonneg)
      (fun t => by rw [censPair, stopLInf_apply, coe_censSubdist]; exact measureReal_le_one)
      (antitone_stopLInf (antitone_censAtRisk P) τ).measurable hδ2
      fun x => (half_le_self hτ.le).trans (censPair_hB x)
  have hcons := tendsto_measure_le_norm_sub_of_weakConv (μ := fun _ : ℕ => canonLaw P)
    tendsto_sqrt_natCast_atTop_atTop hconv hδ2
  have hX : Tendsto (fun n => canonLaw P {ω | censEmpPair τ n ω ∉ kaplanMeierDom 1
      (4 * (δ / 2)⁻¹)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcons
      (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
    by_contra hlt
    simp only [mem_ofPred_eq, not_le] at hlt
    have hA := monotone_stopLInf (monotone_empSubdistLInf (fun i : Fin n => (ω i).1)
      fun i => (censIndicator_mem_Icc (ω i).2).1) τ
    refine hω (mem_kaplanMeierDom_of hA
      (fun t => (empSubdistLInf_mem_Icc _ (fun i => censIndicator_mem_Icc _) _).1)
      (fun t => (empSubdistLInf_mem_Icc _ (fun i => censIndicator_mem_Icc _) _).2)
      (antitone_stopLInf (antitone_empAtRiskLInf _) τ).measurable hδ2 fun x => ?_)
    have h1 := abs_apply_sub_le (censEmpPair τ n ω).2 (censPair P τ).2 x
    have h2 : ‖(censEmpPair τ n ω).2 - (censPair P τ).2‖ ≤
        ‖censEmpPair τ n ω - censPair P τ‖ := norm_snd_le (censEmpPair τ n ω - censPair P τ)
    have h4 := le_stopLInf_censAtRisk P τ x
    have h5 : (censPair P τ).2 x = stopLInf τ (censAtRisk P) x := rfl
    rw [abs_le] at h1
    have h6 : δ / 2 ≤ (censEmpPair τ n ω).2 x := by linarith
    exact h6.trans (le_abs_self _)
  have h := weakConv_kaplanMeier (lc := true) (A := (censPair P τ).1) (B := (censPair P τ).2)
    hτ censPair_hB (censPair_hBi hτ) (censPair_hBc hτ) hθ
    (μ := fun _ : ℕ => canonLaw P) tendsto_sqrt_natCast_atTop_atTop (X := censEmpPair τ) hX
    (μ₀ := L) hX₀m (fun x => by rw [stepClosure_eq_regLInf]; exact hX₀D x) hsep
    (by rw [hmap]; exact hconv)
  have e : (L.map fun x => prodIntDeriv (-nelsonAalenMap (censPair P τ))
      (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 (X₀ x))) =
      L.map fun h => prodIntDeriv (-nelsonAalenMap (censPair P τ))
        (-nelsonAalenDeriv true (censPair P τ).1 (censPair P τ).2 h) :=
    Measure.map_congr (hae.mono fun x hx => by simp only [hx, id_eq])
  rw [← e]
  exact h

end Censored

/-! ### Half-spaces: the input of Example 3.10.35 -/

section HalfSpaces

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

/-- The affine functions `x ↦ ⟪v, x⟫ + c`, as a linear image of `E × ℝ`. -/
noncomputable def affineFunLin : (E × ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun q := fun x => ⟪q.1, x⟫ + q.2
  map_add' a b := by
    funext x
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, Pi.add_apply]
    ring
  map_smul' c a := by
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul,
      RingHom.id_apply, Pi.smul_apply]
    ring

/-- **The closed half-spaces of a finite-dimensional inner product space form a VC class**:
`H(v, r)` is the complement of `{x : 0 < ⟪v, x⟫ − r}`, the trace at level `0` of the subgraph of
a member of the finite-dimensional space of affine functions (Lemma 2.6.16, p. 212,
`isVCSubgraph_of_subset_finiteDimensional`; permanence under preimages and complements). -/
theorem isVCClass_range_trimHalfSpace :
    IsVCClass (range fun q : E × ℝ => trimHalfSpace q.1 q.2) := by
  set V := LinearMap.range (affineFunLin (E := E))
  have h := ((isVCSubgraph_of_subset_finiteDimensional V subset_rfl).preimage
    (fun x : E => (x, (0 : ℝ)))).compl
  refine h.mono ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨_, ⟨_, ⟨affineFunLin (q.1, -q.2), ⟨(q.1, -q.2), rfl⟩, rfl⟩, rfl⟩, ?_⟩
  ext x
  simp only [mem_compl_iff, mem_preimage, mem_subgraph, affineFunLin, LinearMap.coe_mk,
    AddHom.coe_mk, trimHalfSpace, mem_ofPred_eq, not_lt]
  constructor <;> intro h <;> linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- The class `{1_H : H a closed half-space}`, indexed by `S^{d−1} × ℝ`. -/
noncomputable def halfSpaceClass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (E → ℝ) :=
  range fun q : 𝕊 × ℝ => (trimHalfSpace (q.1 : E) q.2).indicator 1

/-- `1_{H(v, r)}` as a member of `halfSpaceClass`. -/
noncomputable def halfSpaceFn (q : 𝕊 × ℝ) : halfSpaceClass E := ⟨_, q, rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem coe_halfSpaceFn (q : 𝕊 × ℝ) :
    ((halfSpaceFn q : halfSpaceClass E) : E → ℝ) = (trimHalfSpace (q.1 : E) q.2).indicator 1 :=
  rfl

instance [Nontrivial E] : Nonempty (halfSpaceClass E) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨halfSpaceFn (⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩, 0)⟩

omit [FiniteDimensional ℝ E] in
theorem measurable_of_mem_halfSpaceClass {f : E → ℝ} (hf : f ∈ halfSpaceClass E) :
    Measurable f := by
  obtain ⟨q, rfl⟩ := hf
  exact measurable_one.indicator (isClosed_trimHalfSpace _ _).measurableSet

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_le_one_of_mem_halfSpaceClass {f : E → ℝ} (hf : f ∈ halfSpaceClass E) (x : E) :
    |f x| ≤ (fun _ => (1 : ℝ)) x := by
  obtain ⟨q, rfl⟩ := hf
  exact abs_indicator_one_le' _ x

omit [MeasurableSpace E] [BorelSpace E] in
theorem isVCSubgraph_halfSpaceClass : IsVCClass (subgraph '' halfSpaceClass E) :=
  (isVCSubgraph_indicatorClass isVCClass_range_trimHalfSpace).mono (by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨((q.1 : E), q.2), rfl⟩, rfl⟩)

/-- Pointwise measurability of the half-space indicators: directions in a countable dense subset
of the sphere and rational levels. For `H(v, r)`, take a rational `r_m ∈ (r, r + 1/(m + 1))` and
a direction `w_m` of the dense set with `‖w_m − v‖ < (r_m − r)/(m + 1)`; then
`1_{H(w_m, r_m)}(x) = 1_{H(v, r)}(x)` as soon as `m + 1 ≥ ‖x‖` (if `⟪v, x⟫ ≤ r`) or `m` is large
(if `⟪v, x⟫ > r`, by continuity). -/
theorem isPointwiseMeasurable_halfSpaceClass : IsPointwiseMeasurable (halfSpaceClass E) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense 𝕊
  refine ⟨fun f hf => measurable_of_mem_halfSpaceClass hf,
    (fun q : 𝕊 × ℝ => (trimHalfSpace (q.1 : E) q.2).indicator 1) ''
      (S ×ˢ range ((↑) : ℚ → ℝ)), ?_, (hSc.prod (countable_range _)).image _, ?_⟩
  · rintro _ ⟨q, -, rfl⟩; exact ⟨q, rfl⟩
  · rintro _ ⟨⟨v, r⟩, rfl⟩
    have hρ : ∀ m : ℕ, ∃ ρ : ℚ, r < ρ ∧ (ρ : ℝ) < r + 1 / (m + 1) := fun m =>
      exists_rat_btwn (lt_add_of_pos_right r (by positivity))
    choose ρ hρ using hρ
    have hw : ∀ m : ℕ, ∃ w ∈ S, dist w v < (ρ m - r) / (m + 1) := fun m => by
      obtain ⟨w, hw1, hw2⟩ := Metric.dense_iff.1 hSd v ((ρ m - r) / (m + 1))
        (div_pos (sub_pos.2 (hρ m).1) (by positivity))
      exact ⟨w, hw2, Metric.mem_ball.1 hw1⟩
    choose w hwS hwd using hw
    have hρt : Tendsto (fun m => (ρ m : ℝ)) atTop (𝓝 r) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add r)
        (fun m => (hρ m).1.le) (fun m => (hρ m).2.le)
    have hwt : Tendsto (fun m => ((w m : 𝕊) : E)) atTop (𝓝 (v : E)) := by
      have h1 : Tendsto w atTop (𝓝 v) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
          (fun m => (hwd m).le) ?_)
        have : Tendsto (fun m : ℕ => ((ρ m : ℝ) - r) * (1 / ((m : ℝ) + 1))) atTop
            (𝓝 ((r - r) * 0)) :=
          (hρt.sub_const r).mul tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_self, zero_mul] at this
        exact this.congr fun m => mul_one_div _ _
      exact (continuous_subtypeVal.tendsto v).comp h1
    refine ⟨fun m => (trimHalfSpace ((w m : 𝕊) : E) (ρ m)).indicator 1,
      fun m => ⟨(w m, (ρ m : ℝ)), ⟨hwS m, ρ m, rfl⟩, rfl⟩, fun x => ?_⟩
    simp only
    by_cases hx : ⟪(v : E), x⟫ ≤ r
    · obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M, fun m hm => ?_⟩)
      have hxv : x ∈ trimHalfSpace (v : E) r := hx
      have hxw : x ∈ trimHalfSpace ((w m : 𝕊) : E) (ρ m) := by
        show ⟪((w m : 𝕊) : E), x⟫ ≤ ρ m
        have h1 : ⟪((w m : 𝕊) : E), x⟫ = ⟪(v : E), x⟫ + ⟪((w m : 𝕊) : E) - v, x⟫ := by
          rw [inner_sub_left]; ring
        have h2 : ⟪((w m : 𝕊) : E) - v, x⟫ ≤ ‖((w m : 𝕊) : E) - v‖ * ‖x‖ :=
          real_inner_le_norm _ _
        have h3 : ‖((w m : 𝕊) : E) - v‖ ≤ ((ρ m : ℝ) - r) / (m + 1) := by
          rw [← dist_eq_norm]; exact (hwd m).le
        have h4 : ‖x‖ ≤ (m : ℝ) + 1 := by
          have : (M : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        have h5 : ((ρ m : ℝ) - r) / (m + 1) * ‖x‖ ≤ (ρ m : ℝ) - r := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h4 (sub_pos.2 (hρ m).1).le
        nlinarith [norm_nonneg x]
      dsimp only
      rw [indicator_of_mem hxw, indicator_of_mem hxv]
    · push Not at hx
      have hlim : Tendsto (fun m => ⟪((w m : 𝕊) : E), x⟫ - ρ m) atTop
          (𝓝 (⟪(v : E), x⟫ - r)) :=
        ((hwt.inner tendsto_const_nhds).sub hρt)
      refine tendsto_const_nhds.congr' ((hlim.eventually (lt_mem_nhds (sub_pos.2 hx))).mono
        fun m hm => ?_)
      have hxv : x ∉ trimHalfSpace (v : E) r := fun h => absurd (h : ⟪(v : E), x⟫ ≤ r)
        (not_le.2 hx)
      have hxw : x ∉ trimHalfSpace ((w m : 𝕊) : E) (ρ m) := fun h => by
        have : ⟪((w m : 𝕊) : E), x⟫ ≤ ρ m := h
        linarith
      dsimp only
      rw [indicator_of_notMem hxw, indicator_of_notMem hxv]

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- **The closed half-spaces are `P`-Donsker** (`L₂(P)` form) for every Borel probability
measure `P = μ` on `E`: VC (`isVCSubgraph_halfSpaceClass`), pointwise measurable, envelope `1`
(Theorem 2.5.2 with the `P F² < ∞` case of Theorem 2.6.8, `isDonskerL2_of_vc`). -/
theorem isDonskerL2_halfSpaceClass : IsDonskerL2 μ (halfSpaceClass E) := by
  have hm : MemLp (fun _ : E => (1 : ℝ)) 2 μ := memLp_const 1
  obtain ⟨𝓖, hsep⟩ := IsPointwiseMeasurable.exists_isPointwiseSeparable (P := μ)
    isPointwiseMeasurable_halfSpaceClass (fun f hf => abs_le_one_of_mem_halfSpaceClass hf) hm
  exact isDonskerL2_of_vc isVCSubgraph_halfSpaceClass
    (fun f hf => measurable_of_mem_halfSpaceClass hf) measurable_const
    (fun f hf => abs_le_one_of_mem_halfSpaceClass hf) hm hsep

/-- The empirical measure `ℙ_n` of the first `n` coordinates of `ω`, with the convention
`ℙ_0 = P`, so that it is always a probability measure. The value at `n = 0` plays no role,
since weak convergence is along `atTop`. -/
noncomputable def empMeasureOr (n : ℕ) (ω : ℕ → E) : Measure E :=
  if 0 < n then empiricalMeasure (fun i : Fin n => ω i) else μ

instance (n : ℕ) (ω : ℕ → E) : IsProbabilityMeasure (empMeasureOr μ n ω) := by
  unfold empMeasureOr
  split_ifs with hn
  · exact isProbabilityMeasure_empiricalMeasure _ hn
  · infer_instance

omit [FiniteDimensional ℝ E] in
/-- The empirical process on the half-spaces, reindexed by `S^{d−1} × ℝ`, is
`√n(ℙ_n − P)` as an element of `ℓ^∞(ℋ)`. -/
theorem lInfPrecomp_halfSpaceFn_empProcLInf {G : E → ℝ} (hGi : Integrable G μ)
    (hG : ∀ f ∈ halfSpaceClass E, ∀ z, |f z| ≤ G z) (n : ℕ) (ω : ℕ → E) :
    lInfPrecomp halfSpaceFn (empProcLInf μ hGi hG (fun i : Fin n => canonSample i ω)) =
      Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ) := by
  refine lp.ext (funext fun q => ?_)
  have hH : MeasurableSet (trimHalfSpace (q.1 : E) q.2) :=
    (isClosed_trimHalfSpace _ _).measurableSet
  simp only [lInfPrecomp_apply, empProcLInf_apply, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, coe_halfSpaceCdf, coe_halfSpaceFn]
  rw [empProc_eq_sqrt_mul, integral_indicator_one hH]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have e : (n : ℝ)⁻¹ * ∑ i : Fin n, (trimHalfSpace (q.1 : E) q.2).indicator (1 : E → ℝ)
      (canonSample i ω) = halfSpaceProb (empMeasureOr μ n ω) q := by
    have hP : empMeasureOr μ n ω = empiricalMeasure (fun i : Fin n => ω i) := by
      simp [empMeasureOr, hn]
    rw [halfSpaceProb, hP, ← integral_empiricalMeasure _
      (measurable_one.indicator hH), integral_indicator_one hH]
    rfl
  rw [e]
  rfl

end HalfSpaces

/-! #### The empirical central limit theorem on the half-spaces and Example 3.10.35 -/

section HalfSpaceCLT

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option hygiene false in
/-- The unit sphere `S^{d−1}` of `E`, as a type. -/
local notation "𝕊" => ↥(Metric.sphere (0 : E) (1 : ℝ))

variable {μ : Measure E} [IsProbabilityMeasure μ] {α ε : ℝ} {V : 𝕊 → 𝕊} {p : 𝕊 → ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- **`L₂(P)`-uniformly continuous paths lie in the tangent set of Lemma 3.10.34**: if
`|h(q) − h(q')| ≤ ε` whenever `‖1_{H(q)} − 1_{H(q')}‖_{P,2} < δ(ε)`, then `h ∈ trimTangent`. This
is the form of `TrimmingHyp.mem_trimTangent_of_rho` (where `ρ_P ≤ ‖·‖_{P,2}`) delivered by the
Donsker theorem (`ae_uniformContinuous_empProcLInf_limit`). -/
theorem TrimmingHyp.mem_trimTangent_of_l2 (H : TrimmingHyp μ α ε V p) {h : LInf (𝕊 × ℝ)}
    (hh : ∀ ε' : ℝ, 0 < ε' → ∃ δ : ℝ, 0 < δ ∧ ∀ q q' : 𝕊 × ℝ,
      eLpNorm ((trimHalfSpace (q.1 : E) q.2).indicator (1 : E → ℝ) -
        (trimHalfSpace (q'.1 : E) q'.2).indicator 1) 2 μ < ENNReal.ofReal δ →
      |h q - h q'| ≤ ε') :
    h ∈ trimTangent (trimRadius α (halfSpaceProb μ)) V := by
  show ∀ u, ContinuousAt (⇑h) (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)
  intro u
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro q hq
  set q₀ : 𝕊 × ℝ := (V u, trimLevel (trimRadius α (halfSpaceProb μ)) V u)
  have hs := H.tendsto_measure_symmDiff u hq
  have hl : Tendsto (fun n => eLpNorm ((trimHalfSpace ((q n).1 : E) (q n).2).indicator
      (1 : E → ℝ) - (trimHalfSpace (q₀.1 : E) q₀.2).indicator 1) 2 μ) atTop (𝓝 0) := by
    have e : ∀ n, eLpNorm ((trimHalfSpace ((q n).1 : E) (q n).2).indicator (1 : E → ℝ) -
        (trimHalfSpace (q₀.1 : E) q₀.2).indicator 1) 2 μ =
        μ (symmDiff (trimHalfSpace ((q n).1 : E) (q n).2) (trimHalfSpace (q₀.1 : E) q₀.2)) ^
          (1 / (2 : ℝ≥0∞).toReal) := fun n =>
      eLpNorm_indicator_sub_indicator (isClosed_trimHalfSpace _ _).measurableSet
        (isClosed_trimHalfSpace _ _).measurableSet two_ne_zero ENNReal.ofNat_ne_top μ
    simp_rw [e]
    have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0 |>.comp hs
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  obtain ⟨δ, hδ, hδh⟩ := hh (ε' / 2) (half_pos hε')
  obtain ⟨N, hN⟩ :=
    (hl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists_forall_of_atTop
  exact ⟨N, fun n hn => by
    rw [Real.dist_eq]; exact (hδh _ _ (hN n hn)).trans_lt (half_lt_self hε')⟩

variable (μ)

/-- **The empirical central limit theorem on the closed half-spaces** (the input of
Example 3.10.35, pp. 542–543): for i.i.d. observations with any Borel law `P = μ` on a
finite-dimensional inner product space (the canonical sample under `canonLaw μ`), with `ℙ_n` the
empirical measure, `√n(ℙ_n − P) ⇝ L = ν ∘ Ψ⁻¹` in `ℓ^∞(ℋ) = ℓ^∞(S^{d−1} × ℝ)`, where `ν` is the
limit of the empirical process in `ℓ^∞(halfSpaceClass)` (a tight Borel law with centered Gaussian
marginals of covariance `cov(1_H(X), 1_{H'}(X))`, i.e. the `P`-Brownian bridge `𝔾_P`) and
`Ψ = lInfPrecomp halfSpaceFn`. Almost all paths of `ν` are uniformly continuous for the
`L₂(P)` seminorm (Addendum 1.5.8, p. 36). -/
theorem weakConv_halfSpaceEmp [Nontrivial E] :
    ∃ ν : Measure (LInf (halfSpaceClass E)), IsProbabilityMeasure ν ∧
      (∀ k (φ : Fin k → halfSpaceClass E) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
          (empiricalCovMatrix (canonLaw μ) canonSample fun j => (φ j : E → ℝ)))) ∧
      (∀ᵐ z ∂ν, ∀ ε' : ℝ, 0 < ε' → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : halfSpaceClass E,
        eLpNorm ((s : E → ℝ) - (t : E → ℝ)) 2 μ < ENNReal.ofReal δ → |z s - z t| ≤ ε') ∧
      IsProbabilityMeasure (ν.map (lInfPrecomp halfSpaceFn)) ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (LInf (𝕊 × ℝ)), IsCompact K ∧
        ENNReal.ofReal (1 - η) ≤ ν.map (lInfPrecomp halfSpaceFn) K) ∧
      WeakConv (fun _ : ℕ => canonLaw μ)
        (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop
        (ν.map (lInfPrecomp halfSpaceFn)) := by
  have hGi : Integrable (fun _ : E => (1 : ℝ)) μ := integrable_const 1
  have hG : ∀ f ∈ halfSpaceClass E, ∀ z, |f z| ≤ (fun _ : E => (1 : ℝ)) z :=
    fun f hf => abs_le_one_of_mem_halfSpaceClass hf
  have hD := isDonskerL2_halfSpaceClass μ
  obtain ⟨ν, hν, htight, hw, hmarg⟩ :=
    hD.exists_weakConv (fun f hf => measurable_of_mem_halfSpaceClass hf) hGi hG
  have hΨ : Continuous (lInfPrecomp (halfSpaceFn (E := E))) := continuous_lInfPrecomp _
  -- paths
  have hmap := map_canonSample μ 0
  have hGi' : Integrable (fun _ : E => (1 : ℝ)) ((canonLaw μ).map (canonSample 0)) := by
    rw [hmap]; exact hGi
  have hw' : WeakConv (fun _ : ℕ => canonLaw μ) (fun n ω => empProcLInf
      ((canonLaw μ).map (canonSample 0)) hGi' hG (fun i : Fin n => canonSample i ω)) atTop ν := by
    have heq : (fun (n : ℕ) (ω : ℕ → E) => empProcLInf ((canonLaw μ).map (canonSample 0)) hGi'
        hG (fun i : Fin n => canonSample i ω)) =
        fun (n : ℕ) ω => empProcLInf μ hGi hG (fun i : Fin n => canonSample i ω) := by
      funext n ω
      ext f
      simp [hmap]
    rw [heq]; exact hw
  have huc := ae_uniformContinuous_empProcLInf_limit hGi' hG (by rw [hmap]; exact hD.1)
    (by rw [hmap]; exact hD.2.2) hw'
  rw [hmap] at huc
  refine ⟨ν, hν, hmarg, huc, (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 hν,
    isTight_map_of_continuous htight hΨ, ?_⟩
  have h := hw.map hΨ
  have heq : (fun (n : ℕ) (ω : ℕ → E) =>
      lInfPrecomp halfSpaceFn (empProcLInf μ hGi hG (fun i : Fin n => canonSample i ω))) =
      fun (n : ℕ) ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ) := by
    funext n ω
    exact lInfPrecomp_halfSpaceFn_empProcLInf μ hGi hG n ω
  rwa [heq] at h

omit [FiniteDimensional ℝ E] in
/-- The path property of `weakConv_halfSpaceEmp` gives paths in the tangent set: under
`TrimmingHyp`, almost every path of the limit `ν ∘ Ψ⁻¹` lies in `trimTangent`. -/
theorem ae_mem_trimTangent_of_halfSpaceEmp (H : TrimmingHyp μ α ε V p)
    {ν : Measure (LInf (halfSpaceClass E))}
    (huc : ∀ᵐ z ∂ν, ∀ ε' : ℝ, 0 < ε' → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : halfSpaceClass E,
      eLpNorm ((s : E → ℝ) - (t : E → ℝ)) 2 μ < ENNReal.ofReal δ → |z s - z t| ≤ ε') :
    ∀ᵐ h ∂(ν.map (lInfPrecomp halfSpaceFn)),
      h ∈ trimTangent (trimRadius α (halfSpaceProb μ)) V := by
  refine (ae_map_iff (continuous_lInfPrecomp _).aemeasurable ?_).2 ?_
  · exact (isClosed_trimTangent _ _).measurableSet
  refine huc.mono fun z hz => H.mem_trimTangent_of_l2 fun ε' hε' => ?_
  obtain ⟨δ, hδ, hδz⟩ := hz ε' hε'
  exact ⟨δ, hδ, fun q q' hqq' => hδz (halfSpaceFn q) (halfSpaceFn q') hqq'⟩

/-- **Example 3.10.35 (multivariate trimming), end to end** (vdV&W (2023), pp. 542–543): for
i.i.d. observations with law `P = μ` satisfying the hypotheses of Lemma 3.10.34
(`TrimmingHyp`), and `ℙ_n` the empirical measure, `√n(R_{ℙ_n} − R_P) ⇝ φ'_P(𝔾)` in
`ℓ^∞(S^{d−1})`, `𝔾 ∼ L` the limit of `√n(ℙ_n − P)` in `ℓ^∞(ℋ)` (`weakConv_halfSpaceEmp`), and
the linearization holds in outer probability. The weak convergence of the input, the tightness
of its limit and the path property, hypotheses of `weakConv_trimMap`, are discharged. -/
theorem weakConv_trimMap_empirical [Nontrivial E] (H : TrimmingHyp μ α ε V p) :
    ∃ L : Measure (LInf (𝕊 × ℝ)),
      (∃ ν : Measure (LInf (halfSpaceClass E)), IsProbabilityMeasure ν ∧
        (∀ k (φ : Fin k → halfSpaceClass E) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw μ) canonSample fun j => (φ j : E → ℝ)))) ∧
        L = ν.map (lInfPrecomp halfSpaceFn)) ∧
      IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (LInf (𝕊 × ℝ)), IsCompact K ∧
        ENNReal.ofReal (1 - η) ≤ L K) ∧
      (∀ᵐ h ∂L, h ∈ trimTangent (trimRadius α (halfSpaceProb μ)) V) ∧
      WeakConv (fun _ : ℕ => canonLaw μ)
        (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L ∧
      (∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => canonLaw μ {ω | η < ‖Real.sqrt n •
        (trimMap α (halfSpaceCdf (empMeasureOr μ n ω)) - trimMap α (halfSpaceCdf μ)) -
        trimDeriv (trimRadius α (halfSpaceProb μ)) V p
          (Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ))‖}) atTop
        (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw μ) (fun n ω => Real.sqrt n •
        (trimMap α (halfSpaceCdf (empMeasureOr μ n ω)) - trimMap α (halfSpaceCdf μ))) atTop
        (L.map (trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) := by
  obtain ⟨ν, hν, hmarg, huc, hL, htight, hconv⟩ := weakConv_halfSpaceEmp μ
  have hpath := ae_mem_trimTangent_of_halfSpaceEmp μ H huc
  refine ⟨_, ⟨ν, hν, hmarg, rfl⟩, hL, htight, hpath, hconv, ?_⟩
  exact weakConv_trimMap H tendsto_sqrt_natCast_atTop_atTop (fun n ω => inferInstance) hconv
    htight hpath

/-- **Example 3.10.35 (multivariate trimmed mean), end to end** (p. 543): under the hypotheses of
Lemma 3.10.34, for Lebesgue (Haar) measure `λ` and `ℙ_n` the empirical measure,
`√n(T(ℙ_n) − T(P)) ⇝ T'(φ'_P(𝔾))` in `E`, `𝔾 ∼ L` as in `weakConv_trimMap_empirical`, with
the linearization in outer probability (`weakConv_trimmedMean` with its inputs discharged). -/
theorem weakConv_trimmedMean_empirical [Nontrivial E] (lam : Measure E)
    [lam.IsAddHaarMeasure] (H : TrimmingHyp μ α ε V p) :
    ∃ L : Measure (LInf (𝕊 × ℝ)),
      (∃ ν : Measure (LInf (halfSpaceClass E)), IsProbabilityMeasure ν ∧
        (∀ k (φ : Fin k → halfSpaceClass E) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw μ) canonSample fun j => (φ j : E → ℝ)))) ∧
        L = ν.map (lInfPrecomp halfSpaceFn)) ∧
      IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ K : Set (LInf (𝕊 × ℝ)), IsCompact K ∧
        ENNReal.ofReal (1 - η) ≤ L K) ∧
      (∀ᵐ h ∂L, h ∈ trimTangent (trimRadius α (halfSpaceProb μ)) V) ∧
      WeakConv (fun _ : ℕ => canonLaw μ)
        (fun n ω => Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)) atTop L ∧
      (∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ => canonLaw μ {ω | η <
        ‖Real.sqrt n • (trimmedMean lam α (empMeasureOr μ n ω) - trimmedMean lam α μ) -
          trimMeanDeriv lam (trimMap α (halfSpaceCdf μ))
            (trimDeriv (trimRadius α (halfSpaceProb μ)) V p
              (Real.sqrt n • (halfSpaceCdf (empMeasureOr μ n ω) - halfSpaceCdf μ)))‖}) atTop
        (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw μ) (fun n ω => Real.sqrt n •
        (trimmedMean lam α (empMeasureOr μ n ω) - trimmedMean lam α μ)) atTop
        (L.map (trimMeanDeriv lam (trimMap α (halfSpaceCdf μ)) ∘
          trimDeriv (trimRadius α (halfSpaceProb μ)) V p)) := by
  obtain ⟨ν, hν, hmarg, huc, hL, htight, hconv⟩ := weakConv_halfSpaceEmp μ
  have hpath := ae_mem_trimTangent_of_halfSpaceEmp μ H huc
  refine ⟨_, ⟨ν, hν, hmarg, rfl⟩, hL, htight, hpath, hconv, ?_⟩
  exact weakConv_trimmedMean lam H tendsto_sqrt_natCast_atTop_atTop (fun n ω => inferInstance)
    hconv htight hpath

end HalfSpaceCLT

/-! ### Two samples: the input of Example 3.10.19 -/

section Wilcoxon

/-- The half-lines `(−∞, t]` together with `∅` (a chain). -/
def wilcoxonSets : Set (Set ℝ) := insert ∅ (range Iic)

/-- The class `{1{x ≤ t} : t ∈ ℝ} ∪ {0}`. -/
noncomputable def wilcoxonClass : Set (ℝ → ℝ) := indicatorClass wilcoxonSets

/-- `1{x ≤ t}` as a member of `wilcoxonClass`. -/
noncomputable def wilcoxonFn (t : ℝ) : wilcoxonClass :=
  ⟨(Iic t).indicator 1, ⟨Iic t, mem_insert_of_mem _ ⟨t, rfl⟩, rfl⟩⟩

/-- `0 = 1_∅` as a member of `wilcoxonClass`. -/
noncomputable def wilcoxonZero : wilcoxonClass :=
  ⟨(∅ : Set ℝ).indicator 1, ⟨∅, mem_insert _ _, rfl⟩⟩

@[simp] theorem coe_wilcoxonFn (t : ℝ) :
    ((wilcoxonFn t : wilcoxonClass) : ℝ → ℝ) = (Iic t).indicator 1 := rfl

@[simp] theorem coe_wilcoxonZero : ((wilcoxonZero : wilcoxonClass) : ℝ → ℝ) = 0 := by
  ext x
  simp [wilcoxonZero]

instance : Nonempty wilcoxonClass := ⟨wilcoxonZero⟩

theorem measurable_of_mem_wilcoxonClass {f : ℝ → ℝ} (hf : f ∈ wilcoxonClass) :
    Measurable f := by
  obtain ⟨C, hC, rfl⟩ := hf
  rcases hC with rfl | ⟨t, rfl⟩
  · exact measurable_one.indicator MeasurableSet.empty
  · exact measurable_one.indicator measurableSet_Iic

theorem abs_le_one_of_mem_wilcoxonClass {f : ℝ → ℝ} (hf : f ∈ wilcoxonClass) (x : ℝ) :
    |f x| ≤ (fun _ => (1 : ℝ)) x := by
  obtain ⟨C, -, rfl⟩ := hf
  exact abs_indicator_one_le' _ x

theorem isVCClass_wilcoxonSets : IsVCClass wilcoxonSets :=
  isVCClass_of_isChain (by
    rintro _ (rfl | ⟨a, rfl⟩) _ (rfl | ⟨b, rfl⟩) -
    · exact Or.inl subset_rfl
    · exact Or.inl (empty_subset _)
    · exact Or.inr (empty_subset _)
    · rcases le_total a b with h | h
      · exact Or.inl (Iic_subset_Iic.2 h)
      · exact Or.inr (Iic_subset_Iic.2 h))

theorem isPointwiseMeasurable_wilcoxonClass : IsPointwiseMeasurable wilcoxonClass := by
  refine ⟨fun f hf => measurable_of_mem_wilcoxonClass hf,
    (fun C : Set ℝ => C.indicator (1 : ℝ → ℝ)) '' insert ∅ (Iic '' range ((↑) : ℚ → ℝ)), ?_,
    (((countable_range _).image _).insert ∅).image _, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    refine ⟨C, ?_, rfl⟩
    rcases hC with rfl | ⟨_, ⟨q, rfl⟩, rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨q, rfl⟩
  · rintro _ ⟨C, hC, rfl⟩
    rcases hC with rfl | ⟨t, rfl⟩
    · exact ⟨fun _ => (∅ : Set ℝ).indicator 1, fun _ => ⟨∅, mem_insert _ _, rfl⟩,
        fun x => tendsto_const_nhds⟩
    have : ∀ m : ℕ, ∃ r : ℚ, t < r ∧ (r : ℝ) < t + 1 / (m + 1) := fun m =>
      exists_rat_btwn (lt_add_of_pos_right t (by positivity))
    choose q hq using this
    have hqt : Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add t)
        (fun m => (hq m).1.le) (fun m => (hq m).2.le)
    refine ⟨fun m => (Iic (q m : ℝ)).indicator 1,
      fun m => ⟨Iic (q m : ℝ), mem_insert_of_mem _ ⟨_, ⟨q m, rfl⟩, rfl⟩, rfl⟩, fun x => ?_⟩
    by_cases hx : x ≤ t
    · refine tendsto_const_nhds.congr fun m => ?_
      simp [indicator, hx, hx.trans (hq m).1.le]
    · push Not at hx
      refine tendsto_const_nhds.congr' ((hqt.eventually (gt_mem_nhds hx)).mono fun m hm => ?_)
      simp [indicator, not_le.2 hx, not_le.2 hm]

/-- **`{1{x ≤ t}} ∪ {0}` is `P`-Donsker** (`L₂(P)` form) for every law `P` on `ℝ` (the classical
Donsker theorem, through the VC route). -/
theorem isDonskerL2_wilcoxonClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P wilcoxonClass := by
  have hm : MemLp (fun _ : ℝ => (1 : ℝ)) 2 P := memLp_const 1
  obtain ⟨𝓖, hsep⟩ := IsPointwiseMeasurable.exists_isPointwiseSeparable (P := P)
    isPointwiseMeasurable_wilcoxonClass (fun f hf => abs_le_one_of_mem_wilcoxonClass hf) hm
  exact isDonskerL2_of_vc (𝓕 := wilcoxonClass)
    (isVCSubgraph_indicatorClass isVCClass_wilcoxonSets)
    (fun f hf => measurable_of_mem_wilcoxonClass hf) measurable_const
    (fun f hf => abs_le_one_of_mem_wilcoxonClass hf) hm hsep

/-- The Donsker limit for `wilcoxonClass`: `𝔾_n ⇝ ν` in `ℓ^∞(wilcoxonClass)`, `ν` tight with the
centered Gaussian marginals of the `P`-Brownian bridge. -/
theorem exists_weakConv_wilcoxonClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ hB : IsPointwiseCenteredBounded P wilcoxonClass, ∃ ν : Measure (LInf wilcoxonClass),
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf wilcoxonClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ k (φ : Fin k → wilcoxonClass) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
          (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : ℝ → ℝ)))) := by
  have hGi : Integrable (fun _ : ℝ => (1 : ℝ)) P := integrable_const 1
  have hG : ∀ f ∈ wilcoxonClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z :=
    fun f hf => abs_le_one_of_mem_wilcoxonClass hf
  obtain ⟨ν, hν, ht, hw, hmarg⟩ := (isDonskerL2_wilcoxonClass P).exists_weakConv
    (fun f hf => measurable_of_mem_wilcoxonClass hf) hGi hG
  exact ⟨isPointwiseCenteredBounded_of_envelope hGi hG, ν, hν, ht, hw, hmarg⟩

/-- The rate `√(mn/N)`, `N = m + n`. -/
noncomputable def wilcoxonRate (m n : ℕ) : ℝ := Real.sqrt ((m : ℝ) * n / (m + n))

/-- The pair `(𝔽_m, 𝔾_n)` of empirical distribution functions of the first `m` coordinates of
`ω.1` and the first `n` coordinates of `ω.2`. -/
noncomputable def wilcoxonEmpPair (m n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : LInf ℝ × LInf ℝ :=
  (empCdfLInf fun i : Fin m => ω.1 i, empCdfLInf fun j : Fin n => ω.2 j)

/-- `√(mn/(m + n)) → ∞` as `m, n → ∞`. -/
theorem tendsto_wilcoxonRate {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => wilcoxonRate (m k) (n k)) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop.2 fun B => ?_)
  have hm' : Tendsto (fun k => (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hn' : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hm'.eventually_ge_atTop (2 * |B| + 1), hn'.eventually_ge_atTop (2 * |B| + 1)]
    with k hk1 hk2
  have hB := le_abs_self B
  have ha := abs_nonneg B
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- `√s 𝔾_m(1{· ≤ t}) = √(ms) (𝔽_m(t) − F(t))`. -/
theorem sqrt_mul_empProc_Iic (P : Measure ℝ) [IsProbabilityMeasure P] {m : ℕ}
    (x : Fin m → ℝ) (s t : ℝ) :
    Real.sqrt s * empProc P ((Iic t).indicator 1) x =
      Real.sqrt (m * s) * (empCdfLInf x t - cdfLInf P t) := by
  rw [empProc, sqrt_mul_inv_sqrt_sum_sub_eq, empCdfLInf_apply, cdfLInf_apply,
    integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
  rfl

/-- The joint reindexing `ℓ^∞(ℝ ⊕ ℝ) → ℓ^∞(ℝ) × ℓ^∞(ℝ)`. -/
noncomputable def sumSplit (z : LInf (ℝ ⊕ ℝ)) : LInf ℝ × LInf ℝ :=
  (lInfPrecomp Sum.inl z, lInfPrecomp Sum.inr z)

theorem continuous_sumSplit : Continuous sumSplit :=
  (continuous_lInfPrecomp _).prodMk (continuous_lInfPrecomp _)

/-- The first sample's process, placed on the left copy of `ℝ` (zero on the right). -/
noncomputable def wilcoxonIdxL : ℝ ⊕ ℝ → wilcoxonClass :=
  Sum.elim wilcoxonFn fun _ => wilcoxonZero

/-- The second sample's process, placed on the right copy of `ℝ` (zero on the left). -/
noncomputable def wilcoxonIdxR : ℝ ⊕ ℝ → wilcoxonClass :=
  Sum.elim (fun _ => wilcoxonZero) wilcoxonFn

theorem sumSplit_wilcoxon (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hBP : IsPointwiseCenteredBounded P wilcoxonClass)
    (hBQ : IsPointwiseCenteredBounded Q wilcoxonClass) (m n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    sumSplit (Real.sqrt ((n : ℝ) / (m + n)) • lInfPrecomp wilcoxonIdxL
        (empProcLInfOf P hBP fun i : Fin m => canonSample i ω.1) +
      Real.sqrt ((m : ℝ) / (m + n)) • lInfPrecomp wilcoxonIdxR
        (empProcLInfOf Q hBQ fun j : Fin n => canonSample j ω.2)) =
      wilcoxonRate m n • (wilcoxonEmpPair m n ω - (cdfLInf P, cdfLInf Q)) := by
  refine Prod.ext (lp.ext (funext fun t => ?_)) (lp.ext (funext fun t => ?_))
  · simp only [sumSplit, wilcoxonRate, wilcoxonEmpPair, lInfPrecomp_apply, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, empProcLInfOf_apply,
      wilcoxonIdxL, wilcoxonIdxR, Sum.elim_inl, coe_wilcoxonFn, coe_wilcoxonZero,
      empProc_zero, mul_zero, add_zero, Prod.smul_fst, Prod.fst_sub, FunLike.coe_sub,
      Pi.sub_apply]
    rw [sqrt_mul_empProc_Iic]
    congr 2
    ring
  · simp only [sumSplit, wilcoxonRate, wilcoxonEmpPair, lInfPrecomp_apply, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, empProcLInfOf_apply,
      wilcoxonIdxL, wilcoxonIdxR, Sum.elim_inr, coe_wilcoxonFn, coe_wilcoxonZero,
      empProc_zero, mul_zero, zero_add, Prod.smul_snd, Prod.snd_sub, FunLike.coe_sub,
      Pi.sub_apply]
    rw [sqrt_mul_empProc_Iic]
    congr 2
    ring

/-- **Example 3.10.19 (Wilcoxon), end to end** (pp. 528–529): for independent i.i.d. samples
`X_1, …, X_m ∼ P` and `Y_1, …, Y_n ∼ Q` on `ℝ` (the canonical product space), with
`m, n → ∞` and `m/N → λ` (`N = m + n`; `λ ∈ [0, 1]`), the pair of empirical distribution
functions satisfies `√(mn/N)((𝔽_m, 𝔾_n) − (F, G)) ⇝ L` in `ℓ^∞(ℝ) × ℓ^∞(ℝ)`, a tight Borel law
concentrated on the tangent set `stieltjesTangent` (pairs of regulated functions); and the
Mann–Whitney form of the Wilcoxon statistic satisfies
`√(mn/N)(∫ 𝔽_m d𝔾_n − P(X ≤ Y)) ⇝ ∫ F dZ₂ + ∫ Z₁ dG`, `(Z₁, Z₂) ∼ L` (`weakConv_wilcoxon` with
its input discharged). The limit is identified: `L = ν ∘ sumSplit⁻¹`, where `ν` is the limit of
`√(n/N) 𝔾_m ⊕ √(m/N) 𝔾'_n` in `ℓ^∞(ℝ ⊕ ℝ)` (`exists_weakConv_add_prod`); each marginal of `ν`
is the convolution of the corresponding marginals of `√(1 − λ) 𝔾_P` (on the left copy of `ℝ`)
and `√λ 𝔾_Q` (on the right copy), i.e. the two components are independent, and `𝔾_P ∼ νP`,
`𝔾_Q ∼ νQ` have the centered Gaussian marginals of the `P`- and `Q`-Brownian bridges. -/
theorem weakConv_wilcoxon_empirical [MeasurableSpace (LInf ℝ × LInf ℝ)]
    [BorelSpace (LInf ℝ × LInf ℝ)] (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) {lam : ℝ}
    (hlam : Tendsto (fun k => (m k : ℝ) / (m k + n k)) atTop (𝓝 lam)) :
    ∃ L : Measure (LInf ℝ × LInf ℝ),
      (∃ νP νQ : Measure (LInf wilcoxonClass), ∃ ν : Measure (LInf (ℝ ⊕ ℝ)),
        (∀ k (φ : Fin k → wilcoxonClass) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ z, g (coordVec φ z) ∂νP = ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : ℝ → ℝ)))) ∧
        (∀ k (φ : Fin k → wilcoxonClass) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
          ∫ z, g (coordVec φ z) ∂νQ = ∫ v, g v ∂(multivariateGaussian 0
            (empiricalCovMatrix (canonLaw Q) canonSample fun j => (φ j : ℝ → ℝ)))) ∧
        (∀ K (c : Fin K → ℝ ⊕ ℝ), ν.map (coordVec c) =
          ((νP.map (lInfPrecomp wilcoxonIdxL)).map fun x => Real.sqrt (1 - lam) • x).map
            (coordVec c) ∗
          ((νQ.map (lInfPrecomp wilcoxonIdxR)).map fun x => Real.sqrt lam • x).map
            (coordVec c)) ∧
        L = ν.map sumSplit) ∧
      IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) ∧
      (∀ᵐ x ∂L, x ∈ stieltjesTangent) ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
        (fun k ω => wilcoxonRate (m k) (n k) •
          (wilcoxonEmpPair (m k) (n k) ω - (cdfLInf P, cdfLInf Q))) atTop L ∧
      WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
        (fun k ω => wilcoxonRate (m k) (n k) •
          (stieltjesMap (wilcoxonEmpPair (m k) (n k) ω) - (P.prod Q).real {p | p.1 ≤ p.2}))
        atTop (L.map (stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤)) := by
  obtain ⟨hBP, νP, hνP, htP, hwP, hmP⟩ := exists_weakConv_wilcoxonClass P
  obtain ⟨hBQ, νQ, hνQ, htQ, hwQ, hmQ⟩ := exists_weakConv_wilcoxonClass Q
  have hFm : ∀ f ∈ wilcoxonClass, Measurable f := fun f hf => measurable_of_mem_wilcoxonClass hf
  have ha := tendsto_sqrt_div_add hm hlam
  have hb : Tendsto (fun k => Real.sqrt ((m k : ℝ) / (m k + n k))) atTop
      (𝓝 (Real.sqrt lam)) := (Real.continuous_sqrt.tendsto _).comp hlam
  have hΨL : Continuous (lInfPrecomp wilcoxonIdxL) := continuous_lInfPrecomp _
  have hΨR : Continuous (lInfPrecomp wilcoxonIdxR) := continuous_lInfPrecomp _
  have h1 := (show WeakConv (fun _ : ℕ => canonLaw P) (fun k ω => empProcLInfOf P hBP
      (fun j : Fin (m k) => canonSample j ω)) atTop νP from fun f => (hwP f).comp hm).map hΨL
  have h2 := (show WeakConv (fun _ : ℕ => canonLaw Q) (fun k ω => empProcLInfOf Q hBQ
      (fun j : Fin (n k) => canonSample j ω)) atTop νQ from fun f => (hwQ f).comp hn).map hΨR
  have : IsProbabilityMeasure (νP.map (lInfPrecomp wilcoxonIdxL)) :=
    (Measure.isProbabilityMeasure_map_iff hΨL.aemeasurable).2 hνP
  have : IsProbabilityMeasure (νQ.map (lInfPrecomp wilcoxonIdxR)) :=
    (Measure.isProbabilityMeasure_map_iff hΨR.aemeasurable).2 hνQ
  have hU := weakConv_smul_const h1 (tendsto_measure_dist_const_lt _ ha)
  have hV := weakConv_smul_const h2 (tendsto_measure_dist_const_lt _ hb)
  have : IsProbabilityMeasure ((νP.map (lInfPrecomp wilcoxonIdxL)).map
      fun x => Real.sqrt (1 - lam) • x) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_const_smul _).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((νQ.map (lInfPrecomp wilcoxonIdxR)).map
      fun x => Real.sqrt lam • x) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_const_smul _).aemeasurable).2 inferInstance
  have hUm : ∀ k K (c : Fin K → ℝ ⊕ ℝ), Measurable fun ω : ℕ → ℝ => coordVec c
      (Real.sqrt ((n k : ℝ) / (m k + n k)) • lInfPrecomp wilcoxonIdxL
        (empProcLInfOf P hBP fun j : Fin (m k) => canonSample j ω)) := fun k K c => by
    simp only [coordVec_smul]
    exact (measurable_coordVec_empProcLInfOf hFm hBP (wilcoxonIdxL ∘ c) (m k)).const_smul
      (Real.sqrt ((n k : ℝ) / (m k + n k)))
  have hVm : ∀ k K (c : Fin K → ℝ ⊕ ℝ), Measurable fun ω : ℕ → ℝ => coordVec c
      (Real.sqrt ((m k : ℝ) / (m k + n k)) • lInfPrecomp wilcoxonIdxR
        (empProcLInfOf Q hBQ fun j : Fin (n k) => canonSample j ω)) := fun k K c => by
    simp only [coordVec_smul]
    exact (measurable_coordVec_empProcLInfOf hFm hBQ (wilcoxonIdxR ∘ c) (n k)).const_smul
      (Real.sqrt ((m k : ℝ) / (m k + n k)))
  obtain ⟨ν, hν, htν, hw, hconvl⟩ := exists_weakConv_add_prod hUm hVm
    (isTight_map_of_continuous (isTight_map_of_continuous htP hΨL) (continuous_const_smul _))
    (isTight_map_of_continuous (isTight_map_of_continuous htQ hΨR) (continuous_const_smul _))
    hU hV
  have hconv : WeakConv (fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
      (fun k ω => wilcoxonRate (m k) (n k) •
        (wilcoxonEmpPair (m k) (n k) ω - (cdfLInf P, cdfLInf Q))) atTop (ν.map sumSplit) := by
    have h := hw.map continuous_sumSplit
    have heq : (fun (k : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) => sumSplit
        (Real.sqrt ((n k : ℝ) / (m k + n k)) • lInfPrecomp wilcoxonIdxL
          (empProcLInfOf P hBP fun i : Fin (m k) => canonSample i ω.1) +
        Real.sqrt ((m k : ℝ) / (m k + n k)) • lInfPrecomp wilcoxonIdxR
          (empProcLInfOf Q hBQ fun j : Fin (n k) => canonSample j ω.2))) =
        fun (k : ℕ) ω => wilcoxonRate (m k) (n k) •
          (wilcoxonEmpPair (m k) (n k) ω - (cdfLInf P, cdfLInf Q)) := by
      funext k ω
      exact sumSplit_wilcoxon P Q hBP hBQ (m k) (n k) ω
    rwa [heq] at h
  set L := ν.map sumSplit
  have hL : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff continuous_sumSplit.aemeasurable).2 hν
  have htight := isTight_map_of_continuous htν continuous_sumSplit
  have hC : IsClosed ((regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))) :=
    isClosed_regLInf.prod isClosed_regLInf
  have hS1 : L ((regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))) = 1 := by
    refine le_antisymm prob_le_one ?_
    have h := hconv.limsup_measure_le_of_isClosed hC
    have hF : ∀ P' : Measure ℝ, cdfLInf P' ∈ regLInf := fun P' =>
      mem_regLInf_of_monotone (by rw [coe_cdfLInf]; exact (cdf P').mono)
    have e : ∀ k : ℕ, ((canonLaw P).prod (canonLaw Q)) {ω | wilcoxonRate (m k) (n k) •
        (wilcoxonEmpPair (m k) (n k) ω - (cdfLInf P, cdfLInf Q)) ∈
        (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))} = 1 := fun k => by
      have : {ω | wilcoxonRate (m k) (n k) •
          (wilcoxonEmpPair (m k) (n k) ω - (cdfLInf P, cdfLInf Q)) ∈
          (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ))} = univ := by
        refine eq_univ_of_forall fun ω => ⟨regLInf.smul_mem _ (regLInf.sub_mem
          (mem_regLInf_of_monotone (monotone_empCdfLInf _)) (hF P)),
          regLInf.smul_mem _ (regLInf.sub_mem
          (mem_regLInf_of_monotone (monotone_empCdfLInf _)) (hF Q))⟩
      rw [this, measure_univ]
    simp only [e, limsup_const] at h
    exact h
  have hpath : ∀ᵐ x ∂L, x ∈ (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ)) := by
    rw [ae_iff, ← compl_def, prob_compl_eq_one_sub hC.measurableSet, hS1, tsub_self]
  have hTan : stieltjesTangent = (regLInf : Set (LInf ℝ)) ×ˢ (regLInf : Set (LInf ℝ)) := by
    rw [stieltjesTangent, stepClosure_eq_regLInf]
  obtain ⟨X₀, hX₀m, hX₀D, hae, hsep, hmap⟩ := exists_rep_of_tight htight hC hpath
  refine ⟨L, ⟨νP, νQ, ν, hmP, hmQ, hconvl, rfl⟩, hL, htight, by rw [hTan]; exact hpath,
    hconv, ?_⟩
  have h := weakConv_wilcoxon (μ := fun _ : ℕ => (canonLaw P).prod (canonLaw Q))
    (tendsto_wilcoxonRate hm hn) (M := 1)
    (X := fun k ω => wilcoxonEmpPair (m k) (n k) ω)
    (Eventually.of_forall fun k ω => empCdfLInf_mem_stieltjesDom _ _) (μ₀ := L) hX₀m
    (fun x => by rw [hTan]; exact hX₀D x) hsep (by rw [hmap]; exact hconv)
  have e : L.map (fun x => stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤ (X₀ x)) =
      L.map (stieltjesDerivAt false (cdfLInf P) (cdfLInf Q) ⊤) :=
    Measure.map_congr (hae.mono fun x hx => by simp only [hx, id_eq])
  rw [← e]
  exact h

end Wilcoxon

/-! ### Non-vacuity -/

section NonVacuity

/-- A single uncensored observation at `0`: `H̄(0) = P(Z ≥ 0) = 1 > 0`. -/
theorem censRiskSet_dirac_pos :
    0 < (Measure.dirac ((0 : ℝ), true)).real (censRiskSet 0) := by
  rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_censRiskSet 0),
    indicator_of_mem (by simp [censRiskSet])]
  norm_num

/-- A continuous law: `Z` uniform on `[−1/2, 1/2]`, all observations uncensored;
`H̄(0) = 1/2 > 0`. -/
theorem censRiskSet_uniform_pos :
    0 < (trimExampleMeasure.prod (Measure.dirac true)).real (censRiskSet 0) := by
  rw [measureReal_def, censRiskSet, Measure.prod_prod, measure_univ, mul_one]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [trimExampleMeasure, Measure.restrict_apply measurableSet_Ici]
  refine (lt_of_lt_of_le ?_ (measure_mono (show Icc (0 : ℝ) (1 / 2) ⊆
    Ici 0 ∩ Icc (-1 / 2) (1 / 2) from fun x hx => ⟨hx.1, by linarith [hx.1], hx.2⟩))).ne'
  rw [Real.volume_Icc]
  norm_num

/-- `weakConv_kaplanMeier_censored` (hence `weakConv_nelsonAalen_censored`) applies to the
point mass `δ_{(0, 1)}` and to the uniform law of `Z` on `[−1/2, 1/2]` (uncensored), with
`τ = 0` and the Borel σ-field on `ℓ^∞(ℝ) × ℓ^∞(ℝ)`. -/
example : True := by
  let _ : MeasurableSpace (LInf ℝ × LInf ℝ) := borel _
  have _ : BorelSpace (LInf ℝ × LInf ℝ) := ⟨rfl⟩
  have _ := weakConv_kaplanMeier_censored (Measure.dirac ((0 : ℝ), true)) censRiskSet_dirac_pos
  have _ := weakConv_kaplanMeier_censored (trimExampleMeasure.prod (Measure.dirac true))
    censRiskSet_uniform_pos
  trivial

/-- `weakConv_trimMap_empirical` and `weakConv_trimmedMean_empirical` apply to the uniform law
on `[−1/2, 1/2]` with `α = 1/4` (`trimExample_hyp`). -/
example : True := by
  have _ := weakConv_trimMap_empirical trimExampleMeasure trimExample_hyp
  have _ := weakConv_trimmedMean_empirical trimExampleMeasure volume trimExample_hyp
  trivial

/-- `weakConv_wilcoxon_empirical` applies with `m = n = k` (`λ = 1/2`). -/
example (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : True := by
  let _ : MeasurableSpace (LInf ℝ × LInf ℝ) := borel _
  have _ : BorelSpace (LInf ℝ × LInf ℝ) := ⟨rfl⟩
  have hlam : Tendsto (fun k : ℕ => (k : ℝ) / (k + k)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
    have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
    ring
  have _ := weakConv_wilcoxon_empirical P Q tendsto_id tendsto_id hlam
  trivial

end NonVacuity

end EmpiricalProcess
