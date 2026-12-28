/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.DonskerOnly
import EmpiricalProcess.Probability.ConverseCLT
import EmpiricalProcess.Donsker.CharacterizationSufficiency

/-!
# Theorem 3.7.1 (i) ⇒ (iii) under a finite envelope

van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, both clauses, in the
product-space mode `ProdCondWeakConvOuterProb` (§1.13, p. 76), for a `P`-Donsker class with a
finite envelope (the book's hypotheses), under pointwise measurability of the class.

## The integrable envelope of a Donsker class

The bootstrap theorems of `EmpiricalProcess.Bootstrap.DonskerOnly` assume an integrable envelope and
square-integrable members. Both follow from the Donsker property:

* `IsDonsker.memLp_two`: `f ∈ L₂(P)` for each member (from the Gaussian marginal limits).
* `IsDonsker.exists_integrable_envelope`: if `‖Pf‖_𝓕 < ∞` and `𝓕` is pointwise measurable
  (Example 2.3.4, p. 174), then `𝓕` has an integrable envelope. This is the second assertion of
  Corollary 2.3.13 (p. 179) in the weaker form "integrable" instead of `P(F > x) = o(x⁻²)`. The
  route: the Donsker limit is a tight law with centered Gaussian marginals, so `E_ν‖z‖² < ∞`
  (Proposition A.2.3, p. 605, order two); for the countable subclass `𝓖`,
  `t² P(‖f − Pf‖_𝓖 > t) → 0` (Lemma 2.3.9, p. 177, second assertion), so `‖f − Pf‖_𝓖` is
  integrable; and `|f| ≤ ‖f − Pf‖_𝓖 + ‖Pf‖_𝓕` for every `f ∈ 𝓕`, since `f` is a pointwise limit
  of members of `𝓖`. No integrable envelope is assumed anywhere along the way (the library's
  Lemma 2.3.9 for the empirical process, `tendsto_sq_mul_measure_lt_supNorm_centeredEval`, assumes
  one only to place `𝔾ₙ` in `ℓ^∞(𝓕)`; here the book's pointwise finiteness
  `sup_f |f(x) − Pf| < ∞`, part of `IsDonsker`, does that).
* For a finite envelope `G`, `‖Pf‖_𝓕 ≤ G(x₀) + sup_f |f(x₀) − Pf| < ∞` at any point `x₀`
  (`IsDonsker.exists_abs_integral_le_of_envelope`).

## Main results

* `IsDonsker.prodCondWeakConvOuterProb_bootProcLInf_of_envelope`: Theorem 3.7.1, (i) ⇒ (iii),
  both clauses, with the Donsker limit given.
* `IsDonsker.exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`: the same with the
  limit taken from the Donsker property.
* Non-vacuity: `exists_prodCondWeakConvOuterProb_ratHalfLine_of_envelope` in
  `EmpiricalProcess.Bootstrap.DonskerPoissonMultiplier`.

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) is assumed; the book assumes only measurable
  members, with outer probabilities and measurable covers throughout. The library's reductions
  of the bootstrap suprema to countable subclasses use it.
* The class is nonempty (for the empty class `ℓ^∞(𝓕)` is a point and the statement is trivial).
* Otherwise the hypotheses are the book's: `𝓕` is `P`-Donsker (`IsDonsker`, p. 130, which
  includes `sup_f |f(x) − Pf| < ∞` for every `x`) with a finite envelope `G`. The integrable
  envelope and `f ∈ L₂(P)` are derived, not assumed.

## Not covered

* Statement (ii) of Theorem 3.7.1 (the Poisson multiplier process `Ŷₙ`) is in
  `EmpiricalProcess.Bootstrap.DonskerPoissonMultiplier` (direction (i) ⇒ (ii)); the converse
  (ii) ⇒ (i) and the Glivenko–Cantelli property under (iii) are in
  `EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeConverse`; (iii) ⇒ (i) is not completed.
* Classes that are not pointwise measurable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section Envelope

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **The marginals of the Donsker limit are centered Gaussian**, for `empProcLInfOf` (pointwise
finiteness only, no envelope): if `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` on `(𝒳^∞, P^∞)` and the members are
measurable and in `L₂(P)`, then the law of `(z(φ_j))_j` under `ν` is the centered normal law with
covariance `(cov(φ_j(X₀), φ_l(X₀)))_{j,l}` (the multivariate central limit theorem and the
uniqueness of weak limits, Lemma 1.3.12 (i), p. 23). -/
theorem map_coordVec_eq_multivariateGaussian_of_weakConv_empProcLInfOf
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    {k : ℕ} (φ : Fin k → 𝓕) :
    ν.map (coordVec φ) =
      multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : 𝒳 → ℝ)) :=
  (hw.map (continuous_coordVec φ)).unique (weakConv_coordVec_empProcLInfOf hB hFm hf2 φ)

/-- **Proposition A.2.3 for the Donsker limit, without an envelope** (p. 605, order two): a
tight weak limit `ν` of `𝔾ₙ` (`empProcLInfOf`, pointwise finiteness only) in `ℓ^∞(𝓕)` has
`E_ν ‖z‖² < ∞`, for measurable members in `L₂(P)`. -/
theorem lintegral_enorm_sq_ne_top_of_weakConv_empProcLInfOf
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤ :=
  lintegral_enorm_sq_ne_top_of_isGaussian htight
    (fun k c => by
      rw [map_coordVec_eq_multivariateGaussian_of_weakConv_empProcLInfOf hB hFm hf2 hw c]
      infer_instance)
    (fun k c => by
      rw [map_coordVec_eq_multivariateGaussian_of_weakConv_empProcLInfOf hB hFm hf2 hw c,
        integral_id_multivariateGaussian])

omit [IsProbabilityMeasure P] in
/-- `‖𝔾ₙ‖_𝓖 ≤ ‖𝔾ₙ‖_{ℓ^∞(𝓕)}` for `𝓖 ⊆ 𝓕`, for `empProcLInfOf`. -/
theorem empProcSup_le_enorm_empProcLInfOf {𝓖 : Set (𝒳 → ℝ)} (h : 𝓖 ⊆ 𝓕)
    (hB : IsPointwiseCenteredBounded P 𝓕) {n : ℕ} (y : Fin n → 𝒳) :
    empProcSup P 𝓖 y ≤ ‖empProcLInfOf P hB y‖ₑ := by
  refine iSup₂_le fun f hf => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (abs_apply_le_norm (empProcLInfOf P hB y) ⟨f, h hf⟩)

/-- **Lemma 2.3.9 (second assertion) for a Donsker class without an envelope** (p. 177): if
`𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` on `(𝒳^∞, P^∞)` (`empProcLInfOf`, pointwise finiteness only) with
`E_ν ‖z‖² < ∞`, then for every countable subclass `𝓖 ⊆ 𝓕` of measurable functions
`t² P(‖f(X₀) − Pf‖_𝓖 > t) → 0`. This is `tendsto_sq_mul_measure_lt_supNorm_centeredEval`
without its integrable envelope. -/
theorem tendsto_sq_mul_measure_lt_supNorm_centeredEval_of_empProcLInfOf
    (hB : IsPointwiseCenteredBounded P 𝓕) {𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ f ∈ 𝓖, Measurable f) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    (hν2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 *
      canonLaw P {ω | (t : ℝ≥0∞) < supNorm (centeredEval P 𝓖 canonSample 0 ω)}) atTop
        (𝓝 0) := by
  have : Countable 𝓖 := h𝓖c.to_subtype
  have hX := measurable_canonSample (𝒳 := 𝒳)
  have hind := iIndepFun_canonSample P
  have hlaw : ∀ i, (canonLaw P).map (canonSample i) = P := map_canonSample P
  set Z := centeredEval P 𝓖 (canonSample (𝒳 := 𝒳))
  set φ : 𝒳 → 𝓖 → ℝ := fun z h => (h : 𝒳 → ℝ) z - ∫ y, (h : 𝒳 → ℝ) y ∂P
  have hφ : Measurable φ := measurable_pi_iff.2 fun h => (h𝓖m h h.2).sub_const _
  have hZm : ∀ i, Measurable (Z i) := fun i => hφ.comp (hX i)
  have hZind : iIndepFun Z (canonLaw P) := hind.comp (fun _ => φ) fun _ => hφ
  have hZid : ∀ i, IdentDistrib (Z i) (Z 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P i).comp hφ
  have hfin : ∀ᵐ ω ∂canonLaw P, supNorm (Z 0 ω) ≠ ⊤ := ae_of_all _ fun ω => by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (hB (canonSample 0 ω)).choose))
      (iSup_le fun h => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal
      ((hB (canonSample 0 ω)).choose_spec (mem_range_self (⟨h, h𝓖𝓕 h.2⟩ : 𝓕)))
  refine tendsto_sq_mul_measure_lt_supNorm hZm hZind hZid hfin ?_
  intro ε hε
  obtain ⟨x₀, hx₀⟩ := eventually_sq_mul_measure_lt_enorm_le_of_weakConv hw hν2 ε hε
  refine ⟨x₀, fun x hx => ?_⟩
  filter_upwards [hx₀ x hx, eventually_ge_atTop 1] with n hn hn1
  refine le_trans ?_ hn
  gcongr 1
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  set c := ENNReal.ofReal (√(n : ℝ))⁻¹ with hcdef
  have hc0 : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.2 hpos
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcs : (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) = x / c := by
    rw [div_eq_mul_inv, hcdef, ENNReal.ofReal_inv_of_pos hpos, inv_inv]
  have hFm : Measurable fun y : Fin n → 𝒳 => empProcSup P 𝓖 y :=
    measurable_empProcSup h𝓖c h𝓖m n
  have hset : {ω | (x : ℝ≥0∞) * ENNReal.ofReal √(n : ℝ) < supNorm (partialSum Z n ω)} =
      {ω | (x : ℝ≥0∞) < empProcSup P 𝓖 (fun i : Fin n => canonSample (i + 1) ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empProcSup_succ_eq]
    rw [hcs, ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct), mul_comm]
  rw [hset, measure_sample_succ_eq hX hind hlaw hFm]
  refine measure_mono fun ω (hω : (x : ℝ≥0∞) < empProcSup P 𝓖
    (fun i : Fin n => canonSample i ω)) =>
      (show (x : ℝ≥0∞) < ‖empProcLInfOf P hB (fun i : Fin n => canonSample i ω)‖ₑ from ?_)
  exact hω.trans_le (empProcSup_le_enorm_empProcLInfOf h𝓖𝓕 hB _)

/-- A weak second moment `t² P(V > t) → 0` gives `∫ V dP < ∞`. -/
theorem lintegral_ne_top_of_tendsto_sq_mul_measure_lt {V : 𝒳 → ℝ≥0∞} (hV : Measurable V)
    (hw : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < V z}) atTop (𝓝 0)) :
    ∫⁻ z, V z ∂P ≠ ⊤ := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hw) 1 one_pos)
  set c : ℝ≥0 := max t₀ 1 with hc
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ c := le_max_right _ _
    exact ENNReal.coe_ne_zero.2 (ne_of_gt (lt_of_lt_of_le one_pos this))
  have htail : ∀ s : ℝ≥0∞, (c : ℝ≥0∞) ≤ s → s ≠ ⊤ → s ^ 2 * P {z | s < V z} ≤ 1 := by
    intro s hs hst
    have h := ht₀ s.toNNReal (le_trans (le_max_left _ _)
      (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hst]; exact hs))
    rwa [ENNReal.coe_toNNReal hst] at h
  have hind := lintegral_indicator_le_of_tail (μ := P) hV hc0 ENNReal.coe_ne_top htail
  refine ne_top_of_le_ne_top (b := (c : ℝ≥0∞) + 4 * 1 * (c : ℝ≥0∞)⁻¹) ?_ ?_
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 hc0)⟩
  calc ∫⁻ z, V z ∂P ≤ ∫⁻ z, ((c : ℝ≥0∞) + {x | (c : ℝ≥0∞) < x}.indicator id (V z)) ∂P :=
        lintegral_mono fun z => le_add_indicator_id _ _
    _ = (c : ℝ≥0∞) + ∫⁻ z, {x | (c : ℝ≥0∞) < x}.indicator id (V z) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr

/-- **An integrable envelope for a pointwise measurable Donsker class with bounded means**
(Corollary 2.3.13, second assertion, p. 179, in the weaker form "integrable" instead of
`P(F > x) = o(x⁻²)`): if `𝓕` is `P`-Donsker (`IsDonsker`, p. 130) and pointwise measurable
(Example 2.3.4, p. 174) and `|Pf| ≤ M` for all `f ∈ 𝓕`, then `𝓕` has an integrable envelope.
The envelope is `‖f − Pf‖_𝓖 + M` for the countable subclass `𝓖`; its integrability comes from
the weak second moment of Lemma 2.3.9 (p. 177) and the Gaussian moment bound of
Proposition A.2.3 (p. 605). No envelope of `𝓕` is assumed. The book's Corollary 2.3.13 needs
no measurability of the class. -/
theorem IsDonsker.exists_integrable_envelope (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    ∃ H : 𝒳 → ℝ, Integrable H P ∧ ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hpm.1 f hf)
  obtain ⟨hB, ν, hν, htight, hw⟩ := hD
  have : IsProbabilityMeasure ν := hν
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have : Countable 𝓖 := h𝓖c.to_subtype
  have hν2 := lintegral_enorm_sq_ne_top_of_weakConv_empProcLInfOf hB hFm hf2 htight hw
  have hwm := tendsto_sq_mul_measure_lt_supNorm_centeredEval_of_empProcLInfOf hB h𝓖𝓕 h𝓖c
    (fun f hf => hFm f (h𝓖𝓕 hf)) hw hν2
  set V : 𝒳 → ℝ≥0∞ := fun z => supNorm fun g : 𝓖 => (g : 𝒳 → ℝ) z - ∫ y, (g : 𝒳 → ℝ) y ∂P
    with hVdef
  have hVm : Measurable V :=
    Measurable.iSup fun g => ((hFm g (h𝓖𝓕 g.2)).sub_const _).eNorm
  have hVle : ∀ z, V z ≤ ENNReal.ofReal (hB z).choose := fun z => iSup_le fun g => by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hB z).choose_spec (mem_range_self (⟨g, h𝓖𝓕 g.2⟩ : 𝓕)))
  have hVne : ∀ z, V z ≠ ⊤ := fun z => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hVle z)
  have hwmP : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < V z}) atTop
      (𝓝 0) := by
    refine hwm.congr fun t => ?_
    congr 1
    rw [show P {z | (t : ℝ≥0∞) < V z} =
        ((canonLaw P).map (canonSample 0)) {z | (t : ℝ≥0∞) < V z} by rw [map_canonSample],
      Measure.map_apply (measurable_canonSample 0) (measurableSet_lt measurable_const hVm)]
    rfl
  have hVi : ∫⁻ z, V z ∂P ≠ ⊤ := lintegral_ne_top_of_tendsto_sq_mul_measure_lt hVm hwmP
  refine ⟨fun z => (V z).toReal + M,
    (integrable_toReal_of_lintegral_ne_top hVm.aemeasurable hVi).add (integrable_const M),
    fun f hf z => ?_⟩
  have hgle : ∀ g ∈ 𝓖, |g z| ≤ (V z).toReal + M := fun g hg => by
    have h1 : |g z - ∫ y, g y ∂P| ≤ (V z).toReal := by
      rw [← Real.norm_eq_abs, ← toReal_eNorm]
      exact ENNReal.toReal_mono (hVne z)
        (le_iSup (fun g' : 𝓖 => ‖(g' : 𝒳 → ℝ) z - ∫ y, (g' : 𝒳 → ℝ) y ∂P‖ₑ) ⟨g, hg⟩)
    calc |g z| = |(g z - ∫ y, g y ∂P) + ∫ y, g y ∂P| := by rw [sub_add_cancel]
      _ ≤ |g z - ∫ y, g y ∂P| + |∫ y, g y ∂P| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 (hM g (h𝓖𝓕 hg))
  obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
  exact le_of_tendsto' ((continuous_abs.tendsto _).comp (hgf z)) fun m => hgle _ (hg𝓖 m)

/-- **Under the Donsker property a finite envelope bounds the means**: if `𝓕` is `P`-Donsker
(`IsDonsker`, p. 130, which includes `sup_f |f(x) − Pf| < ∞` for every `x`) and `|f| ≤ G` for a
finite (real-valued) `G`, then `sup_{f ∈ 𝓕} |Pf| < ∞`: `|Pf| ≤ G(x₀) + sup_f |f(x₀) − Pf|` at any
point `x₀`. -/
theorem IsDonsker.exists_abs_integral_le_of_envelope (hD : IsDonsker P 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) : ∃ M : ℝ, ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M := by
  obtain ⟨hB, -⟩ := hD
  obtain ⟨x₀⟩ := P.nonempty_of_neZero
  refine ⟨G x₀ + (hB x₀).choose, fun f hf => ?_⟩
  have h1 := (hB x₀).choose_spec (mem_range_self (⟨f, hf⟩ : 𝓕))
  calc |∫ x, f x ∂P| = |f x₀ - (f x₀ - ∫ x, f x ∂P)| := by rw [sub_sub_cancel]
    _ ≤ |f x₀| + |f x₀ - ∫ x, f x ∂P| := abs_sub _ _
    _ ≤ _ := add_le_add (hG f hf x₀) h1

/-- **A pointwise measurable Donsker class with a finite envelope has an integrable envelope**
(Corollary 2.3.13, p. 179, with the bound on the means from the finite envelope): if `𝓕` is
pointwise measurable and `P`-Donsker with a finite envelope `G`, then `𝓕` has a `P`-integrable
envelope `H`. -/
theorem IsDonsker.exists_integrable_envelope_of_envelope (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ H : 𝒳 → ℝ, Integrable H P ∧ ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z := by
  obtain ⟨M, hM⟩ := hD.exists_abs_integral_le_of_envelope hG
  exact hD.exists_integrable_envelope hpm hM

end Envelope

/-! ### Theorem 3.7.1, (i) ⇒ (iii), under a finite envelope -/

section Bootstrap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- **Theorem 3.7.1, (i) ⇒ (iii), both clauses, under a finite envelope, with the limit given**
(van der Vaart and Wellner (2023), p. 494; the product-space mode of §1.13, p. 76): on the
canonical space `(𝒳^∞, P^∞)`, let `𝓕` be a nonempty pointwise measurable (Example 2.3.4,
p. 174) `P`-Donsker class (`IsDonsker`, p. 130) with a finite envelope `G`, and let `ν` be the
weak limit of `𝔾ₙ` in `ℓ^∞(𝓕)`. Then the Efron bootstrap process
`Ĝₙ(ω, I) = n^{-1/2} ∑ⱼ (δ_{X_{I j}(ω)} − ℙₙ)` (resampling indices `I` uniform on
`Fin n → Fin n`) satisfies `sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →P* 0`, and `Ĝₙ` is
asymptotically measurable jointly in the data and the indices (`ProdCondWeakConvOuterProb`).

Deviations from the book: pointwise measurability and a nonempty class are assumed. The book's
hypotheses are otherwise used as stated: no integrable or square-integrable envelope and no
`f ∈ L₂(P)` is assumed; both are derived (`IsDonsker.memLp_two`,
`IsDonsker.exists_integrable_envelope_of_envelope`). -/
theorem IsDonsker.prodCondWeakConvOuterProb_bootProcLInf_of_envelope [Nonempty 𝓕]
    (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hB : IsPointwiseCenteredBounded P 𝓕)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν) :
    ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν := by
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hpm.1 f hf)
  obtain ⟨H, hHi, hH⟩ := hD.exists_integrable_envelope_of_envelope hpm hG
  obtain ⟨ν', hν', -, hw', hb⟩ :=
    hD.exists_prodCondWeakConvOuterProb_bootProcLInf hpm hf2 hHi hH
  have : IsProbabilityMeasure ν' := hν'
  have he : ν' = ν := (show WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν' from hw').unique
    hw
  subst he
  exact hb

/-- **Theorem 3.7.1, (i) ⇒ (iii), both clauses, under a finite envelope** (van der Vaart and
Wellner (2023), p. 494): for a nonempty pointwise measurable (Example 2.3.4, p. 174) `P`-Donsker
class `𝓕` (`IsDonsker`, p. 130) with a finite envelope `G`, the empirical process converges
weakly in `ℓ^∞(𝓕)` to a tight Borel probability measure `ν`, and the Efron bootstrap process
satisfies `ProdCondWeakConvOuterProb` with limit `ν`. As
`IsDonsker.prodCondWeakConvOuterProb_bootProcLInf_of_envelope`, this has the book's hypotheses
except pointwise measurability and nonemptiness. -/
theorem IsDonsker.exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope [Nonempty 𝓕]
    (hD : IsDonsker P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν := by
  obtain ⟨hB, ν, hν, htight, hw⟩ := id hD
  have : IsProbabilityMeasure ν := hν
  exact ⟨hB, ν, hν, htight, hw,
    hD.prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm hG hB hw⟩

end Bootstrap

end EmpiricalProcess
