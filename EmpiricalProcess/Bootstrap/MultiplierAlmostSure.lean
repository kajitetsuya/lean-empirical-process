/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrapOuterAS
import EmpiricalProcess.Statistics.ExchangeableBootstrapExamples
import EmpiricalProcess.Bootstrap.DonskerPoissonMultiplier
import EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable

/-!
# The conditional multiplier central limit theorem almost surely

van der Vaart and Wellner (2023), Theorem 2.9.7, (i) ⇒ (ii) (p. 273), both clauses, in the
product-space mode `ProdCondWeakConvOuterAS` (§1.13, p. 76), and Lemma 2.9.5 (p. 270) in the
book's normalization. Page numbers are printed pages.

## Setting

Data `X₀, X₁, …` are i.i.d. with law `P`; multipliers `ξ₁, …, ξₙ` are i.i.d. with law `R` on
`(ℝⁿ, Rⁿ)`, independent of the data. The multiplier process is the library's
`multProcCenteredLInf P hGi hG (fun i => (ξ i, X i ω)) = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P) ∈ ℓ^∞(𝓕)`.
`ProdCondWeakConvOuterAS` asks that `sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dν| → 0` outer almost surely
(almost uniformly) and that `E_ξ h(𝔾'ₙ)* − E_ξ h(𝔾'ₙ)_* → 0` almost surely for every `h ∈ BL₁`,
the stars being taken jointly in the data and the multipliers: the two assertions of (ii).

## Method

The book's proof repeats the in-probability argument with Corollary 2.9.9, whose proof rests on
the isoperimetric inequality of Lemma 2.9.8. Here the theorem is reduced instead to the outer
almost sure exchangeable bootstrap (Theorem 3.7.13, `prodCondWeakConvOuterAS_exchProc`) with the
same i.i.d. weights (Example 3.7.12, `pi_exchangeableWeightConditions`):
`𝔾'ₙ − Ĝₙ = (n^{-1/2} ∑ ξᵢ) (ℙₙ − P)` with `Ĝₙ = n^{-1/2} ∑ (ξᵢ − ξ̄) δ_{Xᵢ}`
(`edist_multProcCenteredLInf_exchProc_le`), `E|n^{-1/2} ∑ ξᵢ| ≤ 1 + E ξ²`, and
`‖ℙₙ − P‖*_𝓕 → 0` almost surely (the Glivenko–Cantelli property, which a Donsker class with an
integrable envelope has: `tendsto_measure_exists_lt_abs_empDev_of_donsker` and Lemma 2.4.6).
The transfer of both clauses along such a perturbation is the general
`ProdCondWeakConvOuterAS.of_edist_le`; no joint measurability of `𝔾'ₙ` is needed.

## Main results

* `ProdCondWeakConvOuterAS.of_edist_le`: transfer along a perturbation
  `d(Y'ₙ, Yₙ) ≤ |Tₙ(w)| Δₙ(ω)` with `E|Tₙ|` bounded and measurable `Δₙ → 0` almost surely.
* `prodCondWeakConvOuterAS_multProcCenteredLInf`: **Theorem 2.9.7, (i) ⇒ (ii)**, limit given, a
  general multiplier variance `σ² = ∫ ξ² dR` (limit with the marginals of `σ 𝔾`), and the
  Glivenko–Cantelli majorant as a hypothesis.
* `prodCondWeakConvOuterAS_multProcCenteredLInf_of_donsker`: for Donsker classes in the library's
  form (finite `L₂(P)`-nets and asymptotic equicontinuity), general sample space.
* `IsDonsker.prodCondWeakConvOuterAS_multProcCenteredLInf`: for `P`-Donsker classes
  (`IsDonsker`, p. 130) on the canonical space, with an envelope in `L₂(P)`.
* `exists_prodCondWeakConvOuterAS_multProcCenteredLInf_ratHalfLine`: non-vacuity.
* `ae_tendsto_multMeanLaw_of_integral_sq_eq_one`: Lemma 2.9.5 with `E ξ² = 1` (the general form
  is `ae_tendsto_multMeanLaw`).

The converse, (ii) ⇒ (i), and the equivalence are in
`EmpiricalProcess.Bootstrap.MultiplierAlmostSureConverse`.

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) and an envelope `G ∈ L₂(P)` of `𝓕` are
  assumed. The book's (i) asks `P*‖f − Pf‖²_𝓕 < ∞`; with an integrable envelope (so that the
  means are bounded) the two agree, and the equivalence in the converse file is stated with
  `P‖f − Pf‖²_𝓕 < ∞` exactly.
* The multipliers need mean zero and `‖ξ‖_{2,1} < ∞` only; their variance is general in
  `prodCondWeakConvOuterAS_multProcCenteredLInf`.
* The proof route is not the book's (see Method); Lemma 2.9.8 and Corollary 2.9.9 for general
  multipliers are not used here. They are formalized, for countable classes, in
  `EmpiricalProcess.Bootstrap.MultiplierIsoperimetry` and
  `EmpiricalProcess.Bootstrap.MultiplierIsoperimetryLimsup`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Transfer of outer almost sure conditional convergence -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If `aₙ → 0` almost uniformly and `0 ≤ bₙ ≤ |aₙ| + cₙ` with measurable `cₙ → 0` almost
surely (`cₙ` with values in `[0, ∞]`), then `bₙ → 0` almost uniformly. -/
theorem tendstoAlmostUniformly_of_le_add {a b : ℕ → Ω → ℝ}
    (ha : TendstoAlmostUniformly μ a atTop fun _ => 0) (hb0 : ∀ n ω, 0 ≤ b n ω)
    {c : ℕ → Ω → ℝ≥0∞} (hcm : ∀ n, Measurable (c n))
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun n => c n ω) atTop (𝓝 0))
    (hle : ∀ n ω, ENNReal.ofReal (b n ω) ≤ ENNReal.ofReal |a n ω| + c n ω) :
    TendstoAlmostUniformly μ b atTop fun _ => 0 := by
  rw [← tendstoOuterAS_iff_tendstoAlmostUniformly] at ha ⊢
  rw [tendstoOuterAS_iff_ae_tendsto] at ha
  set V : ℕ → Ω → ℝ≥0∞ := fun n => measurableCover μ (fun ω => edist (a n ω) 0) with hV
  refine tendstoOuterAS_of_edist_le (g := fun n ω => V n ω + c n ω)
    (fun n => (measurable_measurableCover _ _).add (hcm n)) (fun n => ?_) ?_
  · refine Eventually.of_forall fun ω => ?_
    have h1 : edist (a n ω) 0 = ENNReal.ofReal |a n ω| := by
      rw [edist_dist, Real.dist_eq, sub_zero]
    have h2 : edist (b n ω) 0 = ENNReal.ofReal (b n ω) := by
      rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (hb0 n ω)]
    rw [h2]
    refine (hle n ω).trans (add_le_add ?_ le_rfl)
    rw [← h1]
    exact le_measurableCover μ (fun ω => edist (a n ω) 0) ω
  · filter_upwards [ha, hc] with ω h1 h2
    have h3 := h1.add h2
    rw [zero_add] at h3
    exact h3

variable {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ν : ∀ n, Measure (W n)}
  [∀ n, IsProbabilityMeasure (ν n)]
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

omit [IsProbabilityMeasure μ] in
/-- `d_BL(ρ ∘ F⁻¹, ρ ∘ F'⁻¹) ≤ ∫ d(F, F') dρ`, in `[0, ∞]` and without integrability. -/
theorem ofReal_dBL_map_le_lintegral_edist {V : Type*} [MeasurableSpace V] (ρ : Measure V)
    [IsProbabilityMeasure ρ] {F F' : V → D} (hF : Measurable F) (hF' : Measurable F') :
    ENNReal.ofReal (dBL (ρ.map F) (ρ.map F')) ≤ ∫⁻ w, edist (F w) (F' w) ∂ρ := by
  by_cases htop : ∫⁻ w, edist (F w) (F' w) ∂ρ = ∞
  · rw [htop]; exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal (Real.iSup_le (fun h => ?_) ENNReal.toReal_nonneg)
  obtain ⟨h, hh⟩ := h
  have hhm : Measurable h := hh.2.continuous.measurable
  have hi : ∀ G : V → D, Measurable G → Integrable (fun w => h (G w)) ρ := fun G hG =>
    Integrable.of_bound (hhm.comp hG).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hh.1 _)
  simp only
  rw [integral_map hF.aemeasurable hhm.aestronglyMeasurable,
    integral_map hF'.aemeasurable hhm.aestronglyMeasurable,
    ← integral_sub (hi F hF) (hi F' hF')]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun w => |h (F w) - h (F' w)|)
    (Eventually.of_forall fun _ => abs_nonneg _)
    (continuous_abs.measurable.comp ((hhm.comp hF).sub (hhm.comp hF'))).aestronglyMeasurable]
  refine ENNReal.toReal_mono htop (lintegral_mono fun w => ?_)
  have := hh.2.edist_le_mul (F w) (F' w)
  rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at this
  exact this

/-- **Transfer of `ProdCondWeakConvOuterAS` along a perturbation**: if `Yₙ` satisfies
`ProdCondWeakConvOuterAS` and the sections of `Yₙ` and `Y'ₙ` are measurable, and
`d(Y'ₙ(ω, w), Yₙ(ω, w)) ≤ |Tₙ(w)| Δₙ(ω)` with measurable `Tₙ` of bounded mean
`∫ |Tₙ| dνₙ ≤ C < ∞` and measurable `Δₙ → 0` almost surely, then `Y'ₙ` satisfies
`ProdCondWeakConvOuterAS` with the same limit. No joint measurability of `Y'ₙ` is needed. -/
theorem ProdCondWeakConvOuterAS.of_edist_le {Y Y' : ∀ n, Ω → W n → D} {L : Measure D}
    [IsProbabilityMeasure L] (h : ProdCondWeakConvOuterAS μ ν Y atTop L)
    (hY : ∀ n ω, Measurable (Y n ω)) (hY' : ∀ n ω, Measurable (Y' n ω))
    {T : ∀ n, W n → ℝ} (hT : ∀ n, Measurable (T n)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hTC : ∀ n, ∫⁻ w, ENNReal.ofReal |T n w| ∂ν n ≤ C)
    {Δ : ℕ → Ω → ℝ≥0∞} (hΔm : ∀ n, Measurable (Δ n))
    (hΔ : ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0))
    (hdist : ∀ n ω w, edist (Y' n ω w) (Y n ω w) ≤ ENNReal.ofReal |T n w| * Δ n ω) :
    ProdCondWeakConvOuterAS μ ν Y' atTop L := by
  rw [prodCondWeakConvOuterAS_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hcond : ∀ (Z : ∀ n, Ω → W n → D), (∀ n ω, Measurable (Z n ω)) → ∀ n ω,
      condBLDist (ν n) (Z n) L ω = dBL ((ν n).map (Z n ω)) L :=
    fun Z hZ n ω => condBLDist_eq_dBL (hZ n ω).aemeasurable L
  have hint : ∀ n ω, ∫⁻ w, edist (Y' n ω w) (Y n ω w) ∂ν n ≤ Δ n ω * C := fun n ω =>
    calc ∫⁻ w, edist (Y' n ω w) (Y n ω w) ∂ν n
        ≤ ∫⁻ w, Δ n ω * ENNReal.ofReal |T n w| ∂ν n :=
          lintegral_mono fun w => (hdist n ω w).trans (le_of_eq (mul_comm _ _))
      _ = Δ n ω * ∫⁻ w, ENNReal.ofReal |T n w| ∂ν n :=
          lintegral_const_mul _ ((continuous_abs.measurable.comp (hT n)).ennreal_ofReal)
      _ ≤ Δ n ω * C := by gcongr; exact hTC n
  refine ⟨?_, fun g hg => ?_⟩
  · refine tendstoAlmostUniformly_of_le_add h1 (fun n ω => ?_)
      (c := fun n ω => Δ n ω * C) (fun n => (hΔm n).mul_const C) ?_ (fun n ω => ?_)
    · rw [hcond Y' hY' n ω]; exact dBL_nonneg _ _
    · filter_upwards [hΔ] with ω hω
      simpa using ENNReal.Tendsto.mul_const hω (Or.inr hC)
    · have : IsProbabilityMeasure ((ν n).map (Y n ω)) :=
        (Measure.isProbabilityMeasure_map_iff (hY n ω).aemeasurable).2 inferInstance
      have : IsProbabilityMeasure ((ν n).map (Y' n ω)) :=
        (Measure.isProbabilityMeasure_map_iff (hY' n ω).aemeasurable).2 inferInstance
      rw [hcond Y' hY' n ω, hcond Y hY n ω, abs_of_nonneg (dBL_nonneg _ _)]
      calc ENNReal.ofReal (dBL ((ν n).map (Y' n ω)) L)
          ≤ ENNReal.ofReal (dBL ((ν n).map (Y' n ω)) ((ν n).map (Y n ω)) +
              dBL ((ν n).map (Y n ω)) L) :=
            ENNReal.ofReal_le_ofReal (dBL_triangle _ _ _)
        _ ≤ ENNReal.ofReal (dBL ((ν n).map (Y' n ω)) ((ν n).map (Y n ω))) +
              ENNReal.ofReal (dBL ((ν n).map (Y n ω)) L) := ENNReal.ofReal_add_le
        _ ≤ Δ n ω * C + ENNReal.ofReal (dBL ((ν n).map (Y n ω)) L) :=
            add_le_add ((ofReal_dBL_map_le_lintegral_edist _ (hY' n ω) (hY n ω)).trans
              (hint n ω)) le_rfl
        _ = _ := add_comm _ _
  · set B : ℕ → Set Ω := fun n => {ω | Δ n ω = ∞} with hB
    have hBm : ∀ n, MeasurableSet (B n) := fun n => hΔm n (measurableSet_singleton ∞)
    have key : ∀ n, ∀ᵐ ω ∂μ, condCoverGap μ (ν n) (fun p => g (Y' n p.1 p.2)) ω ≤
        condCoverGap μ (ν n) (fun p => g (Y n p.1 p.2)) ω +
          ENNReal.ofReal (2 * (Δ n ω).toReal) * C + 4 * (B n).indicator 1 ω := by
      intro n
      obtain ⟨U₁, V₁, hU₁, hV₁, hV₁T, hTU₁, -, -, hI₁⟩ :=
        exists_sandwich_lintegral_le_condCoverGap (ν := ν n) μ
          (T := fun p => g (Y n p.1 p.2)) (fun p => hg.1 _)
      set β : Ω × W n → ℝ := fun p => (B n).indicator (fun _ => (1 : ℝ)) p.1 with hβ
      set E : Ω × W n → ℝ := fun p => |T n p.2| * (Δ n p.1).toReal with hE
      have hβm : Measurable β := (measurable_const.indicator (hBm n)).comp measurable_fst
      have hEm : Measurable E :=
        ((continuous_abs.measurable.comp (hT n)).comp measurable_snd).mul
          ((hΔm n).ennreal_toReal.comp measurable_fst)
      have hE0 : ∀ p, 0 ≤ E p := fun p => mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
      have hclose : ∀ p, |g (Y' n p.1 p.2) - g (Y n p.1 p.2)| ≤ E p + 2 * β p := by
        rintro ⟨ω, w⟩
        by_cases hω : ω ∈ B n
        · have hb : β (ω, w) = 1 := by simp [hβ, hω]
          rw [hb]
          linarith [abs_sub (g (Y' n ω w)) (g (Y n ω w)), hg.1 (Y' n ω w), hg.1 (Y n ω w),
            hE0 (ω, w)]
        · have hb : β (ω, w) = 0 := by simp [hβ, hω]
          have hfin : Δ n ω ≠ ∞ := hω
          have h1 : ENNReal.ofReal |g (Y' n ω w) - g (Y n ω w)| ≤
              edist (Y' n ω w) (Y n ω w) := by
            have := hg.2.edist_le_mul (Y' n ω w) (Y n ω w)
            rwa [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at this
          have h2 := h1.trans (hdist n ω w)
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (abs_nonneg _)] at h2
          rw [hb, mul_zero, add_zero]
          exact (ENNReal.ofReal_le_ofReal_iff (hE0 (ω, w))).1 h2
      have hVT : ∀ p, V₁ p - E p - 2 * β p ≤ g (Y' n p.1 p.2) := fun p => by
        linarith [hV₁T p, (abs_le.1 (hclose p)).1]
      have hTU : ∀ p, g (Y' n p.1 p.2) ≤ U₁ p + E p + 2 * β p := fun p => by
        linarith [hTU₁ p, (abs_le.1 (hclose p)).2]
      filter_upwards [condCoverGap_ae_le_of_sandwich (μ := μ) (ν := ν n)
        (T := fun p => g (Y' n p.1 p.2)) (U := fun p => U₁ p + E p + 2 * β p)
        (V := fun p => V₁ p - E p - 2 * β p) ((hU₁.add hEm).add (hβm.const_mul 2))
        ((hV₁.sub hEm).sub (hβm.const_mul 2)) hVT hTU] with ω hω
      refine hω.trans ?_
      have hA : Measurable fun w => ENNReal.ofReal (U₁ (ω, w) - V₁ (ω, w)) :=
        ((hU₁.comp measurable_prodMk_left).sub (hV₁.comp measurable_prodMk_left)).ennreal_ofReal
      have hTm : Measurable fun w => ENNReal.ofReal |T n w| :=
        (continuous_abs.measurable.comp (hT n)).ennreal_ofReal
      calc ∫⁻ w, ENNReal.ofReal ((U₁ (ω, w) + E (ω, w) + 2 * β (ω, w)) -
            (V₁ (ω, w) - E (ω, w) - 2 * β (ω, w))) ∂ν n
          ≤ ∫⁻ w, (ENNReal.ofReal (U₁ (ω, w) - V₁ (ω, w)) +
              ENNReal.ofReal (2 * (Δ n ω).toReal) * ENNReal.ofReal |T n w| +
              4 * (B n).indicator 1 ω) ∂ν n := by
            refine lintegral_mono fun w => ?_
            have e1 : (U₁ (ω, w) + E (ω, w) + 2 * β (ω, w)) -
                (V₁ (ω, w) - E (ω, w) - 2 * β (ω, w)) = (U₁ (ω, w) - V₁ (ω, w)) +
                (2 * (Δ n ω).toReal) * |T n w| + 4 * β (ω, w) := by
              simp only [hE]; ring
            rw [e1]
            refine (ENNReal.ofReal_add_le).trans (add_le_add ((ENNReal.ofReal_add_le).trans
              (add_le_add le_rfl (le_of_eq (ENNReal.ofReal_mul (by positivity))))) ?_)
            by_cases hωB : ω ∈ B n
            · simp [hβ, hωB]
            · simp [hβ, hωB]
        _ = ∫⁻ w, ENNReal.ofReal (U₁ (ω, w) - V₁ (ω, w)) ∂ν n +
              ENNReal.ofReal (2 * (Δ n ω).toReal) * ∫⁻ w, ENNReal.ofReal |T n w| ∂ν n +
              4 * (B n).indicator 1 ω := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_left hA, lintegral_const_mul _ hTm]
        _ ≤ _ := by
            gcongr
            · exact hI₁ ω
            · exact hTC n
    filter_upwards [ae_all_iff.2 key, h2 g hg, hΔ] with ω hk hg0 hΔω
    have hr : Tendsto (fun n => (Δ n ω).toReal) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hΔω
      rw [ENNReal.toReal_zero] at this
      exact this
    have hc : Tendsto (fun n => ENNReal.ofReal (2 * (Δ n ω).toReal) * C) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hr.const_mul 2)) (Or.inr hC)
      simpa using this
    have hi : Tendsto (fun n => 4 * (B n).indicator (1 : Ω → ℝ≥0∞) ω) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hΔω.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))] with n hn
      have : ω ∉ B n := fun h => by
        have h' : Δ n ω = ∞ := h
        rw [h'] at hn; exact absurd hn (by simp)
      simp [this]
    have hsum := (hg0.add hc).add hi
    simp only [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) hk

end Transfer

/-! ### The multiplier process and the weighted bootstrap with the same weights -/

section Multiplier

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- `𝔾ₙ f = √n (ℙₙ − P) f` along a sample: `empProc_eq_sqrt_mul` with the empirical mean
written as `empDev`. -/
theorem empProc_eq_sqrt_mul_empDev {Ω : Type*} (X : ℕ → Ω → 𝒳)
    (f : 𝒳 → ℝ) (n : ℕ) (ω : Ω) :
    empProc P f (fun i : Fin n => X i ω) = √(n : ℝ) * empDev P X n f ω := by
  rw [empProc_eq_sqrt_mul]
  unfold empDev
  rw [Fin.sum_univ_eq_sum_range (fun i => f (X i ω)) n]

/-- **The multiplier process and the weighted bootstrap at the same weights**: with
`𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{xᵢ} − P)` and `Ĝₙ = n^{-1/2} ∑ (ξᵢ − ξ̄) δ_{xᵢ}`,
`‖𝔾'ₙ − Ĝₙ‖_𝓕 = |n^{-1/2} ∑ ξᵢ| ‖ℙₙ − P‖_𝓕`; here bounded by `|n^{-1/2} ∑ ξᵢ| S` for any
`S ≥ ‖ℙₙ − P‖_𝓕 = sup_f n^{-1/2} |𝔾ₙ f|`. -/
theorem edist_multProcCenteredLInf_exchProc_le (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) (ξ : Fin n → ℝ) {S : ℝ≥0∞}
    (hS : ∀ f ∈ 𝓕, ENNReal.ofReal ((√(n : ℝ))⁻¹ * |empProc P f x|) ≤ S) :
    edist (multProcCenteredLInf P hGi hG (fun i => (ξ i, x i))) (exchProc hG x ξ) ≤
      ENNReal.ofReal |(√(n : ℝ))⁻¹ * ∑ i, ξ i| * S := by
  have heq : multProcCenteredLInf P hGi hG (fun i => (ξ i, x i)) - exchProc hG x ξ =
      ((n : ℝ)⁻¹ * ∑ i, ξ i) • empProcLInf P hGi hG x := by
    rw [show exchProc hG x ξ = multProcLInf hG (fun i => (ξ i - (n : ℝ)⁻¹ * ∑ j, ξ j, x i))
      from rfl, wildProc_eq hGi hG x ξ, sub_sub_cancel]
  rw [edist_dist, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hinv : (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn'.le]
  by_cases hT : ENNReal.ofReal |(√(n : ℝ))⁻¹ * ∑ i, ξ i| = 0
  · have h0 : (√(n : ℝ))⁻¹ * ∑ i, ξ i = 0 := by
      rw [ENNReal.ofReal_eq_zero] at hT
      exact abs_nonpos_iff.1 hT
    rw [hinv, mul_assoc, h0, mul_zero, abs_zero, zero_mul, ENNReal.ofReal_zero]
    exact zero_le
  by_cases hS' : S = ∞
  · rw [hS', ENNReal.mul_top hT]; exact le_top
  set s := S.toReal with hs_def
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hnorm : ‖empProcLInf P hGi hG x‖ ≤ √(n : ℝ) * s := by
    refine lp.norm_le_of_forall_le (by positivity) fun f => ?_
    rw [empProcLInf_apply, Real.norm_eq_abs]
    have h1 := hS f f.2
    rw [← ENNReal.ofReal_toReal hS', ENNReal.ofReal_le_ofReal_iff hs0] at h1
    rw [inv_mul_le_iff₀ hs] at h1
    exact h1
  rw [← ENNReal.ofReal_toReal hS', ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |(n : ℝ)⁻¹ * ∑ i, ξ i| * ‖empProcLInf P hGi hG x‖
      ≤ |(n : ℝ)⁻¹ * ∑ i, ξ i| * (√(n : ℝ) * s) := by gcongr
    _ = |(√(n : ℝ))⁻¹ * ∑ i, ξ i| * s := by
        rw [hinv, mul_assoc, abs_mul ((√(n : ℝ))⁻¹),
          abs_of_pos (inv_pos.2 hs)]
        field_simp

end Multiplier

/-! ### Theorem 2.9.7, (i) ⇒ (ii) -/

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- **The conditional multiplier CLT outer almost surely, limit given** (van der Vaart and
Wellner (2023), Theorem 2.9.7, (i) ⇒ (ii), p. 273, both clauses): for i.i.d. `X₀, X₁, …` with
law `P`, a pointwise measurable class (Example 2.3.4, p. 174) with an envelope `G ∈ L₂(P)`,
finite `L₂(P)`-nets (`hnet`), the Rademacher equicontinuity condition `hrad`, a measurable
majorant `Δₙ ≥ ‖ℙₙ − P‖_𝓕` tending to zero almost surely (`hGC`, the Glivenko–Cantelli
property), and i.i.d. multipliers with law `R` of mean zero and `‖ξ‖_{2,1} < ∞`, the multiplier
process `𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` satisfies `ProdCondWeakConvOuterAS` with limit any
`ν` that has the Gaussian marginals of `σ 𝔾` (`σ² = ∫ ξ² dR`, `hνm`) and `L₂(P)`-uniformly
continuous paths (`hνc`). Proved by comparison with the exchangeable bootstrap at the same
weights (see the module docstring). -/
theorem prodCondWeakConvOuterAS_multProcCenteredLInf (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (hGC : ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ 𝓕, ENNReal.ofReal |empDev P X n f ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0))
    (R : Measure ℝ) [IsProbabilityMeasure R] (hR0 : ∫ x, x ∂R = 0)
    (hL : lorentzNorm R 2 ≠ ∞) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂R) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ProdCondWeakConvOuterAS μ (fun n => Measure.pi fun _ : Fin n => R)
      (fun n ω ξ => multProcCenteredLInf P (hG2.integrable one_le_two) hG
        (fun i : Fin n => (ξ i, X i ω))) atTop ν := by
  obtain ⟨hQ, hL2, hlay, hmax, hW2⟩ := pi_exchangeableWeightConditions R hL
  have hτ : ∫ x, x ^ 2 ∂R - (∫ x, x ∂R) ^ 2 = ∫ x, x ^ 2 ∂R := by rw [hR0]; ring
  rw [hτ] at hW2
  have hex := prodCondWeakConvOuterAS_exchProc rankCLT hX hind hid hP hpm hG2 hG hnet hrad
    (fun n => Measure.pi fun _ : Fin n => R) hQ hL2 hlay hmax hW2 hνm hνc
  obtain ⟨Δ, hΔm, hΔle, hΔ⟩ := hGC
  have h2 : MemLp id 2 R := memLp_id_two_of_lorentzNorm_ne_top R hL
  refine hex.of_edist_le (fun n ω => (continuous_exchProc hG _).measurable)
    (fun n ω => (continuous_multProcCenteredLInf_weights _ hG _).measurable)
    (T := fun n ξ => (√(n : ℝ))⁻¹ * ∑ i, ξ i) (fun n => by fun_prop)
    (C := 1 + ENNReal.ofReal (∫ x, x ^ 2 ∂R)) (by simp)
    (fun n => lintegral_ofReal_abs_inv_sqrt_sum_le R h2 hR0 n) hΔm hΔ fun n ω ξ => ?_
  refine edist_multProcCenteredLInf_exchProc_le _ hG _ ξ fun f hf => (le_trans ?_ (hΔle n ω))
  refine le_trans ?_ (le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓕) =>
    ENNReal.ofReal |empDev P X n f ω|) f hf le_rfl)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [empProc_eq_sqrt_mul_empDev, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [inv_mul_cancel₀ (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne', one_mul]

/-- **Donsker classes are weak Glivenko–Cantelli**: under finite `L₂(P)`-nets and asymptotic
equicontinuity of `𝔾ₙ` (the library's form of the Donsker property), `‖ℙₙ − P‖_𝓕 → 0` in outer
probability, since `𝔾ₙ` is asymptotically tight (Lemma 2.3.9 direction of Theorem 1.5.7) and
`‖ℙₙ − P‖_𝓕 = n^{-1/2} ‖𝔾ₙ‖_𝓕`. -/
theorem tendsto_measure_exists_lt_abs_empDev_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ 𝓕, x < |empDev P X n f ω|}) atTop (𝓝 0) := by
  subst hP
  have hat := asymptoticallyTight_empProcLInf hX hind hid hFm hGi hG hf2 hnet haec
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_inv_sqrt_mul_norm_lt hat hx) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measure_mono fun ω hω => ?_
  obtain ⟨f, hf, hlt⟩ := hω
  show x < (√(n : ℝ))⁻¹ * ‖empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)‖
  have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i ω)) ⟨f, hf⟩
  rw [empProcLInf_apply, empProc_eq_sqrt_mul_empDev, Real.norm_eq_abs, abs_mul,
    abs_of_pos hs] at h1
  calc x < |empDev (μ.map (X 0)) X n f ω| := hlt
    _ = (√(n : ℝ))⁻¹ * (√(n : ℝ) * |empDev (μ.map (X 0)) X n f ω|) := by
        rw [inv_mul_cancel_left₀ hs.ne']
    _ ≤ _ := by gcongr

/-- **Theorem 2.9.7, (i) ⇒ (ii), for Donsker classes, general sample space** (van der Vaart
and Wellner (2023), p. 273): for i.i.d. `X₀, X₁, …` with law `P`, a pointwise measurable class
with an envelope `G ∈ L₂(P)`, finite `L₂(P)`-nets (`hnet`) and asymptotically
`L₂(P)`-equicontinuous empirical process (`haec`), whose empirical process converges weakly to
`ν`, a measurable majorant of `‖ℙₙ − P‖_𝓕` tending to zero almost surely (`hGC`), and i.i.d.
multipliers of mean zero, variance one and `‖ξ‖_{2,1} < ∞`, the multiplier process satisfies
`ProdCondWeakConvOuterAS` with limit `ν`. -/
theorem prodCondWeakConvOuterAS_multProcCenteredLInf_of_donsker (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf P (hG2.integrable one_le_two) hG
      (fun i : Fin n => X i ω)) atTop ν)
    (hGC : ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ 𝓕, ENNReal.ofReal |empDev P X n f ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0))
    (R : Measure ℝ) [IsProbabilityMeasure R] (hR0 : ∫ x, x ∂R = 0)
    (hR1 : ∫ x, x ^ 2 ∂R = 1) (hL : lorentzNorm R 2 ≠ ∞) :
    ProdCondWeakConvOuterAS μ (fun n => Measure.pi fun _ : Fin n => R)
      (fun n ω ξ => multProcCenteredLInf P (hG2.integrable one_le_two) hG
        (fun i : Fin n => (ξ i, X i ω))) atTop ν := by
  subst hP
  have hGi := hG2.integrable one_le_two
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  have hradΩ := exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec
  have hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) y
        ∂(Measure.pi fun _ : Fin k => μ.map (X 0)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, K₀, hK⟩ := hradΩ ε hε
    refine ⟨δ, hδ, K₀, fun k hk => le_trans ?_ (hK k hk)⟩
    rw [← map_fun_eq_pi hX hind hid (g := fun i : Fin k => (i : ℕ)) Fin.val_injective]
    exact lintegral_map_le _ (measurable_pi_iff.2 fun i : Fin k => hX i).aemeasurable
  have hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      ((∫ x, x ^ 2 ∂R) • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) := fun k φ => by
    rw [hR1, one_smul]
    exact map_coordVec_eq_multivariateGaussian_of_weakConv hX hind hid hpm.1 hGi hG hf2 hw φ
  exact prodCondWeakConvOuterAS_multProcCenteredLInf hX hind hid rfl hpm hG2 hG hnet hrad hGC R
    hR0 hL hνm (ae_uniformContinuous_empProcLInf_limit hGi hG hf2 haec hw)

end Main

/-! ### The canonical space: `P`-Donsker classes -/

section Canonical

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Theorem 2.9.7, (i) ⇒ (ii), both clauses** (van der Vaart and Wellner (2023), p. 273):
on the canonical space `(𝒳^∞, P^∞)`, let `𝓕` be a pointwise measurable (Example 2.3.4, p. 174)
`P`-Donsker class (`IsDonsker`, p. 130) with an envelope `H ∈ L₂(P)`, and `ν` the weak limit of
`𝔾ₙ`. For i.i.d. multipliers with a law `R` of mean zero, variance one and `‖ξ‖_{2,1} < ∞`, the
multiplier process `𝔾'ₙ = n^{-1/2} ∑ ξᵢ (δ_{Xᵢ} − P)` satisfies
`sup_{h ∈ BL₁} |E_ξ h(𝔾'ₙ) − ∫ h dν| →as* 0` and `E_ξ h(𝔾'ₙ)* − E_ξ h(𝔾'ₙ)_* → 0` almost surely
for every `h ∈ BL₁` (`ProdCondWeakConvOuterAS`). Deviations: pointwise measurability and an
`L₂(P)` envelope of `𝓕` in place of the book's `P*‖f − Pf‖²_𝓕 < ∞` (equivalent when the means
are bounded; the equivalence with the book's condition is
`isDonsker_and_lintegral_centeredSup_sq_iff_exists_prodCondWeakConvOuterAS`). The
Glivenko–Cantelli property used in the proof is derived from the Donsker property and the
envelope. -/
theorem IsDonsker.prodCondWeakConvOuterAS_multProcCenteredLInf (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {H : 𝒳 → ℝ} (hH2 : MemLp H 2 P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (hB : IsPointwiseCenteredBounded P 𝓕)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν)
    (R : Measure ℝ) [IsProbabilityMeasure R] (hR0 : ∫ x, x ∂R = 0)
    (hR1 : ∫ x, x ^ 2 ∂R = 1) (hL : lorentzNorm R 2 ≠ ∞) :
    ProdCondWeakConvOuterAS (canonLaw P) (fun n => Measure.pi fun _ : Fin n => R)
      (fun n ω ξ => multProcCenteredLInf P (hH2.integrable one_le_two) hH
        (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν := by
  have hHi := hH2.integrable one_le_two
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hpm.1 f hf)
  obtain ⟨-, hnet, haec⟩ := hD.isDonskerL2 hpm.1 hf2 fun _ hf =>
    abs_integral_le_integral_of_envelope hHi hH hf
  have hFi : ∀ f ∈ 𝓕, Integrable f P := fun f hf => (hf2 f hf).integrable one_le_two
  have hW : IsWeakGlivenkoCantelli P 𝓕 := ⟨hFi, fun x hx =>
    tendsto_measure_exists_lt_abs_empDev_of_donsker measurable_canonSample
      (iIndepFun_canonSample P) (identDistrib_canonSample P) (map_canonSample P 0) hpm.1 hHi hH
      hf2 hnet haec hx⟩
  exact prodCondWeakConvOuterAS_multProcCenteredLInf_of_donsker measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) (map_canonSample P 0) hpm hH2 hH hnet
    haec hw (hW.isGlivenkoCantelli_of_integrable hHi hH).2 R hR0 hR1 hL

end Canonical

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of Theorem 2.9.7, (i) ⇒ (ii)**: for every law `P` on `ℝ`, the rational
half-line indicators `{1_{[q, ∞)} : q ∈ ℚ}` form a pointwise measurable `P`-Donsker class with
the envelope `1 ∈ L₂(P)`, and with Rademacher multipliers (mean `0`, variance `1`,
`‖ξ‖_{2,1} = 1`) the multiplier process satisfies `ProdCondWeakConvOuterAS` with limit the law
`ν` of the `P`-Brownian bridge. -/
theorem exists_prodCondWeakConvOuterAS_multProcCenteredLInf_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ hB : IsPointwiseCenteredBounded P ratHalfLineClass,
      ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ProdCondWeakConvOuterAS (canonLaw P) (fun n => Measure.pi fun _ : Fin n => radLaw)
        (fun n ω ξ => multProcCenteredLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hD : IsDonsker P ratHalfLineClass :=
    (isDonskerL2_ratHalfLineClass P).isDonsker hm (integrable_const 1) ratHalfLineClass_le_one
  obtain ⟨hB, ν, hν, htight, hw⟩ := id hD
  have : IsProbabilityMeasure ν := hν
  have hL : lorentzNorm radLaw 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lorentzNorm_le_of_ae_abs_le (c := 1) ?_)
    filter_upwards [radLaw_abs_eq_one] with x hx
    exact hx.le
  exact ⟨hB, ν, hν, htight, hw, hD.prodCondWeakConvOuterAS_multProcCenteredLInf hpm
    (memLp_const 1) ratHalfLineClass_le_one hB hw radLaw integral_radLaw integral_sq_radLaw hL⟩

end Examples

/-! ### Lemma 2.9.5 in the book's normalization -/

section Lemma295

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}

/-- **Lemma 2.9.5** (p. 270) in the book's normalization `E ξ = 0`, `E ξ² = 1`: for i.i.d.
random vectors `Z₀, Z₁, …` in `ℝᵏ` with `E Z₀ = 0` and `E‖Z₀‖² < ∞`, independent of the
i.i.d. multipliers, the conditional law of `n^{-1/2} ∑_{i<n} ξᵢ Zᵢ` given `Z₀, Z₁, …` converges
weakly to `N(0, cov Z₀)` for almost every sequence `Z₀, Z₁, …`. This is
`ae_tendsto_multMeanLaw` (any multiplier variance `σ²`, limit `N(0, σ² cov Z₀)`) at `σ² = 1`;
the finite second moment of the multipliers follows from `∫ ξ² dQ = 1`. -/
theorem ae_tendsto_multMeanLaw_of_integral_sq_eq_one [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (h2 : MemLp (Y 0) 2 μ) (hmean : μ[Y 0] = 0)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0)
    (hQ1 : ∫ x, x ^ 2 ∂Q = 1) :
    ∀ᵐ ω ∂μ, Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))
      (fun n => ⟨multMeanLaw Q (fun i => Y i ω) n, inferInstance⟩) atTop
      (𝓝 ⟨multivariateGaussian 0 (covMatrix μ (Y 0)), inferInstance⟩) := by
  have hint : Integrable (fun x : ℝ => x ^ 2) Q := by
    by_contra hni
    rw [integral_undef hni] at hQ1
    exact zero_ne_one hQ1
  have hQ2 : MemLp id 2 Q := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hint
  have h := ae_tendsto_multMeanLaw Y hind hid h2 hmean hQ2 hQ0
  simp only [hQ1, one_smul] at h
  exact h

end Lemma295

end EmpiricalProcess
