/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootWeightedIndexTheorem

/-!
# Cattaneo, Jansson and Nagasawa (2020): display (9) for `n`-dependent weighted index criteria

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Condition CRA (p. 2209) and Theorem 1,
display (9) (p. 2210), for the criteria

`mₙ(z, θ) = wₙ(z) 1(x₁(z) + ⟪x₂(z), θ⟫ ≥ 0)`

with weights `wₙ` that depend on `n`, normalized by `qₙ > 0` with `nqₙ = rₙ³`. This is the
setting of the conditional maximum score estimator of Section 4.3, where
`wₙ(z) = y Kₙ(w)`, `Kₙ(w) = κ(w/bₙ)/bₙᵈ` and `qₙ = bₙᵈ` (Supplemental Material, Corollary CMS,
pp. 22–24; see `EmpiricalProcess.Literature.CubeRootCondMaxScore`).

## Condition CRA, verified

* (i) and (iii), manageability: the uniform entropy bound of the weighted VC classes, with
  constants not depending on the weight (`exists_uniformEntropyIntegral_indexTilt_le`), and
  Pollard's maximal inequality (`exists_pollard_indexTilt`) for each `n`.
* (iii), the moment bound `qₙ E(|wₙ| d̄^δ)² ≤ 2B_ψ δ E‖x₂‖`, from a bounded weighted conditional
  density `ψₙ` of the weight `√qₙ wₙ` (`integral_sq_mul_band_le_of_weightDensity`).
* (iv), the covariance limit `rₙqₙ E[(mₙ(θ₀ + s/rₙ) − mₙ(θ₀))(mₙ(θ₀ + t/rₙ) − mₙ(θ₀))] →
  C(s, t) = indexCov P x₂ ψ θ₀ s t`, when `ψₙ(x₂, ·) → ψ(x₂, −⟪x₂, θ₀⟫)` locally uniformly at the
  index for almost every `x₂` (`tendsto_indexCov_seq`).
* (v): the Lindeberg condition from `qₙ|wₙ| ≤ C̄` (the paper: `qₙ d̄ₙ ≤ sup|κ|`, p. 24), and the
  Lipschitz bound `E|mₙ(θ) − mₙ(θ')| ≤ 2B_φ E‖x₂‖ ‖θ − θ'‖` from a bounded weighted density `φₙ`
  of the weight `√|wₙ|`.
* The near maximizers of the paper's criterion are near maximizers of the tilted one when
  `|wₙ| ≤ Wₙ` with `qₙWₙ` bounded (`tendsto_near_indexTilt_iff_indexCrit_seq`).

The population parts of Condition CRA (i)–(ii) (`Mₙ → M₀` uniformly, the derivatives of `Mₙ`,
`rₙ ∂Mₙ(θ₀) → 0`, positive definiteness) enter as hypotheses in the paper's form.

## Main declarations

* `tendsto_inv_mul_intervalIntegral_of_locUnif`, `integral_sq_mul_band_le_of_weightDensity`,
  `tendsto_indexCov_seq`, `tendsto_near_indexTilt_iff_indexCrit_seq`.
* `weakConv_indexEstimator_argmax_seq`: **Theorem 1, display (9)**, for `n`-dependent weighted
  index criteria.

**Literature input.** None.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Averages of locally uniformly convergent functions over shrinking intervals -/

section Average

/-- **Averages over shrinking intervals of locally uniformly convergent functions**: if the
`gₙ` are bounded and measurable and `gₙ → L` uniformly near `t₀` (for every `ε > 0` there is
`ρ > 0` with `|gₙ(x) − L| ≤ ε` for `|x − t₀| < ρ` and all large `n`), `δₙ → 0`, `δₙ > 0`, then
`δₙ⁻¹ ∫_{t₀ + δₙa}^{t₀ + δₙb} gₙ → (b − a) L`. -/
theorem tendsto_inv_mul_intervalIntegral_of_locUnif {g : ℕ → ℝ → ℝ} {t0 L : ℝ}
    (hgm : ∀ n, Measurable (g n)) {B : ℝ} (hgB : ∀ n x, |g n x| ≤ B)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x, |x - t0| < ρ → |g n x - L| ≤ ε)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ᶠ n in atTop, 0 < δ n) (a b : ℝ) :
    Tendsto (fun n => (δ n)⁻¹ * ∫ x in t0 + δ n * a..t0 + δ n * b, g n x) atTop
      (𝓝 ((b - a) * L)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D := |b - a| + 1 with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨ρ, hρ, hρg⟩ := hg (ε / (2 * D)) (by positivity)
  set V := |a| + |b| + 1 with hVdef
  have hδρ : ∀ᶠ n in atTop, V * δ n < ρ := by
    have : Tendsto (fun n => V * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul V
    exact this.eventually (gt_mem_nhds hρ)
  filter_upwards [hδpos, hδρ, hρg] with n hn hVn hgn
  set lo := t0 + δ n * a
  set hi := t0 + δ n * b
  have hint : IntervalIntegrable (g n) volume lo hi :=
    (intervalIntegrable_const (c := B)).mono_fun' (hgm n).aestronglyMeasurable
      (ae_of_all _ fun x => (le_of_eq (Real.norm_eq_abs _)).trans (hgB n x))
  set I := ∫ x in lo..hi, (g n x - L) with hIdef
  have hsplit : ∫ x in lo..hi, g n x = I + δ n * (b - a) * L := by
    rw [hIdef, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [lo, hi]
    ring
  have hbd : ∀ x ∈ Set.uIoc lo hi, ‖g n x - L‖ ≤ ε / (2 * D) := by
    intro x hx
    have hx' := Set.uIoc_subset_uIcc hx
    rw [Set.mem_uIcc] at hx'
    have ha1 : δ n * a ≤ δ n * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hn.le
    have ha2 : -(δ n * |a|) ≤ δ n * a := by nlinarith [neg_abs_le a]
    have hb1 : δ n * b ≤ δ n * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hn.le
    have hb2 : -(δ n * |b|) ≤ δ n * b := by nlinarith [neg_abs_le b]
    have ha0 : 0 ≤ δ n * |a| := mul_nonneg hn.le (abs_nonneg a)
    have hb0 : 0 ≤ δ n * |b| := mul_nonneg hn.le (abs_nonneg b)
    have h1 : |x - t0| ≤ δ n * (|a| + |b|) := by
      rw [abs_le, mul_add]
      simp only [lo, hi] at hx'
      rcases hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have h2 : |x - t0| < ρ := by
      calc |x - t0| ≤ δ n * (|a| + |b|) := h1
        _ ≤ V * δ n := by rw [hVdef]; nlinarith
        _ < ρ := hVn
    rw [Real.norm_eq_abs]
    exact hgn x h2
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [← hIdef, Real.norm_eq_abs] at hI
  have hlen : |hi - lo| = δ n * |b - a| := by
    rw [show hi - lo = δ n * (b - a) by simp only [lo, hi]; ring, abs_mul, abs_of_pos hn]
  rw [hlen] at hI
  rw [Real.dist_eq, hsplit]
  have e : (δ n)⁻¹ * (I + δ n * (b - a) * L) - (b - a) * L = (δ n)⁻¹ * I := by
    field_simp
    ring
  rw [e, abs_mul, abs_inv, abs_of_pos hn]
  calc (δ n)⁻¹ * |I| ≤ (δ n)⁻¹ * (ε / (2 * D) * (δ n * |b - a|)) := by gcongr
    _ = ε / (2 * D) * |b - a| := by field_simp
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg (b - a)]

end Average

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Band probabilities under a weighted density -/

section Band

variable {P : Measure Z} {v x1 : Z → ℝ} {x2 : Z → E} {ψ : E → ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- **Weighted band probabilities**: under a weighted conditional density `ψ ≤ B_ψ` of the
weight `v`, `E[v² 1(|x₁ + ⟪x₂, θ⟫| ≤ c‖x₂‖)] ≤ 2B_ψ c E‖x₂‖` for `c ≥ 0`. -/
theorem integral_sq_mul_band_le_of_weightDensity [IsFiniteMeasure P] (hv : Measurable v)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (hψ : HasIndexWeightDensity P v x1 x2 ψ)
    {Bψ : ℝ} (hψ0 : ∀ u t, 0 ≤ ψ u t) (hψB : ∀ u t, ψ u t ≤ Bψ)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) (θ : E) {c : ℝ} (hc : 0 ≤ c) :
    ∫ z, v z ^ 2 * msEnv θ c (indexPt x1 x2 z) ∂P ≤ 2 * Bψ * c * ∫ z, ‖x2 z‖ ∂P := by
  have hB : 0 ≤ Bψ := (hψ0 0 0).trans (hψB 0 0)
  set T : Set (E × ℝ) := {p | |p.2 + ⟪p.1, θ⟫| ≤ ‖p.1‖ * c}
  have hT : MeasurableSet T :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_msIndexPair θ))
      (measurable_fst.norm.mul measurable_const)
  have henv : ∀ z, msEnv θ c (indexPt x1 x2 z) = T.indicator 1 (x2 z, x1 z) := fun z => by
    simp only [msEnv, indexPt, msIndex, Set.indicator, T, mem_ofPred_eq, Pi.one_apply]
    exact if_congr Iff.rfl rfl rfl
  have hslice : ∀ u : E, volume (Prod.mk u ⁻¹' T) = ENNReal.ofReal (2 * (‖u‖ * c)) := by
    intro u
    have : Prod.mk u ⁻¹' T = Icc (-⟪u, θ⟫ - ‖u‖ * c) (-⟪u, θ⟫ + ‖u‖ * c) := by
      ext t; simp only [T, mem_preimage, mem_ofPred_eq, mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [this, Real.volume_Icc]; ring_nf
  have hm : Measurable fun z => v z ^ 2 * T.indicator (1 : E × ℝ → ℝ) (x2 z, x1 z) :=
    (hv.pow_const 2).mul ((measurable_one.indicator hT).comp (hx2.prodMk hx1))
  have h1 : ∫⁻ z, ENNReal.ofReal (v z ^ 2 * T.indicator (1 : E × ℝ → ℝ) (x2 z, x1 z)) ∂P ≤
      ENNReal.ofReal (2 * Bψ * c * ∫ z, ‖x2 z‖ ∂P) := by
    have e2 : (fun z => ENNReal.ofReal (v z ^ 2 * T.indicator (1 : E × ℝ → ℝ) (x2 z, x1 z))) =
        fun z => ENNReal.ofReal (v z ^ 2) * T.indicator (1 : E × ℝ → ℝ≥0∞) (x2 z, x1 z) := by
      funext z
      by_cases hz : (x2 z, x1 z) ∈ T
      · simp [indicator_of_mem hz]
      · simp [indicator_of_notMem hz]
    rw [e2, hψ _ (measurable_one.indicator hT)]
    calc ∫⁻ z, ∫⁻ t, T.indicator (1 : E × ℝ → ℝ≥0∞) (x2 z, t) * ENNReal.ofReal (ψ (x2 z) t)
          ∂volume ∂P
        ≤ ∫⁻ z, ENNReal.ofReal Bψ * volume (Prod.mk (x2 z) ⁻¹' T) ∂P := by
          refine lintegral_mono fun z => ?_
          calc ∫⁻ t, T.indicator (1 : E × ℝ → ℝ≥0∞) (x2 z, t) * ENNReal.ofReal (ψ (x2 z) t)
              ≤ ∫⁻ t, ENNReal.ofReal Bψ *
                  (Prod.mk (x2 z) ⁻¹' T).indicator (1 : ℝ → ℝ≥0∞) t := by
                refine lintegral_mono fun t => ?_
                by_cases ht : (x2 z, t) ∈ T
                · rw [indicator_of_mem ht,
                    indicator_of_mem (show t ∈ Prod.mk (x2 z) ⁻¹' T from ht)]
                  simp only [Pi.one_apply, one_mul, mul_one]
                  exact ENNReal.ofReal_le_ofReal (hψB _ _)
                · rw [indicator_of_notMem ht]; simp
            _ = ENNReal.ofReal Bψ * volume (Prod.mk (x2 z) ⁻¹' T) := by
                rw [lintegral_const_mul _ (measurable_one.indicator (measurable_prodMk_left hT)),
                  lintegral_indicator_one (measurable_prodMk_left hT)]
      _ = ENNReal.ofReal (∫ z, 2 * Bψ * c * ‖x2 z‖ ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hx2i.const_mul _)
            (Eventually.of_forall fun z => by positivity)]
          refine lintegral_congr fun z => ?_
          rw [hslice, ← ENNReal.ofReal_mul hB]; ring_nf
      _ = ENNReal.ofReal (2 * Bψ * c * ∫ z, ‖x2 z‖ ∂P) := by rw [integral_const_mul]
  have h2 := integral_eq_lintegral_of_nonneg_ae (μ := P)
    (f := fun z => v z ^ 2 * T.indicator (1 : E × ℝ → ℝ) (x2 z, x1 z))
    (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (indicator_nonneg
      (fun _ _ => zero_le_one) _)) hm.aestronglyMeasurable
  simp_rw [henv]
  rw [h2]
  have hEx : 0 ≤ ∫ z, ‖x2 z‖ ∂P := integral_nonneg fun z => norm_nonneg _
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal (by positivity)]

end Band

/-! ### Condition CRA (iv) for `n`-dependent weights -/

section CovarianceSeq

variable {P : Measure Z} {w : ℕ → Z → ℝ} {x1 : Z → ℝ} {x2 : Z → E} {f : E → ℝ → ℝ}
  {ψn : ℕ → E → ℝ → ℝ} {ψ : E → ℝ → ℝ}

/-- **Condition CRA (iv), the covariance display, for `n`-dependent weights**: if `√qₙ wₙ` has a
weighted conditional density `ψₙ ≤ B_ψ` and, for almost every `x₂`, `ψₙ(x₂, ·)` converges to
`ψ(x₂, −⟪x₂, θ₀⟫)` uniformly near `−⟪x₂, θ₀⟫`, then
`rₙqₙ E[(m̃ₙ(θ₀ + s/rₙ) − m̃ₙ(θ₀))(m̃ₙ(θ₀ + t/rₙ) − m̃ₙ(θ₀))] → C(s, t) = indexCov P x₂ ψ θ₀ s t`
for `rₙ → ∞` (the computation of the Supplemental Material, pp. 23–24, for conditional maximum
score, where `ψₙ` carries the kernel weight `bₙᵈ Kₙ(w)²`). -/
theorem tendsto_indexCov_seq [IsProbabilityMeasure P] (hw : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f) {B : ℝ} (hfB : ∀ v t, f v t ≤ B)
    {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n)
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψn n))
    (hψm : ∀ n, Measurable (Function.uncurry (ψn n)))
    {Bψ : ℝ} (hψ0 : ∀ n v t, 0 ≤ ψn n v t) (hψB : ∀ n v t, ψn n v t ≤ Bψ)
    (hx2i : Integrable (fun z => ‖x2 z‖) P) (θ0 : E)
    (hψc : ∀ᵐ z ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪x2 z, θ0⟫| < ρ → |ψn n (x2 z) x - ψ (x2 z) (-⟪x2 z, θ0⟫)| ≤ ε)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (s t : E) :
    Tendsto (fun n => r n * q n * ∫ z, (indexTiltCrit (w n) x1 x2 θ0 (θ0 + (r n)⁻¹ • s) z -
      indexTiltCrit (w n) x1 x2 θ0 θ0 z) * (indexTiltCrit (w n) x1 x2 θ0 (θ0 + (r n)⁻¹ • t) z -
        indexTiltCrit (w n) x1 x2 θ0 θ0 z) ∂P) atTop (𝓝 (indexCov P x2 ψ θ0 s t)) := by
  have hfv : ∀ n v, Measurable (ψn n v) := fun n v =>
    (hψm n).comp (measurable_const.prodMk measurable_id)
  have hfvB : ∀ n v x, |ψn n v x| ≤ Bψ := fun n v x => by
    rw [abs_of_nonneg (hψ0 n v x)]; exact hψB n v x
  have hB : 0 ≤ Bψ := (hψ0 0 0 0).trans (hψB 0 0 0)
  set lo : ℝ → E → ℝ := fun ρ v => msLo (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫) with hlo
  set hi : ℝ → E → ℝ := fun ρ v => msHi (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫) with hhi
  set T : ℝ → Set (E × ℝ) := fun ρ =>
    {p | lo ρ p.1 ≤ p.2 + ⟪p.1, θ0⟫ ∧ p.2 + ⟪p.1, θ0⟫ < hi ρ p.1} with hT
  have h1m : Measurable fun v : E => ⟪v, s⟫ := (continuous_id.inner continuous_const).measurable
  have h2m : Measurable fun v : E => ⟪v, t⟫ := (continuous_id.inner continuous_const).measurable
  have hloM : ∀ ρ, Measurable (lo ρ) := fun ρ => by
    simp only [hlo, msLo]
    exact (((measurable_const.mul h1m).max measurable_const).min
      ((measurable_const.mul h2m).max measurable_const)).neg
  have hhiM : ∀ ρ, Measurable (hi ρ) := fun ρ => by
    simp only [hhi, msHi]
    exact ((measurable_const.mul h1m).neg.max measurable_const).min
      ((measurable_const.mul h2m).neg.max measurable_const)
  have hTm : ∀ ρ, MeasurableSet (T ρ) := fun ρ =>
    (measurableSet_le ((hloM ρ).comp measurable_fst) (measurable_msIndexPair θ0)).inter
      (measurableSet_lt (measurable_msIndexPair θ0) ((hhiM ρ).comp measurable_fst))
  set G : ℕ → ℝ → E → ℝ := fun n ρ v =>
    ∫ x in -⟪v, θ0⟫ + lo ρ v..-⟪v, θ0⟫ + hi ρ v, ψn n v x with hG
  have hslice : ∀ ρ v, Prod.mk v ⁻¹' T ρ = Ico (-⟪v, θ0⟫ + lo ρ v) (-⟪v, θ0⟫ + hi ρ v) := by
    intro ρ v; ext x
    simp only [hT, mem_preimage, mem_ofPred_eq, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hlohi : ∀ ρ v, lo ρ v ≤ hi ρ v := fun ρ v =>
    (msLo_le_zero _ _).trans (msHi_nonneg _ _)
  have hL : ∀ n ρ v, ∫⁻ x, (T ρ).indicator 1 (v, x) * ENNReal.ofReal (ψn n v x) =
      ENNReal.ofReal (G n ρ v) := by
    intro n ρ v
    have e1 : (fun x => (T ρ).indicator 1 (v, x) * ENNReal.ofReal (ψn n v x)) =
        (Prod.mk v ⁻¹' T ρ).indicator fun x => ENNReal.ofReal (ψn n v x) := by
      funext x
      by_cases hx : (v, x) ∈ T ρ
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Prod.mk v ⁻¹' T ρ from hx)]
        simp
      · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ Prod.mk v ⁻¹' T ρ from hx)]
        simp
    rw [e1, lintegral_indicator (measurable_prodMk_left (hTm ρ)), hslice,
      ← ofReal_integral_eq_lintegral_ofReal, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hlohi ρ v])]
    · have : IsFiniteMeasure (volume.restrict
          (Ico (-⟪v, θ0⟫ + lo ρ v) (-⟪v, θ0⟫ + hi ρ v))) := ⟨by simp⟩
      exact Integrable.of_bound (hfv n v).aestronglyMeasurable Bψ
        (ae_of_all _ fun x => (le_of_eq (Real.norm_eq_abs _)).trans (hfvB n v x))
    · exact ae_of_all _ fun x => hψ0 n v x
  have hGnn : ∀ n ρ v, 0 ≤ G n ρ v := fun n ρ v =>
    intervalIntegral.integral_nonneg (by linarith [hlohi ρ v]) fun x _ => hψ0 n v x
  have hGm : ∀ n ρ, Measurable fun z => G n ρ (x2 z) := by
    intro n ρ
    have hmeasL : Measurable fun v : E =>
        ∫⁻ x, (T ρ).indicator 1 (v, x) * ENNReal.ofReal (ψn n v x) :=
      Measurable.lintegral_prod_right' (f := fun p : E × ℝ =>
        (T ρ).indicator 1 p * ENNReal.ofReal (ψn n p.1 p.2))
        ((measurable_one.indicator (hTm ρ)).mul (ENNReal.measurable_ofReal.comp (hψm n)))
    have heq : (fun v => G n ρ v) = fun v =>
        (∫⁻ x, (T ρ).indicator 1 (v, x) * ENNReal.ofReal (ψn n v x)).toReal := by
      funext v; rw [hL n ρ v, ENNReal.toReal_ofReal (hGnn n ρ v)]
    rw [show (fun z => G n ρ (x2 z)) = (fun v => G n ρ v) ∘ x2 from rfl, heq]
    exact hmeasL.ennreal_toReal.comp hx2
  -- the expectation of the product is `E Gₙ(x₂)`
  have hprod : ∀ n ρ, q n * ∫ z, (indexTiltCrit (w n) x1 x2 θ0 (θ0 + ρ • s) z -
      indexTiltCrit (w n) x1 x2 θ0 θ0 z) * (indexTiltCrit (w n) x1 x2 θ0 (θ0 + ρ • t) z -
        indexTiltCrit (w n) x1 x2 θ0 θ0 z) ∂P = ∫ z, G n ρ (x2 z) ∂P := by
    intro n ρ
    have hae : (fun z => q n * ((indexTiltCrit (w n) x1 x2 θ0 (θ0 + ρ • s) z -
        indexTiltCrit (w n) x1 x2 θ0 θ0 z) * (indexTiltCrit (w n) x1 x2 θ0 (θ0 + ρ • t) z -
          indexTiltCrit (w n) x1 x2 θ0 θ0 z))) =ᵐ[P]
        fun z => (Real.sqrt (q n) * w n z) ^ 2 * (T ρ).indicator 1 (x2 z, x1 z) := by
      filter_upwards [indexTiltCrit_ae_eq (w := w n) hx1 hx2 hd hfB θ0 (θ0 + ρ • s),
        indexTiltCrit_ae_eq (w := w n) hx1 hx2 hd hfB θ0 (θ0 + ρ • t),
        indexTiltCrit_ae_eq (w := w n) hx1 hx2 hd hfB θ0 θ0] with z h1 h2 h3
      rw [h1, h2, h3]
      have hidx : ∀ u : E, x1 z + ⟪x2 z, θ0 + ρ • u⟫ = (x1 z + ⟪x2 z, θ0⟫) + ρ * ⟪x2 z, u⟫ :=
        fun u => by
          simp only [inner_add_right, inner_smul_right]; ring
      simp only [indexCrit, hidx]
      rw [← mul_sub, ← mul_sub, mul_mul_mul_comm, ← sq, ind_incr_mul_ind_incr, mul_pow,
        Real.sq_sqrt (hq n), mul_assoc]
      simp only [Set.indicator, hT, mem_ofPred_eq, Pi.one_apply]
      rw [ite_and]
    rw [← integral_const_mul, integral_congr_ae hae]
    have hInd : Measurable fun z => (T ρ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z) :=
      (measurable_one.indicator (hTm ρ)).comp (hx2.prodMk hx1)
    have hvm : Measurable fun z => Real.sqrt (q n) * w n z := measurable_const.mul (hw n)
    have hlint : ∫⁻ z, ENNReal.ofReal ((Real.sqrt (q n) * w n z) ^ 2 *
        (T ρ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z)) ∂P =
        ∫⁻ z, ENNReal.ofReal (G n ρ (x2 z)) ∂P := by
      have e2 : (fun z => ENNReal.ofReal ((Real.sqrt (q n) * w n z) ^ 2 *
          (T ρ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z))) =
          fun z => ENNReal.ofReal ((Real.sqrt (q n) * w n z) ^ 2) *
            (T ρ).indicator (1 : E × ℝ → ℝ≥0∞) (x2 z, x1 z) := by
        funext z
        by_cases hz : (x2 z, x1 z) ∈ T ρ
        · simp [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
      rw [e2, hψ n _ (measurable_one.indicator (hTm ρ))]
      exact lintegral_congr fun z => hL n ρ (x2 z)
    have h1 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z =>
      (Real.sqrt (q n) * w n z) ^ 2 * (T ρ).indicator (1 : E × ℝ → ℝ) (x2 z, x1 z))
      (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (indicator_nonneg
        (fun _ _ => zero_le_one) _)) ((hvm.pow_const 2).mul hInd).aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z => G n ρ (x2 z))
      (ae_of_all _ fun z => hGnn n ρ (x2 z)) (hGm n ρ).aestronglyMeasurable
    rw [h1, h2, hlint]
  -- dominated convergence for `rₙ Gₙ(x₂)`
  have hbound : ∀ n ρ v, |ρ⁻¹ * G n ρ v| ≤ Bψ * (‖v‖ * ‖s‖) := by
    intro n ρ v
    have hlen : hi ρ v - lo ρ v ≤ |ρ| * (‖v‖ * ‖s‖) := by
      have := msHi_sub_msLo_le_abs (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫)
      rw [abs_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
    have hGle : |G n ρ v| ≤ Bψ * (hi ρ v - lo ρ v) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -⟪v, θ0⟫ + lo ρ v)
        (b := -⟪v, θ0⟫ + hi ρ v) (C := Bψ) (f := ψn n v) fun x _ => by
          rw [Real.norm_eq_abs]; exact hfvB n v x
      rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith [hlohi ρ v])]; ring
    have hρρ : |ρ⁻¹| * |ρ| ≤ 1 := by
      rw [← abs_mul]
      rcases eq_or_ne ρ 0 with h | h
      · simp [h]
      · rw [inv_mul_cancel₀ h, abs_one]
    rw [abs_mul]
    calc |ρ⁻¹| * |G n ρ v| ≤ |ρ⁻¹| * (Bψ * (|ρ| * (‖v‖ * ‖s‖))) :=
          mul_le_mul_of_nonneg_left (hGle.trans (mul_le_mul_of_nonneg_left hlen hB))
            (abs_nonneg _)
      _ = (|ρ⁻¹| * |ρ|) * (Bψ * (‖v‖ * ‖s‖)) := by ring
      _ ≤ 1 * (Bψ * (‖v‖ * ‖s‖)) := mul_le_mul_of_nonneg_right hρρ (by positivity)
      _ = Bψ * (‖v‖ * ‖s‖) := one_mul _
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hδ : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hpoint : ∀ v : E, (∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪v, θ0⟫| < ρ → |ψn n v x - ψ v (-⟪v, θ0⟫)| ≤ ε) → Tendsto
      (fun n => ((r n)⁻¹)⁻¹ * G n (r n)⁻¹ v)
      atTop (𝓝 (ψ v (-⟪v, θ0⟫) * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫)) := by
    intro v hcv
    have h3 := tendsto_inv_mul_intervalIntegral_of_locUnif (g := fun n => ψn n v)
      (fun n => hfv n v) (fun n => hfvB n v) hcv hδ
      (hrpos.mono fun n hn => inv_pos.2 hn) (msLo ⟪v, s⟫ ⟪v, t⟫) (msHi ⟪v, s⟫ ⟪v, t⟫)
    rw [msHi_sub_msLo, mul_comm] at h3
    refine h3.congr' ?_
    filter_upwards [hrpos] with n hn
    simp only [hG, hlo, hhi]
    rw [msLo_smul (inv_nonneg.2 hn.le), msHi_smul (inv_nonneg.2 hn.le)]
  have hdom := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n z => ((r n)⁻¹)⁻¹ * G n (r n)⁻¹ (x2 z))
    (f := fun z => ψ (x2 z) (-⟪x2 z, θ0⟫) * twoSidedBrownianCov 1 ⟪x2 z, s⟫ ⟪x2 z, t⟫)
    (fun z => Bψ * (‖x2 z‖ * ‖s‖))
    (fun n => (measurable_const.mul (hGm n (r n)⁻¹)).aestronglyMeasurable)
    ((hx2i.mul_const _).const_mul Bψ)
    (fun n => Eventually.of_forall fun z =>
      (le_of_eq (Real.norm_eq_abs _)).trans (hbound n (r n)⁻¹ (x2 z)))
    (hψc.mono fun z hz => hpoint (x2 z) hz)
  refine hdom.congr fun n => ?_
  rw [mul_assoc, hprod n (r n)⁻¹, integral_const_mul, inv_inv]

end CovarianceSeq

/-! ### Near maximizers for `n`-dependent weights -/

section NearMaxSeq

/-- **Near maximizers of the paper's criterion and of the tilted one coincide for `n`-dependent
weights**: if `|wₙ| ≤ Wₙ`, `rₙ²Wₙ/n → 0` and the regressors have null ties, then near maximizers
(up to `o_P(rₙ⁻²)`) of `n⁻¹∑ᵢ mₙ(zᵢ, θ)` and of `n⁻¹∑ᵢ m̃ₙ(zᵢ, θ)` coincide (both directions). -/
theorem tendsto_near_indexTilt_iff_indexCrit_seq {P : Measure Z} [IsProbabilityMeasure P]
    {w : ℕ → Z → ℝ} {x1 : Z → ℝ} {x2 : Z → E} (hx1 : Measurable x1) (hx2 : Measurable x2)
    {W : ℕ → ℝ} (hW : ∀ n z, |w n z| ≤ W n) {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (hrW : Tendsto (fun n => r n ^ 2 * W n / n) atTop (𝓝 0))
    (hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0) (θ0 : E)
    {Θ : Set E} {θhat : ∀ n, (Fin n → Z) → E} :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, indexCrit (w n) x1 x2 (θhat n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, indexCrit (w n) x1 x2 θ (x i)}) atTop (𝓝 0)) ↔
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, indexTiltCrit (w n) x1 x2 θ0 (θhat n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, indexTiltCrit (w n) x1 x2 θ0 θ (x i)}) atTop (𝓝 0)) := by
  have hclose : ∀ ε : ℝ, 0 < ε → ∃ B : ∀ n, Set (Fin n → Z),
      Tendsto (fun n => Measure.pi (fun _ : Fin n => P) (B n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x ∉ B n, ∀ θ, |(n : ℝ)⁻¹ * ∑ i, indexCrit (w n) x1 x2 θ (x i) -
        (n : ℝ)⁻¹ * ∑ i, indexTiltCrit (w n) x1 x2 θ0 θ (x i)| ≤ ε / r n ^ 2 := by
    intro ε hε
    refine ⟨fun n => {x | (fun i => indexPt x1 x2 (x i)) ∈ msManyTies n}, ?_, ?_⟩
    · simp only [measure_pi_indexPt_msManyTies hx1 hx2 hnull]
      exact tendsto_const_nhds
    · set k : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ)
      have hlim : Tendsto (fun n => k * (r n ^ 2 * W n / n)) atTop (𝓝 0) := by
        simpa using hrW.const_mul k
      filter_upwards [hlim.eventually (gt_mem_nhds hε), hr] with n hn hrn x hx θ
      rw [abs_sub_comm]
      refine (abs_sampleMean_indexTilt_sub_le (hW n) hx θ0 θ).trans ?_
      have hr2 : 0 < r n ^ 2 := by positivity
      rw [le_div_iff₀ hr2]
      have : W n * k / n * r n ^ 2 = k * (r n ^ 2 * W n / n) := by ring
      rw [this]
      exact hn.le
  constructor
  · exact tendsto_near_of_close (μ := fun n => Measure.pi fun _ : Fin n => P)
      (F := fun n x θ => (n : ℝ)⁻¹ * ∑ i, indexCrit (w n) x1 x2 θ (x i))
      (G := fun n x θ => (n : ℝ)⁻¹ * ∑ i, indexTiltCrit (w n) x1 x2 θ0 θ (x i)) (θh := θhat)
      (r := r) hclose
  · refine tendsto_near_of_close (μ := fun n => Measure.pi fun _ : Fin n => P)
      (G := fun n x θ => (n : ℝ)⁻¹ * ∑ i, indexCrit (w n) x1 x2 θ (x i))
      (F := fun n x θ => (n : ℝ)⁻¹ * ∑ i, indexTiltCrit (w n) x1 x2 θ0 θ (x i)) (θh := θhat)
      (r := r) fun ε hε => ?_
    obtain ⟨B, hB, hn⟩ := hclose ε hε
    exact ⟨B, hB, hn.mono fun n hn x hx θ => by rw [abs_sub_comm]; exact hn x hx θ⟩

end NearMaxSeq
/-! ### Display (9) for `n`-dependent weights -/

section Display9Seq

/-- **Theorem 1, display (9), for `n`-dependent weighted single-index criteria** (Cattaneo,
Jansson and Nagasawa (2020), Condition CRA, p. 2209, and Theorem 1, p. 2210): for
`mₙ(z, θ) = wₙ(z) 1(x₁(z) + ⟪x₂(z), θ⟫ ≥ 0)`, `qₙ > 0`, `nqₙ = rₙ³`, `rₙ → ∞`, and any
approximate maximizer `θ̂ₙ ∈ Θ` of `M̂ₙ(θ) = n⁻¹∑ᵢ mₙ(zᵢ, θ)` (up to `o_P(rₙ⁻²)`),
`rₙ(θ̂ₙ − θ₀) ⇝ ŝ`, the almost surely unique maximizer of `s ↦ G₀(s) − ½ s′H₀s`,
`H₀ = −D²M₀(θ₀)`, with `G₀` a centred Gaussian process with covariance
`C(s, t) = E[ψ(x₂, −⟪x₂, θ₀⟫) K(⟪x₂, s⟫, ⟪x₂, t⟫)]` (`indexCov`).

**Conditions.**
* the weights: `wₙ` measurable with `qₙ|wₙ| ≤ C̄` (`hqW`) and `qₙ E wₙ² ≤ A₀` (`hmom0`);
* the regressors: a bounded conditional density `f(x₂, ·)` of `x₁` given `x₂` (null ties) and
  `E‖x₂‖ < ∞`;
* weighted densities: `√qₙ wₙ` has a weighted conditional density `ψₙ ≤ B_ψ` (`hψ`) with
  `ψₙ(x₂, ·) → ψ(x₂, −⟪x₂, θ₀⟫)` uniformly near the index for almost every `x₂` (`hψc`), and
  `√|wₙ|` has a weighted conditional density `φₙ ≤ B_φ` (`hφ`);
* the population criterion `Mₙ(θ) = E mₙ(z, θ)`: Condition CRA (i)–(ii) in the paper's form
  (`hdet`, `hwsep`, `hDM`, `hD2M`, `hD2unif`, `hD2c`, `hD1`, `hpd`), with `Θ` compact and
  convex and `ball θ₀ η ⊆ Θ`;
* the limit process, as in `weakConv_indexEstimator_argmax`.

The proof verifies Condition CRA (i), (iii)–(v) for the tilted criterion (see the module
docstring) and applies `weakConv_estimator_argmax_of_CRA_iid_closedBall`.

**Literature input.** None.

**Non-vacuity.** `weakConv_cmsExample_argmax`
(`EmpiricalProcess.Literature.CubeRootCondMaxScoreExample`) applies this theorem (through
`weakConv_cmsEstimator_argmax`) to a conditional maximum score law with a kernel weight and
`bₙ → 0`. -/
theorem weakConv_indexEstimator_argmax_seq (P : Measure Z) [IsProbabilityMeasure P]
    {w : ℕ → Z → ℝ} {x1 : Z → ℝ} {x2 : Z → E} (hw : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q r : ℕ → ℝ} (hq : ∀ n, 0 < q n) (hr0 : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3)
    {Cbar : ℝ} (hqW : ∀ n z, q n * |w n z| ≤ Cbar)
    {A0 : ℝ} (hmom0 : ∀ᶠ n in atTop, q n * ∫ z, w n z ^ 2 ∂P ≤ A0)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f)
    {B : ℝ} (hfB : ∀ v t, f v t ≤ B) (hx2i : Integrable (fun z => ‖x2 z‖) P)
    {ψn : ℕ → E → ℝ → ℝ} {ψ : E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψn n))
    (hψm : ∀ n, Measurable (Function.uncurry (ψn n)))
    {Bψ : ℝ} (hψ0 : ∀ n v t, 0 ≤ ψn n v t) (hψB : ∀ n v t, ψn n v t ≤ Bψ)
    {φn : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |w n z|) x1 x2 (φn n))
    {Bφ : ℝ} (hφ0 : ∀ n v t, 0 ≤ φn n v t) (hφB : ∀ n v t, φn n v t ≤ Bφ)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ)
    (hψc : ∀ᵐ z ∂P, ∀ ε : ℝ, 0 < ε → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ x,
      |x - -⟪x2 z, θ0⟫| < ρ → |ψn n (x2 z) x - ψ (x2 z) (-⟪x2 z, θ0⟫)| ≤ ε)
    {M0 : E → ℝ}
    (hdet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      |∫ z, indexCrit (w n) x1 x2 θ z ∂P - M0 θ| ≤ ε)
    (hwsep : ∀ δ : ℝ, 0 < δ → ∃ c > 0, ∀ θ ∈ Θ, δ ≤ dist θ θ0 → M0 θ + c ≤ M0 θ0)
    {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, indexCrit (w n) x1 x2 θ z ∂P) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2c : ContinuousAt D2M0 θ0)
    (hD1 : Tendsto (fun n => r n * ‖DM n θ0‖) atTop (𝓝 0))
    (hpd : ∀ h : E, h ≠ 0 → D2M0 θ0 h h < 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (indexCov P x2 ψ θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + D2M0 θ0 s s / 2 < G0 ω (sl ω) + D2M0 θ0 (sl ω) (sl ω) / 2)
    {θhat : ∀ n, (Fin n → Z) → E} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, indexCrit (w n) x1 x2 (θhat n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, indexCrit (w n) x1 x2 θ (x i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n x => r n • (θhat n x - θ0)) atTop (P'.map sl) := by
  set m : ℕ → E → Z → ℝ := fun n => indexTiltCrit (w n) x1 x2 θ0 with hmdef
  set W : ℕ → ℝ := fun n => Cbar / q n with hWdef
  have hW : ∀ n z, |w n z| ≤ W n := fun n z => by
    rw [hWdef, le_div_iff₀ (hq n), mul_comm]; exact hqW n z
  have hm : ∀ n θ, Measurable (m n θ) := fun n => measurable_indexTiltCrit (hw n) hx1 hx2 θ0
  have hmi : ∀ n θ, Integrable (m n θ) P := fun n =>
    integrable_indexTiltCrit (hw n) hx1 hx2 (hW n) θ0
  have hMeq : ∀ n θ, ∫ z, m n θ z ∂P = ∫ z, indexCrit (w n) x1 x2 θ z ∂P := fun n θ =>
    integral_indexTiltCrit_eq hx1 hx2 hd hfB θ0 θ
  have hEx : 0 ≤ ∫ z, ‖x2 z‖ ∂P := integral_nonneg fun z => norm_nonneg _
  obtain ⟨z0⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hCbar : 0 ≤ Cbar := (mul_nonneg (hq 0).le (abs_nonneg _)).trans (hqW 0 z0)
  have hΘcl : IsClosed Θ := hΘ.isClosed
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hnull : ∀ θ : E, P {z | x1 z + ⟪x2 z, θ⟫ = 0} = 0 :=
    measure_index_eq_zero hx1 hx2 hd hfB
  -- Condition CRA (i)–(ii)
  obtain ⟨κ, hκ, hcoer⟩ := exists_coercive_of_posDef (-D2M0 θ0) fun h hh => by
    simp only [neg_apply]; linarith [hpd h hh]
  have hDMm : ∀ n : ℕ, ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, m n θ z ∂P) (DM n θ) θ := by
    intro n θ hθ
    have := hDM n θ hθ
    simp only [← hMeq] at this
    exact this
  -- Condition CRA (iii)
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_indexTilt_le hx1 hx2 θ0
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hcn.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpt : ∀ n δ z, q n * indexEnv (w n) x1 x2 θ0 δ z ^ 2 =
      (Real.sqrt (q n) * w n z) ^ 2 * msEnv θ0 δ (indexPt x1 x2 z) := fun n δ z => by
    rw [indexEnv, mul_pow, sq_abs, msEnv_sq, mul_pow, Real.sq_sqrt (hq n).le]; ring
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η →
      q n * ∫ z, indexEnv (w n) x1 x2 θ0 δ z ^ 2 ∂P ≤ (2 * Bψ * ∫ z, ‖x2 z‖ ∂P) * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [← integral_const_mul]
      simp_rw [hpt]
      have := integral_sq_mul_band_le_of_weightDensity
        (v := fun z => Real.sqrt (q n) * w n z) (measurable_const.mul (hw n)) hx1 hx2
        (hψ n) (hψ0 n) (hψB n) hx2i θ0 hδ.le
      linarith
  -- separability and measurability on closed balls
  have hpsep : ∀ R : ℝ, 0 < R → ∀ n, ∃ 𝓖 : Set (Z → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 m (closedBall 0 R) n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → Z → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 m (closedBall 0 R) n s z)) := by
    intro R hR n
    obtain ⟨S, hSc, hS⟩ := exists_countable_approx_cubeRootClass_indexTilt (w n) x1 x2 θ0 hΘc
      hΘcl hη hint r hR n (hr0 n)
    refine ⟨cubeRootClass Θ r θ0 m (closedBall 0 R) n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨v, hvS, -, hvz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 m (closedBall 0 R) n (v k),
      fun k => mem_image_of_mem _ (hvS k), fun z => tendsto_const_nhds.congr' (by
        filter_upwards [hvz z] with k hk; exact hk.symm)⟩
  have hclassm : ∀ (K : Set E) (n : ℕ) (s : K),
      Measurable (cubeRootClass Θ r θ0 m K n s) := fun K n s =>
    measurable_cubeRootClass hm n s
  have hsmeas : ∀ R : ℝ, 0 < R → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 m (closedBall 0 R)) n) δ) (x, e) := by
    intro R hR n δ _ e
    obtain ⟨S, hSc, hS⟩ := exists_countable_approx_cubeRootClass_indexTilt (w n) x1 x2 θ0 hΘc
      hΘcl hη hint r hR n (hr0 n)
    refine measurable_indepSignedSup_of_approx (fun i u => (hclassm _ n u).const_mul _) hSc
      (fun u => ?_) δ e
    obtain ⟨v, hvS, hv, hvz⟩ := hS u
    exact ⟨v, hvS, hv, fun i y => (tendsto_const_nhds.congr' (by
      filter_upwards [hvz y] with k hk; exact hk.symm)).const_mul _⟩
  -- the localized process as an element of `ℓ^∞(K)`
  have hloc_bdd : ∀ (K : Set E) (n : ℕ) (x : Fin n → Z),
      BddAbove (range fun s : K => ‖localize Θ (r n) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s‖) := by
    intro K n x
    have hW0 : 0 ≤ W n := div_nonneg hCbar (hq n).le
    refine ⟨r n ^ 2 * (4 * W n), ?_⟩
    rintro _ ⟨s, rfl⟩
    simp only [localize, Real.norm_eq_abs]
    by_cases hs : θ0 + (r n)⁻¹ • (s : E) ∈ Θ
    · rw [indicator_of_mem hs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      gcongr
      set θ := θ0 + (r n)⁻¹ • (s : E)
      have hmean : ∀ θ', |(n : ℝ)⁻¹ * ∑ i, m n θ' (x i)| ≤ W n := fun θ' =>
        abs_inv_mul_sum_le_of_abs_le hW0 (fun z => (abs_indexTiltCrit_le _ x1 x2 θ0 θ' z).trans
          (hW n z)) x
      have hint1 : ∀ θ', |∫ z, m n θ' z ∂P| ≤ W n := fun θ' => by
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ z, |m n θ' z| ∂P ≤ ∫ _z, W n ∂P :=
              integral_mono (hmi n θ').abs (integrable_const _)
                fun z => (abs_indexTiltCrit_le _ x1 x2 θ0 θ' z).trans (hW n z)
          _ = W n := by simp
      simp only [Pi.sub_apply]
      have h1 := hmean θ; have h2 := hmean θ0; have h3 := hint1 θ; have h4 := hint1 θ0
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith
    · rw [indicator_of_notMem hs, abs_zero]; positivity
  -- Pollard's maximal inequality
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_indexTilt hx1 hx2 θ0
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P|) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((fun n : ℕ => ∫ z, w n z ^ 2 ∂P) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (hCp P (w n) (hw n) (hW n) (by omega)).1 Θ hΘc η hη hint⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i) - ∫ z, m n θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, indexEnv (w n) x1 x2 θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (hCp P (w n) (hw n) (hW n) (by omega)).2 δ hδ⟩
  -- the limit process
  set H : E →L[ℝ] E →L[ℝ] ℝ := D2M0 θ0
  have hquad : ∀ s : E, -(1 / 2) * (-H) s s = H s s / 2 := fun s => by
    simp only [neg_apply]; ring
  have hpath' : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * (-H) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * (-H) s s <
        G0 ω (sl ω) + -(1 / 2) * (-H) (sl ω) (sl ω) := by
    filter_upwards [hsl] with ω hω
    simp only [hquad]
    refine ⟨((hG0c ω).add ?_).upperSemicontinuous, hω⟩
    have : Continuous fun s : E => H s s := by fun_prop
    exact this.div_const 2
  have hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    have : IsFiniteMeasure (P'.map sl) := Measure.isFiniteMeasure_map _ _
    obtain ⟨K, hK, hKc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P'.map sl)) (ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨K, hK, ?_⟩
    have h := hKc _ rfl
    rwa [Measure.map_apply hslm hK.isClosed.measurableSet.compl] at h
  -- near maximization of the tilted criterion
  have hrW : Tendsto (fun n => r n ^ 2 * W n / n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => Cbar * (r n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hr).const_mul Cbar
    refine h.congr' ?_
    filter_upwards [hrq, hrpos, eventually_gt_atTop 0] with n hn hrn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [hWdef]
    have hqn := hq n
    field_simp
    rw [← hn]
    ring
  have hnear' := (tendsto_near_indexTilt_iff_indexCrit_seq hx1 hx2 hW hrpos hrW hnull θ0).1 hnear
  have hX : ∀ s, Measurable ((fun s ω => G0 ω s) s) := hG0m
  have hXc : ∀ ω, Continuous fun s => (fun s ω => G0 ω s) s ω := hG0c
  exact weakConv_estimator_argmax_of_CRA_iid_closedBall P hη hint hr hrq
    (Eventually.of_forall hq) (m := m) hm (fun n θ _ => hmi n θ) (M0 := M0)
    (fun ε hε => (hdet ε hε).mono fun n hn θ hθ => by rw [hMeq]; exact hn θ hθ) hwsep
    hDMm hD2M hD2unif hD2c hD1 hκ hcoer
    (K0 := Cp) (A0 := A0) (e0 := fun n => ∫ z, w n z ^ 2 ∂P) hmax0 hmom0
    (dbar := fun n δ => indexEnv (w n) x1 x2 θ0 δ)
    (fun n δ => measurable_indexEnv (hw n) hx1 hx2 θ0 δ)
    (fun n δ θ _ hθ z => abs_indexTiltCrit_sub_le_indexEnv (w n) x1 x2 θ0 hθ z)
    (fun n δ => MemLp.of_bound (measurable_indexEnv (hw n) hx1 hx2 θ0 δ).aestronglyMeasurable
      (W n) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (indexEnv_nonneg _ _ _ _ _ _)]
        exact (indexEnv_le _ _ _ _ _ _).trans (hW n z)))
    hmax hmom hJ0 (Eventually.of_forall fun n δ _ _ x => (hJ (w n) (hw n)).2 Θ δ x)
    (fun R _ ε hε => ⟨Cbar, Eventually.of_forall fun n => by
      have : {z : Z | Cbar < q n * indexEnv (w n) x1 x2 θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (mul_le_mul_of_nonneg_left (indexEnv_le _ _ _ _ _ _) (hq n).le).trans (hqW n z)
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R _ => ⟨2 * Bφ * ∫ z, ‖x2 z‖ ∂P, Eventually.of_forall fun n θ θ' _ _ => by
      have hle : ∫ z, |m n θ z - m n θ' z| ∂P ≤
          ∫ z, Real.sqrt |w n z| ^ 2 * msEnv θ' ‖θ - θ'‖ (indexPt x1 x2 z) ∂P := by
        refine integral_mono ((hmi n θ).sub (hmi n θ')).abs ?_ fun z => ?_
        · refine Integrable.of_bound (((continuous_abs.measurable.comp (hw n)).sqrt.pow_const
            2).mul ((measurable_msEnv θ' _).comp (measurable_indexPt hx1 hx2))).aestronglyMeasurable
            (W n) (Eventually.of_forall fun z => ?_)
          rw [Real.sq_sqrt (abs_nonneg _), Real.norm_eq_abs, abs_mul, abs_abs,
            abs_of_nonneg (msEnv_nonneg _ _ _)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (msEnv_le_one _ _ _)).trans (hW n z)
        · rw [Real.sq_sqrt (abs_nonneg _)]
          exact abs_indexTiltCrit_sub_le_indexEnv (w n) x1 x2 θ0 le_rfl z
      refine hle.trans ((integral_sq_mul_band_le_of_weightDensity
        (continuous_abs.measurable.comp (hw n)).sqrt hx1 hx2 (hφ n) (hφ0 n) (hφB n) hx2i θ'
        (norm_nonneg _)).trans (le_of_eq (by ring)))⟩)
    (fun s t => tendsto_indexCov_seq hw hx1 hx2 hd hfB (fun n => (hq n).le) hψ hψm hψ0 hψB
      hx2i θ0 hψc hr s t) hpsep hsmeas
    (GK := fun K n x => toLInf fun s : K => localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x i)) - fun θ => ∫ z, m n θ z ∂P) s)
    (fun K _ n x s => toLInf_apply (hloc_bdd K n x) s)
    (G0K := fun K ω => restrictLInf (hG0c ω) K)
    (fun K hK ω s => restrictLInf_apply (hG0c ω) hK s)
    (fun K hK => (measurable_restrictLInf_path (X := fun s ω => G0 ω s) hX hXc hK).aemeasurable)
    (fun K hK ε hε => exists_isCompact_le_map_restrictLInf_path (X := fun s ω => G0 ω s)
      hX hXc hK ε hε)
    (fun K hK k u => map_coordVec_map_restrictLInf_path hG0 hX hXc hK u)
    hθhatΘ hnear' hslm hpath' hltight

end Display9Seq

end CubeRoot

end EmpiricalProcess
