/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreMulti
import EmpiricalProcess.Literature.CubeRootMaxScoreBootstrap

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1 with `d ≥ 1`: bootstrap ingredients

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), Section 4.1
(pp. 2211–2212), and its Supplemental Material (Condition CRA (iv) on p. 2209 of the paper,
Condition CRA₀ (iv) and the proof of Corollary MS, pp. 14–17; Lemmas A.8–A.10, pp. 7–11).

The maximum score criterion with `x₂` in a finite-dimensional real inner product space `E` is
`m_MS(z, θ) = (2y − 1) 1(x₁ + ⟪x₂, θ⟫ ≥ 0)` (`msCritVec`), and `m̃ = msTiltCrit θ₀` is the
tie-broken version of `EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit`, equal to `m_MS`
almost surely. Display (9) for `d ≥ 1` (`weakConv_msVecEstimator_argmax`) uses Condition CRA at
`θ₀` only. Display (10) needs three further ingredients, proved here.

* **Condition CRA (iv), locally uniform in `θ`** (`locallyUniformCovariance_msTilt`): for every
  `δₙ > 0` with `δₙ = O(n^{−1/3})`,
  `sup_{θ ∈ Θ, ‖θ − θ₀‖ ≤ δₙ} |δₙ⁻¹ E[(m̃(z, θ + δₙs) − m̃(z, θ))(m̃(z, θ + δₙt) − m̃(z, θ))] −
  C_MS(s, t)| → 0`, under the conditions of display (9): a bounded conditional density of `x₁`
  given `x₂`, continuous at `−⟪x₂, θ₀⟫`, and `E‖x₂‖ < ∞`. The supremum is reduced to sequences
  `θₙ` (`eventually_forall_mem_of_seq`), and along a sequence the expectation is an average of
  the conditional density over an interval of length `O(δₙ)` within `O(δₙ)` of `−⟪x₂, θ₀⟫`
  (`tendsto_inv_mul_intervalIntegral_shift`, `tendsto_msCov_of_tendsto`).
* **Pollard's maximal inequality for the bootstrap sample** (`exists_pollard_msTilt_boot`):
  the library's Theorem 2.14.1 applied conditionally on the data, as for the sample
  (`exists_pollard_msTilt`).
* **Ties in the bootstrap sample** (`abs_sampleMean_msTiltCrit_boot_sub_le`): outside the null
  event `msManyTies` of the data, at each `θ` at most `dim E` distinct data points are ties, so
  the bootstrap criteria for `m̃` and `m_MS` differ by at most `dim E · K / n` when every index is
  drawn at most `K` times. With the largest multiplicity in Efron's resampling `o_P(n^{1/3})`
  (`tendsto_efronMeasure_exists_le_bootCount`), near maximizers of the paper's reshaped bootstrap
  criterion are near maximizers of the tilted one (`tendsto_near_reshape_msTilt_of_msCritVec`),
  and likewise for the sample criterion on a general probability space
  (`tendsto_near_msTilt_of_msCritVec_iid`).

## Main declarations

* `eventually_forall_mem_of_seq`, `tendsto_inv_mul_intervalIntegral_shift`,
  `tendsto_msCov_of_tendsto`, `locallyUniformCovariance_msTilt`.
* `exists_pollard_msTilt_boot`.
* `abs_sampleMean_msTiltCrit_boot_sub_le`, `abs_reshape_msTiltCrit_sub_le`,
  `tendsto_near_msTilt_of_msCritVec_iid`, `tendsto_near_reshape_msTilt_of_msCritVec`.

## Deviations

The covariance condition is verified under the density conditions of
`weakConv_msVecEstimator_argmax` (bounded density, continuity at `−⟪x₂, θ₀⟫` for almost every
`x₂`, `E‖x₂‖ < ∞`), which are weaker than Condition MS (ii). The paper's proof of Corollary MS
verifies Condition CRA₀ (iv) for `m_MS` directly; here it is verified for `m̃`, which equals
`m_MS` almost surely, so the expectations coincide.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Uniformity in the parameter through sequences -/

section Sequences

/-- **A uniform statement from sequences**: if `p n (uₙ)` holds eventually for every sequence
`uₙ` eventually in `Sₙ`, and `Sₙ` is eventually nonempty, then eventually `p n a` holds for every
`a ∈ Sₙ`. -/
theorem eventually_forall_mem_of_seq {α : Type*} {S : ℕ → Set α} {p : ℕ → α → Prop}
    (hS : ∀ᶠ n in atTop, (S n).Nonempty)
    (h : ∀ u : ℕ → α, (∀ᶠ n in atTop, u n ∈ S n) → ∀ᶠ n in atTop, p n (u n)) :
    ∀ᶠ n in atTop, ∀ a ∈ S n, p n a := by
  classical
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨a0⟩ : Nonempty α := by
    obtain ⟨n, hn⟩ := hS.exists
    exact ⟨hn.some⟩
  set u : ℕ → α := fun n => if h1 : ∃ b ∈ S n, ¬ p n b then h1.choose
    else if h2 : (S n).Nonempty then h2.some else a0 with hudef
  have hu : ∀ᶠ n in atTop, u n ∈ S n := hS.mono fun n hn => by
    simp only [hudef]
    split_ifs with h1
    · exact h1.choose_spec.1
    · exact hn.some_mem
  have hfreq : ∃ᶠ n in atTop, ∃ b ∈ S n, ¬ p n b := hcon.mono fun n hn => by
    push Not at hn
    exact hn
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually (h u hu)).exists
  simp only [hudef, dite_eq_left hn1] at hn2
  exact hn1.choose_spec.2 hn2

end Sequences

/-! ### Averages of a function continuous at a point over shrinking moving intervals -/

section Average

/-- **Averages over shrinking intervals near a continuity point**: if `g` is bounded,
measurable and continuous at `t₀`, `δₙ → 0`, `δₙ > 0` and `|cₙ − t₀| ≤ Aδₙ`, then
`δₙ⁻¹ ∫_{cₙ + δₙa}^{cₙ + δₙb} g → (b − a) g(t₀)`. -/
theorem tendsto_inv_mul_intervalIntegral_shift {g : ℝ → ℝ} {t0 : ℝ} (hg : ContinuousAt g t0)
    (hgm : Measurable g) {B : ℝ} (hgB : ∀ x, |g x| ≤ B) {δ c : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ᶠ n in atTop, 0 < δ n) {A : ℝ}
    (hc : ∀ᶠ n in atTop, |c n - t0| ≤ A * δ n) (a b : ℝ) :
    Tendsto (fun n => (δ n)⁻¹ * ∫ x in c n + δ n * a..c n + δ n * b, g x) atTop
      (𝓝 ((b - a) * g t0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D := |b - a| + 1 with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨ρ, hρ, hρg⟩ := Metric.continuousAt_iff.1 hg (ε / (2 * D)) (by positivity)
  set W := |A| + |a| + |b| + 1 with hWdef
  have hδρ : ∀ᶠ n in atTop, W * δ n < ρ := by
    have : Tendsto (fun n => W * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul W
    exact this.eventually (gt_mem_nhds hρ)
  filter_upwards [hδpos, hc, hδρ] with n hn hcn hWn
  set lo := c n + δ n * a
  set hi := c n + δ n * b
  have hint : IntervalIntegrable g volume lo hi :=
    (intervalIntegrable_const (c := B)).mono_fun' hgm.aestronglyMeasurable
      (ae_of_all _ fun x => (le_of_eq (Real.norm_eq_abs _)).trans (hgB x))
  set I := ∫ x in lo..hi, (g x - g t0) with hIdef
  have hsplit : ∫ x in lo..hi, g x = I + δ n * (b - a) * g t0 := by
    rw [hIdef, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [lo, hi]
    ring
  have hbd : ∀ x ∈ Set.uIoc lo hi, ‖g x - g t0‖ ≤ ε / (2 * D) := by
    intro x hx
    have hx' := Set.uIoc_subset_uIcc hx
    rw [Set.mem_uIcc] at hx'
    have ha1 : δ n * a ≤ δ n * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hn.le
    have ha2 : -(δ n * |a|) ≤ δ n * a := by nlinarith [neg_abs_le a]
    have hb1 : δ n * b ≤ δ n * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hn.le
    have hb2 : -(δ n * |b|) ≤ δ n * b := by nlinarith [neg_abs_le b]
    have ha0 : 0 ≤ δ n * |a| := mul_nonneg hn.le (abs_nonneg a)
    have hb0 : 0 ≤ δ n * |b| := mul_nonneg hn.le (abs_nonneg b)
    have h1 : |x - c n| ≤ δ n * (|a| + |b|) := by
      rw [abs_le, mul_add]
      simp only [lo, hi] at hx'
      rcases hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hA : A * δ n ≤ |A| * δ n := mul_le_mul_of_nonneg_right (le_abs_self A) hn.le
    have h2 : dist x t0 < ρ := by
      rw [Real.dist_eq]
      calc |x - t0| ≤ |x - c n| + |c n - t0| := abs_sub_le _ _ _
        _ ≤ δ n * (|a| + |b|) + A * δ n := add_le_add h1 hcn
        _ ≤ W * δ n := by rw [hWdef]; nlinarith
        _ < ρ := hWn
    rw [← dist_eq_norm]
    exact (hρg h2).le
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [← hIdef, Real.norm_eq_abs] at hI
  have hlen : |hi - lo| = δ n * |b - a| := by
    rw [show hi - lo = δ n * (b - a) by simp only [lo, hi]; ring, abs_mul, abs_of_pos hn]
  rw [hlen] at hI
  rw [Real.dist_eq, hsplit]
  have e : (δ n)⁻¹ * (I + δ n * (b - a) * g t0) - (b - a) * g t0 = (δ n)⁻¹ * I := by
    field_simp
    ring
  rw [e, abs_mul, abs_inv, abs_of_pos hn]
  calc (δ n)⁻¹ * |I| ≤ (δ n)⁻¹ * (ε / (2 * D) * (δ n * |b - a|)) := by gcongr
    _ = ε / (2 * D) * |b - a| := by field_simp
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg (b - a)]

end Average

/-! ### Condition CRA (iv), locally uniform in `θ` -/

section Covariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}

/-- **The covariance display of Condition CRA (iv) along a sequence of base points**: if
`‖θₙ − θ₀‖ ≤ δₙ`, `δₙ > 0` and `δₙ → 0`, then
`δₙ⁻¹ E[(m̃(z, θₙ + δₙs) − m̃(z, θₙ))(m̃(z, θₙ + δₙt) − m̃(z, θₙ))] → C_MS(s, t)` (`msCov`),
when `x₁` has a bounded conditional density `f(x₂, ·)`, continuous at `−⟪x₂, θ₀⟫` for almost
every `x₂`, and `E‖x₂‖ < ∞`. For `θₙ = θ₀`, `δₙ = 1/rₙ` this is `tendsto_msCov`.

Non-vacuity: the hypotheses hold for the concrete law `msVecExample`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`), with a limit `C_MS` that is not
identically zero (`msCov_msVecExample`). -/
theorem tendsto_msCov_of_tendsto [IsProbabilityMeasure P] (hd : HasMsCondDensity P f)
    (hfm : Measurable (Function.uncurry f)) {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t)
    (hfB : ∀ v t, f v t ≤ B) (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) (θ0 : E)
    (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫)) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ᶠ n in atTop, 0 < δ n) {θn : ℕ → E}
    (hθn : ∀ᶠ n in atTop, ‖θn n - θ0‖ ≤ δ n) (s t : E) :
    Tendsto (fun n => (δ n)⁻¹ * ∫ z, (msTiltCrit θ0 (θn n + δ n • s) z -
      msTiltCrit θ0 (θn n) z) * (msTiltCrit θ0 (θn n + δ n • t) z - msTiltCrit θ0 (θn n) z) ∂P)
      atTop (𝓝 (msCov P f θ0 s t)) := by
  have hfv : ∀ v, Measurable (f v) := fun v => hfm.comp (measurable_const.prodMk measurable_id)
  have hfvB : ∀ v x, |f v x| ≤ B := fun v x => by rw [abs_of_nonneg (hf0 v x)]; exact hfB v x
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  -- the interval of the product of increments, at scale `ρ` and base point `θ`
  set lo : ℝ → E → ℝ := fun ρ v => msLo (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫) with hlo
  set hi : ℝ → E → ℝ := fun ρ v => msHi (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫) with hhi
  set T : ℝ → E → Set (E × ℝ) := fun ρ θ =>
    {p | lo ρ p.1 ≤ p.2 + ⟪p.1, θ⟫ ∧ p.2 + ⟪p.1, θ⟫ < hi ρ p.1} with hT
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
  have hTm : ∀ ρ θ, MeasurableSet (T ρ θ) := fun ρ θ =>
    (measurableSet_le ((hloM ρ).comp measurable_fst) (measurable_msIndexPair θ)).inter
      (measurableSet_lt (measurable_msIndexPair θ) ((hhiM ρ).comp measurable_fst))
  -- the conditional integral over the interval
  set G : ℝ → E → E → ℝ := fun ρ θ v =>
    ∫ x in -⟪v, θ⟫ + lo ρ v..-⟪v, θ⟫ + hi ρ v, f v x with hG
  have hslice : ∀ ρ θ v, Prod.mk v ⁻¹' T ρ θ =
      Ico (-⟪v, θ⟫ + lo ρ v) (-⟪v, θ⟫ + hi ρ v) := by
    intro ρ θ v; ext x
    simp only [hT, mem_preimage, mem_ofPred_eq, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hlohi : ∀ ρ v, lo ρ v ≤ hi ρ v := fun ρ v =>
    (msLo_le_zero _ _).trans (msHi_nonneg _ _)
  have hL : ∀ ρ θ v, ∫⁻ x, (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (f v x) =
      ENNReal.ofReal (G ρ θ v) := by
    intro ρ θ v
    have e1 : (fun x => (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (f v x)) =
        (Prod.mk v ⁻¹' T ρ θ).indicator fun x => ENNReal.ofReal (f v x) := by
      funext x
      by_cases hx : (v, x) ∈ T ρ θ
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Prod.mk v ⁻¹' T ρ θ from hx)]
        simp
      · rw [indicator_of_notMem hx,
          indicator_of_notMem (show x ∉ Prod.mk v ⁻¹' T ρ θ from hx)]
        simp
    rw [e1, lintegral_indicator (measurable_prodMk_left (hTm ρ θ)), hslice,
      ← ofReal_integral_eq_lintegral_ofReal, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hlohi ρ v])]
    · have : IsFiniteMeasure (volume.restrict
          (Ico (-⟪v, θ⟫ + lo ρ v) (-⟪v, θ⟫ + hi ρ v))) := ⟨by simp⟩
      exact Integrable.of_bound (hfv v).aestronglyMeasurable B
        (ae_of_all _ fun x => (le_of_eq (Real.norm_eq_abs _)).trans (hfvB v x))
    · exact ae_of_all _ fun x => hf0 v x
  have hGnn : ∀ ρ θ v, 0 ≤ G ρ θ v := fun ρ θ v =>
    intervalIntegral.integral_nonneg (by linarith [hlohi ρ v]) fun x _ => hf0 v x
  have hGm : ∀ ρ θ, Measurable fun z : Bool × ℝ × E => G ρ θ z.2.2 := by
    intro ρ θ
    have hmeasL : Measurable fun v : E =>
        ∫⁻ x, (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (f v x) :=
      Measurable.lintegral_prod_right' (f := fun p : E × ℝ =>
        (T ρ θ).indicator 1 p * ENNReal.ofReal (f p.1 p.2))
        ((measurable_one.indicator (hTm ρ θ)).mul (ENNReal.measurable_ofReal.comp hfm))
    have heq : (fun v => G ρ θ v) = fun v =>
        (∫⁻ x, (T ρ θ).indicator 1 (v, x) * ENNReal.ofReal (f v x)).toReal := by
      funext v; rw [hL ρ θ v, ENNReal.toReal_ofReal (hGnn ρ θ v)]
    rw [show (fun z : Bool × ℝ × E => G ρ θ z.2.2) = (fun v => G ρ θ v) ∘ fun z => z.2.2
      from rfl, heq]
    exact (hmeasL.ennreal_toReal).comp (measurable_snd.comp measurable_snd)
  -- the expectation of the product is `E G(x₂)`
  have hprod : ∀ ρ θ, ∫ z, (msTiltCrit θ0 (θ + ρ • s) z - msTiltCrit θ0 θ z) *
      (msTiltCrit θ0 (θ + ρ • t) z - msTiltCrit θ0 θ z) ∂P = ∫ z, G ρ θ z.2.2 ∂P := by
    intro ρ θ
    have hae : (fun z => (msTiltCrit θ0 (θ + ρ • s) z - msTiltCrit θ0 θ z) *
        (msTiltCrit θ0 (θ + ρ • t) z - msTiltCrit θ0 θ z)) =ᵐ[P]
        fun z => (T ρ θ).indicator 1 (z.2.2, z.2.1) := by
      filter_upwards [msTiltCrit_ae_eq hd hfB θ0 (θ + ρ • s),
        msTiltCrit_ae_eq hd hfB θ0 (θ + ρ • t), msTiltCrit_ae_eq hd hfB θ0 θ]
        with z h1 h2 h3
      rw [h1, h2, h3]
      have hidx : ∀ u : E, msIndex (θ + ρ • u) z = msIndex θ z + ρ * ⟪z.2.2, u⟫ :=
        fun u => by
          simp only [msIndex, inner_add_right, inner_smul_right]; ring
      simp only [msCritVec, hidx]
      rw [← mul_sub, ← mul_sub, mul_mul_mul_comm, boolSign_mul_self, one_mul,
        ind_incr_mul_ind_incr]
      simp only [Set.indicator, hT, mem_ofPred_eq, Pi.one_apply]
      rw [ite_and]
      rfl
    rw [integral_congr_ae hae]
    have hInd : Measurable fun z : Bool × ℝ × E =>
        (T ρ θ).indicator (1 : E × ℝ → ℝ) (z.2.2, z.2.1) :=
      (measurable_one.indicator (hTm ρ θ)).comp measurable_x2x1
    have hlint : ∫⁻ z, ENNReal.ofReal ((T ρ θ).indicator (1 : E × ℝ → ℝ) (z.2.2, z.2.1)) ∂P =
        ∫⁻ z, ENNReal.ofReal (G ρ θ z.2.2) ∂P := by
      have e2 : (fun z : Bool × ℝ × E =>
          ENNReal.ofReal ((T ρ θ).indicator (1 : E × ℝ → ℝ) (z.2.2, z.2.1))) =
          fun z => (T ρ θ).indicator (1 : E × ℝ → ℝ≥0∞) (z.2.2, z.2.1) := by
        funext z
        by_cases hz : (z.2.2, z.2.1) ∈ T ρ θ
        · simp [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
      rw [e2, hd _ (measurable_one.indicator (hTm ρ θ))]
      exact lintegral_congr fun z => hL ρ θ z.2.2
    have h1 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z : Bool × ℝ × E =>
      (T ρ θ).indicator (1 : E × ℝ → ℝ) (z.2.2, z.2.1)) (ae_of_all _ fun z => indicator_nonneg
        (fun _ _ => zero_le_one) _) hInd.aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun z : Bool × ℝ × E =>
      G ρ θ z.2.2) (ae_of_all _ fun z => hGnn ρ θ z.2.2) (hGm ρ θ).aestronglyMeasurable
    rw [h1, h2, hlint]
  -- dominated convergence for `δₙ⁻¹ G(x₂)`
  have hbound : ∀ ρ θ v, |ρ⁻¹ * G ρ θ v| ≤ B * (‖v‖ * ‖s‖) := by
    intro ρ θ v
    have hlen : hi ρ v - lo ρ v ≤ |ρ| * (‖v‖ * ‖s‖) := by
      have := msHi_sub_msLo_le_abs (ρ * ⟪v, s⟫) (ρ * ⟪v, t⟫)
      rw [abs_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
    have hGle : |G ρ θ v| ≤ B * (hi ρ v - lo ρ v) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -⟪v, θ⟫ + lo ρ v)
        (b := -⟪v, θ⟫ + hi ρ v) (C := B) (f := f v) fun x _ => by
          rw [Real.norm_eq_abs]; exact hfvB v x
      rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith [hlohi ρ v])]; ring
    have hρρ : |ρ⁻¹| * |ρ| ≤ 1 := by
      rw [← abs_mul]
      rcases eq_or_ne ρ 0 with h | h
      · simp [h]
      · rw [inv_mul_cancel₀ h, abs_one]
    rw [abs_mul]
    calc |ρ⁻¹| * |G ρ θ v| ≤ |ρ⁻¹| * (B * (|ρ| * (‖v‖ * ‖s‖))) :=
          mul_le_mul_of_nonneg_left (hGle.trans (mul_le_mul_of_nonneg_left hlen hB))
            (abs_nonneg _)
      _ = (|ρ⁻¹| * |ρ|) * (B * (‖v‖ * ‖s‖)) := by ring
      _ ≤ 1 * (B * (‖v‖ * ‖s‖)) := mul_le_mul_of_nonneg_right hρρ (by positivity)
      _ = B * (‖v‖ * ‖s‖) := one_mul _
  have hpoint : ∀ v : E, ContinuousAt (f v) (-⟪v, θ0⟫) → Tendsto
      (fun n => (δ n)⁻¹ * G (δ n) (θn n) v)
      atTop (𝓝 (f v (-⟪v, θ0⟫) * twoSidedBrownianCov 1 ⟪v, s⟫ ⟪v, t⟫)) := by
    intro v hfcv
    have hc : ∀ᶠ n in atTop, |-⟪v, θn n⟫ - -⟪v, θ0⟫| ≤ ‖v‖ * δ n := by
      filter_upwards [hθn] with n hn
      rw [show -⟪v, θn n⟫ - -⟪v, θ0⟫ = -⟪v, θn n - θ0⟫ by rw [inner_sub_right]; ring, abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg v))
    have h3 := tendsto_inv_mul_intervalIntegral_shift hfcv (hfv v) (hfvB v) hδ hδpos hc
      (msLo ⟪v, s⟫ ⟪v, t⟫) (msHi ⟪v, s⟫ ⟪v, t⟫)
    rw [msHi_sub_msLo, mul_comm] at h3
    refine h3.congr' ?_
    filter_upwards [hδpos] with n hn
    simp only [hG, hlo, hhi]
    rw [msLo_smul hn.le, msHi_smul hn.le]
  have hdom := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n z => (δ n)⁻¹ * G (δ n) (θn n) z.2.2)
    (f := fun z => f z.2.2 (-⟪z.2.2, θ0⟫) * twoSidedBrownianCov 1 ⟪z.2.2, s⟫ ⟪z.2.2, t⟫)
    (fun z => B * (‖z.2.2‖ * ‖s‖))
    (fun n => (measurable_const.mul (hGm (δ n) (θn n))).aestronglyMeasurable)
    ((hx2.mul_const _).const_mul B)
    (fun n => Eventually.of_forall fun z =>
      (le_of_eq (Real.norm_eq_abs _)).trans (hbound (δ n) (θn n) z.2.2))
    (hfc.mono fun z hz => hpoint z.2.2 hz)
  refine hdom.congr fun n => ?_
  rw [hprod (δ n) (θn n), integral_const_mul]

/-- **Condition CRA (iv) for the maximum score criterion with `d ≥ 1`, locally uniform in `θ`**
(Supplemental Material, Condition CRA₀ (iv), p. 14, verified for `m_MS` in the proof of
Corollary MS, pp. 16–17): with `qₙ = 1`, for every `δₙ > 0` with `δₙ = O(rₙ⁻¹)` (`rₙ → ∞`),
`sup_{θ ∈ Θ, ‖θ − θ₀‖ ≤ δₙ} |δₙ⁻¹ E[(m̃(z, θ + δₙs) − m̃(z, θ))(m̃(z, θ + δₙt) − m̃(z, θ))] −
C_MS(s, t)| → 0`, under a bounded conditional density of `x₁` given `x₂`, continuous at
`−⟪x₂, θ₀⟫` for almost every `x₂`, and `E‖x₂‖ < ∞`. The positivity condition on `C_MS` in
Condition CRA (iv) is not part of `LocallyUniformCovariance`.

Proof: `δₙ → 0`, and the supremum is reduced to sequences (`eventually_forall_mem_of_seq`),
along which `tendsto_msCov_of_tendsto` applies.

Non-vacuity: the hypotheses hold for `msVecExample`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`), and the theorem is used in
`condWeakConvOuterProb_msVecBootstrap_argmax`. -/
theorem locallyUniformCovariance_msTilt [IsProbabilityMeasure P] (hd : HasMsCondDensity P f)
    (hfm : Measurable (Function.uncurry f)) {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t)
    (hfB : ∀ v t, f v t ≤ B) (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) (θ0 : E)
    (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫)) {Θ : Set E} (hθ0 : θ0 ∈ Θ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    LocallyUniformCovariance P Θ θ0 r (fun _ => 1) (fun _ => msTiltCrit θ0) (msCov P f θ0) := by
  intro δ hδpos ⟨C, hC⟩ s t ε hε
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hr) (hδpos.mono fun n hn => hn.le) hC
  have hS : ∀ᶠ n in atTop, ({θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ δ n} : Set E).Nonempty :=
    hδpos.mono fun n hn => ⟨θ0, hθ0, by rw [sub_self, norm_zero]; exact hn.le⟩
  have h := eventually_forall_mem_of_seq (S := fun n => {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ δ n})
    (p := fun n θ => |1 / δ n * ∫ z, (msTiltCrit θ0 (θ + δ n • s) z - msTiltCrit θ0 θ z) *
      (msTiltCrit θ0 (θ + δ n • t) z - msTiltCrit θ0 θ z) ∂P - msCov P f θ0 s t| ≤ ε) hS
    (fun u hu => by
      have hlim := tendsto_msCov_of_tendsto hd hfm hf0 hfB hx2 θ0 hfc hδ hδpos
        (hu.mono fun n hn => hn.2) s t
      filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn
      rw [Real.dist_eq] at hn
      rw [one_div]
      exact hn.le)
  filter_upwards [h] with n hn θ hθ hθδ
  exact hn θ ⟨hθ, hθδ⟩

end Covariance

/-! ### Pollard's maximal inequality for the bootstrap sample -/

section Pollard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Conversion of the bound of Theorem 2.14.1 to the form `C √(I / n)`. -/
private theorem inv_ofReal_sqrt_mul_le_of_le'' {n : ℕ} (hn : 0 < n) {A : ℝ≥0∞} {C : ℝ}
    (hA : A ≤ ENNReal.ofReal C) (hC : 0 ≤ C) {I : ℝ} (hI : 0 ≤ I) :
    (ENNReal.ofReal (Real.sqrt n))⁻¹ * (A * ENNReal.ofReal (Real.sqrt I)) ≤
      ENNReal.ofReal (C * Real.sqrt (I / n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [← ENNReal.ofReal_inv_of_pos hs]
  calc ENNReal.ofReal (Real.sqrt n)⁻¹ * (A * ENNReal.ofReal (Real.sqrt I))
      ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt I)) := by
        gcongr
    _ = ENNReal.ofReal ((Real.sqrt n)⁻¹ * (C * Real.sqrt I)) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
    _ = ENNReal.ofReal (C * Real.sqrt (I / n)) := by
        rw [Real.sqrt_div hI]; ring_nf

/-- **Pollard's maximal inequality for the bootstrap empirical process of the tilted classes**
(D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4 (1989), 341–354,
Theorem 4.2, applied conditionally on the data, in the two forms used in the proof of
Theorem 1, online appendix, pp. 7–11): there is a constant `C ≥ 0` such that for every law `P`
of `z` and every `n ≥ 1`, on `Pⁿ ⊗` (Efron's resampling measure), with `ℙ*ₙ` the empirical
measure of the bootstrap sample `X*_j = X_{w_j}`,
* `E* sup_{θ ∈ Θ} |ℙ*ₙ m̃(θ) − ℙₙ m̃(θ)| ≤ C √(1/n)` for every convex `Θ` containing a ball
  around `θ₀` (envelope `1`);
* `E* sup_{‖θ − θ₀‖ < δ} |(ℙ*ₙ − ℙₙ)(m̃(θ) − m̃(θ₀))| ≤ C √(P(d̄^δ)² / n)` for all `δ > 0`.
Proof: the library's Theorem 2.14.1 (van der Vaart and Wellner 2023, p. 330), applied
conditionally to i.i.d. sampling from `ℙₙ` and integrated with Jensen's inequality
(`outerLIntegral_iSup_boot_le_uniformEntropy_of_approx`), with the pointwise separability of
`exists_countable_approx_msTilt` and the VC bound of Theorem 2.6.7 (p. 206). -/
theorem exists_pollard_msTilt_boot (θ0 : E) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P] {n : ℕ}, 0 < n →
      (∀ Θ : Set E, Convex ℝ Θ → ∀ η : ℝ, 0 < η → ball θ0 η ⊆ Θ →
        outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
          (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal
            |sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)) θ -
              sampleMean (fun z θ => msTiltCrit θ0 θ z) p.1 θ|) ≤
          ENNReal.ofReal (C * Real.sqrt (1 / n))) ∧
      (∀ δ : ℝ, 0 < δ → outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (efronMeasure n))
        (fun p => MEstimators.locSup
          (fun θ => sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)) θ -
            sampleMean (fun z θ => msTiltCrit θ0 θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, msEnv θ0 δ z ^ 2 ∂P) / n))) := by
  obtain ⟨a, b, ha, hb, hJ1, hJ2⟩ := exists_uniformEntropyIntegral_msTilt_le θ0
  set κ : ℝ := a * max 2 0 + b * Real.sqrt (max 2 0)
  have hκ : 0 ≤ κ := by positivity
  have hm := measurable_msTiltCrit θ0
  refine ⟨2 * (1 + (rademacherConst : ℝ) * κ), by positivity, fun P _ n hn =>
    ⟨fun Θ hΘ η hη hball => ?_, fun δ hδ => ?_⟩⟩
  · obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_msTilt θ0 hΘ hη hball isOpen_univ
    have hS' : ∀ θ ∈ Θ, ∃ u : ℕ → E, (∀ k, u k ∈ S) ∧
        ∀ z, Tendsto (fun k => msTiltCrit θ0 (u k) z) atTop (𝓝 (msTiltCrit θ0 θ z)) := by
      intro θ hθ
      obtain ⟨u, huS, -, hu⟩ := hS θ ⟨hθ, mem_univ θ⟩
      refine ⟨u, huS, fun z => tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hu z] with k hk
      rw [msTiltCrit, msTiltCrit, hk]
    refine (outerLIntegral_iSup_boot_le_uniformEntropy_of_approx P (fun θ _ => hm θ)
      (hSU.trans inter_subset_left) hSc hS' (measurable_const (a := (1 : ℝ)))
      (fun θ _ z => abs_msTiltCrit_le_one θ0 θ z) hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P measurable_const
      (B := 1) (fun _ => by norm_num)]
    have hI : ∫ _ : Bool × ℝ × E, (1 : ℝ) ^ 2 ∂P = 1 := by simp
    rw [hI]
    exact inv_ofReal_sqrt_mul_le_of_le'' hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      (hJ1 _ (image_subset_range _ _) 2)) (by positivity) (by norm_num)
  · set U : Set E := {θ | ‖θ - θ0‖ < δ}
    have hUb : U = ball θ0 δ := by ext θ; simp [U, dist_eq_norm]
    set g : E → Bool × ℝ × E → ℝ := fun θ z => msTiltCrit θ0 θ z - msTiltCrit θ0 θ0 z
    obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_msTilt θ0 (convex_ball θ0 δ) hδ
      subset_rfl isOpen_univ
    have hS' : ∀ θ ∈ U, ∃ u : ℕ → E, (∀ k, u k ∈ S) ∧
        ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g θ z)) := by
      intro θ hθ
      obtain ⟨u, huS, -, hu⟩ := hS θ ⟨hUb ▸ hθ, mem_univ θ⟩
      refine ⟨u, huS, fun z => tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hu z] with k hk
      simp only [g, msTiltCrit, hk]
    have hgF : ∀ θ ∈ U, ∀ z, |g θ z| ≤ msEnv θ0 δ z := fun θ hθ z =>
      abs_msTiltCrit_sub_le_msEnv θ0 (le_of_lt hθ) z
    have hle : ∀ p : (Fin n → Bool × ℝ × E) × (Fin n → Fin n), MEstimators.locSup
        (fun θ => sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => p.1 (p.2 j)) θ -
          sampleMean (fun z θ => msTiltCrit θ0 θ z) p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ ≤
        ⨆ θ ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ j, g θ (p.1 (p.2 j)) -
          (n : ℝ)⁻¹ * ∑ i, g θ (p.1 i)| := by
      intro p
      refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ (show θ ∈ U from hθ) (le_of_eq ?_)
      simp only [g, sampleMean, Finset.sum_sub_distrib]
      ring_nf
    refine (outerLIntegral_mono hle).trans ?_
    refine (outerLIntegral_iSup_boot_le_uniformEntropy_of_approx P
      (fun θ _ => (hm θ).sub (hm θ0)) (by rw [hUb]; exact hSU.trans inter_subset_left) hSc hS'
      (measurable_msEnv θ0 δ) hgF hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P (measurable_msEnv θ0 δ)
      (B := 1) (fun z => by
        rw [abs_of_nonneg (msEnv_nonneg θ0 δ z)]; exact msEnv_le_one θ0 δ z)]
    have hsub : g '' S ⊆ incrClass univ θ0 (msTiltCrit θ0) δ := by
      rintro _ ⟨θ, hθ, rfl⟩
      have : θ ∈ ball θ0 δ := (hSU hθ).1
      rw [mem_ball, dist_eq_norm] at this
      exact ⟨θ, ⟨mem_univ θ, this.le⟩, rfl⟩
    exact inv_ofReal_sqrt_mul_le_of_le'' hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      ((uniformEntropyIntegral_mono_set hsub _ _).trans (hJ2 univ δ 2))) (by positivity)
      (integral_nonneg fun z => sq_nonneg _)

end Pollard

/-! ### Ties in the bootstrap sample -/

section Ties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The two bootstrap criteria are close outside `msManyTies`**: if no `θ` is a tie for more
than `dim E` data points and every index is drawn at most `K` times by `w`, then
`|n⁻¹∑ⱼ m̃(x_{w_j}, θ) − n⁻¹∑ⱼ m_MS(x_{w_j}, θ)| ≤ dim E · K / n` for every `θ`. -/
theorem abs_sampleMean_msTiltCrit_boot_sub_le {n : ℕ} {x : Fin n → Bool × ℝ × E}
    (hx : x ∉ msManyTies n) (w : Fin n → Fin n) {K : ℝ} (hK : ∀ i, (bootCount w i : ℝ) ≤ K)
    (θ0 θ : E) :
    |(n : ℝ)⁻¹ * ∑ j, msTiltCrit θ0 θ (x (w j)) - (n : ℝ)⁻¹ * ∑ j, msCritVec θ (x (w j))| ≤
      (Module.finrank ℝ E : ℝ) * K / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans (hK ⟨0, hn⟩)
  set T := Finset.univ.filter fun i => msIndex θ (x i) = 0 with hT
  have hcard : T.card ≤ Module.finrank ℝ E := by
    by_contra h
    exact hx ⟨θ, by convert (show Module.finrank ℝ E + 1 ≤ T.card by omega) using 2⟩
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |msTiltCrit θ0 θ (x (w j)) - msCritVec θ (x (w j))|
      ≤ ∑ j, (if w j ∈ T then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hmem : w j ∈ T ↔ msIndex θ (x (w j)) = 0 := by simp [hT]
        by_cases hi : msIndex θ (x (w j)) = 0
        · rw [ite_eq_left (hmem.2 hi)]
          rcases msTiltInd_eq_zero_or_one θ0 θ (x (w j)) with h | h <;>
            simp only [msTiltCrit, msCritVec, h, hi, le_refl, ite_true] <;>
            (cases (x (w j)).1 <;> simp [boolSign])
        · rw [msTiltCrit_eq_msCritVec hi, sub_self, abs_zero, ite_eq_right (fun h => hi (hmem.1 h))]
    _ = ∑ j, ∑ i ∈ T, (if w j = i then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_ite_eq]
    _ = ∑ i ∈ T, (bootCount w i : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_boole]
        rfl
    _ ≤ ∑ _i ∈ T, K := Finset.sum_le_sum fun i _ => hK i
    _ = T.card * K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Module.finrank ℝ E * K := by gcongr

/-- **The reshaped bootstrap criteria for `m̃` and `m_MS` are close outside `msManyTies`**: for
the same `θ̂` and `H̃`, they differ by at most `dim E · (K + 1)/n` when every index is drawn at
most `K` times. -/
theorem abs_reshape_msTiltCrit_sub_le {n : ℕ} {x : Fin n → Bool × ℝ × E}
    (hx : x ∉ msManyTies n) (w : Fin n → Fin n) {K : ℝ} (hK : ∀ i, (bootCount w i : ℝ) ≤ K)
    (θ0 θh : E) (H : E →L[ℝ] E →L[ℝ] ℝ) (θ : E) :
    |reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => x (w j)))
        (sampleMean (fun z θ => msTiltCrit θ0 θ z) x) θh H θ -
      reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => x (w j)))
        (sampleMean (fun z θ => msCritVec θ z) x) θh H θ| ≤
      (Module.finrank ℝ E : ℝ) * (K + 1) / n := by
  have e : reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => x (w j)))
        (sampleMean (fun z θ => msTiltCrit θ0 θ z) x) θh H θ -
      reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => x (w j)))
        (sampleMean (fun z θ => msCritVec θ z) x) θh H θ =
      ((n : ℝ)⁻¹ * ∑ j, msTiltCrit θ0 θ (x (w j)) - (n : ℝ)⁻¹ * ∑ j, msCritVec θ (x (w j))) -
        ((n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i) - (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)) := by
    unfold reshape sampleMean
    ring
  rw [e]
  have h1 := abs_sampleMean_msTiltCrit_boot_sub_le hx w hK θ0 θ
  have h2 := abs_sampleMean_msTiltCrit_sub_le hx θ0 θ
  calc _ ≤ |(n : ℝ)⁻¹ * ∑ j, msTiltCrit θ0 θ (x (w j)) - (n : ℝ)⁻¹ * ∑ j, msCritVec θ (x (w j))|
        + |(n : ℝ)⁻¹ * ∑ i, msTiltCrit θ0 θ (x i) - (n : ℝ)⁻¹ * ∑ i, msCritVec θ (x i)| :=
        abs_sub _ _
    _ ≤ (Module.finrank ℝ E : ℝ) * K / n + (Module.finrank ℝ E : ℝ) / n := add_le_add h1 h2
    _ = (Module.finrank ℝ E : ℝ) * (K + 1) / n := by ring

end Ties

/-! ### Near maximizers: from the paper's criteria to the tilted ones -/

section NearMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {P : Measure (Bool × ℝ × E)}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `2k/n ≤ (ε/2)/(n^{1/3})²` for all large `n`. -/
private theorem eventually_two_mul_div_le' (k : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * k / (n : ℝ) ≤ ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (4 * |k| / ε + 1), eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hεr : 4 * |k| ≤ ε * r := by
    have : 4 * |k| / ε ≤ r := by linarith
    have h := (div_le_iff₀ hε).1 this
    linarith
  rw [← hr3, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : k ≤ |k| := le_abs_self k
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 hεr), sq_nonneg r, abs_nonneg k]

/-- `2 dim E (c n^{1/3} + 1)/n ≤ (ε/2)/(n^{1/3})²` for all large `n`, `c = ε/(8(k + 1))`. -/
private theorem eventually_two_mul_boot_div_le {k : ℝ} (hk : 0 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * (k * (ε / (8 * (k + 1)) * (n : ℝ) ^ (1 / 3 : ℝ) + 1) / n) ≤
      ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (8 * k / ε + 1), eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  set c := ε / (8 * (k + 1)) with hcdef
  have hk1 : 0 < k + 1 := by linarith
  have hc : 2 * k * c ≤ ε / 4 := by
    rw [hcdef, show 2 * k * (ε / (8 * (k + 1))) = ε / 4 * (k / (k + 1)) by field_simp; ring]
    have : k / (k + 1) ≤ 1 := (div_le_one hk1).2 (by linarith)
    nlinarith
  have h2k : 2 * k ≤ ε / 4 * r := by
    have h1 : 8 * k / ε ≤ r := by linarith
    have h2 := (div_le_iff₀ hε).1 h1
    linarith
  have hnum : 2 * (k * (c * r + 1)) ≤ ε * r / 2 := by nlinarith
  rw [← hr3]
  calc 2 * (k * (c * r + 1) / r ^ 3) = 2 * (k * (c * r + 1)) / r ^ 3 := by ring
    _ ≤ ε * r / 2 / r ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = ε / 2 / r ^ 2 := by field_simp

/-- **Ties in the data are null on a general probability space**: for i.i.d. data `Xᵢ ∼ P`
with null ties, `μ((X₁, …, Xₙ) ∈ msManyTies n) = 0`. -/
theorem measure_preimage_msManyTies [IsProbabilityMeasure P]
    (hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0) {X : ℕ → Ω → Bool × ℝ × E}
    (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P) (n : ℕ) :
    μ {ω | (fun i : Fin n => X i ω) ∈ msManyTies n} = 0 := by
  have hXm : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  refine le_antisymm ?_ zero_le
  calc μ {ω | (fun i : Fin n => X i ω) ∈ msManyTies n} =
        μ ((fun ω (i : Fin n) => X i ω) ⁻¹' msManyTies n) := rfl
    _ ≤ (μ.map fun ω (i : Fin n) => X i ω) (msManyTies n) :=
        Measure.le_map_apply hXm.aemeasurable _
    _ = 0 := by rw [hlawn n, measure_msManyTies hnull n]

/-- **Near maximizers of the paper's sample criterion are near maximizers of the tilted one**, on
a general probability space: as `tendsto_near_msTilt_of_msCritVec`, for i.i.d. data `Xᵢ ∼ P` on
`(Ω, μ)` with null ties and `rₙ = n^{1/3}`.

Non-vacuity: used in `condWeakConvOuterProb_msVecBootstrap_argmax`. -/
theorem tendsto_near_msTilt_of_msCritVec_iid [IsProbabilityMeasure P]
    (hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0) (θ0 : E) {Θ : Set E}
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (X i ω)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 (θhat n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 θ (X i ω)})
      atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnear (ε / 2) (by linarith)) (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_two_mul_div_le' (Module.finrank ℝ E : ℝ) ε hε] with n hn
  set r := (n : ℝ) ^ (1 / 3 : ℝ)
  refine (measure_mono (t := {ω | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (X i ω) +
      ε / 2 / r ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (X i ω)} ∪
      {ω | (fun i : Fin n => X i ω) ∈ msManyTies n}) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · rintro ω ⟨θ, hθ, hlt⟩
    by_cases hx : (fun i : Fin n => X i ω) ∈ msManyTies n
    · right; exact hx
    · left
      refine ⟨θ, hθ, ?_⟩
      have h1 := abs_le.1 (abs_sampleMean_msTiltCrit_sub_le hx θ0 (θhat n ω))
      have h2 := abs_le.1 (abs_sampleMean_msTiltCrit_sub_le hx θ0 θ)
      have h4 : ε / r ^ 2 = ε / 2 / r ^ 2 + ε / 2 / r ^ 2 := by ring
      have h5 : 2 * (Module.finrank ℝ E : ℝ) / n = (Module.finrank ℝ E : ℝ) / n +
          (Module.finrank ℝ E : ℝ) / n := by ring
      linarith
  · rw [measure_preimage_msManyTies hnull hX hlawn n, add_zero]

/-- **Near maximizers of the paper's reshaped bootstrap criterion are near maximizers of the
tilted one**: for i.i.d. data `Xᵢ ∼ P` on `(Ω, μ)` with null ties, Efron's resampling
`w ∼ efronMeasure n` and any `θ̂ₙ`, `H̃ₙ`, if `θ̃*ₙ` maximizes the reshaped bootstrap criterion
`M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` built from `m_MS` up to `o_P(rₙ⁻²)`,
`rₙ = n^{1/3}`, so it does for the one built from `m̃`. Outside the null event of ties in the
data the two differ by at most `dim E (K + 1)/n`, `K` the largest multiplicity of the
resampling (`abs_reshape_msTiltCrit_sub_le`), and `P(K ≥ c n^{1/3}) → 0` for every `c > 0`
(`tendsto_efronMeasure_exists_le_bootCount`).

Non-vacuity: used in `condWeakConvOuterProb_msVecBootstrap_argmax`. -/
theorem tendsto_near_reshape_msTilt_of_msCritVec [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] (hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0) (θ0 : E)
    {Θ : Set E} {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ}
    {θt : ∀ n, Ω → (Fin n → Fin n) → E}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0) := by
  intro ε hε
  set k : ℝ := (Module.finrank ℝ E : ℝ) with hkdef
  have hk : 0 ≤ k := Nat.cast_nonneg _
  set c : ℝ := ε / (8 * (k + 1)) with hcdef
  have hc : 0 < c := by positivity
  have hlim := (hnear (ε / 2) (by linarith)).add (tendsto_efronMeasure_exists_le_bootCount hc)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_two_mul_boot_div_le hk hε] with n hn
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set ν := efronMeasure n
  set A := {p : Ω × (Fin n → Fin n) | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / 2 / r ^ 2 <
        reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ} with hAdef
  set N := {ω : Ω | (fun i : Fin n => X i ω) ∈ msManyTies n} with hNdef
  set W := {w : Fin n → Fin n | ∃ i, c * r ≤ bootCount w i} with hWdef
  have hN : (μ.prod ν) (N ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, measure_preimage_msManyTies hnull hX hlawn n, zero_mul]
  have hW : (μ.prod ν) (univ ×ˢ W) = ν W := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  refine (measure_mono (t := A ∪ (N ×ˢ univ ∪ univ ×ˢ W)) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · rintro p ⟨θ, hθ, hlt⟩
    by_cases hx : (fun i : Fin n => X i p.1) ∈ msManyTies n
    · exact Or.inr (Or.inl ⟨hx, mem_univ _⟩)
    by_cases hw : ∃ i, c * r ≤ bootCount p.2 i
    · exact Or.inr (Or.inr ⟨mem_univ _, hw⟩)
    push Not at hw
    left
    refine ⟨θ, hθ, ?_⟩
    have hK : ∀ i, (bootCount p.2 i : ℝ) ≤ c * r := fun i => (hw i).le
    have h1 := abs_le.1 (abs_reshape_msTiltCrit_sub_le hx p.2 hK θ0 (θhat n p.1) (Ht n p.1)
      (θt n p.1 p.2))
    have h2 := abs_le.1 (abs_reshape_msTiltCrit_sub_le hx p.2 hK θ0 (θhat n p.1) (Ht n p.1) θ)
    have h4 : ε / r ^ 2 = ε / 2 / r ^ 2 + ε / 2 / r ^ 2 := by ring
    have h5 : 2 * (k * (c * r + 1) / n) = k * (c * r + 1) / n + k * (c * r + 1) / n := by ring
    rw [← hkdef] at h1 h2
    linarith
  · calc (μ.prod ν) A + (μ.prod ν) (N ×ˢ univ ∪ univ ×ˢ W)
        ≤ (μ.prod ν) A + ((μ.prod ν) (N ×ˢ univ) + (μ.prod ν) (univ ×ˢ W)) := by
          gcongr; exact measure_union_le _ _
      _ = (μ.prod ν) A + ν W := by rw [hN, hW, zero_add]

/-- **Near maximizers of the tilted sample criterion are near maximizers of the paper's one**:
the converse of `tendsto_near_msTilt_of_msCritVec_iid`, by the same bound.

Non-vacuity: used in `condWeakConvOuterProb_msVecExample_bootstrap_argmax`. -/
theorem tendsto_near_msCritVec_of_msTilt_iid [IsProbabilityMeasure P]
    (hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0) (θ0 : E) {Θ : Set E}
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 θ (X i ω)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (X i ω)})
      atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnear (ε / 2) (by linarith)) (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_two_mul_div_le' (Module.finrank ℝ E : ℝ) ε hε] with n hn
  set r := (n : ℝ) ^ (1 / 3 : ℝ)
  refine (measure_mono (t := {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 (θhat n ω) (X i ω) + ε / 2 / r ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, msTiltCrit θ0 θ (X i ω)} ∪
      {ω | (fun i : Fin n => X i ω) ∈ msManyTies n}) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · rintro ω ⟨θ, hθ, hlt⟩
    by_cases hx : (fun i : Fin n => X i ω) ∈ msManyTies n
    · right; exact hx
    · left
      refine ⟨θ, hθ, ?_⟩
      have h1 := abs_le.1 (abs_sampleMean_msTiltCrit_sub_le hx θ0 (θhat n ω))
      have h2 := abs_le.1 (abs_sampleMean_msTiltCrit_sub_le hx θ0 θ)
      have h4 : ε / r ^ 2 = ε / 2 / r ^ 2 + ε / 2 / r ^ 2 := by ring
      have h5 : 2 * (Module.finrank ℝ E : ℝ) / n = (Module.finrank ℝ E : ℝ) / n +
          (Module.finrank ℝ E : ℝ) / n := by ring
      linarith
  · rw [measure_preimage_msManyTies hnull hX hlawn n, add_zero]

/-- **Near maximizers of the tilted reshaped bootstrap criterion are near maximizers of the
paper's one**: the converse of `tendsto_near_reshape_msTilt_of_msCritVec`, by the same bound.

Non-vacuity: used in `condWeakConvOuterProb_msVecExample_bootstrap_argmax`. -/
theorem tendsto_near_reshape_msCritVec_of_msTilt [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] (hnull : ∀ θ : E, P {z | msIndex θ z = 0} = 0) (θ0 : E)
    {Θ : Set E} {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ}
    {θt : ∀ n, Ω → (Fin n → Fin n) → E}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ}) atTop (𝓝 0) := by
  intro ε hε
  set k : ℝ := (Module.finrank ℝ E : ℝ) with hkdef
  have hk : 0 ≤ k := Nat.cast_nonneg _
  set c : ℝ := ε / (8 * (k + 1)) with hcdef
  have hc : 0 < c := by positivity
  have hlim := (hnear (ε / 2) (by linarith)).add (tendsto_efronMeasure_exists_le_bootCount hc)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_two_mul_boot_div_le hk hε] with n hn
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set ν := efronMeasure n
  set A := {p : Ω × (Fin n → Fin n) | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) (θt n p.1 p.2) + ε / 2 / r ^ 2 <
        reshape (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msTiltCrit θ0 θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (Ht n p.1) θ} with hAdef
  set N := {ω : Ω | (fun i : Fin n => X i ω) ∈ msManyTies n} with hNdef
  set W := {w : Fin n → Fin n | ∃ i, c * r ≤ bootCount w i} with hWdef
  have hN : (μ.prod ν) (N ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, measure_preimage_msManyTies hnull hX hlawn n, zero_mul]
  have hW : (μ.prod ν) (univ ×ˢ W) = ν W := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  refine (measure_mono (t := A ∪ (N ×ˢ univ ∪ univ ×ˢ W)) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · rintro p ⟨θ, hθ, hlt⟩
    by_cases hx : (fun i : Fin n => X i p.1) ∈ msManyTies n
    · exact Or.inr (Or.inl ⟨hx, mem_univ _⟩)
    by_cases hw : ∃ i, c * r ≤ bootCount p.2 i
    · exact Or.inr (Or.inr ⟨mem_univ _, hw⟩)
    push Not at hw
    left
    refine ⟨θ, hθ, ?_⟩
    have hK : ∀ i, (bootCount p.2 i : ℝ) ≤ c * r := fun i => (hw i).le
    have h1 := abs_le.1 (abs_reshape_msTiltCrit_sub_le hx p.2 hK θ0 (θhat n p.1) (Ht n p.1)
      (θt n p.1 p.2))
    have h2 := abs_le.1 (abs_reshape_msTiltCrit_sub_le hx p.2 hK θ0 (θhat n p.1) (Ht n p.1) θ)
    have h4 : ε / r ^ 2 = ε / 2 / r ^ 2 + ε / 2 / r ^ 2 := by ring
    have h5 : 2 * (k * (c * r + 1) / n) = k * (c * r + 1) / n + k * (c * r + 1) / n := by ring
    rw [← hkdef] at h1 h2
    linarith
  · calc (μ.prod ν) A + (μ.prod ν) (N ×ˢ univ ∪ univ ×ˢ W)
        ≤ (μ.prod ν) A + ((μ.prod ν) (N ×ˢ univ) + (μ.prod ν) (univ ×ˢ W)) := by
          gcongr; exact measure_union_le _ _
      _ = (μ.prod ν) A + ν W := by rw [hN, hW, zero_add]

end NearMax

end CubeRoot

end EmpiricalProcess
