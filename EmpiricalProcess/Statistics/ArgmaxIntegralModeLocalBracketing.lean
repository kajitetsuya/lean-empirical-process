/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxIntegralMode
import EmpiricalProcess.Statistics.ArgmaxChangingClassesLocalBracketing
import EmpiricalProcess.Statistics.ArgmaxMonotoneDensityRate

/-!
# Example 3.2.13 as a corollary of Theorem 3.2.10 (bracketing route)

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.13 (integral mode, pp. 402–403), derived
from the general Theorem 3.2.10 (pp. 400–401) under the bracketing condition (3.2.9),
`weakConv_localCrit_argmax_of_normalizedLocalBracketing`. For i.i.d. observations with a
Lebesgue density `p`, the criterion is `m_θ = 1_{[θ+α, θ+β]}` (the book: `α = −1`, `β = 1`), and
`θ̂ₙ` maximizes `θ ↦ ℙₙ m_θ` up to `o_P(n^{−2/3})`.

The book: "the conditions of the theorem are satisfied with `φ(δ) = c√δ` for a constant `c`,
leading to a rate of convergence `n^{1/3}`". Here every condition of the general theorem is
discharged for the window classes, with the envelopes
`M_δ = 1_{(θ₀−δ+β, θ₀+δ+β]} + 1_{[θ₀−δ+α, θ₀+δ+α)}` (`windowEnvelope`), `φ(δ) = κ√(κδ)`
(that is `c√δ` with `c = κ^{3/2}`; any `κ > 0` with `κ³ > 8p(θ₀ + β)`), the exponent `1/2` in
the monotonicity condition on `φ(δ)/δ^α`, and `rₙ = n^{1/3}/κ = (√n/c)^{2/3}`.

## Main declarations

* `exists_normalizedLocalBracketing_windowCrit`: (3.2.9) in the book's normalization by
  `‖M_δ‖_{P,2}`, from the lower bound `‖M_δ‖_{P,2} ≳ √δ` near the window end `θ₀ + β` (where
  `p > 0`) and the bracketing numbers of the window classes, uniformly in `δ`.
* `tendsto_lindeberg_windowEnvelope`, `windowCrit_sq_sub_le_of_lt`,
  `tendsto_integral_sq_windowCrit_div`: the first and second displays of Theorem 3.2.10 and
  (3.2.11), the last two through the density primitive `Φ`, with
  `E(G(g) − G(h))² = (p(θ₀ + α) + p(θ₀ + β))|g − h|/κ³`; `windowRate_sq_mul_eq`: the rate
  equation `rₙ² φ(1/rₙ) = √n`.
* `weakConv_windowEstimator_scaled_of_normalizedLocalBracketing`: the conclusion of Theorem 3.2.10
  at its own rate, `(n^{1/3}/κ)(θ̂ₙ − θ₀) ⇝ argmax_h {G₀(h) + ½(p′(θ₀ + β) − p′(θ₀ + α))h²}` for a
  two-sided Brownian motion `G₀` with variance parameter `(p(θ₀ + α) + p(θ₀ + β))/κ³`.
* `weakConv_windowEstimator_of_normalizedLocalBracketing`: **Example 3.2.13 as a corollary**,
  with exactly the hypotheses and the conclusion of the direct proof
  `weakConv_windowEstimator`: `n^{1/3}(θ̂ₙ − θ₀) ⇝ argmax_h {G(h) + ½(p′(θ₀ + β) − p′(θ₀ + α))h²}`
  with `G` a two-sided Brownian motion with variance parameter `p(θ₀ + α) + p(θ₀ + β)`.
* `weakConv_windowArgmax_epanechnikov_of_normalizedLocalBracketing`: non-vacuity for the
  Epanechnikov density `(3/4)(1 − x²)⁺`, the window `[θ − 1/2, θ + 1/2]` and exact maximizers.

## What is reused

The rate `n^{1/3}|θ̂ₙ − θ₀| = O*_P(1)` (Theorem 3.2.5, needed as the tightness input of the
general theorem), the consistency, the first-order condition `p(θ₀ + α) = p(θ₀ + β)`, the two-term
expansion of `θ ↦ P m_θ`, the positivity of `p(θ₀ + α) + p(θ₀ + β)`, and the two-sided Brownian
motion with its a.s. unique maximizer are taken from the direct proof
(`boundedOuterProb_rate_windowEstimator`, `tendsto_measure_windowEstimator`,
`eq_of_forall_windowMean_le`, `abs_windowMean_sub_le`,
`MonotoneDensity.pos_add_of_hasDerivAt_sub_neg`, `exists_twoSidedBrownianMotion_limit`). The
convergence of the localized criterion and its covariance come from the general theorem, not
from the direct verification `changingClassBracketing_localCritClass_windowCrit`.

## Compared with the book

* **Normalization (an unstated rescaling step; the book's conclusion is correct).**
  Theorem 3.2.10 with `φ(δ) = c√δ` gives the rate `rₙ = (√n/c)^{2/3}`, not
  `n^{1/3}`, and (3.2.11) gives `E(G(g) − G(h))² = (p(θ₀ − 1) + p(θ₀ + 1))|g − h|/c²`, not the
  book's `(p(θ₀ − 1) + p(θ₀ + 1))|g − h|`. The constant `c` cannot in general be taken equal to
  `1`, since `‖M_δ‖²_{P,2} ≤ φ(δ)²` forces `c² ≳ 2(p(θ₀ − 1) + p(θ₀ + 1))`. The book's stated
  conclusion (rate `n^{1/3}`, variance function without `c`) follows from the theorem's
  conclusion by the continuous mapping theorem and Brownian scaling: if `ĥ` maximizes
  `G₀(h) + ½Vh²` with `G₀` of variance parameter `v/κ³`, then `κĥ` maximizes
  `G(h) + ½Vh²` with `G(h) = κ²G₀(h/κ)` of variance parameter `v`
  (`weakConv_windowEstimator_of_normalizedLocalBracketing`). The book leaves this Brownian
  rescaling step unstated; its conclusion agrees with the one proved here.
* The proof of (3.2.9) here bounds `‖M_δ‖_{P,2}` below by a multiple of `√δ`, using
  `p(θ₀ + β) > 0`, which follows from the book's hypotheses (`p′(θ₀ + β) − p′(θ₀ + α) < 0` and
  the first-order condition). The book uses the Vapnik–Červonenkis route (3.2.8), which needs no
  such bound.
* The book notes that the classes `𝓜_δ` are Vapnik–Červonenkis (the route (3.2.8)); the
  bracketing route (3.2.9) is used here.
* The remaining differences from the book (a density differentiable only at the window ends,
  near maximizers, a general window, the well-separated maximum in the form of Corollary 3.2.3)
  are those of `weakConv_windowEstimator`.

## Not formalized

* Example 3.2.13 through the uniform entropy route (3.2.8).
-/

namespace EmpiricalProcess

namespace WindowEstimator

open MeasureTheory Set Filter Topology ProbabilityTheory IntervalIndicators
open scoped ENNReal NNReal

section Bounds

variable {p : ℝ → ℝ}

/-- Two-sided bounds `(p(c) − η)(b − a) ≤ Φ(b) − Φ(a) ≤ (p(c) + η)(b − a)` near a point `c` of
continuity of the density. -/
private theorem exists_densityPrimitive_sub_two_sided (hpi : Integrable p volume) {c η : ℝ}
    (hc : ContinuousAt p c) (hη : 0 < η) : ∃ w > 0, ∀ a b, c - w ≤ a → a ≤ b → b ≤ c + w →
      (p c - η) * (b - a) ≤ densityPrimitive p b - densityPrimitive p a ∧
        densityPrimitive p b - densityPrimitive p a ≤ (p c + η) * (b - a) := by
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc η hη
  refine ⟨δ / 2, half_pos hδ, fun a b ha hab hb => ?_⟩
  rw [← intervalIntegral_eq_sub_densityPrimitive hpi]
  have hx : ∀ x ∈ Icc a b, p c - η ≤ p x ∧ p x ≤ p c + η := fun x hx => by
    have hx' : dist x c < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have := hδc hx'
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  constructor
  · have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      hpi.intervalIntegrable fun x hx' => (hx x hx').1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  · have h := intervalIntegral.integral_mono_on hab hpi.intervalIntegrable
      intervalIntegrable_const fun x hx' => (hx x hx').2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

/-- The two-sided bounds as bounds on `P(c − δ, c + δ]` and `P[c − δ, c + δ)`. -/
private theorem measureReal_end_bounds {P : Measure ℝ} [IsFiniteMeasure P] (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x))
    {c w lo hi : ℝ}
    (hb : ∀ a b, c - w ≤ a → a ≤ b → b ≤ c + w →
      lo * (b - a) ≤ densityPrimitive p b - densityPrimitive p a ∧
        densityPrimitive p b - densityPrimitive p a ≤ hi * (b - a))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδw : δ ≤ w) :
    (lo * (2 * δ) ≤ P.real (Ioc (c - δ) (c + δ)) ∧ P.real (Ioc (c - δ) (c + δ)) ≤ hi * (2 * δ))
      ∧ (lo * (2 * δ) ≤ P.real (Ico (c - δ) (c + δ)) ∧
        P.real (Ico (c - δ) (c + δ)) ≤ hi * (2 * δ)) := by
  have h := hb (c - δ) (c + δ) (by linarith) (by linarith) (by linarith)
  rw [show c + δ - (c - δ) = 2 * δ by ring] at h
  rw [measureReal_eq_densityPrimitive_sub hpm hp0 hP (by linarith) measurableSet_Ioc
    (Filter.EventuallyEqSet.refl _ _), measureReal_eq_densityPrimitive_sub hpm hp0 hP (by linarith)
    measurableSet_Ico Ico_ae_eq_Ioc]
  exact ⟨h, h⟩

end Bounds

section Envelope

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

private theorem memLp_windowEnvelope (P : Measure ℝ) [IsProbabilityMeasure P] (α β θ0 δ : ℝ) :
    MemLp (windowEnvelope α β θ0 δ) 2 P :=
  memLp_of_abs_le P (measurable_windowEnvelope _ _ _ _) (C := 2) fun z => by
    rw [abs_of_nonneg (windowEnvelope_nonneg _ _ _ _ _)]
    exact windowEnvelope_le_two _ _ _ _ _

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_two_eq_ofReal_sqrt_integral {f : ℝ → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal √(∫ z, f z ^ 2 ∂P) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have heq : ∫ z, ‖f z‖ ^ (ENNReal.toReal 2) ∂P = ∫ z, f z ^ 2 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]

/-- `P M_δ = P(θ₀ − δ + β, θ₀ + δ + β] + P[θ₀ − δ + α, θ₀ + δ + α)` for the window envelope. -/
private theorem integral_windowEnvelope (α β θ0 δ : ℝ) :
    ∫ z, windowEnvelope α β θ0 δ z ∂P =
      P.real (Ioc (θ0 - δ + β) (θ0 + δ + β)) + P.real (Ico (θ0 - δ + α) (θ0 + δ + α)) := by
  unfold windowEnvelope
  rw [integral_add ((memLp_indicator_one P measurableSet_Ioc).integrable one_le_two)
    ((memLp_indicator_one P measurableSet_Ico).integrable one_le_two),
    integral_indicator_one measurableSet_Ioc, integral_indicator_one measurableSet_Ico]

/-- **Upper bound on the envelope**: `‖M_δ‖_{P,2} ≤ √(8 hᵢ δ)` when `P` has density at most
`hᵢ` (in the sense of the primitive) near both window ends. -/
private theorem eLpNorm_windowEnvelope_le (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β θ0 w lo lo' hi : ℝ}
    (hbα : ∀ a b, θ0 + α - w ≤ a → a ≤ b → b ≤ θ0 + α + w →
      lo' * (b - a) ≤ densityPrimitive p b - densityPrimitive p a ∧
        densityPrimitive p b - densityPrimitive p a ≤ hi * (b - a))
    (hbβ : ∀ a b, θ0 + β - w ≤ a → a ≤ b → b ≤ θ0 + β + w →
      lo * (b - a) ≤ densityPrimitive p b - densityPrimitive p a ∧
        densityPrimitive p b - densityPrimitive p a ≤ hi * (b - a))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδw : δ ≤ w) :
    eLpNorm (windowEnvelope α β θ0 δ) 2 P ≤ ENNReal.ofReal √(8 * hi * δ) := by
  have hM := memLp_windowEnvelope P α β θ0 δ
  refine eLpNorm_two_le_of_integral_sq_le hM ?_
  have h1 := (measureReal_end_bounds (P := P) hpm hp0 hP hbβ hδ hδw).1.2
  have h2 := (measureReal_end_bounds (P := P) hpm hp0 hP hbα hδ hδw).2.2
  rw [show θ0 + β - δ = θ0 - δ + β by ring, show θ0 + β + δ = θ0 + δ + β by ring] at h1
  rw [show θ0 + α - δ = θ0 - δ + α by ring, show θ0 + α + δ = θ0 + δ + α by ring] at h2
  calc ∫ z, windowEnvelope α β θ0 δ z ^ 2 ∂P ≤ ∫ z, 2 * windowEnvelope α β θ0 δ z ∂P :=
        integral_mono hM.integrable_sq ((hM.integrable one_le_two).const_mul 2) fun z => by
          have a := windowEnvelope_nonneg α β θ0 δ z
          have b := windowEnvelope_le_two α β θ0 δ z
          nlinarith
    _ = 2 * (P.real (Ioc (θ0 - δ + β) (θ0 + δ + β)) +
          P.real (Ico (θ0 - δ + α) (θ0 + δ + α))) := by
        rw [integral_const_mul, integral_windowEnvelope]
    _ ≤ 8 * hi * δ := by linarith

/-- **Lower bound on the envelope near the window ends**: `‖M_δ‖_{P,2} ≥ √(2 lo δ)` when `P`
has density at least `lo` (in the sense of the primitive) near `θ₀ + β`. -/
private theorem ofReal_sqrt_le_eLpNorm_windowEnvelope (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β θ0 w lo hi : ℝ}
    (hbβ : ∀ a b, θ0 + β - w ≤ a → a ≤ b → b ≤ θ0 + β + w →
      lo * (b - a) ≤ densityPrimitive p b - densityPrimitive p a ∧
        densityPrimitive p b - densityPrimitive p a ≤ hi * (b - a))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδw : δ ≤ w) :
    ENNReal.ofReal √(2 * lo * δ) ≤ eLpNorm (windowEnvelope α β θ0 δ) 2 P := by
  have hM := memLp_windowEnvelope P α β θ0 δ
  rw [eLpNorm_two_eq_ofReal_sqrt_integral hM]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  have h1 := (measureReal_end_bounds (P := P) hpm hp0 hP hbβ hδ hδw).1.1
  rw [show θ0 + β - δ = θ0 - δ + β by ring, show θ0 + β + δ = θ0 + δ + β by ring] at h1
  calc 2 * lo * δ = lo * (2 * δ) := by ring
    _ ≤ P.real (Ioc (θ0 - δ + β) (θ0 + δ + β)) := h1
    _ = ∫ z, (Ioc (θ0 - δ + β) (θ0 + δ + β)).indicator (1 : ℝ → ℝ) z ^ 2 ∂P :=
        (integral_indicator_one_sq P measurableSet_Ioc).symm
    _ ≤ ∫ z, windowEnvelope α β θ0 δ z ^ 2 ∂P :=
        integral_mono (memLp_indicator_one P measurableSet_Ioc).integrable_sq
          hM.integrable_sq fun z => by
          refine pow_le_pow_left₀ (indicator_one_nonneg _ _) ?_ 2
          unfold windowEnvelope
          linarith [indicator_one_nonneg (Ico (θ0 - δ + α) (θ0 + δ + α)) z]

/-- **The bracketing condition (3.2.9) for the window classes**, in the book's normalization by
`‖M_δ‖_{P,2}`: with the envelopes `M_δ = 1_{(θ₀−δ+β, θ₀+δ+β]} + 1_{[θ₀−δ+α, θ₀+δ+α)}`, the
lower bound `‖M_δ‖_{P,2} ≥ √(2 lo δ)` and the bracketing numbers
`N_[](η, 𝓜_δ) ≤ (⌊16 hᵢ δ/η²⌋ + 1)²` give `N_[](ε‖M_δ‖_{P,2}, 𝓜_δ) ≤ (⌊8hᵢ/(lo ε²)⌋ + 1)²`,
uniformly in `δ`. -/
private theorem normalizedLocalBracketing_windowCrit_of_bounds (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x))
    {α β θ0 w lo lo' hi δ0 : ℝ} (hαβ : α ≤ β) (hlo : 0 < lo) (hlohi : lo ≤ hi)
    (hbα : ∀ a b, θ0 + α - w ≤ a → a ≤ b → b ≤ θ0 + α + w →
      lo' * (b - a) ≤ densityPrimitive p b - densityPrimitive p a ∧
        densityPrimitive p b - densityPrimitive p a ≤ hi * (b - a))
    (hbβ : ∀ a b, θ0 + β - w ≤ a → a ≤ b → b ≤ θ0 + β + w →
      lo * (b - a) ≤ densityPrimitive p b - densityPrimitive p a ∧
        densityPrimitive p b - densityPrimitive p a ≤ hi * (b - a))
    (hδ0w : δ0 ≤ w) :
    NormalizedLocalBracketing P (windowCrit α β) θ0 (windowEnvelope α β θ0) δ0 := by
  have hhi : 0 < hi := hlo.trans_le hlohi
  set g : ℝ → ℝ≥0∞ := fun ε =>
    entropyIntegrand ((((⌊8 * hi / lo / ε ^ 2⌋₊ + 1) ^ 2 : ℕ) : ℕ∞)) with hgdef
  have hg : ∫⁻ ε in Ioc 0 1, g ε ≠ ⊤ :=
    lintegral_entropyIntegrand_ne_top_of_le_sq_inv_sq (by positivity) fun _ _ _ => le_rfl
  refine ne_top_of_le_ne_top hg (setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_)
  refine iSup₂_le fun δ hδ =>
    (sqrtLogIntegrand_le_entropyIntegrand _).trans (entropyIntegrand_mono ?_)
  have hδw : δ ≤ w := hδ.2.le.trans hδ0w
  have hδ0 : 0 < δ := hδ.1
  have hsub : MEstimators.critDiffClass (windowCrit α β) θ0 δ ⊆
      (fun θ => windowCrit α β θ - windowCrit α β θ0) '' Icc (θ0 - δ) (θ0 + δ) := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ' : |θ - θ0| < δ := by simpa [Real.norm_eq_abs] using hθ
    obtain ⟨h1, h2⟩ := abs_lt.1 hθ'
    exact ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
  have hV1 := (measureReal_end_bounds (P := P) hpm hp0 hP hbβ hδ0.le hδw).1.2
  have hV2 := (measureReal_end_bounds (P := P) hpm hp0 hP hbα hδ0.le hδw).2.2
  rw [show θ0 + β - δ = θ0 - δ + β by ring, show θ0 + β + δ = θ0 + δ + β by ring] at hV1
  rw [show θ0 + α - δ = θ0 - δ + α by ring, show θ0 + α + δ = θ0 + δ + α by ring] at hV2
  have hρ : 0 < ε * √(2 * lo * δ) := mul_pos hε.1 (Real.sqrt_pos.2 (by positivity))
  have hbr := l2BracketingNumber_windowCrit_sub_le P hαβ θ0
    (show θ0 - δ ≤ θ0 + δ by linarith) hV1 hV2 hρ hsub
  have harg : 8 * (hi * (2 * δ)) / (ε * √(2 * lo * δ)) ^ 2 = 8 * hi / lo / ε ^ 2 := by
    have hε0 : ε ≠ 0 := hε.1.ne'
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [harg] at hbr
  refine (bracketingNumber_antitone_radius ?_).trans hbr
  rw [ENNReal.ofReal_mul hε.1.le]
  gcongr
  exact ofReal_sqrt_le_eLpNorm_windowEnvelope hpm hp0 hP hbβ hδ0.le hδw

/-- **(3.2.9) for the window classes** (Example 3.2.13, p. 403), in the book's normalization by
`‖M_δ‖_{P,2}` (`NormalizedLocalBracketing`), with the envelopes
`M_δ = 1_{(θ₀−δ+β, θ₀+δ+β]} + 1_{[θ₀−δ+α, θ₀+δ+α)}` of `𝓜_δ = {m_θ − m_θ₀ : |θ − θ₀| < δ}`,
`m_θ = 1_{[θ+α, θ+β]}`: if `P` has a density `p` continuous at `θ₀ + α` and `θ₀ + β` and
`p(θ₀ + β) > 0`, then (3.2.9) holds for every `δ₀` up to some positive radius.

The positivity of the density at a window end gives the lower bound `‖M_δ‖_{P,2} ≳ √δ`; with
the bracketing numbers `N_[](η, 𝓜_δ) ≲ (δ/η² + 1)²` of the window classes, the integrand
`sup_δ √(log N_[](ε‖M_δ‖_{P,2}, 𝓜_δ))` is bounded by `√(log (C/ε² + 1)²)`, which is
integrable on `(0, 1]`. -/
theorem exists_normalizedLocalBracketing_windowCrit (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β θ0 : ℝ} (hαβ : α ≤ β)
    (hc1 : ContinuousAt p (θ0 + α)) (hc2 : ContinuousAt p (θ0 + β)) (hpos : 0 < p (θ0 + β)) :
    ∃ w > 0, ∀ δ0, δ0 ≤ w →
      NormalizedLocalBracketing P (windowCrit α β) θ0 (windowEnvelope α β θ0) δ0 := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  have hη : 0 < p (θ0 + β) / 2 := half_pos hpos
  obtain ⟨wa, hwa, hba⟩ := exists_densityPrimitive_sub_two_sided hpi hc1 hη
  obtain ⟨wb, hwb, hbb⟩ := exists_densityPrimitive_sub_two_sided hpi hc2 hη
  set hi := max (p (θ0 + α) + p (θ0 + β) / 2) (p (θ0 + β) + p (θ0 + β) / 2) with hhidef
  have hlohi : p (θ0 + β) - p (θ0 + β) / 2 ≤ hi :=
    le_trans (by linarith) (le_max_right _ _)
  refine ⟨min wa wb, lt_min hwa hwb, fun δ0 hδ0 => ?_⟩
  refine normalizedLocalBracketing_windowCrit_of_bounds (w := min wa wb) hpm hp0 hP hαβ
    (lo := p (θ0 + β) - p (θ0 + β) / 2) (lo' := p (θ0 + α) - p (θ0 + β) / 2) (hi := hi)
    (by linarith) hlohi (fun a b ha hab hb => ?_) (fun a b ha hab hb => ?_) hδ0
  · obtain ⟨h1, h2⟩ := hba a b (by linarith [min_le_left wa wb]) hab
      (by linarith [min_le_left wa wb])
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))⟩
  · obtain ⟨h1, h2⟩ := hbb a b (by linarith [min_le_right wa wb]) hab
      (by linarith [min_le_right wa wb])
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))⟩

end Envelope

/-! ### The displays of Theorem 3.2.10 for the window classes, with `φ(δ) = κ√(κδ)` -/

section Displays

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- `(κ√(κδ))² = κ³δ`. -/
private theorem sq_mul_sqrt_mul {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) :
    (κ * √(κ * δ)) ^ 2 = κ ^ 3 * δ := by
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hκ hδ)]
  ring

/-- `(f(c + δu) − f(c))/δ → f′(c)u` as `δ ↓ 0`. -/
private theorem tendsto_div_sub_of_hasDerivAt {f : ℝ → ℝ} {c d : ℝ} (hd : HasDerivAt f d c)
    (u : ℝ) : Tendsto (fun δ => (f (c + δ * u) - f c) / δ) (𝓝[>] 0) (𝓝 (d * u)) := by
  have h2 : HasDerivAt (fun δ : ℝ => c + δ * u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add c
  have h3 : HasDerivAt f d (c + 0 * u) := by simpa using hd
  have h := (h3.comp (0 : ℝ) h2).tendsto_slope_zero_right
  refine h.congr' (Eventually.of_forall fun δ => ?_)
  simp only [Function.comp, zero_add, zero_mul, add_zero, smul_eq_mul]
  rw [div_eq_inv_mul]

/-- **(3.2.11) for the window classes** (Example 3.2.13, p. 403): with `φ(δ) = κ√(κδ)`,
`P(m_{θ₀+δg} − m_{θ₀+δh})²/φ(δ)² → (p(θ₀ + α) + p(θ₀ + β))|g − h|/κ³` as `δ ↓ 0`, where
`m_θ = 1_{[θ+α, θ+β]}`. Only continuity of `p` at the two window ends is used. -/
theorem tendsto_integral_sq_windowCrit_div (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x))
    {α β θ0 : ℝ} (hαβ : α < β) (hc1 : ContinuousAt p (θ0 + α))
    (hc2 : ContinuousAt p (θ0 + β)) {κ : ℝ} (hκ : 0 < κ) (g h : ℝ) :
    Tendsto (fun δ => (∫ z, (windowCrit α β (θ0 + δ • g) z -
        windowCrit α β (θ0 + δ • h) z) ^ 2 ∂P) / (κ * √(κ * δ)) ^ 2) (𝓝[>] 0)
      (𝓝 ((p (θ0 + α) + p (θ0 + β)) * |g - h| / κ ^ 3)) := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  set Φ := densityPrimitive p with hΦdef
  have T : ∀ c, HasDerivAt Φ (p c) c → Tendsto
      (fun δ => |Φ (c + δ * g) - Φ (c + δ * h)| / δ) (𝓝[>] 0) (𝓝 (p c * |g - h|)) := by
    intro c hc
    have h1 := ((tendsto_div_sub_of_hasDerivAt hc g).sub
      (tendsto_div_sub_of_hasDerivAt hc h)).abs
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp0 c)] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    rw [← sub_div, abs_div, abs_of_pos hδ', sub_sub_sub_cancel_right]
  have hlim := ((T _ (hasDerivAt_densityPrimitive hpm hpi hc2)).add
    (T _ (hasDerivAt_densityPrimitive hpm hpi hc1))).div_const (κ ^ 3)
  rw [show (p (θ0 + β) * |g - h| + p (θ0 + α) * |g - h|) / κ ^ 3 =
    (p (θ0 + α) + p (θ0 + β)) * |g - h| / κ ^ 3 by ring] at hlim
  refine hlim.congr' ?_
  have hpos : 0 < (β - α) / (|g| + |h| + 1) := div_pos (by linarith) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
  obtain ⟨hδ0, hδ1⟩ := hδ
  have huw : |δ • g - δ • h| ≤ β - α := by
    rw [smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hδ0]
    have h1 : |g - h| ≤ |g| + |h| + 1 := by linarith [abs_sub g h]
    have h2 : δ * (|g| + |h| + 1) < β - α := (lt_div_iff₀ (by positivity)).1 hδ1
    nlinarith
  rw [integral_sq_windowCrit_add_sub hpm hp0 hP hαβ.le θ0 huw, sq_mul_sqrt_mul hκ.le hδ0.le]
  simp only [smul_eq_mul, hΦdef]
  field_simp

/-- **The second display of Theorem 3.2.10 for the window classes**, in the `ε`-`δ` form of
`weakConv_localCrit_argmax_of_normalizedLocalBracketing`, with `φ(δ) = κ√(κδ)`: from the local
Lipschitz bound of the primitive at the window ends,
`P(m_{θ₀+δg} − m_{θ₀+δh})² ≤ 2Cδ|g − h| ≤ γ φ(δ)²` for `|g − h| < γκ³/(2C)`. -/
theorem windowCrit_sq_sub_le_of_lt (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) {α β θ0 : ℝ} (hαβ : α < β)
    (hc1 : ContinuousAt p (θ0 + α)) (hc2 : ContinuousAt p (θ0 + β)) {κ : ℝ} (hκ : 0 < κ)
    (K γ : ℝ) (hγ : 0 < γ) :
    ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : ℝ, ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
      ∫ x, (windowCrit α β (θ0 + δ • g) x - windowCrit α β (θ0 + δ • h) x) ^ 2 ∂P ≤
        γ * (κ * √(κ * δ)) ^ 2 := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  obtain ⟨C1, w1, hC1, hw1, hL1⟩ := exists_abs_densityPrimitive_sub_le hpi hp0 hc1
  obtain ⟨C2, w2, hC2, hw2, hL2⟩ := exists_abs_densityPrimitive_sub_le hpi hp0 hc2
  set C := max C1 C2 with hCdef
  have hC : 0 < C := lt_max_of_lt_left hC1
  set w := min (min w1 w2) ((β - α) / 2) with hwdef
  have hw : 0 < w := lt_min (lt_min hw1 hw2) (by linarith)
  refine ⟨γ * κ ^ 3 / (2 * C), by positivity, w / (|K| + 1), by positivity,
    fun δ hδ hδ1 g h hg hh hgh => ?_⟩
  rw [Real.norm_eq_abs] at hg hh
  rw [Real.norm_eq_abs] at hgh
  have hK : δ * (|K| + 1) < w := (lt_div_iff₀ (by positivity)).1 hδ1
  have hgw : |δ * g| ≤ w := by
    rw [abs_mul, abs_of_pos hδ]
    nlinarith [le_abs_self K, abs_nonneg g]
  have hhw : |δ * h| ≤ w := by
    rw [abs_mul, abs_of_pos hδ]
    nlinarith [le_abs_self K, abs_nonneg h]
  have hd : |δ * g - δ * h| = δ * |g - h| := by rw [← mul_sub, abs_mul, abs_of_pos hδ]
  have huw : |δ • g - δ • h| ≤ β - α := by
    rw [smul_eq_mul, smul_eq_mul]
    have := abs_sub (δ * g) (δ * h)
    have : w ≤ (β - α) / 2 := min_le_right _ _
    linarith
  rw [integral_sq_windowCrit_add_sub hpm hp0 hP hαβ.le θ0 huw, sq_mul_sqrt_mul hκ.le hδ.le]
  simp only [smul_eq_mul]
  have hw1' : w ≤ w1 := (min_le_left _ _).trans (min_le_left _ _)
  have hw2' : w ≤ w2 := (min_le_left _ _).trans (min_le_right _ _)
  have e2 := hL2 (θ0 + β + δ * h) (θ0 + β + δ * g)
    (by rw [show θ0 + β + δ * h - (θ0 + β) = δ * h by ring]; linarith)
    (by rw [show θ0 + β + δ * g - (θ0 + β) = δ * g by ring]; linarith)
  have e1 := hL1 (θ0 + α + δ * h) (θ0 + α + δ * g)
    (by rw [show θ0 + α + δ * h - (θ0 + α) = δ * h by ring]; linarith)
    (by rw [show θ0 + α + δ * g - (θ0 + α) = δ * g by ring]; linarith)
  rw [show θ0 + β + δ * g - (θ0 + β + δ * h) = δ * g - δ * h by ring, hd] at e2
  rw [show θ0 + α + δ * g - (θ0 + α + δ * h) = δ * g - δ * h by ring, hd] at e1
  have hab : 0 ≤ δ * |g - h| := by positivity
  have h1 : C1 * (δ * |g - h|) ≤ C * (δ * |g - h|) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hab
  have h2 : C2 * (δ * |g - h|) ≤ C * (δ * |g - h|) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hab
  have h3 : 2 * C * |g - h| ≤ γ * κ ^ 3 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).1 hgh
    linarith
  calc |densityPrimitive p (θ0 + β + δ * g) - densityPrimitive p (θ0 + β + δ * h)| +
        |densityPrimitive p (θ0 + α + δ * g) - densityPrimitive p (θ0 + α + δ * h)|
      ≤ C * (δ * |g - h|) + C * (δ * |g - h|) := by linarith
    _ = δ * (2 * C * |g - h|) := by ring
    _ ≤ δ * (γ * κ ^ 3) := mul_le_mul_of_nonneg_left h3 hδ.le
    _ = γ * (κ ^ 3 * δ) := by ring

omit [IsProbabilityMeasure P] in
/-- **The first display of Theorem 3.2.10 for the window classes**: the envelopes are bounded
by `2`, while `ηφ(δ)²/δ² = ηκ³/δ → ∞`, so the truncated second moments vanish for small `δ`. -/
theorem tendsto_lindeberg_windowEnvelope (α β θ0 : ℝ) {κ : ℝ} (hκ : 0 < κ) (η : ℝ)
    (hη : 0 < η) :
    Tendsto (fun δ => (∫ x, {u : ℝ | η * (κ * √(κ * δ)) ^ 2 / δ ^ 2 < u}.indicator
      (fun u => u ^ 2) (windowEnvelope α β θ0 δ x) ∂P) / (κ * √(κ * δ)) ^ 2) (𝓝[>] 0)
      (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η * κ ^ 3 / 2 by positivity)] with δ hδ
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hthr : 2 < η * (κ * √(κ * δ)) ^ 2 / δ ^ 2 := by
    rw [sq_mul_sqrt_mul hκ.le hδ0.le, lt_div_iff₀ (by positivity)]
    have : 2 * δ < η * κ ^ 3 := by linarith
    nlinarith
  symm
  rw [div_eq_zero_iff]
  left
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  refine indicator_of_notMem (fun hx => ?_) _
  have := windowEnvelope_le_two α β θ0 δ x
  simp only [mem_ofPred_eq] at hx
  linarith

/-- The rate equation `rₙ² φ(1/rₙ) = √n` for `φ(δ) = κ√(κδ)` and `rₙ = n^{1/3}/κ`, that is
`rₙ = (√n/c)^{2/3}` with `c = κ^{3/2}`. -/
theorem windowRate_sq_mul_eq {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) ^ (1 / 3 : ℝ) / κ) ^ 2 * (κ * √(κ * ((n : ℝ) ^ (1 / 3 : ℝ) / κ)⁻¹)) =
      √(n : ℝ) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
  have e1 : κ * ((n : ℝ) ^ (1 / 3 : ℝ) / κ)⁻¹ = κ ^ 2 * (1 / (n : ℝ) ^ (1 / 3 : ℝ)) := by
    field_simp
  rw [e1, Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le, ← rpow_one_third_sq_mul_sqrt hx]
  field_simp

/-- `δ ↦ φ(δ)/δ^{1/2}` is constant for `φ(δ) = κ√(κδ)`. -/
private theorem antitoneOn_mul_sqrt_div_rpow {κ : ℝ} (hκ : 0 < κ) (δ0 : ℝ) :
    AntitoneOn (fun δ => κ * √(κ * δ) / δ ^ (1 / 2 : ℝ)) (Ioo 0 δ0) := by
  have e : ∀ δ ∈ Ioo (0 : ℝ) δ0, κ * √(κ * δ) / δ ^ (1 / 2 : ℝ) = κ * √κ := fun δ hδ => by
    have hs : 0 < √δ := Real.sqrt_pos.2 hδ.1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hκ.le]
    field_simp
  intro x hx y hy _
  simp only
  rw [e x hx, e y hy]

end Displays

/-! ### Example 3.2.13 from Theorem 3.2.10 -/

section Corollary

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

private theorem bddAbove_range_norm_of_continuous' {f : ℝ → ℝ} (hf : Continuous f) {K : Set ℝ}
    (hK : IsCompact K) : BddAbove (range fun h : K => ‖f h‖) := by
  have h := hK.bddAbove_image (f := fun h => ‖f h‖) (continuous_norm.comp hf).continuousOn
  rwa [image_eq_range] at h

/-- **Example 3.2.13 through Theorem 3.2.10 (bracketing route), at the rate of the theorem.**
Assume the hypotheses of `weakConv_windowEstimator`: `P` has a Lebesgue density `p`
differentiable at the window ends `θ₀ + α`, `θ₀ + β` with derivatives `d₁`, `d₂`,
`d₂ − d₁ < 0`, `θ₀` is a well-separated maximum of `θ ↦ P 1_{[θ+α, θ+β]}`, and `θ̂ₙ` maximizes
`θ ↦ ℙₙ 1_{[θ+α, θ+β]}` up to `o_P(n^{−2/3})`. Let `κ > 0` with `8p(θ₀ + β) < κ³`. Then
`weakConv_localCrit_argmax_of_normalizedLocalBracketing` applies with the envelopes
`M_δ = 1_{(θ₀−δ+β, θ₀+δ+β]} + 1_{[θ₀−δ+α, θ₀+δ+α)}`, `φ(δ) = κ√(κδ)` (the book's `c√δ` with
`c = κ^{3/2}`, `α = 1/2` in the monotonicity condition), `rₙ = n^{1/3}/κ = (√n/c)^{2/3}`,
`aₙ = rₙ²`, (3.2.11) with `E(G(g) − G(h))² = (p(θ₀ + α) + p(θ₀ + β))|g − h|/κ³`, and
the drift `½(d₂ − d₁)h²`; so `(n^{1/3}/κ)(θ̂ₙ − θ₀)` converges to the a.s. unique maximizer of
`G + ½(d₂ − d₁)h²` for a two-sided Brownian motion `G` with variance parameter
`(p(θ₀ + α) + p(θ₀ + β))/κ³`.

**Discharged hypotheses.** (3.2.9) in the book's normalization from the lower bound
`‖M_δ‖_{P,2} ≥ √(2 lo δ)` near the window ends (`p(θ₀ + β) > 0`, which follows from
`d₂ − d₁ < 0` and the first-order condition `p(θ₀ + α) = p(θ₀ + β)`, hence from the
hypotheses; the book itself uses the Vapnik–Červonenkis route (3.2.8)) and the bracketing
numbers of the window classes; `‖M_δ‖_{P,2} ≤ φ(δ)` from the upper bound of the density near the
ends; the first display because `M_δ ≤ 2`; the second display and (3.2.11) through the density
primitive. The rate (`boundedOuterProb_rate_windowEstimator`), the consistency
(`tendsto_measure_windowEstimator`), the two-term expansion (`abs_windowMean_sub_le`) and the
Brownian limit with its maximizer (`exists_twoSidedBrownianMotion_limit`) are reused from the
direct proof. -/
theorem weakConv_windowEstimator_scaled_of_normalizedLocalBracketing (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x))
    {α β θ0 d1 d2 : ℝ} (hαβ : α < β) (hd1 : HasDerivAt p d1 (θ0 + α))
    (hd2 : HasDerivAt p d2 (θ0 + β)) (hV : d2 - d1 < 0)
    (hsep : ∀ G : Set ℝ, IsOpen G → θ0 ∈ G → ∃ δ > 0, ∀ θ, θ ∉ G →
      ∫ z, windowCrit α β θ z ∂P ≤ ∫ z, windowCrit α β θ0 z ∂P - δ)
    {θn : ∀ n, (Fin n → ℝ) → ℝ}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ, (n : ℝ)⁻¹ * ∑ i, windowCrit α β (θn n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)}) atTop
      (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hκp : 8 * p (θ0 + β) < κ ^ 3) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s)
        (twoSidedBrownianCov ((p (θ0 + α) + p (θ0 + β)) / κ ^ 3)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, h ≠ hl ω →
        G ω h + 1 / 2 * (d2 - d1) * h ^ 2 < G ω (hl ω) + 1 / 2 * (d2 - d1) * hl ω ^ 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n x => ((n : ℝ) ^ (1 / 3 : ℝ) / κ) • (θn n x - θ0)) atTop (P'.map hl) := by
  have hpi := integrable_of_withDensity hpm hp0 hP
  have hM : ∀ θ, ∫ z, windowCrit α β θ z ∂P = windowMean p α β θ := fun θ =>
    integral_windowCrit hpm hp0 hP hαβ.le θ
  have hmax : ∀ θ, windowMean p α β θ ≤ windowMean p α β θ0 := by
    intro θ
    rcases eq_or_ne θ θ0 with rfl | hne
    · exact le_rfl
    obtain ⟨δ, hδ, h⟩ := hsep {θ}ᶜ isOpen_compl_singleton hne.symm
    have := h θ (by simp)
    rw [hM, hM] at this
    linarith
  have heq := eq_of_forall_windowMean_le hpm hpi hd1.continuousAt hd2.continuousAt hmax
  have hcons := tendsto_measure_windowEstimator P hαβ.le hsep hnear
  have hrate := boundedOuterProb_rate_windowEstimator hpm hp0 hP hαβ hd1 hd2 hV heq hnear hcons
  -- the density at the window ends is positive
  set pe := p (θ0 + β) with hpedef
  have hpe : 0 < pe := by
    have := MonotoneDensity.pos_add_of_hasDerivAt_sub_neg hp0 hd1 hd2 hV
    rw [heq] at this
    linarith
  -- two-sided density bounds near the window ends
  set η := min (pe / 2) ((κ ^ 3 - 8 * pe) / 8) with hηdef
  have hη : 0 < η := lt_min (half_pos hpe) (by linarith)
  have hηpe : η ≤ pe / 2 := min_le_left _ _
  have hηκ : 8 * (pe + η) ≤ κ ^ 3 := by
    have := min_le_right (pe / 2) ((κ ^ 3 - 8 * pe) / 8)
    linarith
  obtain ⟨wa, hwa, hba⟩ := exists_densityPrimitive_sub_two_sided hpi hd1.continuousAt hη
  obtain ⟨wb, hwb, hbb⟩ := exists_densityPrimitive_sub_two_sided hpi hd2.continuousAt hη
  set w := min wa wb with hwdef
  have hw : 0 < w := lt_min hwa hwb
  have hbα : ∀ a b, θ0 + α - w ≤ a → a ≤ b → b ≤ θ0 + α + w →
      (pe - η) * (b - a) ≤ densityPrimitive p b - densityPrimitive p a ∧
        densityPrimitive p b - densityPrimitive p a ≤ (pe + η) * (b - a) := by
    intro a b ha hab hb
    have h := hba a b (by linarith [min_le_left wa wb]) hab (by linarith [min_le_left wa wb])
    rwa [heq] at h
  have hbβ : ∀ a b, θ0 + β - w ≤ a → a ≤ b → b ≤ θ0 + β + w →
      (pe - η) * (b - a) ≤ densityPrimitive p b - densityPrimitive p a ∧
        densityPrimitive p b - densityPrimitive p a ≤ (pe + η) * (b - a) := fun a b ha hab hb =>
    hbb a b (by linarith [min_le_right wa wb]) hab (by linarith [min_le_right wa wb])
  have hlo : 0 < pe - η := by linarith
  -- the Brownian limit
  set v0 := (p (θ0 + α) + p (θ0 + β)) / κ ^ 3 with hv0def
  obtain ⟨Ω', _, P', G0, G0K, sl, hP', hcont, hG, hG0K, hG0Km, hG0Kt, hG0Kmarg, hslm, hsl⟩ :=
    exists_twoSidedBrownianMotion_limit v0 (-(d2 - d1) / 2)
      (div_nonneg (add_nonneg (hp0 _) (hp0 _)) (by positivity)) (by linarith)
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hcont, hG, hslm, ?_, ?_⟩
  · filter_upwards [hsl] with ω hω h hh
    have hq : ∀ s : ℝ, G0 ω s + 1 / 2 * (d2 - d1) * s ^ 2 = G0 ω s - -(d2 - d1) / 2 * s ^ 2 :=
      fun s => by ring
    rw [hq, hq]
    exact hω.2 h hh
  -- the scales
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) / κ with hrdef
  have hr : Tendsto r atTop atTop := tendsto_rpow_one_third.atTop_div_const hκ
  -- the drift
  set D := d2 - d1 with hDdef
  have hq : ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h ∈ K,
      |ArgmaxLimits.localCrit univ (r n ^ 2) (r n) θ0 (fun θ => ∫ z, windowCrit α β θ z ∂P) h -
        1 / 2 * D * h ^ 2| ≤ ε := by
    intro K hK ε hε
    obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
    obtain ⟨δ, hδ, hT⟩ := abs_windowMean_sub_le hpi hd1 hd2 heq
      (show 0 < ε / R ^ 2 by positivity)
    have hu := (tendsto_inv_atTop_zero.comp hr).eventually (gt_mem_nhds (div_pos hδ hR0))
    filter_upwards [hr.eventually_gt_atTop 0, hu] with n hn hn' h hh
    simp only [Function.comp] at hn'
    have hhR : |h| ≤ R := by simpa [Real.norm_eq_abs] using hR h hh
    set k := (r n)⁻¹ * h with hkdef
    have hk : |k| < δ := by
      rw [hkdef, abs_mul, abs_of_pos (inv_pos.2 hn)]
      calc (r n)⁻¹ * |h| ≤ (r n)⁻¹ * R := mul_le_mul_of_nonneg_left hhR (inv_pos.2 hn).le
        _ < δ / R * R := mul_lt_mul_of_pos_right hn' hR0
        _ = δ := div_mul_cancel₀ _ hR0.ne'
    have e1 := hT k hk
    have hrk : r n ^ 2 * k ^ 2 = h ^ 2 := by
      rw [hkdef]; field_simp
    have hloc : ArgmaxLimits.localCrit univ (r n ^ 2) (r n) θ0
        (fun θ => ∫ z, windowCrit α β θ z ∂P) h =
        r n ^ 2 * (windowMean p α β (θ0 + k) - windowMean p α β θ0) := by
      simp only [ArgmaxLimits.localCrit, indicator_univ, smul_eq_mul, hM, hkdef]
    rw [hloc]
    have e2 : r n ^ 2 * (windowMean p α β (θ0 + k) - windowMean p α β θ0) - 1 / 2 * D * h ^ 2 =
        r n ^ 2 * (windowMean p α β (θ0 + k) - windowMean p α β θ0 -
          1 / 2 * (d2 - d1) * k ^ 2) := by
      rw [← hrk, hDdef]; ring
    rw [e2, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hh2 : h ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg h) hhR 2
    calc r n ^ 2 * |windowMean p α β (θ0 + k) - windowMean p α β θ0 - 1 / 2 * (d2 - d1) * k ^ 2|
        ≤ r n ^ 2 * (ε / R ^ 2 * k ^ 2) := mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
      _ = ε / R ^ 2 * h ^ 2 := by rw [← hrk]; ring
      _ ≤ ε / R ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hh2 (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  -- the restrictions of the localized criterion to compacta
  have hbdd : ∀ (n : ℕ) (x : Fin n → ℝ) (K : Set ℝ), BddAbove (range fun h : K =>
      ‖ArgmaxLimits.localCrit univ (r n ^ 2) (r n) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)) -
          fun θ => ∫ z, windowCrit α β θ z ∂P) h‖) := by
    intro n x K
    have hb : ∀ θ, |((fun θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)) -
        fun θ => ∫ z, windowCrit α β θ z ∂P) θ| ≤ 2 := fun θ => by
      have h1 := abs_mean_windowCrit_le_one α β θ x
      have h2 := abs_integral_windowCrit_le_one P α β θ
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by norm_num))
    refine ⟨|r n ^ 2| * (2 * 2), ?_⟩
    rintro _ ⟨h, rfl⟩
    exact (le_of_eq (Real.norm_eq_abs _)).trans (abs_localCrit_univ_le hb _ _ _ _)
  set GK : ∀ K : Set ℝ, ∀ n, (Fin n → ℝ) → LInf K := fun K n x => CubeRoot.toLInf fun h : K =>
    ArgmaxLimits.localCrit univ (r n ^ 2) (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)) -
        fun θ => ∫ z, windowCrit α β θ z ∂P) h with hGKdef
  -- Theorem 3.2.10
  refine weakConv_localCrit_argmax_of_normalizedLocalBracketing P (Θ := univ) (θ0 := θ0)
    univ_mem (measurable_windowCrit α β) (fun θ _ => integrable_windowCrit P α β θ) hw
    (M := windowEnvelope α β θ0) (fun δ _ _ => measurable_windowEnvelope _ _ _ _)
    (fun δ _ _ θ hθ x => abs_windowCrit_sub_le_windowEnvelope hαβ.le
      (by rw [Real.norm_eq_abs] at hθ; exact hθ.le) x)
    (φ := fun δ => κ * √(κ * δ)) (fun δ hδ _ => by positivity)
    (fun δ hδ hδw => ?_) (α := 1 / 2) (antitoneOn_mul_sqrt_div_rpow hκ w)
    (tendsto_lindeberg_windowEnvelope α β θ0 hκ)
    (windowCrit_sq_sub_le_of_lt hpm hp0 hP hαβ hd1.continuousAt hd2.continuousAt hκ)
    (v := fun g h => (p (θ0 + α) + p (θ0 + β)) * |g - h| / κ ^ 3)
    (tendsto_integral_sq_windowCrit_div hpm hp0 hP hαβ hd1.continuousAt hd2.continuousAt hκ)
    (normalizedLocalBracketing_windowCrit_of_bounds hpm hp0 hP hαβ.le hlo (by linarith) hbα hbβ
      le_rfl)
    (r := r) (a := fun n => r n ^ 2) hr
    ((eventually_gt_atTop 0).mono fun n hn => windowRate_sq_mul_eq hκ hn)
    (Eventually.of_forall fun _ => rfl) (GK := GK)
    (fun K _ n x h => CubeRoot.toLInf_apply (hbdd n x K) h)
    (P' := P') (G := G0) (GK' := G0K) hG0K (fun K hK => (hG0Km K hK).aemeasurable) hG0Kt
    (fun K hK k c => ?_) (q := fun h => 1 / 2 * D * h ^ 2)
    (fun K hK => bddAbove_range_norm_of_continuous'
      (f := fun h : ℝ => 1 / 2 * D * h ^ 2) (by fun_prop) hK) hq
    (θn := θn) (Eventually.of_forall fun _ _ => mem_univ _) (fun ε hε => ?_) (fun ε hε => ?_)
    (hl := sl) hslm ?_ (fun ε hε => exists_isCompact_measure_not_mem_le hslm ε hε)
  · -- `‖M_δ‖_{P,2} ≤ φ(δ)`
    refine (eLpNorm_windowEnvelope_le hpm hp0 hP hbα hbβ hδ.le hδw.le).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc √(8 * (pe + η) * δ) ≤ √(κ ^ 3 * δ) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hηκ hδ.le)
      _ = κ * √(κ * δ) := by
          rw [← sq_mul_sqrt_mul hκ.le hδ.le, Real.sqrt_sq (by positivity)]
  · -- the Gaussian marginals
    rw [hG0Kmarg K hK k c]
    congr 1
    ext j l
    simp only [Matrix.of_apply, sub_zero]
    rw [twoSidedBrownianCov_eq_abs, hv0def]
    ring
  · -- near maximization
    refine (hnear (ε * κ ^ 2) (by positivity)).congr fun n => ?_
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_univ, true_and, hrdef, div_pow, div_div_eq_mul_div]
  · -- tightness of `rₙ(θ̂ₙ − θ₀)`
    obtain ⟨K0, hK0⟩ := hrate ε hε
    refine ⟨Metric.closedBall 0 (K0 / κ), isCompact_closedBall _ _,
      Filter.limsup_le_of_le (h := hK0.mono fun n hn => (measure_mono ?_).trans hn)⟩
    intro x hx
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, not_le, norm_smul,
      Real.norm_eq_abs] at hx ⊢
    have hy : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [hrdef, abs_div, abs_of_nonneg hy, abs_of_pos hκ, div_mul_eq_mul_div,
      div_lt_div_iff_of_pos_right hκ] at hx
    rw [abs_mul, abs_abs, abs_of_nonneg hy]
    exact hx
  · -- the unique maximizer of `G + ½(d₂ − d₁)h²`
    filter_upwards [hsl] with ω hω
    have e : (fun h => G0 ω h + 1 / 2 * D * h ^ 2) = fun s => G0 ω s - -(d2 - d1) / 2 * s ^ 2 := by
      funext s; rw [hDdef]; ring
    refine ⟨by rw [e]; exact hω.1, fun h hh => ?_⟩
    have e' : ∀ s, G0 ω s + 1 / 2 * D * s ^ 2 = G0 ω s - -(d2 - d1) / 2 * s ^ 2 :=
      fun s => congrFun e s
    rw [e', e']
    exact hω.2 h hh

end Corollary

section Rescaled

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **Example 3.2.13 as a corollary of Theorem 3.2.10 (bracketing route)**, in the book's
normalization `n^{1/3}(θ̂ₙ − θ₀)`. The hypotheses and the conclusion are exactly those of
the direct proof `weakConv_windowEstimator`: `n^{1/3}(θ̂ₙ − θ₀)` converges to the a.s. unique
maximizer of `h ↦ G(h) + ½(d₂ − d₁)h²` for a two-sided Brownian motion `G` with variance
parameter `p(θ₀ + α) + p(θ₀ + β)`.

**Proof.** `weakConv_windowEstimator_scaled_of_normalizedLocalBracketing` with
`κ = 8p(θ₀ + β) + 1` gives `(n^{1/3}/κ)(θ̂ₙ − θ₀) ⇝ ĥ`, the maximizer of `G₀ + ½(d₂ − d₁)h²`
for a two-sided Brownian motion `G₀` with variance parameter `(p(θ₀ + α) + p(θ₀ + β))/κ³`.
Multiplying by `κ` (continuous mapping), `n^{1/3}(θ̂ₙ − θ₀) ⇝ κĥ`, and `κĥ` is the maximizer of
`h ↦ κ²G₀(h/κ) + ½(d₂ − d₁)h² = κ²(G₀(h/κ) + ½(d₂ − d₁)(h/κ)²)`, where `G(h) = κ²G₀(h/κ)` is a
two-sided Brownian motion with variance parameter `p(θ₀ + α) + p(θ₀ + β)` (Brownian scaling at the
level of covariances: `κ⁴ · κ⁻³ · κ⁻¹ = 1`). -/
theorem weakConv_windowEstimator_of_normalizedLocalBracketing (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x))
    {α β θ0 d1 d2 : ℝ} (hαβ : α < β) (hd1 : HasDerivAt p d1 (θ0 + α))
    (hd2 : HasDerivAt p d2 (θ0 + β)) (hV : d2 - d1 < 0)
    (hsep : ∀ G : Set ℝ, IsOpen G → θ0 ∈ G → ∃ δ > 0, ∀ θ, θ ∉ G →
      ∫ z, windowCrit α β θ z ∂P ≤ ∫ z, windowCrit α β θ0 z ∂P - δ)
    {θn : ∀ n, (Fin n → ℝ) → ℝ}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ, (n : ℝ)⁻¹ * ∑ i, windowCrit α β (θn n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, windowCrit α β θ (x i)}) atTop
      (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s)
        (twoSidedBrownianCov (p (θ0 + α) + p (θ0 + β))) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, h ≠ hl ω →
        G ω h + 1 / 2 * (d2 - d1) * h ^ 2 < G ω (hl ω) + 1 / 2 * (d2 - d1) * hl ω ^ 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θn n x - θ0)) atTop (P'.map hl) := by
  set κ := 8 * p (θ0 + β) + 1 with hκdef
  have hκ1 : 1 ≤ κ := by linarith [hp0 (θ0 + β)]
  have hκ : 0 < κ := one_pos.trans_le hκ1
  have hκp : 8 * p (θ0 + β) < κ ^ 3 := by
    have : κ ≤ κ ^ 3 := by nlinarith [mul_le_mul hκ1 hκ1 zero_le_one hκ.le]
    linarith
  obtain ⟨Ω', _, P', G0, sl, hP', hcont, hG, hslm, hsl, hconv⟩ :=
    weakConv_windowEstimator_scaled_of_normalizedLocalBracketing hpm hp0 hP hαβ hd1 hd2 hV
      hsep hnear hκ hκp
  set V := p (θ0 + α) + p (θ0 + β) with hVdef
  refine ⟨Ω', inferInstance, P', fun ω h => κ ^ 2 * G0 ω (h / κ), fun ω => κ * sl ω, hP',
    fun ω => continuous_const.mul ((hcont ω).comp (continuous_id.div_const κ)), ⟨?_, ?_, ?_⟩,
    measurable_const.mul hslm, ?_, ?_⟩
  · exact (hG.isGaussianProcess.comp_right fun s : ℝ => s / κ).smul fun _ => κ ^ 2
  · intro t
    rw [integral_const_mul]
    rw [hG.integral_eq_zero (t / κ), mul_zero]
  · intro s t
    rw [covariance_const_mul_left, covariance_const_mul_right]
    rw [hG.covariance_eq (s / κ) (t / κ), twoSidedBrownianCov_eq_abs,
      twoSidedBrownianCov_eq_abs, ← sub_div, abs_div, abs_div, abs_div, abs_of_pos hκ]
    field_simp
  · filter_upwards [hsl] with ω hω h hh
    have hne : h / κ ≠ sl ω := fun he => hh (by rw [← he]; field_simp)
    have h1 := mul_lt_mul_of_pos_left (hω (h / κ) hne) (pow_pos hκ 2)
    have e1 : κ ^ 2 * (G0 ω (h / κ) + 1 / 2 * (d2 - d1) * (h / κ) ^ 2) =
        κ ^ 2 * G0 ω (h / κ) + 1 / 2 * (d2 - d1) * h ^ 2 := by
      field_simp
    have e2 : κ ^ 2 * (G0 ω (sl ω) + 1 / 2 * (d2 - d1) * sl ω ^ 2) =
        κ ^ 2 * G0 ω (κ * sl ω / κ) + 1 / 2 * (d2 - d1) * (κ * sl ω) ^ 2 := by
      rw [mul_div_cancel_left₀ _ hκ.ne']
      ring
    rw [e1, e2] at h1
    exact h1
  · have h := hconv.map (g := fun y : ℝ => κ * y) (continuous_const.mul continuous_id)
    rw [Measure.map_map (by fun_prop : Measurable fun y : ℝ => κ * y) hslm] at h
    have e : (fun (n : ℕ) (x : Fin n → ℝ) =>
        κ * (((n : ℝ) ^ (1 / 3 : ℝ) / κ) • (θn n x - θ0))) =
        fun (n : ℕ) (x : Fin n → ℝ) => (n : ℝ) ^ (1 / 3 : ℝ) • (θn n x - θ0) := by
      funext n x
      simp only [smul_eq_mul]
      field_simp
    rw [e] at h
    exact h

end Rescaled

/-! ### Non-vacuity: the Epanechnikov density -/

section Epanechnikov

/-- **Non-vacuity of `weakConv_windowEstimator_of_normalizedLocalBracketing`**: for the
Epanechnikov law `p(x) = (3/4)(1 − x²)⁺`, the window `[θ − 1/2, θ + 1/2]` and exact maximizers
`θ̂ₙ`, every hypothesis holds with `θ₀ = 0`, `p′(−1/2) = 3/4`, `p′(1/2) = −3/4`, and
`n^{1/3} θ̂ₙ ⇝ argmax_h (G(h) − (3/4)h²)` for a two-sided Brownian motion `G` with variance
parameter `p(−1/2) + p(1/2) = 9/8`, now through Theorem 3.2.10 (bracketing route). In the scaled
form (`weakConv_windowEstimator_scaled_of_normalizedLocalBracketing`) any `κ > 0` with
`κ³ > 8p(1/2) = 9/2` (for instance `κ = 2`) is admissible. -/
theorem weakConv_windowArgmax_epanechnikov_of_normalizedLocalBracketing :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s) (twoSidedBrownianCov (9 / 8)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, h ≠ hl ω → G ω h - 3 / 4 * h ^ 2 < G ω (hl ω) - 3 / 4 * hl ω ^ 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => epanechnikovLaw)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • windowArgmax (-(1 / 2)) (1 / 2) n x) atTop
        (P'.map hl) := by
  have hd1 : HasDerivAt epanechnikov (3 / 4) (0 + -(1 / 2)) := by
    have := hasDerivAt_epanechnikov (x := 0 + -(1 / 2)) (by norm_num)
    convert this using 1; norm_num
  have hd2 : HasDerivAt epanechnikov (-(3 / 4)) (0 + 1 / 2) := by
    have := hasDerivAt_epanechnikov (x := 0 + 1 / 2) (by norm_num)
    convert this using 1; norm_num
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi
      (fun _ : Fin n => epanechnikovLaw) {x | ∃ θ, (n : ℝ)⁻¹ * ∑ i, windowCrit (-(1 / 2)) (1 / 2)
        (windowArgmax (-(1 / 2)) (1 / 2) n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          (n : ℝ)⁻¹ * ∑ i, windowCrit (-(1 / 2)) (1 / 2) θ (x i)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine measure_mono_null (fun x hx => ?_) measure_empty
    obtain ⟨θ, hθ⟩ := hx
    have h1 := mean_windowCrit_le_windowArgmax (-(1 / 2)) (1 / 2) x θ
    have h2 : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by positivity
    exact absurd hθ (not_lt.2 (by linarith))
  obtain ⟨Ω', m, P', G, hl, h1, h2, h3, h4, h5, h6⟩ :=
    weakConv_windowEstimator_of_normalizedLocalBracketing (P := epanechnikovLaw)
      continuous_epanechnikov.measurable epanechnikov_nonneg rfl (by norm_num) hd1 hd2
      (by norm_num) wellSeparated_windowCrit_epanechnikov hnear
  have hv : epanechnikov (0 + -(1 / 2)) + epanechnikov (0 + 1 / 2) = 9 / 8 := by
    rw [epanechnikov_of_abs_le (by norm_num), epanechnikov_of_abs_le (by norm_num)]; norm_num
  rw [hv] at h3
  refine ⟨Ω', m, P', G, hl, h1, h2, h3, h4, ?_, ?_⟩
  · filter_upwards [h5] with ω hω h hh
    have := hω h hh
    linarith
  · simpa only [sub_zero] using h6

end Epanechnikov

end WindowEstimator

end EmpiricalProcess
