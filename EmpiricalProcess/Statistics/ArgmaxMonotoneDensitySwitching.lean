/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxMonotoneDensityGlobal

/-!
# Example 3.2.14: from the switching argmax to the Grenander estimator

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.14 (monotone densities, pp. 403–405). The
Grenander estimator `f̂ₙ` (the left derivative of the least concave majorant of `𝔽ₙ`) and the
largest point of maximum `ŝₙ(a)` of `s ↦ 𝔽ₙ(s) − as` over `s ≥ 0` satisfy the switching relation
`f̂ₙ(t) < a ⟺ ŝₙ(a) < t` (the book, p. 403, footnote: "A precise proof is given in Lemma 4.1 of
Van der Laan and Van der Vaart (2006)"). Hence
`P(n^{1/3}(f̂ₙ(t) − f(t)) < x) = P(ĥₙ < 0)` with `ĥₙ = n^{1/3}(ŝₙ(f(t) + xn^{−1/3}) − t)`, and the
book concludes `P(ĥₙ < 0) → P(ĥ < 0)` from `ĥₙ ⇝ ĥ` (p. 404).

## Main declarations

* `WeakConv.tendsto_measure_lt_of_measure_singleton_eq_zero`: for real statistics `Xₙ ⇝ L` and
  `L{c} = 0`, `P*(Xₙ < c) → L(−∞, c)` (portmanteau theorem, no measurability of `Xₙ` needed).
* `tendsto_measure_grenander_lt`: **Example 3.2.14 for an estimator satisfying the switching
  relation**: `P*(n^{1/3}(f̂ₙ(t) − p(t)) < x) → P(ĥ < 0)`, `ĥ` the point of maximum of
  `h ↦ G(h) + ½p′(t)h² − xh` constructed in `weakConv_switchingArgmax_of_antitoneOn_Ici`,
  whenever `P(ĥ = 0) = 0`.

## Hypotheses compared with the book

* The switching relation enters here as the hypothesis `hswitch` on a given estimator `f̂ₙ`
  (the book does not prove it; it cites Lemma 4.1 of van der Laan and van der Vaart (2006)). The
  least concave majorant, the Grenander estimator and the switching relation are formalized in
  `Statistics/ArgmaxGrenander.lean` (`MonotoneDensity.grenanderEstimator_lt_iff`), which states
  Example 3.2.14 with no hypothesis on the estimator
  (`MonotoneDensity.tendsto_measure_grenanderEstimator_lt_chernoff`, with the exponential example
  `MonotoneDensity.tendsto_measure_grenanderEstimator_lt_chernoff_exponential`).
* `P(ĥ = 0) = 0` is an assumption of the conclusion here; the passage `P(ĥₙ < 0) → P(ĥ < 0)` in
  the book uses it tacitly. It is proved, and the premise discharged, in
  `Statistics/ArgmaxChernoffAtoms.lean` (`BrownianArgmax.measure_argmax_eq_zero`,
  `MonotoneDensity.tendsto_measure_grenander_lt_chernoff`), which also gives the final
  identification `n^{1/3}(f̂ₙ(t) − f(t)) ⇝ |4f′(t)f(t)|^{1/3} argmax_h {ℤ(h) − h²}` through
  Problem 3.2.5 (`Statistics/ArgmaxChernoffLaw.lean`).

## Not formalized

* Nothing beyond the above in this file: the switching relation for the Grenander estimator is in
  `Statistics/ArgmaxGrenander.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

section Portmanteau

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Distribution functions converge at continuity points** (the portmanteau theorem for the
closed set `(−∞, c]` and the open set `(−∞, c)`): if the real statistics `Xₙ ⇝ L` and
`L{c} = 0`, then `P*(Xₙ < c) → L(−∞, c)`. The statistics need not be measurable. -/
theorem WeakConv.tendsto_measure_lt_of_measure_singleton_eq_zero {X : ∀ n, Ω n → ℝ}
    {L : Measure ℝ} [IsProbabilityMeasure L] (h : WeakConv μ X atTop L) {c : ℝ}
    (hc : L {c} = 0) :
    Tendsto (fun n => μ n {ω | X n ω < c}) atTop (𝓝 (L (Iio c))) := by
  have hup : limsup (fun n => μ n {ω | X n ω < c}) atTop ≤ L (Iio c) := by
    calc limsup (fun n => μ n {ω | X n ω < c}) atTop
        ≤ limsup (fun n => μ n {ω | X n ω ∈ Iic c}) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n =>
            measure_mono fun ω (hω : X n ω < c) => (show X n ω ∈ Iic c from hω.le))
      _ ≤ L (Iic c) := h.limsup_measure_le_of_isClosed isClosed_Iic
      _ ≤ L (Iio c) + L {c} := by rw [← Iio_union_right]; exact measure_union_le _ _
      _ = L (Iio c) := by rw [hc, add_zero]
  have hlow : L (Iio c) ≤ liminf (fun n => μ n {ω | X n ω < c}) atTop := by
    refine (h.le_liminf_one_sub_measure_of_isOpen isOpen_Iio).trans
      (liminf_le_liminf (Eventually.of_forall fun n => ?_))
    have h1 := measure_univ_le_add_compl (μ := μ n) {ω | X n ω < c}
    rw [measure_univ] at h1
    have e : {ω | X n ω ∉ Iio c} = {ω | X n ω < c}ᶜ := rfl
    rw [e]
    exact tsub_le_iff_right.2 h1
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

end Portmanteau

namespace MonotoneDensity

open WindowEstimator IntervalIndicators

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **Example 3.2.14 for an estimator satisfying the switching relation** (monotone densities;
van der Vaart and Wellner (2023), pp. 403–405). Let `X₁, X₂, …` be i.i.d. with a Lebesgue density
`p` nonincreasing on `[0, ∞)`, differentiable at `t > 0` with `p′(t) = d < 0`, and fix `x ∈ ℝ`.
Let `ŝₙ ≥ 0` maximize `s ↦ 𝔽ₙ(s) − (p(t) + xn^{−1/3})s` over `s ≥ 0` up to `o_P(n^{−2/3})` (the
book's `ŝₙ(p(t) + xn^{−1/3})`), and let `f̂ₙ` satisfy the switching relation
`f̂ₙ < p(t) + xn^{−1/3} ⟺ ŝₙ < t` (Lemma 4.1 of van der Laan and van der Vaart (2006), cited by
the book, for the Grenander estimator at `t` and the largest maximizer). Then there are a
two-sided Brownian motion `G` with variance parameter `p(t)` and a measurable point of maximum
`ĥ` of `h ↦ G(h) + ½dh² − xh` with `n^{1/3}(ŝₙ − t) ⇝ ĥ`, and if `P(ĥ = 0) = 0`,
`P*(n^{1/3}(f̂ₙ − p(t)) < x) → P(ĥ < 0)` (the book, p. 404:
`P(n^{1/3}(f̂ₙ(t) − f(t)) < x) = P(ĥₙ < 0) → P(ĥ < 0)`).

**Compared with the book**: the switching relation is a hypothesis here (see the module
docstring; it is proved for the Grenander estimator in `grenanderEstimator_lt_iff`),
near maximizers are allowed, `P` need not be supported on `[0, ∞)`, and `P(ĥ = 0) = 0`, used
tacitly in the book, is an explicit assumption of the conclusion.

**Non-vacuity**: all hypotheses hold for the standard exponential law at `t = 1` with the
Grenander estimator and `ŝₙ = lastSwitchingArgmax` (see the proof of
`tendsto_measure_grenanderEstimator_lt_chernoff` and its exponential example in
`Statistics/ArgmaxGrenander.lean`); the implication's premise `P(ĥ = 0) = 0` is proved in
`Statistics/ArgmaxChernoffAtoms.lean` (`BrownianArgmax.measure_argmax_eq_zero`). -/
theorem tendsto_measure_grenander_lt (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) (hanti : AntitoneOn p (Ici 0))
    {t d : ℝ} (ht : 0 < t) (hd : HasDerivAt p d t) (hd0 : d < 0) (x : ℝ)
    {sn : ∀ n, (Fin n → ℝ) → ℝ} (hsn : ∀ n y, sn n y ∈ Ici (0 : ℝ))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {y | ∃ s ∈ Ici (0 : ℝ), (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop
        (𝓝 0))
    {fhat : ∀ n, (Fin n → ℝ) → ℝ}
    (hswitch : ∀ n y, fhat n y < p t + x / (n : ℝ) ^ (1 / 3 : ℝ) ↔ sn n y < t) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G : Ω' → ℝ → ℝ) (hl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G ω s) (twoSidedBrownianCov (p t)) P' ∧
      Measurable hl ∧
      (∀ᵐ ω ∂P', ∀ h, G ω h + (1 / 2 * d * h ^ 2 - x * h) ≤
        G ω (hl ω) + (1 / 2 * d * hl ω ^ 2 - x * hl ω)) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n y => (n : ℝ) ^ (1 / 3 : ℝ) • (sn n y - t)) atTop (P'.map hl) ∧
      (P' {ω | hl ω = 0} = 0 → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
        {y | (n : ℝ) ^ (1 / 3 : ℝ) * (fhat n y - p t) < x}) atTop
        (𝓝 (P' {ω | hl ω < 0}))) := by
  obtain ⟨Ω', m, P', G, hl, hP', hc, hG, hlm, hmax, hw⟩ :=
    weakConv_switchingArgmax_of_antitoneOn_Ici hpm hp0 hP hanti ht hd hd0 x hsn hnear
  refine ⟨Ω', m, P', G, hl, hP', hc, hG, hlm, hmax, hw, fun h0 => ?_⟩
  have hL : IsProbabilityMeasure (P'.map hl) :=
    (Measure.isProbabilityMeasure_map_iff hlm.aemeasurable).2 inferInstance
  have hsing : (P'.map hl) {0} = 0 := by
    rw [Measure.map_apply hlm (measurableSet_singleton 0)]
    exact h0
  have hlim := hw.tendsto_measure_lt_of_measure_singleton_eq_zero hsing
  rw [Measure.map_apply hlm measurableSet_Iio] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext y
  have hr := rpow_one_third_pos hn
  simp only [mem_ofPred_eq, smul_eq_mul]
  constructor
  · intro h
    have hs : sn n y < t := by nlinarith
    have hf := (hswitch n y).2 hs
    have h2 : fhat n y - p t < x / (n : ℝ) ^ (1 / 3 : ℝ) := by linarith
    rw [lt_div_iff₀ hr] at h2
    linarith
  · intro h
    have h2 : fhat n y - p t < x / (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [lt_div_iff₀ hr]; linarith
    have hs := (hswitch n y).1 (by linarith)
    nlinarith

end MonotoneDensity

end EmpiricalProcess
