/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootBootstrapCRA
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Cattaneo, Jansson and Nagasawa (2020): Lemma A.8 and conditional tightness

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, and its Supplemental Material (online appendix;
Lemma A.8 and its proof are on pp. 7–8).

The reshaped bootstrap criterion is
`M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½(θ − θ̂ₙ)′H̃ₙ(θ − θ̂ₙ)` (`reshape`), with `M̂*ₙ` the bootstrap
criterion, `M̂ₙ` the sample criterion, `θ̂ₙ` the sample estimator and `H̃ₙ` an estimator of
`H₀`. Lemma A.8 states that the reshaped bootstrap estimator `θ̃*ₙ` satisfies
`rₙ(θ̃*ₙ − θ̂ₙ) = O_P(1)` if `rₙ(θ̂ₙ − θ₀) = O_P(1)`, `θ̃*ₙ − θ̂ₙ = o_P(1)`, `H̃ₙ →_P H`
positive definite and `M̃*ₙ(θ̃*ₙ) ≥ sup_Θ M̃*ₙ − o_P(rₙ⁻²)`, under Condition CRA (iii).

## Main declarations

* `boundedOuterProb_rate_reshape_sub`: **Lemma A.8** (p. 7), with a bootstrap maximal
  inequality at `θ₀` as hypothesis (see below).
* `boundedOuterProb_rate_reshape_sub_of_CRA`: Lemma A.8 with its consistency hypothesis
  `θ̃*ₙ − θ̂ₙ = o_P(1)` discharged by Lemma A.6 (`tendsto_measure_norm_reshape_sub`) and near
  maximization in the paper's form.
* `boundedOuterProb_of_near_at`: near maximization at rate `rₙ⁻²` over `Θ` gives the one-sided
  `O_P(1)` comparison with any (random) point of `Θ` used by the rate theorem.
* `tendsto_measure_le_measure_argmax_mem`: the conditional form, in probability, of the argmax
  inequality of van der Vaart and Wellner (2023), Lemma 3.2.1 (p. 394), without tightness.
* `exists_isCompact_tendsto_measure_lt_measure_notMem_of_jointTight`: joint tightness of a
  near maximizer gives conditional tightness in probability, under the hypotheses of the
  conditional argmax theorem `condWeakConvOuterProb_argmax_add_drift` on a proper space.
* `condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate`: **Theorem 1, display (10)**,
  with the joint `O_P(1)` of Lemma A.8 in place of the conditional tightness hypothesis of
  `condWeakConvOuterProb_reshapedBootstrap_argmax`, and near maximization in the joint form.
* `condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA`: the same with the joint `O_P(1)`
  discharged by `boundedOuterProb_rate_reshape_sub_of_CRA` on `μ ⊗ νₙ`: display (10) from
  Condition CRA except `hconv` (Lemmas A.9–A.10) and the limit conditions.
* `boundedOuterProb_rate_reshape_sub_example` (rate attained, degenerate stochastic part),
  `boundedOuterProb_rate_reshape_sub_of_CRA_example` (nonzero bootstrap process, rate attained)
  and `condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate_example` (degenerate):
  non-vacuity.

## The literature input: Pollard's maximal inequality for the bootstrap

The proof on p. 8 bounds, by "Pollard (1989, Theorem 4.2)", the modulus of the bootstrap
empirical process `M̂*ₙ − M̂ₙ` at `θ₀`:
`E* sup_{‖θ − θ₀‖ < δ} |(M̂*ₙ − M̂ₙ)(θ) − (M̂*ₙ − M̂ₙ)(θ₀)| ≤ C √(E[d̄ₙ^δ(z)²]/n)`, the expectation
under the joint law of data and bootstrap draw. (D. Pollard, *Asymptotics via empirical
processes*, Statist. Sci. 4 (1989), 341–354, Theorem 4.2: for a manageable class with envelope
`F`, `E* sup_f |ℙₙ f − P f| ≤ C √(E F²/n)`; applied conditionally on the data to the bootstrap
sample, which is i.i.d. from the empirical measure, uniform manageability of the classes
`𝒟ₙ^δ` of Condition CRA (iii) bounds the conditional expectation by `C √(ℙₙ(d̄ₙ^δ)²/n)`, and
Jensen's inequality gives the displayed bound; the joint outer expectation equals the iterated
one when the supremum is jointly measurable, which, with Pollard's measurability condition, is
implicit in the paper.) Manageability is not defined in this library, so this inequality is
the hypothesis `hmax`, in the same form as the hypothesis `hmax` of Lemma A.3
(`boundedOuterProb_rate_of_expansion`); `hmom` is the moment part of Condition CRA (iii),
`qₙ E[d̄ₙ^δ(z)²] ≤ A δ`, and `hrq` is `nqₙ = rₙ³`. For the consistency step of
`boundedOuterProb_rate_reshape_sub_of_CRA` the same theorem gives
`E* sup_Θ |M̂*ₙ − M̂ₙ| ≤ K₀ √(E[m̄ₙ(z)²]/n)` (`hmax0`, Condition CRA (i), as on p. 6).

## Proof

As on pp. 7–8, the rate is obtained by peeling around the random centre `θ̂ₙ`. Here the
peeling is not redone: for a fixed bound `R` the problem is restricted to the event
`Gₙ = {rₙ‖θ̂ₙ − θ₀‖ ≤ R, ‖H̃ₙ − H‖ ≤ κ}` and recentred at `θ̂ₙ` (parameter `h = θ − θ̂ₙ`,
centre `0`, criterion `M̃*ₙ(θ̂ₙ + h) − M̃*ₙ(θ̂ₙ)` on `Gₙ` and the deterministic `−½H(h, h)` off
it), and the general rate theorem `MEstimators.boundedOuterProb_rate_mul_dist_general` (van der
Vaart and Wellner (2023), Theorem 3.2.5, p. 397, with random criteria and normalizer
`sₙ = rₙ^{3/2}`, `φₙ(δ) = √δ`) is applied to the restricted problem. On `Gₙ` the drift is
`−½H̃ₙ(h, h) ≤ −(κ/2)‖h‖²` and the modulus at `θ̂ₙ` of radius `δ > 1/rₙ` is at most twice the
modulus at `θ₀` of radius `(1 + R)δ` (this is the paper's step from
`rₙ‖θ − θ̂ₙ‖ ≤ 2^j, rₙ‖θ̂ₙ − θ₀‖ ≤ 2^K` to `rₙ‖θ − θ₀‖ ≤ 2^{j+1}`). The complement of `Gₙ` has
small probability for `R` large.

## Deviations

* `Θ` lies in a real normed space `E` (the paper: `ℝᵈ`); `H̃ₙ`, `H` are continuous bilinear
  forms; positive definiteness of `H` is the coercive form `H(h, h) ≥ 2κ‖h‖²` (in `ℝᵈ`
  equivalent, `2κ = λ_min(H)`); symmetry of `H` is not used.
* In Lemma A.8, data and bootstrap draw live on one probability space `(Ωₙ, μₙ)` (the paper's
  statements are under the joint law), and no measurability is assumed (outer probabilities).
  The conditional-tightness and display (10) results assume measurability: `hθhatm`, `hθtm`,
  `hGKm` (display (10)) and `hsnm`, `hGSm` (the conditional argmax lemmas).
* Only `rₙ > 0` eventually is needed (not `rₙ → ∞`) in `boundedOuterProb_rate_reshape_sub`;
  near maximization enters only through the one-sided comparison with `θ̂ₙ`,
  `(rₙ²(M̃*ₙ(θ̂ₙ) − M̃*ₙ(θ̃*ₙ)))⁺ = O*_P(1)`, weaker than the paper's
  `M̃*ₙ(θ̃*ₙ) ≥ sup_Θ M̃*ₙ − o_P(rₙ⁻²)` (`boundedOuterProb_of_near_at`).
* The bootstrap criterion is arbitrary; for the nonparametric bootstrap it is the sample mean of
  `mₙ` over the resampled data (`sampleMean`).

## Conditional tightness

Joint `O_P(1)` does not by itself give the conditional tightness used by the conditional argmax
theorem (module docstring of `EmpiricalProcess.Literature.CubeRootBootstrapConditional`). With
the other hypotheses of that theorem it does, on a proper space:
`exists_isCompact_tendsto_measure_lt_measure_notMem_of_jointTight`. The argument splits
`νₙ(Sₙ ∉ K)` at a joint-tightness compact `A`; on `A` the conditional argmax inequality bounds
the mass outside a neighbourhood of a compact `K₁` carrying most of the law of the limit
maximizer, uniformly in `A`, and off `A` Markov's inequality applies. Hence display (10)
follows from Lemma A.8 and the remaining high-level conditions
(`condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate`), and, with Lemma A.8 applied on
`Ωₙ = Ω × Wₙ` under `μ ⊗ νₙ`, from Condition CRA except Lemmas A.9–A.10 and the limit
conditions (`condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA`).

## Lemmas A.9–A.10

In this file Lemmas A.9 and A.10 (conditional finite-dimensional convergence and conditional
stochastic equicontinuity of the bootstrap process `G̃*ₙ`) remain the hypothesis `hconv` of
display (10). Conditional forms of them, under the further hypotheses `hstat` (stationary
increments of `G₀`) and `hGQ` (`sup_{‖v‖ ≤ R}|Ĝₙ(v) + Qₙ(v)| = o_P(√n)`), are in
`EmpiricalProcess.Literature.CubeRootBootstrapA9` (Lemma A.9, through a conditional
Lindeberg–Feller theorem for resampled sums) and `EmpiricalProcess.Literature.CubeRootBootstrapA10`
(Lemmas A.9–A.10 combined, `CubeRoot.condWeakConvOuterProb_bootLocProc_of_CRA`). There display
(10) is derived for the nonparametric bootstrap with `hconv` discharged by the conditional form
of Lemmas A.9–A.10, assuming `hstat` and `hGQ`
(`CubeRoot.condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA_iid`). Both are derived from
Condition CRA in `EmpiricalProcess.Literature.CubeRootBootstrapA11`, which also gives Lemma A.10
in the paper's unconditional form.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

section LemmaA8

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- Near maximization at rate `rₙ⁻²` over `Θ` gives, for any (random) comparison point
`θcₙ ∈ Θ`, the one-sided bound `(rₙ²(Fₙ(θcₙ) − Fₙ(θ̃ₙ)))⁺ = O*_P(1)` used by the rate theorem.
With `θcₙ = θ₀` deterministic this is `boundedOuterProb_of_near`. -/
theorem boundedOuterProb_of_near_at [∀ n, IsFiniteMeasure (μ n)] {E : Type*} {Θ : Set E}
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {F : ∀ n, Ω n → E → ℝ} {θc θt : ∀ n, Ω n → E}
    (hθc : ∀ n ω, θc n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      F n ω (θt n ω) + ε / r n ^ 2 < F n ω θ}) atTop (𝓝 0)) :
    MEstimators.BoundedOuterProb μ fun n ω =>
      max 0 (r n ^ 2 * (F n ω (θc n ω) - F n ω (θt n ω))) := by
  intro ε hε
  refine ⟨1, ((MEstimators.eventually_le_ofReal_of_tendsto (hnear 1 one_pos) hε).and hr).mono
    fun n hn => le_trans (measure_mono fun ω hω => ?_) hn.1⟩
  simp only [mem_ofPred_eq] at hω ⊢
  have h1 : 1 < r n ^ 2 * (F n ω (θc n ω) - F n ω (θt n ω)) := by
    rw [abs_of_nonneg (le_max_left _ _)] at hω
    rcases max_cases 0 (r n ^ 2 * (F n ω (θc n ω) - F n ω (θt n ω))) with h | h
    · rw [h.1] at hω; linarith
    · rw [h.1] at hω; exact hω
  refine ⟨θc n ω, hθc n ω, ?_⟩
  have hr2 : 0 < r n ^ 2 := by have := hn.2; positivity
  have : 1 / r n ^ 2 < F n ω (θc n ω) - F n ω (θt n ω) := by
    rw [div_lt_iff₀ hr2]; linarith
  linarith

/-- `√(x/y³) = √x/(y√y)` for `y > 0`. -/
private theorem sqrt_div_pow_three {x y : ℝ} (hy : 0 < y) :
    Real.sqrt (x / y ^ 3) = Real.sqrt x / (y * Real.sqrt y) := by
  rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ y ^ 3),
    show y ^ 3 = y ^ 2 * y by ring, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]

/-- `y² √(1/y) = y √y` for `y > 0`. -/
private theorem sq_mul_sqrt_one_div {y : ℝ} (hy : 0 < y) :
    y ^ 2 * Real.sqrt (1 / y) = y * Real.sqrt y := by
  have hu : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hyu : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy.le).symm
  rw [one_div, Real.sqrt_inv]
  set u := Real.sqrt y
  rw [hyu]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma A.8** (online appendix, p. 7; proof pp. 7–8): the rate of the reshaped bootstrap
estimator, `rₙ(θ̃*ₙ − θ̂ₙ) = O_P(1)`.

Here `(Ωₙ, μₙ)` carries data and bootstrap draw jointly, `M̂*ₙ` (`Mstar`) and `M̂ₙ` (`Mhat`) are
the bootstrap and sample criteria, `θ̂ₙ` (`θhat`) the sample estimator, `H̃ₙ` (`Ht`) the
curvature estimator, and `M̃*ₙ = reshape M̂*ₙ M̂ₙ θ̂ₙ H̃ₙ`. Hypotheses:
* `hmax`: Pollard's maximal inequality for the bootstrap process `M̂*ₙ − M̂ₙ` at `θ₀` (Pollard
  (1989), Theorem 4.2, as invoked on p. 8; see the module docstring):
  `E* sup_{‖θ − θ₀‖ < δ} |(M̂*ₙ − M̂ₙ)(θ) − (M̂*ₙ − M̂ₙ)(θ₀)| ≤ C √(eₙ(δ)/n)` for `0 < δ < η`, with
  `eₙ(δ) = E[d̄ₙ^δ(z)²]`;
* `hmom`, `hrq`, `hq`: Condition CRA (iii) `qₙ eₙ(δ) ≤ A δ` and `nqₙ = rₙ³`, `qₙ > 0`;
* `hH`, `hcoer`: `H̃ₙ →_P H`, with `H(h, h) ≥ 2κ‖h‖²`, `κ > 0`;
* `hrate`: `rₙ(θ̂ₙ − θ₀) = O_P(1)` (Lemma A.3, `boundedOuterProb_rate_of_expansion`);
* `hcons`: `θ̃*ₙ − θ̂ₙ = o_P(1)` (Lemma A.6, `tendsto_measure_norm_reshape_sub`);
* `hnear`: `(rₙ²(M̃*ₙ(θ̂ₙ) − M̃*ₙ(θ̃*ₙ)))⁺ = O*_P(1)`, implied by the paper's
  `M̃*ₙ(θ̃*ₙ) ≥ sup_Θ M̃*ₙ − o_P(rₙ⁻²)` when `θ̂ₙ ∈ Θ` (`boundedOuterProb_of_near_at`).

Deviations from the paper are listed in the module docstring: `rₙ > 0` eventually in place of
`rₙ → ∞`, a normed space in place of `ℝᵈ`, no symmetry of `H`, the weaker near-maximization
hypothesis, outer probabilities without measurability.

Non-vacuity: `boundedOuterProb_rate_reshape_sub_example`, with the rate attained. -/
theorem boundedOuterProb_rate_reshape_sub [∀ n, IsFiniteMeasure (μ n)] {θ0 : E} {η : ℝ}
    (hη : 0 < η) {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {q : ℕ → ℝ}
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {Mstar Mhat : ∀ n, Ω n → E → ℝ} {C A : ℝ} {e : ℕ → ℝ → ℝ}
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ n) (fun ω => MEstimators.locSup (fun θ => Mstar n ω θ - Mhat n ω θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A * δ)
    {Ht : ∀ n, Ω n → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖Ht n ω - H‖}) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {θhat θt : ∀ n, Ω n → E}
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => r n * ‖θhat n ω - θ0‖)
    (hcons : MEstimators.TendstoZeroOuterProb μ fun n ω => ‖θt n ω - θhat n ω‖)
    (hnear : MEstimators.BoundedOuterProb μ fun n ω => max 0 (r n ^ 2 *
      (reshape (Mstar n ω) (Mhat n ω) (θhat n ω) (Ht n ω) (θhat n ω) -
        reshape (Mstar n ω) (Mhat n ω) (θhat n ω) (Ht n ω) (θt n ω)))) :
    MEstimators.BoundedOuterProb μ fun n ω => r n * ‖θt n ω - θhat n ω‖ := by
  classical
  intro ε hε
  obtain ⟨R0, hR0⟩ := hrate (ε / 3) (by positivity)
  set R : ℝ := max R0 0 with hRdef
  have hR : 0 ≤ R := le_max_right _ _
  have hR1 : 0 < 1 + R := by linarith
  -- the good event and the restricted, recentred problem
  set G : ∀ n, Ω n → Prop := fun n ω => r n * ‖θhat n ω - θ0‖ ≤ R ∧ ‖Ht n ω - H‖ ≤ κ
    with hGdef
  set Hg : ∀ n, Ω n → E →L[ℝ] E →L[ℝ] ℝ := fun n ω => if G n ω then Ht n ω else H with hHg
  set Mbar : ∀ n, Ω n → E → ℝ := fun n ω h => -(1 / 2) * Hg n ω h h with hMbar
  set Wg : ∀ n, Ω n → E → ℝ := fun n ω h => if G n ω then
    (Mstar n ω (θhat n ω + h) - Mhat n ω (θhat n ω + h)) -
      (Mstar n ω (θhat n ω) - Mhat n ω (θhat n ω)) else 0 with hWg
  set Mn : ∀ n, Ω n → E → ℝ := fun n ω h => Mbar n ω h + Wg n ω h with hMn
  set θh : ∀ n, Ω n → E := fun n ω => if G n ω then θt n ω - θhat n ω else 0 with hθh
  set B : ℝ := 2 * (max C 0 * Real.sqrt (max A 0 * (1 + R))) with hB
  have hB0 : 0 ≤ B := by positivity
  have hgen := MEstimators.boundedOuterProb_rate_mul_dist_general μ Mn Mbar
    (fun _ _ h => ‖h‖) (fun _ => (0 : E)) (Eventually.of_forall fun _ _ _ => norm_nonneg _) θh
    r (fun n => r n * Real.sqrt (r n)) (fun _ δ => Real.sqrt δ) (α := 1) (c := κ / 2) (C := B)
    (η0 := ENNReal.ofReal (η / (1 + R))) (by norm_num) (by positivity) hB0 hr
    (hr.mono fun n hn => by have := Real.sqrt_pos.2 hn; positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · -- combine: the restricted estimator agrees with `θ̃*ₙ − θ̂ₙ` on the good event
    obtain ⟨K1, hK1⟩ := hgen (ε / 3) (by positivity)
    refine ⟨K1, ?_⟩
    filter_upwards [hR0, hK1, MEstimators.eventually_le_ofReal_of_tendsto (hH κ hκ)
      (show 0 < ε / 3 by positivity)] with n h1 h2 h3
    calc μ n {ω | K1 < |r n * ‖θt n ω - θhat n ω‖|}
        ≤ μ n ({ω | K1 < |r n * ‖θh n ω‖|} ∪ ({ω | R0 < |r n * ‖θhat n ω - θ0‖|} ∪
            {ω | κ < ‖Ht n ω - H‖})) := by
          refine measure_mono fun ω hω => ?_
          by_cases hG : G n ω
          · left
            simp only [mem_ofPred_eq, hθh, ite_eq_left hG] at hω ⊢
            exact hω
          · right
            simp only [hGdef, not_and_or, not_le] at hG
            rcases hG with hG | hG
            · left
              exact lt_of_le_of_lt (le_max_left _ _) (hG.trans_le (le_abs_self _))
            · right
              exact hG
      _ ≤ ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) :=
          (measure_union_le _ _).trans (add_le_add h2 ((measure_union_le _ _).trans
            (add_le_add h1 h3)))
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · -- the drift: `−½ Hg(h, h) ≤ −(κ/2)‖h‖²`
    refine Eventually.of_forall fun n ω h _ => ?_
    have hqd : κ * ‖h‖ ^ 2 ≤ Hg n ω h h := by
      by_cases hG : G n ω
      · simp only [hHg, ite_eq_left hG]
        have hb : |(Ht n ω - H) h h| ≤ ‖Ht n ω - H‖ * ‖h‖ * ‖h‖ :=
          (Real.norm_eq_abs _).symm.le.trans ((Ht n ω - H).le_opNorm₂ h h)
        have heq : Ht n ω h h = H h h + (Ht n ω - H) h h := by
          simp only [sub_apply]; ring
        have hk : ‖Ht n ω - H‖ * (‖h‖ * ‖h‖) ≤ κ * (‖h‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_right hG.2 (mul_self_nonneg _)
        have := hcoer h
        nlinarith [abs_le.1 hb]
      · simp only [hHg, ite_eq_right hG]
        have := hcoer h
        nlinarith [sq_nonneg ‖h‖]
    simp only [hMbar, map_zero, mul_zero, sub_zero]
    nlinarith
  · -- the modulus, from the maximal inequality at `θ₀`
    filter_upwards [hmax, hmom, hrq, hq, hr, eventually_gt_atTop 0] with n hmn hmomn hrqn hqn
      hrn hn0 δ hδr hδη
    have hδ : 0 < δ := lt_trans (one_div_pos.2 hrn) hδr
    have hδ' : (1 + R) * δ < η := by
      have := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hδη
      rwa [lt_div_iff₀ hR1, mul_comm] at this
    have hrδ : 1 < δ * r n := (div_lt_iff₀ hrn).1 hδr
    have hsr : 0 < Real.sqrt (r n) := Real.sqrt_pos.2 hrn
    set L : Ω n → ℝ≥0∞ := fun ω => MEstimators.locSup
      (fun θ => Mstar n ω θ - Mhat n ω θ) (fun θ => ‖θ - θ0‖) θ0 ((1 + R) * δ) with hL
    have hpt : ∀ ω, MEstimators.locSup (fun h => Mn n ω h - Mbar n ω h) (fun h => ‖h‖) 0 δ ≤
        2 * L ω := by
      intro ω
      refine iSup₂_le fun h hh => ?_
      have hh' : ‖h‖ < δ := hh
      by_cases hG : G n ω
      · have hc : ‖θhat n ω - θ0‖ ≤ R * δ := by
          have h1 : ‖θhat n ω - θ0‖ * r n ≤ R := by rw [mul_comm]; exact hG.1
          have h2 : R ≤ R * (δ * r n) := le_mul_of_one_le_right hR hrδ.le
          have h3 : ‖θhat n ω - θ0‖ * r n ≤ R * δ * r n := by nlinarith
          exact le_of_mul_le_mul_right h3 hrn
        have hθ1 : ‖θhat n ω + h - θ0‖ < (1 + R) * δ := by
          calc ‖θhat n ω + h - θ0‖ = ‖(θhat n ω - θ0) + h‖ := by congr 1; abel
            _ ≤ ‖θhat n ω - θ0‖ + ‖h‖ := norm_add_le _ _
            _ < R * δ + δ := by linarith
            _ = (1 + R) * δ := by ring
        have hθ2 : ‖θhat n ω - θ0‖ < (1 + R) * δ := by nlinarith
        have heq : Mn n ω h - Mbar n ω h - (Mn n ω 0 - Mbar n ω 0) =
            ((Mstar n ω (θhat n ω + h) - Mhat n ω (θhat n ω + h)) - (Mstar n ω θ0 - Mhat n ω θ0))
              - ((Mstar n ω (θhat n ω) - Mhat n ω (θhat n ω)) -
                (Mstar n ω θ0 - Mhat n ω θ0)) := by
          simp only [hMn, hWg, ite_eq_left hG, add_zero]
          ring
        calc ENNReal.ofReal |Mn n ω h - Mbar n ω h - (Mn n ω 0 - Mbar n ω 0)|
            ≤ ENNReal.ofReal (|(Mstar n ω (θhat n ω + h) - Mhat n ω (θhat n ω + h)) -
                (Mstar n ω θ0 - Mhat n ω θ0)| +
                |(Mstar n ω (θhat n ω) - Mhat n ω (θhat n ω)) -
                (Mstar n ω θ0 - Mhat n ω θ0)|) := by
              rw [heq]; exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
          _ ≤ ENNReal.ofReal |(Mstar n ω (θhat n ω + h) - Mhat n ω (θhat n ω + h)) -
                (Mstar n ω θ0 - Mhat n ω θ0)| +
              ENNReal.ofReal |(Mstar n ω (θhat n ω) - Mhat n ω (θhat n ω)) -
                (Mstar n ω θ0 - Mhat n ω θ0)| := ENNReal.ofReal_add_le
          _ ≤ L ω + L ω := add_le_add
              (MEstimators.ofReal_le_locSup (W := fun θ => Mstar n ω θ - Mhat n ω θ)
                (d := fun θ => ‖θ - θ0‖) (θ0 := θ0) hθ1)
              (MEstimators.ofReal_le_locSup (W := fun θ => Mstar n ω θ - Mhat n ω θ)
                (d := fun θ => ‖θ - θ0‖) (θ0 := θ0) hθ2)
          _ = 2 * L ω := (two_mul _).symm
      · have heq : Mn n ω h - Mbar n ω h - (Mn n ω 0 - Mbar n ω 0) = 0 := by
          simp only [hMn, hWg, ite_eq_right hG]
          ring
        rw [heq, abs_zero, ENNReal.ofReal_zero]
        exact zero_le
    have h2s : ENNReal.ofReal (2 * (r n * Real.sqrt (r n))) =
        2 * ENNReal.ofReal (r n * Real.sqrt (r n)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    -- the maximal inequality in rate form
    have hmaxδ : C * Real.sqrt (e n ((1 + R) * δ) / n) ≤
        max C 0 * Real.sqrt (max A 0 * (1 + R)) * Real.sqrt δ / (r n * Real.sqrt (r n)) := by
      have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
      have he : e n ((1 + R) * δ) / n ≤ max A 0 * (1 + R) * δ / r n ^ 3 := by
        rw [← hrqn, div_le_div_iff₀ hn0' (by positivity)]
        have := (hmomn _ (by positivity) hδ').trans
          (mul_le_mul_of_nonneg_right (le_max_left A 0) (by positivity))
        nlinarith
      calc C * Real.sqrt (e n ((1 + R) * δ) / n)
          ≤ max C 0 * Real.sqrt (max A 0 * (1 + R) * δ / r n ^ 3) :=
            mul_le_mul (le_max_left _ _) (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)
              (le_max_right _ _)
        _ = _ := by
            rw [sqrt_div_pow_three hrn, Real.sqrt_mul (by positivity)]
            ring
    calc outerLIntegral (μ n) (fun ω => ENNReal.ofReal (r n * Real.sqrt (r n)) *
          MEstimators.locSup (fun θ => Mn n ω θ - Mbar n ω θ) ((fun _ _ h => ‖h‖) n ω)
            ((fun _ => (0 : E)) n) δ)
        ≤ outerLIntegral (μ n) (fun ω => ENNReal.ofReal (2 * (r n * Real.sqrt (r n))) *
            L ω) := by
          refine outerLIntegral_mono fun ω => ?_
          calc ENNReal.ofReal (r n * Real.sqrt (r n)) *
                MEstimators.locSup (fun θ => Mn n ω θ - Mbar n ω θ) (fun h => ‖h‖) 0 δ
              ≤ ENNReal.ofReal (r n * Real.sqrt (r n)) * (2 * L ω) := by gcongr; exact hpt ω
            _ = ENNReal.ofReal (2 * (r n * Real.sqrt (r n))) * L ω := by rw [h2s]; ring
      _ ≤ ENNReal.ofReal (2 * (r n * Real.sqrt (r n))) * outerLIntegral (μ n) L :=
          outerLIntegral_const_mul_le _ _
      _ ≤ ENNReal.ofReal (2 * (r n * Real.sqrt (r n))) *
            ENNReal.ofReal (C * Real.sqrt (e n ((1 + R) * δ) / n)) := by
          gcongr
          exact hmn _ (by positivity) hδ'
      _ ≤ ENNReal.ofReal (2 * (r n * Real.sqrt (r n))) *
            ENNReal.ofReal (max C 0 * Real.sqrt (max A 0 * (1 + R)) * Real.sqrt δ /
              (r n * Real.sqrt (r n))) := by
          gcongr
      _ = ENNReal.ofReal (B * Real.sqrt δ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hB]
          field_simp
  · -- the scaling bound, `α = 1`
    filter_upwards [hr] with n hrn t ht
    rw [Real.rpow_one, Real.sqrt_mul (by linarith)]
    have hst : Real.sqrt t ≤ t := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hst (Real.sqrt_nonneg _)
  · -- the rate condition
    filter_upwards [hr] with n hrn
    rw [sq_mul_sqrt_one_div hrn]
  · -- near maximization for the restricted problem
    intro e' he'
    obtain ⟨K2, hK2⟩ := hnear e' he'
    refine ⟨max K2 0, hK2.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
    simp only [mem_ofPred_eq] at hω ⊢
    by_cases hG : G n ω
    · have heq : Mn n ω ((fun _ => (0 : E)) n) - Mn n ω (θh n ω) =
          reshape (Mstar n ω) (Mhat n ω) (θhat n ω) (Ht n ω) (θhat n ω) -
            reshape (Mstar n ω) (Mhat n ω) (θhat n ω) (Ht n ω) (θt n ω) := by
        simp only [hMn, hWg, hMbar, hHg, hθh, ite_eq_left hG, reshape, quadDrift, add_zero,
          sub_self, map_zero, mul_zero, add_sub_cancel]
        ring
      rw [heq] at hω
      exact lt_of_le_of_lt (le_max_left _ _) hω
    · have heq : Mn n ω ((fun _ => (0 : E)) n) - Mn n ω (θh n ω) = 0 := by
        simp only [hMn, hWg, hθh, ite_eq_right hG]
        ring
      rw [heq, mul_zero, max_self, abs_zero] at hω
      exact absurd hω (not_lt.2 (le_max_right _ _))
  · -- consistency of the restricted estimator
    intro e' he'
    have hc : 0 < η / (1 + R) / 8 := by positivity
    refine (MEstimators.eventually_le_ofReal_of_tendsto (hcons _ hc) he').mono
      fun n hn => le_trans (measure_mono fun ω hω => ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hω
    have hηR : 0 < η / (1 + R) := by positivity
    by_cases hG : G n ω
    · simp only [hθh, ite_eq_left hG] at h4
      rw [abs_of_nonneg (norm_nonneg _)]
      linarith
    · simp only [hθh, ite_eq_right hG, norm_zero, mul_zero] at h4
      linarith

/-- **Lemma A.8 from Condition CRA, with Lemma A.6** (online appendix, pp. 6–8):
`rₙ(θ̃*ₙ − θ̂ₙ) = O_P(1)` under the hypotheses of Theorem 1 that the proof of Lemmas A.6 and A.8
uses, with near maximization in the paper's form `M̃*ₙ(θ̃*ₙ) ≥ sup_Θ M̃*ₙ − o_P(rₙ⁻²)` (`hnear`)
and `θ̂ₙ, θ̃*ₙ ∈ Θ`.

The consistency `θ̃*ₙ − θ̂ₙ = o_P(1)` is derived by Lemma A.6 (`tendsto_measure_norm_reshape_sub`),
whose uniform convergence `sup_Θ |M̂*ₙ − M̂ₙ| →_P 0` comes from Pollard's maximal inequality for
the bootstrap process over the class `𝓜ₙ` of Condition CRA (i) (Pollard (1989), Theorem 4.2, as
invoked on p. 6): `hmax0`, `E* sup_Θ |M̂*ₙ − M̂ₙ| ≤ K₀ √(E[m̄ₙ(z)²]/n)`, with `hmom0`,
`qₙ E[m̄ₙ(z)²] ≤ A₀` (Condition CRA (i)). The other hypotheses are those of
`boundedOuterProb_rate_reshape_sub`; `rₙ → ∞` is used to pass from near maximization at rate
`rₙ⁻²` to rate `o_P(1)` and to `nqₙ → ∞`.

Non-vacuity: `boundedOuterProb_rate_reshape_sub_of_CRA_example`, with a nonzero bootstrap
process and the rate attained. -/
theorem boundedOuterProb_rate_reshape_sub_of_CRA [∀ n, IsFiniteMeasure (μ n)] {Θ : Set E}
    {θ0 : E} {η : ℝ} (hη : 0 < η) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {q : ℕ → ℝ}
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {Mstar Mhat : ∀ n, Ω n → E → ℝ} {K0 A0 C A : ℝ} {e0 : ℕ → ℝ} {e : ℕ → ℝ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (μ n)
      (fun ω => ⨆ θ ∈ Θ, ENNReal.ofReal |Mstar n ω θ - Mhat n ω θ|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ n) (fun ω => MEstimators.locSup (fun θ => Mstar n ω θ - Mhat n ω θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A * δ)
    {Ht : ∀ n, Ω n → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖Ht n ω - H‖}) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {θhat θt : ∀ n, Ω n → E} (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ) (hθtΘ : ∀ n ω, θt n ω ∈ Θ)
    (hrate : MEstimators.BoundedOuterProb μ fun n ω => r n * ‖θhat n ω - θ0‖)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ,
      reshape (Mstar n ω) (Mhat n ω) (θhat n ω) (Ht n ω) (θt n ω) + ε / r n ^ 2 <
        reshape (Mstar n ω) (Mhat n ω) (θhat n ω) (Ht n ω) θ}) atTop (𝓝 0)) :
    MEstimators.BoundedOuterProb μ fun n ω => r n * ‖θt n ω - θhat n ω‖ := by
  have hrpos := hr.eventually_gt_atTop 0
  have hnq : Tendsto (fun n : ℕ => (n : ℝ) * q n) atTop atTop := by
    refine (tendsto_pow_atTop (three_ne_zero)).comp hr |>.congr' ?_
    filter_upwards [hrq] with n hn
    exact hn.symm
  have hstoch : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ∃ θ ∈ Θ, ε < |Mstar n ω θ - Mhat n ω θ|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_lt_of_maximal hmax0 hq hmom0 hnq hε) (fun _ => zero_le)
      fun n => measure_mono fun ω ⟨θ, hθ, hlt⟩ => ?_
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).2 hlt |>.trans_le
      (le_iSup₂ (f := fun θ (_ : θ ∈ Θ) => ENNReal.ofReal |Mstar n ω θ - Mhat n ω θ|) θ hθ)
  have hcons : MEstimators.TendstoZeroOuterProb μ fun n ω => ‖θt n ω - θhat n ω‖ := by
    intro δ hδ
    simpa only [abs_norm] using tendsto_measure_norm_reshape_sub hstoch hH hκ hcoer hθhatΘ hθtΘ
      (tendsto_near_of_near_rate hr hnear) hδ
  exact boundedOuterProb_rate_reshape_sub hη hrpos hrq hq hmax hmom hH hκ hcoer hrate hcons
    (boundedOuterProb_of_near_at hrpos hθhatΘ hnear)

end LemmaA8

/-! ### Conditional tightness from joint tightness -/

section CondTight

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ν : ∀ n, Measure (W n)}
  [∀ n, IsProbabilityMeasure (ν n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Markov's inequality for sections** (with Fubini's theorem): for any set `A ⊆ Ω × Wₙ`
(not necessarily measurable) and `0 < η < ∞`, `μ*(νₙ(A_ω) > η) ≤ (μ ⊗ νₙ)*(A)/η`, where `A_ω`
is the section at `ω`. -/
theorem measure_lt_measure_prodMk_preimage_le {n : ℕ} (A : Set (Ω × W n)) {η : ℝ≥0∞}
    (hη : 0 < η) (hηt : η ≠ ∞) :
    μ {ω | η < ν n (Prod.mk ω ⁻¹' A)} ≤ (μ.prod (ν n)) A / η := by
  set T := toMeasurable (μ.prod (ν n)) A
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hmeas : Measurable fun ω => ν n (Prod.mk ω ⁻¹' T) := measurable_measure_prodMk_left hT
  calc μ {ω | η < ν n (Prod.mk ω ⁻¹' A)}
      ≤ μ {ω | η ≤ ν n (Prod.mk ω ⁻¹' T)} := measure_mono fun ω hω =>
        hω.le.trans (measure_mono (preimage_mono (subset_toMeasurable _ _)))
    _ ≤ (∫⁻ ω, ν n (Prod.mk ω ⁻¹' T) ∂μ) / η :=
        meas_ge_le_lintegral_div hmeas.aemeasurable hη.ne' hηt
    _ = (μ.prod (ν n)) A / η := by
        rw [← Measure.prod_apply hT, measure_toMeasurable]

variable [IsFiniteMeasure μ]

/-- **The conditional argmax inequality in probability** (the conditional form of van der Vaart
and Wellner (2023), Lemma 3.2.1, p. 394). Let `A` be compact, `B` arbitrary, `S = A ∪ B`, and
suppose the
processes `Gₙ(ω, w, ·) + qₙ(ω, ·)` satisfy the conditions of
`condWeakConvOuterProb_argmax_add_drift` on `S` (conditional convergence of `Gₙ` in `ℓ^∞(S)`,
drifts converging uniformly on `S` in outer probability, conditional near maximization of `Sₙ`,
almost all limit paths upper semicontinuous with a unique maximum at `ŝ`). For a closed `F` and
`c` with `P*(ŝ ∈ F ∪ Bᶜ) < c`, `μ(νₙ(Sₙ ∈ F ∩ A) ≥ c) → 0`. No tightness of `Sₙ` is assumed.

Proof: along a further subsequence of any subsequence, almost every sample satisfies the
hypotheses of Lemma 3.2.1 (`limsup_measure_argmax_le`) for the conditional laws
(`exists_subseq_ae_eventually_notMem`), which gives `limsup νₙ(Sₙ ∈ F ∩ A) ≤ P*(ŝ ∈ F ∪ Bᶜ) < c`
for that sample; dominated convergence of the indicators concludes.

Deviations from Lemma 3.2.1 (besides the conditional form): `A` is compact; the separation
condition of the book is replaced by upper semicontinuity of the limit paths with a unique
maximum (which implies it on compact `A`, `exists_sep_of_upperSemicontinuous`); the sections
`w ↦ Gₙ(ω, w)|_S` are measurable and `(ω, w) ↦ Sₙ(ω, w)` is jointly measurable.

Non-vacuity: exercised only through the degenerate example
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate_example`. -/
theorem tendsto_measure_le_measure_argmax_mem {T : Type*} [MetricSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] {A B : Set T} (hA : IsCompact A)
    {G : ∀ n, Ω → W n → T → ℝ} {GS : ∀ n, Ω → W n → LInf ↥(A ∪ B)}
    (hGS : ∀ n ω w (t : ↥(A ∪ B)), GS n ω w t = G n ω w t)
    (hGSm : ∀ n ω, Measurable (GS n ω))
    {G' : Ω' → T → ℝ} {GS' : Ω' → LInf ↥(A ∪ B)}
    (hGS' : ∀ ω' (t : ↥(A ∪ B)), GS' ω' t = G' ω' t) (hGS'm : AEMeasurable GS' P)
    (hconv : CondWeakConvOuterProb μ (fun n ω => (ν n).map (GS n ω)) atTop (P.map GS'))
    {q : ℕ → Ω → T → ℝ} {q' : T → ℝ}
    (hqb : ∀ n ω, BddAbove (range fun t : ↥(A ∪ B) => ‖q n ω t‖))
    (hq'b : BddAbove (range fun t : ↥(A ∪ B) => ‖q' t‖))
    (hq : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ∃ t ∈ A ∪ B, ε < |q n ω t - q' t|}) atTop (𝓝 0))
    {sn : ∀ n, Ω → W n → T} (hsnm : ∀ n, Measurable (Function.uncurry (sn n)))
    {sl : Ω' → T}
    (hpath : ∀ᵐ ω' ∂P, UpperSemicontinuous (fun t => G' ω' t + q' t) ∧
      ∀ t, t ≠ sl ω' → G' ω' t + q' t < G' ω' (sl ω') + q' (sl ω'))
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n => μ {ω | η < ν n {w | ∃ t,
      G n ω w (sn n ω w) + q n ω (sn n ω w) + ε < G n ω w t + q n ω t}}) atTop (𝓝 0))
    {F : Set T} (hF : IsClosed F) {c : ℝ≥0∞} (hc : P {ω' | sl ω' ∈ F ∪ Bᶜ} < c) :
    Tendsto (fun n => μ {ω | c ≤ ν n {w | sn n ω w ∈ F ∩ A}}) atTop (𝓝 0) := by
  have hFA : MeasurableSet (F ∩ A) := (hF.inter hA.isClosed).measurableSet
  have hmeas : ∀ n, Measurable fun ω => ν n {w | sn n ω w ∈ F ∩ A} := fun n =>
    measurable_measure_prodMk_left ((hsnm n) hFA)
  have hsetm : ∀ n, MeasurableSet {ω | c ≤ ν n {w | sn n ω w ∈ F ∩ A}} := fun n =>
    measurableSet_le measurable_const (hmeas n)
  have : IsProbabilityMeasure (P.map GS') :=
    (Measure.isProbabilityMeasure_map_iff hGS'm).2 inferInstance
  refine tendsto_of_subseq_tendsto fun φ0 hφ0 => ?_
  obtain ⟨θ, -, hθ⟩ := strictMono_subseq_of_tendsto_atTop hφ0
  let A1 : ℕ → ℕ → Set Ω := fun j n =>
    {ω | 1 / ((j : ℝ) + 1) < dBL ((ν n).map (GS n ω)) (P.map GS')}
  let A2 : ℕ → ℕ → Set Ω := fun j n =>
    {ω | ∃ t ∈ A ∪ B, 1 / ((j : ℝ) + 1) < |q n ω t - q' t|}
  let A4 : ℕ × ℕ → ℕ → Set Ω := fun p n =>
    {ω | ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹ < ν n {w | ∃ t, G n ω w (sn n ω w) + q n ω (sn n ω w) +
      1 / ((p.1 : ℝ) + 1) < G n ω w t + q n ω t}}
  have hAll : ∀ k, Tendsto (fun n => μ (Sum.elim A1 (Sum.elim A2 A4) k n)) atTop (𝓝 0) := by
    rintro (j | j | p)
    · exact (condWeakConvOuterProb_iff.1 hconv) _ (by positivity)
    · exact hq _ (by positivity)
    · exact hnear _ (by positivity) _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))
  obtain ⟨ψ, -, hae⟩ := exists_subseq_ae_eventually_notMem hAll hθ
  refine ⟨θ ∘ ψ, ?_⟩
  have hgoal := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ)
    (L := atTop) (A := (∅ : Set Ω)) MeasurableSet.empty
    (fun i => hsetm (φ0 ((θ ∘ ψ) i))) ?_
  · simpa using hgoal
  filter_upwards [hae] with ω hω
  set N : ℕ → ℕ := fun i => φ0 (θ (ψ i)) with hN
  have h1 : ∀ j, ∀ᶠ i in atTop, ω ∉ A1 j (N i) := fun j => hω (Sum.inl j)
  have h2 : ∀ j, ∀ᶠ i in atTop, ω ∉ A2 j (N i) := fun j => hω (Sum.inr (Sum.inl j))
  have h4 : ∀ p, ∀ᶠ i in atTop, ω ∉ A4 p (N i) := fun p => hω (Sum.inr (Sum.inr p))
  -- conditional process convergence along the sample sequence
  have hconvω : WeakConv (fun i => ν (N i)) (fun i => GS (N i) ω) atTop (P.map GS') := by
    refine weakConv_of_tendsto_dBL_map (fun i => hGSm _ ω) ?_
    refine tendsto_zero_of_forall_eventually_le_inv
      (Eventually.of_forall fun _ => dBL_nonneg _ _) fun j => ?_
    filter_upwards [h1 j] with i hi
    exact not_lt.1 hi
  have hqω : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ t ∈ A ∪ B, |q (N i) ω t - q' t| ≤ δ := by
    intro δ hδ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    filter_upwards [h2 j] with i hi t ht
    simp only [A2, mem_ofPred_eq, not_exists, not_and, not_lt] at hi
    exact (hi t ht).trans hj.le
  have hnearω : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => ν (N i) {w | ∃ t,
      G (N i) ω w (sn (N i) ω w) + q (N i) ω (sn (N i) ω w) + ε <
        G (N i) ω w t + q (N i) ω t}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    obtain ⟨j, hj⟩ := exists_inv_natSucc_lt hη
    filter_upwards [h4 (k, j)] with i hi
    refine (measure_mono fun w hw => ?_).trans ((not_lt.1 hi).trans hj.le)
    obtain ⟨t, ht⟩ := hw
    exact ⟨t, by linarith⟩
  -- the process plus the drift
  set c' : LInf ↥(A ∪ B) := toLInf fun t : ↥(A ∪ B) => q' t with hc'
  have hcont : Continuous fun x : LInf ↥(A ∪ B) => x + c' := continuous_id.add continuous_const
  have hMconv : WeakConv (fun i => ν (N i))
      (fun i w => GS (N i) ω w + toLInf (fun t : ↥(A ∪ B) => q (N i) ω t)) atTop
      (P.map ((fun x => x + c') ∘ GS')) := by
    have h1' := hconvω.map hcont
    rw [AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hGS'm] at h1'
    have : IsProbabilityMeasure (P.map ((fun x => x + c') ∘ GS')) :=
      (Measure.isProbabilityMeasure_map_iff
        (hcont.measurable.comp_aemeasurable hGS'm)).2 inferInstance
    refine weakConv_of_eventually_dist_le h1' fun δ hδ => ?_
    filter_upwards [hqω δ hδ] with i hi w
    rw [dist_eq_norm, add_sub_add_left_eq_sub]
    exact norm_toLInf_sub_le (hqb _ ω) hq'b hδ.le fun t => hi t t.2
  have hsep : ∀ᵐ ω' ∂P, ∀ U : Set T, IsOpen U → sl ω' ∈ U →
      ∃ δ > 0, ∀ h ∈ A, h ∉ U → G' ω' h + q' h ≤ G' ω' (sl ω') + q' (sl ω') - δ :=
    hpath.mono fun ω' hω' U hU hx => exists_sep_of_upperSemicontinuous hω'.1 hω'.2 hA hU hx
  have hlem := limsup_measure_argmax_le (μ := fun i => ν (N i)) (A := A) (B := B)
    (S := A ∪ B) subset_rfl (M := fun i w t => G (N i) ω w t + q (N i) ω t)
    (MS := fun i w => GS (N i) ω w + toLInf (fun t : ↥(A ∪ B) => q (N i) ω t)) ?_
    (M' := fun ω' t => G' ω' t + q' t) (MS' := (fun x => x + c') ∘ GS') ?_
    (hcont.measurable.comp_aemeasurable hGS'm) hMconv (hn := fun i w => sn (N i) ω w)
    (hl := sl) hnearω hsep hF
  · filter_upwards [eventually_lt_of_limsup_lt (hlem.trans_lt hc)] with i hi
    simp only [mem_empty_iff_false, iff_false, not_le]
    exact hi
  · intro i w t
    rw [FunLike.coe_add, Pi.add_apply, hGS, toLInf_apply (hqb _ ω)]
  · intro ω' t
    rw [Function.comp_apply, FunLike.coe_add, Pi.add_apply, hGS', hc', toLInf_apply hq'b]

/-- **Conditional tightness from joint tightness for near maximizers** (reduces the
conditional tightness hypothesis of `condWeakConvOuterProb_argmax_add_drift` to joint
tightness). Under the hypotheses of the conditional argmax
theorem `condWeakConvOuterProb_argmax_add_drift` on a proper metric space `T`, with its
conditional tightness hypothesis replaced by tightness under the joint law of data and
bootstrap draw (`hjoint`: for every `ε > 0` a compact `K` with `(μ ⊗ νₙ)(Sₙ ∉ K) ≤ ε`
eventually), `Sₙ` is conditionally tight in probability: for every `ε > 0` a compact `K` with
`μ*(νₙ(Sₙ ∉ K) > ε) → 0`.

Proof: take `K₁` compact with `P(ŝ ∉ K₁) ≤ ε/4` and `K = cthickening 1 K₁`, `F` the complement
of the open `1`-thickening of `K₁`. For a joint-tightness compact `A`,
`νₙ(Sₙ ∉ K) ≤ νₙ(Sₙ ∈ F ∩ A) + νₙ(Sₙ ∉ A)`; the first term is below `ε/2` with probability
tending to one by `tendsto_measure_le_measure_argmax_mem` (with `B = K₁`), the second has
`μ(· > ε/2) ≤ (μ ⊗ νₙ)(Sₙ ∉ A)/(ε/2)` by Markov's inequality, which is small for `A` large.
The joint tightness of the reshaped bootstrap estimator is Lemma A.8
(`boundedOuterProb_rate_reshape_sub`).

Non-vacuity: exercised through the degenerate example
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate_example`. -/
theorem exists_isCompact_tendsto_measure_lt_measure_notMem_of_jointTight {T : Type*}
    [MetricSpace T] [ProperSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {G : ∀ n, Ω → W n → T → ℝ} {GK : ∀ K : Set T, ∀ n, Ω → W n → LInf K}
    (hGK : ∀ K : Set T, IsCompact K → ∀ n ω w (t : K), GK K n ω w t = G n ω w t)
    (hGKm : ∀ K : Set T, IsCompact K → ∀ n ω, Measurable (GK K n ω))
    {G' : Ω' → T → ℝ} {GK' : ∀ K : Set T, Ω' → LInf K}
    (hGK' : ∀ K : Set T, IsCompact K → ∀ ω' (t : K), GK' K ω' t = G' ω' t)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P)
    (hconv : ∀ K, IsCompact K →
      CondWeakConvOuterProb μ (fun n ω => (ν n).map (GK K n ω)) atTop (P.map (GK' K)))
    {q : ℕ → Ω → T → ℝ} {q' : T → ℝ}
    (hqb : ∀ K : Set T, IsCompact K → ∀ n ω, BddAbove (range fun t : K => ‖q n ω t‖))
    (hq'b : ∀ K : Set T, IsCompact K → BddAbove (range fun t : K => ‖q' t‖))
    (hq : ∀ K : Set T, IsCompact K → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ∃ t ∈ K, ε < |q n ω t - q' t|}) atTop (𝓝 0))
    {sn : ∀ n, Ω → W n → T} (hsnm : ∀ n, Measurable (Function.uncurry (sn n)))
    {sl : Ω' → T}
    (hpath : ∀ᵐ ω' ∂P, UpperSemicontinuous (fun t => G' ω' t + q' t) ∧
      ∀ t, t ≠ sl ω' → G' ω' t + q' t < G' ω' (sl ω') + q' (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε)
    (hjoint : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      ∀ᶠ n in atTop, (μ.prod (ν n)) {p | sn n p.1 p.2 ∉ K} ≤ ENNReal.ofReal ε)
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n => μ {ω | η < ν n {w | ∃ t,
      G n ω w (sn n ω w) + q n ω (sn n ω w) + ε < G n ω w t + q n ω t}}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      Tendsto (fun n => μ {ω | ENNReal.ofReal ε < ν n {w | sn n ω w ∉ K}}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨K1, hK1, hPK1⟩ := hltight (ε / 4) (by positivity)
  refine ⟨cthickening 1 K1, hK1.cthickening, ENNReal.tendsto_nhds_zero.2 fun γ hγ => ?_⟩
  obtain ⟨γ', hγ'0, hγ'⟩ : ∃ γ' : ℝ, 0 < γ' ∧ ENNReal.ofReal γ' ≤ γ := by
    rcases eq_or_ne γ ⊤ with rfl | hγt
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨γ.toReal, ENNReal.toReal_pos hγ.ne' hγt, (ENNReal.ofReal_toReal hγt).le⟩
  obtain ⟨A, hA, hjA⟩ := hjoint (ε / 2 * (γ' / 2)) (by positivity)
  set F : Set T := (thickening 1 K1)ᶜ with hFdef
  have hF : IsClosed F := isOpen_thickening.isClosed_compl
  have hS : IsCompact (A ∪ K1) := hA.union hK1
  have hc : P {ω' | sl ω' ∈ F ∪ K1ᶜ} < ENNReal.ofReal (ε / 2) := by
    refine lt_of_le_of_lt ((measure_mono fun ω' hω' => ?_).trans hPK1)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    rcases hω' with h | h
    · exact fun hK => h (self_subset_thickening one_pos K1 hK)
    · exact h
  have hlim := tendsto_measure_le_measure_argmax_mem hA (B := K1) (GS := GK (A ∪ K1))
    (hGK _ hS) (hGKm _ hS) (hGK' _ hS) (hGK'm _ hS) (hconv _ hS) (hqb _ hS) (hq'b _ hS)
    (hq _ hS) hsnm hpath hnear hF hc
  have hev1 := (ENNReal.tendsto_nhds_zero.1 hlim) (ENNReal.ofReal (γ' / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hev1, hjA] with n hn1 hn2
  have hMarkov := measure_lt_measure_prodMk_preimage_le (μ := μ) (ν := ν)
    {p : Ω × W n | sn n p.1 p.2 ∉ A} (η := ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top
  have hdiv : (μ.prod (ν n)) {p | sn n p.1 p.2 ∉ A} / ENNReal.ofReal (ε / 2) ≤
      ENNReal.ofReal (γ' / 2) := by
    refine (ENNReal.div_le_div_right hn2 _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  calc μ {ω | ENNReal.ofReal ε < ν n {w | sn n ω w ∉ cthickening 1 K1}}
      ≤ μ ({ω | ENNReal.ofReal (ε / 2) ≤ ν n {w | sn n ω w ∈ F ∩ A}} ∪
          {ω | ENNReal.ofReal (ε / 2) < ν n (Prod.mk ω ⁻¹' {p | sn n p.1 p.2 ∉ A})}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hcon hω
        have hsub : {w | sn n ω w ∉ cthickening 1 K1} ⊆
            {w | sn n ω w ∈ F ∩ A} ∪ Prod.mk ω ⁻¹' {p | sn n p.1 p.2 ∉ A} := by
          intro w hw
          by_cases hwA : sn n ω w ∈ A
          · exact Or.inl ⟨fun h => hw (thickening_subset_cthickening _ _ h), hwA⟩
          · exact Or.inr hwA
        have h3 := (measure_mono (μ := ν n) hsub).trans (measure_union_le _ _)
        have h4 : ν n {w | sn n ω w ∈ F ∩ A} + ν n (Prod.mk ω ⁻¹' {p | sn n p.1 p.2 ∉ A}) <
            ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          (add_le_add le_rfl hcon.2).trans_lt (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top
            hcon.1)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h4
        exact absurd (h3.trans_lt h4) (not_lt.2 hω.le)
    _ ≤ ENNReal.ofReal (γ' / 2) + ENNReal.ofReal (γ' / 2) :=
        (measure_union_le _ _).trans (add_le_add hn1 (hMarkov.trans hdiv))
    _ = ENNReal.ofReal γ' := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ ≤ γ := hγ'

end CondTight

/-! ### Theorem 1, display (10), with the joint forms of Lemma A.8 and near maximization -/

section Display10

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ν : ∀ n, Measure (W n)}
  [∀ n, IsProbabilityMeasure (ν n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Theorem 1, display (10)** (p. 2210) **with joint tightness**:
`rₙ(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) + Q₀(s)}`, `Q₀(s) = −½ s′H₀s`, from the hypotheses of
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointNear` with its conditional tightness
hypothesis replaced by the paper's joint `O_P(1)`, `hjrate`:
`rₙ‖θ̃*ₙ − θ̂ₙ‖ = O*_P(1)` under `μ ⊗ νₙ`. This is the conclusion of Lemma A.8
(`boundedOuterProb_rate_reshape_sub`, or `boundedOuterProb_rate_reshape_sub_of_CRA`, applied with
`Ωₙ = Ω × Wₙ` and `μₙ = μ ⊗ νₙ`). Conditional tightness is derived by
`exists_isCompact_tendsto_measure_lt_measure_notMem_of_jointTight`. The remaining hypotheses are
those of `condWeakConvOuterProb_reshapedBootstrap_argmax` (in particular `hconv`, the
conditional convergence `G̃*ₙ ⇝_P G₀` of Lemmas A.9–A.10, which is not derived here), with near
maximization `hnear` in the paper's joint form.

Non-vacuity: `condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate_example`
(degenerate); an instance with a nondegenerate limit needs Lemmas A.9–A.10 for a concrete
model. -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate {Θ : Set E} {θ0 : E}
    {δ : ℝ} (hδ : 0 < δ) (hint : ball θ0 δ ⊆ Θ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n))
    (hθhat : TendstoOuterProb μ θhat atTop fun _ => θ0) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : TendstoOuterProb μ Ht atTop fun _ => H)
    {Mhat : ℕ → Ω → E → ℝ} {Mstar : ∀ n, Ω → W n → E → ℝ}
    {GK : ∀ K : Set E, ∀ n, Ω → W n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω w (s : K),
      GK K n ω w s = localize Θ (r n) (θhat n ω) (Mstar n ω w - Mhat n ω) s)
    (hGKm : ∀ K : Set E, IsCompact K → ∀ n ω, Measurable (GK K n ω))
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω' (s : K), G0K K ω' s = G0 ω' s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P)
    (hconv : ∀ K, IsCompact K →
      CondWeakConvOuterProb μ (fun n ω => (ν n).map (GK K n ω)) atTop (P.map (G0K K)))
    {θt : ∀ n, Ω → W n → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ.prod (ν n)) {p | ∃ θ ∈ Θ,
      reshape (Mstar n p.1 p.2) (Mhat n p.1) (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) +
          ε / r n ^ 2 <
        reshape (Mstar n p.1 p.2) (Mhat n p.1) (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0))
    (hjrate : MEstimators.BoundedOuterProb (fun n => μ.prod (ν n))
      fun n p => r n * ‖θt n p.1 p.2 - θhat n p.1‖)
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P, UpperSemicontinuous (fun s => G0 ω' s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω' →
        G0 ω' s + -(1 / 2) * H s s < G0 ω' (sl ω') + -(1 / 2) * H (sl ω') (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε) :
    CondWeakConvOuterProb μ
      (fun n ω => (ν n).map fun w => r n • (θt n ω w - θhat n ω)) atTop (P.map sl) := by
  have hnearc : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n => μ {ω | η < ν n {w |
      ∃ θ ∈ Θ, reshape (Mstar n ω w) (Mhat n ω) (θhat n ω) (Ht n ω) (θt n ω w) + ε / r n ^ 2 <
        reshape (Mstar n ω w) (Mhat n ω) (θhat n ω) (Ht n ω) θ}}) atTop (𝓝 0) :=
    fun ε hε _ hη => tendsto_measure_lt_measure_prodMk_preimage (hnear ε hε) hη
  -- the drift converges (Lemma A.7)
  have hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ s ∈ K,
      ε < |localize Θ (r n) (θhat n ω) (quadDrift (θhat n ω) (Ht n ω)) s -
        -(1 / 2) * H s s|}) atTop (𝓝 0) := by
    intro K hK ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_localize_quadDrift (μ := fun _ => μ) hr hδ hint
        (fun η hη => hθhat η hη) (fun η hη => by simpa [dist_eq_norm] using hH η hη) R hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    obtain ⟨s, hs, hlt⟩ := hω
    exact ⟨s, hR s hs, hlt⟩
  -- near maximization of the localized criterion
  have hnearl : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → Tendsto (fun n => μ {ω | η < ν n {w |
      ∃ t, localize Θ (r n) (θhat n ω) (Mstar n ω w - Mhat n ω)
          (r n • (θt n ω w - θhat n ω)) +
        localize Θ (r n) (θhat n ω) (quadDrift (θhat n ω) (Ht n ω))
          (r n • (θt n ω w - θhat n ω)) + ε <
        localize Θ (r n) (θhat n ω) (Mstar n ω w - Mhat n ω) t +
          localize Θ (r n) (θhat n ω) (quadDrift (θhat n ω) (Ht n ω)) t}}) atTop (𝓝 0) := by
    intro ε hε η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnearc ε hε η hη)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hr.eventually_gt_atTop 0] with n hrn
    refine measure_mono fun ω hω => ?_
    refine lt_of_lt_of_le hω (measure_mono fun w hw => ?_)
    obtain ⟨s, hs⟩ := hw
    simp only [← localize_reshape] at hs
    exact exists_lt_of_exists_localize_lt hrn.ne' (hθhatΘ n ω) (hθtΘ n ω w) ⟨s, hs⟩
  -- joint tightness from the joint rate
  have hjoint : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in atTop,
      (μ.prod (ν n)) {p | r n • (θt n p.1 p.2 - θhat n p.1) ∉ K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hjrate ε hε
    refine ⟨closedBall 0 (max M 0), isCompact_closedBall _ _, hM.mono fun n hn =>
      le_trans (measure_mono fun p hp => ?_) hn⟩
    simp only [mem_ofPred_eq, mem_closedBall_zero_iff, not_le] at hp ⊢
    rw [norm_smul, Real.norm_eq_abs, ← abs_norm, ← abs_mul] at hp
    exact lt_of_le_of_lt (le_max_left _ _) hp
  have hntight := exists_isCompact_tendsto_measure_lt_measure_notMem_of_jointTight (T := E)
    (G := fun n ω w => localize Θ (r n) (θhat n ω) (Mstar n ω w - Mhat n ω)) hGK hGKm hG0K
    hG0Km hconv (q := fun n ω => localize Θ (r n) (θhat n ω) (quadDrift (θhat n ω) (Ht n ω)))
    (q' := fun s => -(1 / 2) * H s s)
    (fun K hK n ω => bddAbove_quad_of_isCompact hK (abs_localize_quadDrift_le (Ht n ω)))
    (fun K hK => bddAbove_quad_of_isCompact hK (abs_quad_le H)) hq
    (sn := fun n ω w => r n • (θt n ω w - θhat n ω))
    (fun n => measurable_const.smul ((hθtm n).sub ((hθhatm n).comp measurable_fst)))
    hpath hltight hjoint hnearl
  exact condWeakConvOuterProb_reshapedBootstrap_argmax hδ hint hr hθhatm hθhat hθhatΘ hH hGK
    hGKm hG0K hG0Km hconv hθtm hθtΘ hnearc hntight hslm hpath hltight

/-- **Theorem 1, display (10), from Condition CRA up to Lemmas A.9–A.10**: the composition of
`condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate` with Lemma A.8 in the form
`boundedOuterProb_rate_reshape_sub_of_CRA`, applied on `Ωₙ = Ω × Wₙ` with the joint law
`μ ⊗ νₙ`. The data-only hypotheses `hrate` (`rₙ(θ̂ₙ − θ₀) = O_P(1)`, Lemma A.3) and `hH`
(`H̃ₙ →_P H`) are transferred to the joint law through cylinder sets
(`(μ ⊗ νₙ)(S × Wₙ) = μ(S)`, `Measure.prod_prod`, which holds for arbitrary sets). The maximal
inequalities `hmax0`, `hmax` (Pollard (1989), Theorem 4.2, for the bootstrap process, as in
`boundedOuterProb_rate_reshape_sub_of_CRA`) and near maximization `hnear` are under the joint
law. The hypotheses not derived from Condition CRA here are: `hconv` (Lemmas A.9–A.10), the
limit conditions `hpath`, `hltight`, the consistency `hθhat` (Lemma A.1) and the measurability
hypotheses `hθhatm`, `hθtm`, `hGKm`.

Non-vacuity: no example is given; one with a nondegenerate limit needs Lemmas A.9–A.10 for a
concrete model. -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_CRA {Θ : Set E} {θ0 : E}
    {δ : ℝ} (hδ : 0 < δ) (hint : ball θ0 δ ⊆ Θ) {η : ℝ} (hη : 0 < η) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {q : ℕ → ℝ}
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n))
    (hθhat : TendstoOuterProb μ θhat atTop fun _ => θ0) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {Ht : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : TendstoOuterProb μ Ht atTop fun _ => H)
    {κ : ℝ} (hκ : 0 < κ) (hcoer : ∀ h : E, 2 * κ * ‖h‖ ^ 2 ≤ H h h)
    {Mhat : ℕ → Ω → E → ℝ} {Mstar : ∀ n, Ω → W n → E → ℝ} {K0 A0 C A : ℝ} {e0 : ℕ → ℝ}
    {e : ℕ → ℝ → ℝ}
    (hmax0 : ∀ᶠ n in atTop, outerLIntegral (μ.prod (ν n))
      (fun p => ⨆ θ ∈ Θ, ENNReal.ofReal |Mstar n p.1 p.2 θ - Mhat n p.1 θ|) ≤
        ENNReal.ofReal (K0 * Real.sqrt (e0 n / n)))
    (hmom0 : ∀ᶠ n in atTop, q n * e0 n ≤ A0)
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ.prod (ν n)) (fun p => MEstimators.locSup
        (fun θ => Mstar n p.1 p.2 θ - Mhat n p.1 θ) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
          ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A * δ)
    {GK : ∀ K : Set E, ∀ n, Ω → W n → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n ω w (s : K),
      GK K n ω w s = localize Θ (r n) (θhat n ω) (Mstar n ω w - Mhat n ω) s)
    (hGKm : ∀ K : Set E, IsCompact K → ∀ n ω, Measurable (GK K n ω))
    {G0 : Ω' → E → ℝ} {G0K : ∀ K : Set E, Ω' → LInf K}
    (hG0K : ∀ K : Set E, IsCompact K → ∀ ω' (s : K), G0K K ω' s = G0 ω' s)
    (hG0Km : ∀ K, IsCompact K → AEMeasurable (G0K K) P)
    (hconv : ∀ K, IsCompact K →
      CondWeakConvOuterProb μ (fun n ω => (ν n).map (GK K n ω)) atTop (P.map (G0K K)))
    {θt : ∀ n, Ω → W n → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ.prod (ν n)) {p | ∃ θ ∈ Θ,
      reshape (Mstar n p.1 p.2) (Mhat n p.1) (θhat n p.1) (Ht n p.1) (θt n p.1 p.2) +
          ε / r n ^ 2 <
        reshape (Mstar n p.1 p.2) (Mhat n p.1) (θhat n p.1) (Ht n p.1) θ}) atTop (𝓝 0))
    {sl : Ω' → E} (hslm : Measurable sl)
    (hpath : ∀ᵐ ω' ∂P, UpperSemicontinuous (fun s => G0 ω' s + -(1 / 2) * H s s) ∧
      ∀ s, s ≠ sl ω' →
        G0 ω' s + -(1 / 2) * H s s < G0 ω' (sl ω') + -(1 / 2) * H (sl ω') (sl ω'))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P {ω' | sl ω' ∉ K} ≤ ENNReal.ofReal ε) :
    CondWeakConvOuterProb μ
      (fun n ω => (ν n).map fun w => r n • (θt n ω w - θhat n ω)) atTop (P.map sl) := by
  have hcyl : ∀ n (S : Set Ω), (μ.prod (ν n)) {p | p.1 ∈ S} = μ S := fun n S => by
    rw [show {p : Ω × W n | p.1 ∈ S} = S ×ˢ univ by ext; simp, Measure.prod_prod,
      measure_univ, mul_one]
  have hjrate := boundedOuterProb_rate_reshape_sub_of_CRA (Ω := fun n => Ω × W n)
    (μ := fun n => μ.prod (ν n)) (Θ := Θ) hη hr hrq hq
    (Mstar := fun n p => Mstar n p.1 p.2) (Mhat := fun n p => Mhat n p.1) hmax0 hmom0 hmax hmom
    (Ht := fun n p => Ht n p.1) ?_ hκ hcoer (θhat := fun n p => θhat n p.1)
    (θt := fun n p => θt n p.1 p.2) (fun n p => hθhatΘ n p.1) (fun n p => hθtΘ n p.1 p.2) ?_
    hnear
  · exact condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate hδ hint hr hθhatm hθhat
      hθhatΘ hH hGK hGKm hG0K hG0Km hconv hθtm hθtΘ hnear hjrate hslm hpath hltight
  · intro ε hε
    have h := hH ε hε
    simp only [dist_eq_norm] at h
    refine h.congr fun n => ?_
    rw [← hcyl n]
    rfl
  · intro ε hε
    obtain ⟨K, hK⟩ := hrate ε hε
    refine ⟨K, hK.mono fun n hn => ?_⟩
    rw [← hcyl n] at hn
    exact hn

end Display10

/-! ### Non-vacuity -/

section Example

/-- **Non-vacuity of Lemma A.8** (`boundedOuterProb_rate_reshape_sub`), with the rate attained:
on `E = ℝ`, `θ₀ = 0`, `η = 1`, `rₙ = n + 1`, `qₙ = (n+1)³/n`, `M̂*ₙ = M̂ₙ = 0` (`C = A = 0`,
`eₙ = 0`), `H̃ₙ = H = 1` (the form `(s, t) ↦ st`, `κ = 1/2`), the random centre
`θ̂ₙ = 1/(n+1)` (so `rₙ|θ̂ₙ − θ₀| = 1`) and `θ̃*ₙ = θ̂ₙ + 1/(n+1)`, whose near-maximization
deficit is `rₙ⁻²/2`. The conclusion is about `rₙ|θ̃*ₙ − θ̂ₙ| = 1`. The stochastic part is
degenerate. -/
theorem boundedOuterProb_rate_reshape_sub_example :
    MEstimators.BoundedOuterProb (fun _ : ℕ => Measure.dirac ())
      fun n (_ : Unit) => ((n : ℝ) + 1) *
        ‖(1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) - 1 / ((n : ℝ) + 1)‖ := by
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hH : ∀ s t : ℝ, ContinuousLinearMap.mul ℝ ℝ s t = s * t := fun _ _ => rfl
  have hval : ∀ n : ℕ, ((n : ℝ) + 1) * ‖1 / ((n : ℝ) + 1)‖ = 1 := by
    intro n
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  refine boundedOuterProb_rate_reshape_sub (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (E := ℝ) (θ0 := 0) (η := 1) one_pos
    (r := fun n => (n : ℝ) + 1) (Eventually.of_forall fun n => by positivity)
    (q := fun n => ((n : ℝ) + 1) ^ 3 / n) ?_ ?_ (Mstar := fun _ _ _ => 0)
    (Mhat := fun _ _ _ => 0) (C := 0) (A := 0) (e := fun _ _ => 0) ?_ ?_
    (Ht := fun _ _ => ContinuousLinearMap.mul ℝ ℝ) (H := ContinuousLinearMap.mul ℝ ℝ) ?_
    (κ := 1 / 2) (by norm_num) ?_ (θhat := fun n _ => 1 / ((n : ℝ) + 1))
    (θt := fun n _ => 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    positivity
  · refine Eventually.of_forall fun n δ _ _ => ?_
    have hloc : ∀ ω : Unit, MEstimators.locSup (fun θ : ℝ => (0 : ℝ) - 0)
        (fun θ => ‖θ - 0‖) 0 δ ≤ 0 := by
      intro ω
      refine iSup₂_le fun θ _ => ?_
      simp
    refine (outerLIntegral_le_lintegral measurable_const hloc).trans ?_
    simp
  · refine Eventually.of_forall fun n δ _ _ => ?_
    simp
  · intro ε hε
    simp [not_lt.2 hε.le]
  · intro h
    show 2 * (1 / 2) * ‖h‖ ^ 2 ≤ h * h
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  · intro ε hε
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    refine le_trans (le_of_eq (measure_mono_null (fun ω hω => ?_) measure_empty)) zero_le
    simp only [mem_ofPred_eq, sub_zero] at hω
    rw [hval n, abs_one] at hω
    exact absurd hω (lt_irrefl 1)
  · intro ε hε
    have hev := hinv.eventually (gt_mem_nhds hε)
    refine tendsto_nhds_of_eventually_eq (hev.mono fun n hn => ?_)
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    simp only [mem_ofPred_eq, add_sub_cancel_right, Real.norm_eq_abs] at hω
    rw [abs_abs, abs_of_pos (by positivity)] at hω
    exact absurd hω (not_lt.2 hn.le)
  · intro ε hε
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    refine le_trans (le_of_eq (measure_mono_null (fun ω hω => ?_) measure_empty)) zero_le
    simp only [mem_ofPred_eq, reshape, quadDrift, hH, sub_self, mul_zero, add_zero,
      add_sub_cancel_right, zero_add] at hω
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk : ((n : ℝ) + 1) ^ 2 * (0 - -(1 / 2) * (1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)))) =
        1 / 2 := by
      field_simp
      ring
    rw [hk, max_eq_right (by norm_num), abs_of_pos (by norm_num)] at hω
    norm_num at hω

/-- The modulus bound of `boundedOuterProb_rate_reshape_sub_of_CRA_example`: with `x = √δ`,
`y = √r`, a quantity at most `t/r` for some `t < δ` and at most `2/r²` is at most
`2√δ/(r√r)`. -/
private theorem le_two_mul_div_of_min_le {x y d t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : d ≤ t / y ^ 2) (ht : t < x ^ 2) (h2 : d ≤ 2 / y ^ 4) : d ≤ 2 * x / (y ^ 2 * y) := by
  rcases le_or_gt (x * y) 1 with h | h
  · refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : t * (y ^ 2 * y) ≤ x ^ 2 * (y ^ 2 * y) := by
      have := mul_le_mul_of_nonneg_right ht.le (by positivity : (0 : ℝ) ≤ y ^ 2 * y)
      linarith
    have hxy : x ^ 2 * (y ^ 2 * y) ≤ 2 * x * y ^ 2 := by
      have : x ^ 2 * (y ^ 2 * y) = (x * y) * (x * y ^ 2) := by ring
      rw [this]
      nlinarith [mul_pos hx (pow_pos hy 2)]
    linarith
  · refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * (y ^ 2 * y) * 1 ≤ 2 * (y ^ 2 * y) * (x * y) :=
      mul_le_mul_of_nonneg_left h.le (by positivity)
    nlinarith

/-- **Non-vacuity of Lemma A.8 from Condition CRA** (`boundedOuterProb_rate_reshape_sub_of_CRA`),
with a nonzero bootstrap process and the rate attained. The instance is deterministic (a
one-point probability space): on `E = ℝ`, `Θ = ℝ`, `θ₀ = 0`, `η = 1`,
`rₙ = n + 1`, `cₙ = 1/rₙ`, `qₙ = rₙ³/n`, `M̂ₙ = 0`, the random centre `θ̂ₙ = cₙ`, and the
bootstrap criterion `M̂*ₙ(θ) = cₙ · clamp(θ − θ̂ₙ, −cₙ, cₙ)`, which is `cₙ`-Lipschitz and bounded
by `cₙ²`, so that the maximal inequalities hold with `K₀ = A₀ = A = 1`, `C = 2`,
`e₀ₙ = 1/qₙ`, `eₙ(δ) = δ/qₙ`. With `H̃ₙ = H = 1` (`κ = 1/2`) the reshaped criterion
`cₙ clamp(h, −cₙ, cₙ) − h²/2` (`h = θ − θ̂ₙ`) is maximized exactly at `h = cₙ`, so
`θ̃*ₙ = θ̂ₙ + cₙ` and `rₙ|θ̃*ₙ − θ̂ₙ| = 1`. -/
theorem boundedOuterProb_rate_reshape_sub_of_CRA_example :
    MEstimators.BoundedOuterProb (fun _ : ℕ => Measure.dirac ())
      fun n (_ : Unit) => ((n : ℝ) + 1) *
        ‖(1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) - 1 / ((n : ℝ) + 1)‖ := by
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc
  have hc0 : ∀ n, 0 < c n := fun n => by rw [hc]; positivity
  set cl : ℕ → ℝ → ℝ := fun n h => max (min h (c n)) (-c n) with hcl
  have hcl_le : ∀ n h, |cl n h| ≤ c n := fun n h =>
    abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [hc0 n])⟩
  have hcl_lip : ∀ n x y, |cl n x - cl n y| ≤ |x - y| := by
    intro n x y
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    simp
  have hcl0 : ∀ n, cl n 0 = 0 := fun n => by
    simp only [hcl, min_eq_left (hc0 n).le]
    exact max_eq_left (by linarith [hc0 n])
  have hclc : ∀ n, cl n (c n) = c n := fun n => by
    simp only [hcl, min_self]
    exact max_eq_left (by linarith [hc0 n])
  have hH : ∀ s t : ℝ, ContinuousLinearMap.mul ℝ ℝ s t = s * t := fun _ _ => rfl
  have hy : ∀ n : ℕ, Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 :=
    fun n => Real.sq_sqrt (by positivity)
  refine boundedOuterProb_rate_reshape_sub_of_CRA (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (E := ℝ) (Θ := univ) (θ0 := 0) (η := 1) one_pos
    (r := fun n => (n : ℝ) + 1) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (q := fun n => ((n : ℝ) + 1) ^ 3 / n) ?_ ?_ (Mstar := fun n _ θ => c n * cl n (θ - c n))
    (Mhat := fun _ _ _ => 0) (K0 := 1) (A0 := 1) (C := 2) (A := 1)
    (e0 := fun n => 1 / (((n : ℝ) + 1) ^ 3 / n)) (e := fun n δ => δ / (((n : ℝ) + 1) ^ 3 / n))
    ?_ ?_ ?_ ?_ (Ht := fun _ _ => ContinuousLinearMap.mul ℝ ℝ)
    (H := ContinuousLinearMap.mul ℝ ℝ) ?_ (κ := 1 / 2) (by norm_num) ?_
    (θhat := fun n _ => c n) (θt := fun n _ => c n + c n) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    positivity
  · -- the global maximal inequality
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hx : (0 : ℝ) < n + 1 := by positivity
    have hpt : ∀ ω : Unit, ⨆ θ ∈ (univ : Set ℝ), ENNReal.ofReal |c n * cl n (θ - c n) - 0| ≤
        ENNReal.ofReal (c n * c n) := by
      intro ω
      refine iSup₂_le fun θ _ => ENNReal.ofReal_le_ofReal ?_
      rw [sub_zero, abs_mul, abs_of_pos (hc0 n)]
      exact mul_le_mul_of_nonneg_left (hcl_le n _) (hc0 n).le
    refine (outerLIntegral_le_lintegral measurable_const hpt).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : 1 / (((n : ℝ) + 1) ^ 3 / n) / n = 1 / ((n : ℝ) + 1) ^ 3 := by field_simp
    rw [he, sqrt_div_pow_three hx, Real.sqrt_one, one_mul, hc]
    have hs : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left hx.le]
      nlinarith
    rw [div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1)])
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    show ((n : ℝ) + 1) ^ 3 / n * (1 / (((n : ℝ) + 1) ^ 3 / n)) ≤ 1
    rw [mul_one_div_cancel (by positivity)]
  · -- the local maximal inequality
    filter_upwards [eventually_gt_atTop 0] with n hn δ hδ _
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hx : (0 : ℝ) < n + 1 := by positivity
    have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
    have hsy : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hx
    have hpt : ∀ ω : Unit, MEstimators.locSup (fun θ => c n * cl n (θ - c n) - 0)
        (fun θ => ‖θ - 0‖) 0 δ ≤ ENNReal.ofReal (2 * Real.sqrt δ /
          (Real.sqrt ((n : ℝ) + 1) ^ 2 * Real.sqrt ((n : ℝ) + 1))) := by
      intro ω
      refine iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      have hθ' : |θ| < δ := by simpa using hθ
      have heq : c n * cl n (θ - c n) - 0 - (c n * cl n (0 - c n) - 0) =
          c n * (cl n (θ - c n) - cl n (0 - c n)) := by ring
      have hlip : |cl n (θ - c n) - cl n (0 - c n)| ≤ |θ| := by
        simpa using hcl_lip n (θ - c n) (0 - c n)
      rw [heq, abs_mul, abs_of_pos (hc0 n)]
      refine le_two_mul_div_of_min_le hsδ hsy (t := |θ|) ?_ ?_ ?_
      · rw [hy n, hc, div_eq_mul_one_div |θ|, mul_comm |θ|]
        exact mul_le_mul_of_nonneg_left hlip (by positivity)
      · rwa [Real.sq_sqrt hδ.le]
      · have h2 : |cl n (θ - c n) - cl n (0 - c n)| ≤ 2 * c n := by
          have := abs_sub (cl n (θ - c n)) (cl n (0 - c n))
          linarith [hcl_le n (θ - c n), hcl_le n (0 - c n)]
        have h4 : (2 : ℝ) / Real.sqrt ((n : ℝ) + 1) ^ 4 = c n * (2 * c n) := by
          rw [show Real.sqrt ((n : ℝ) + 1) ^ 4 = (Real.sqrt ((n : ℝ) + 1) ^ 2) ^ 2 by ring,
            hy n, hc]
          field_simp
        rw [h4]
        exact mul_le_mul_of_nonneg_left h2 (hc0 n).le
    refine (outerLIntegral_le_lintegral measurable_const hpt).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have he : δ / (((n : ℝ) + 1) ^ 3 / n) / n = δ / ((n : ℝ) + 1) ^ 3 := by field_simp
    rw [he, sqrt_div_pow_three hx, hy n]
    ring
  · filter_upwards [eventually_gt_atTop 0] with n hn δ _ _
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    show ((n : ℝ) + 1) ^ 3 / n * (δ / (((n : ℝ) + 1) ^ 3 / n)) ≤ 1 * δ
    rw [mul_div_cancel₀ _ (by positivity), one_mul]
  · intro ε hε
    simp [not_lt.2 hε.le]
  · intro h
    show 2 * (1 / 2) * ‖h‖ ^ 2 ≤ h * h
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  · intro ε hε
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    refine le_trans (le_of_eq (measure_mono_null (fun ω hω => ?_) measure_empty)) zero_le
    simp only [mem_ofPred_eq, sub_zero] at hω
    rw [Real.norm_eq_abs, abs_of_pos (hc0 n), hc, mul_one_div_cancel (by positivity),
      abs_one] at hω
    exact absurd hω (lt_irrefl 1)
  · -- `θ̃*ₙ` maximizes the reshaped criterion exactly
    intro ε hε
    refine tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => ?_)
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    obtain ⟨θ, -, hθ⟩ := hω
    simp only [reshape, quadDrift, hH, sub_zero, add_sub_cancel_right, hclc] at hθ
    have hk1 : |cl n (θ - c n)| ≤ c n := hcl_le n _
    have hk2 : cl n (θ - c n) ^ 2 ≤ (θ - c n) ^ 2 := by
      have := hcl_lip n (θ - c n) 0
      rw [hcl0, sub_zero, sub_zero] at this
      exact sq_le_sq.2 this
    have hpos : 0 < ε / ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith [le_abs_self (cl n (θ - c n)), sq_nonneg (c n - |cl n (θ - c n)|),
      sq_abs (cl n (θ - c n)), hc0 n]

/-- **Non-vacuity of `condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate`**: the
degenerate, deterministic instance of `condWeakConvOuterProb_reshapedBootstrap_argmax_example`
(`E = ℝ`, `Θ = ℝ`, `θ₀ = θ̂ₙ = θ̃*ₙ = 0`, `rₙ = n + 1`, `H̃ₙ = H₀ = 1`, `M̂ₙ = M̂*ₙ = 0`, `G₀ = 0`)
with near maximization and the rate in the joint forms. An instance with a nondegenerate limit
needs Lemmas A.9–A.10 for a concrete model (conditional forms are in
`EmpiricalProcess.Literature.CubeRootBootstrapA10`). -/
theorem condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate_example :
    CondWeakConvOuterProb (Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) => (Measure.dirac ()).map
        fun _ : Unit => ((n : ℝ) + 1) • ((0 : ℝ) - 0)) atTop
      ((Measure.dirac ()).map fun _ : Unit => (0 : ℝ)) := by
  have hH : ∀ s : ℝ, ContinuousLinearMap.mul ℝ ℝ s s = s * s := fun _ => rfl
  refine condWeakConvOuterProb_reshapedBootstrap_argmax_of_jointRate (E := ℝ) (Θ := univ)
    (θ0 := 0) one_pos (subset_univ _) (r := fun n : ℕ => (n : ℝ) + 1)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (θhat := fun _ _ => 0) (fun _ => measurable_const) ?_ (fun _ _ => mem_univ _)
    (Ht := fun _ _ => ContinuousLinearMap.mul ℝ ℝ) (H := ContinuousLinearMap.mul ℝ ℝ) ?_
    (Mhat := fun _ _ => 0) (Mstar := fun _ _ _ => 0) (GK := fun _ _ _ _ => 0) ?_
    (fun _ _ _ _ => measurable_const) (G0 := fun _ => 0) (G0K := fun _ _ => 0) ?_
    (fun _ _ => aemeasurable_const) ?_ (θt := fun _ _ _ => 0) (fun _ => measurable_const)
    (fun _ _ _ => mem_univ _) ?_ ?_ (sl := fun _ => 0) measurable_const ?_ ?_
  · intro ε hε
    simp [not_lt.2 hε.le]
  · intro ε hε
    simp [not_lt.2 hε.le]
  · intro K _ n ω w s
    simp [localize]
  · intro K _ ω' s
    rfl
  · intro K _
    rw [condWeakConvOuterProb_iff]
    intro ε hε
    simp [dBL, not_lt.2 hε.le]
  · intro ε hε
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
    symm
    refine measure_mono_null (fun p hp => ?_) measure_empty
    exfalso
    obtain ⟨θ, -, hθ⟩ := hp
    simp only [reshape, quadDrift, sub_zero, sub_self, hH, zero_add] at hθ
    have : 0 < ε / ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith [sq_nonneg θ]
  · intro ε hε
    refine ⟨0, Eventually.of_forall fun n => ?_⟩
    simp
  · refine Eventually.of_forall fun _ => ⟨?_, fun s hs => ?_⟩
    · exact (continuous_const.add (continuous_const.mul
        ((ContinuousLinearMap.mul ℝ ℝ).continuous₂.comp
          (continuous_id.prodMk continuous_id)))).upperSemicontinuous
    · simp only [hH, Pi.zero_apply, zero_add]
      have : 0 < s * s := mul_self_pos.2 hs
      linarith
  · intro ε hε
    exact ⟨{0}, isCompact_singleton, by simp⟩

end Example

end CubeRoot

end EmpiricalProcess
