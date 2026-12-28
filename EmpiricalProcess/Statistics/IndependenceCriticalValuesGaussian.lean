/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.IndependenceBootstrapZ
import EmpiricalProcess.Statistics.GaussianUpperQuantile

/-!
# Critical values of the bootstrap test of independence without a crossing hypothesis

van der Vaart and Wellner (2023), §3.9, p. 516: "the upper `α`-quantiles `ĉₙ` of its
(conditional) distribution satisfy `ĉₙ → inf {t > 0 : P(‖Z_{P×Q}‖_{𝓕×𝓖} > t) ≤ α}` a.s." and
the test rejecting for `Kₙ > ĉₙ` "is asymptotically of level `α`". In
`EmpiricalProcess.Statistics.IndependenceBootstrapZ` these statements take the strict crossing
of the limit law of the norm at `c` (`IsStrictUpperQuantile`) and, for the exact level, the
absence of an atom at `c` as hypotheses. Here both are derived from Corollary A.2.10 (p. 610)
for a tight limit with centered normal marginals, which is the case of `Z_{P×Q}`
(`ae_weakConv_indepBootZ` constructs a tight limit whose marginals are centered normal, stated
there through integrals of bounded continuous functions; `map_coordVec_eq_of_integral_eq`
converts that form into the equality of image measures used here).

## Main results

* `ae_tendsto_indepBootCritVal_of_isTight`: `ĉₙ → c` almost surely, with
  `c = upperQuantile (ν ∘ ‖·‖⁻¹) α` the book's limit, for every `α ∈ (0, 1)`.
* `tendsto_measure_lt_indepBootCritVal_of_isTight`: `P*(Kₙ > ĉₙ) → α` when the limit is not
  degenerate (`ν ≠ δ₀`).

## Relation to the book

The book's limit is `inf {t > 0 : …}`; the library's `upperQuantile` takes the infimum over all
real `t`, which is the same for `α ∈ (0, 1)` because the norm is nonnegative and the crossing is
strict (`CriticalValues`, docstring of `upperQuantile`). The other hypotheses are those of
`ae_tendsto_indepBootCritVal` and `tendsto_measure_lt_indepBootCritVal`, which are stated with
the conditional convergence `hZ` of the bootstrap process as input; `hZ` is the conclusion of
`ae_weakConv_indepBootZ` (Theorem 3.9.3). Non-vacuity of the crossing step:
`isStrictUpperQuantile_upperQuantile_map_norm_linfUnit`. No example of the full theorems of this
file is given: it would need a tight, non-degenerate limit together with the measurability
hypothesis `hĉm` and the convergence `hZn` of the test statistics for one concrete class.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

variable {𝒳 𝒴 T : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {H : Measure (𝒳 × 𝒴)}
  [IsProbabilityMeasure H] {Zb : (ℕ → 𝒳 × 𝒴) → ∀ n, (Fin n → 𝒳 × 𝒴) → LInf T}
  {ν : Measure (LInf T)} [IsProbabilityMeasure ν] {α : ℝ}

/-- **Marginals from integrals of bounded continuous functions**: if
`∫ φ(z(c₁), …, z(c_k)) dν(z) = ∫ φ dN(0, S)` for every bounded continuous `φ`, then the image of
`ν` under `z ↦ (z(c₁), …, z(c_k))` is `N(0, S)`. This turns the form of the marginals in
`ae_weakConv_indepBootZ` into the hypothesis `hνm` of this file. -/
theorem map_coordVec_eq_of_integral_eq {k : ℕ} {c : Fin k → T}
    {S : Matrix (Fin k) (Fin k) ℝ}
    (h : ∀ φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ,
      ∫ w, φ (coordVec c w) ∂ν = ∫ v, φ v ∂(multivariateGaussian 0 S)) :
    ν.map (coordVec c) = multivariateGaussian 0 S := by
  have : IsProbabilityMeasure (ν.map (coordVec c)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_coordVec c).aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_map (continuous_coordVec c).aemeasurable φ.continuous.aestronglyMeasurable]
  exact h φ

/-- **Convergence of the bootstrap critical values of the test of independence, with no
crossing hypothesis** (van der Vaart and Wellner (2023), p. 516): if `Ẑₙ ⇝ ν` given almost every
data sequence (Theorem 3.9.3, `ae_weakConv_indepBootZ`), `ν` is tight with centered
multivariate normal marginals, and `α ∈ (0, 1)`, then `ĉₙ → upperQuantile (ν ∘ ‖·‖⁻¹) α`
given almost every data sequence. The strict crossing required by
`ae_tendsto_indepBootCritVal` is Corollary A.2.10
(`isStrictUpperQuantile_upperQuantile_map_norm_of_isTight`). -/
theorem ae_tendsto_indepBootCritVal_of_isTight
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S)
    (hZ : ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
      (Zb z) atTop ν)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ z ∂canonLaw H, Tendsto (fun n => indepBootCritVal Zb α n z) atTop
      (𝓝 (upperQuantile (ν.map (‖·‖)) α)) :=
  ae_tendsto_indepBootCritVal hZ
    (isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν hνm hα0 hα1)

/-- **Exact asymptotic level `α` of the bootstrap test of independence, with no crossing or atom
hypothesis** (van der Vaart and Wellner (2023), p. 516): under the hypotheses of
`tendsto_measure_lt_indepBootCritVal` with its crossing and atom conditions removed, `ν` tight
with centered normal marginals and not degenerate (`ν ≠ δ₀`), and `α ∈ (0, 1)`, the test
statistics `Kₙ = ‖Zₙ‖` satisfy `P*(Kₙ > ĉₙ) → α`. Corollary A.2.10 gives the strict crossing at
`upperQuantile (ν ∘ ‖·‖⁻¹) α` and the absence of atoms. -/
theorem tendsto_measure_lt_indepBootCritVal_of_isTight
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ k (c : Fin k → T), ∃ S : Matrix (Fin k) (Fin k) ℝ,
      ν.map (coordVec c) = multivariateGaussian 0 S)
    (hne : ν ≠ Measure.dirac 0)
    (hZ : ∀ᵐ z ∂canonLaw H, WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
      (Zb z) atTop ν)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hĉm : ∀ n, AEStronglyMeasurable (indepBootCritVal Zb α n) (canonLaw H))
    {Zn : ℕ → (ℕ → 𝒳 × 𝒴) → LInf T} {ν₀ : Measure (LInf T)} [IsProbabilityMeasure ν₀]
    (htν₀ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν₀ K)
    (hmarg : ∀ k (c : Fin k → T) (φ : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
      ∫ w, φ (coordVec c w) ∂ν₀ = ∫ w, φ (coordVec c w) ∂ν)
    (hZn : WeakConv (fun _ : ℕ => canonLaw H) Zn atTop ν₀) :
    Tendsto (fun n => canonLaw H {z | indepBootCritVal Zb α n z < ‖Zn n z‖}) atTop
      (𝓝 (ENNReal.ofReal α)) :=
  tendsto_measure_lt_indepBootCritVal htν hZ
    (isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htν hνm hα0 hα1)
    (measure_singleton_map_norm_eq_zero_of_isTight htν hνm hne _) hĉm htν₀ hmarg hZn

end EmpiricalProcess
