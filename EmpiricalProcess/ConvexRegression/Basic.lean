/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.L2Aux
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kur, Gao, Guntuboyina and Sen (2024): suboptimality of convex least squares

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, and its Supplementary Material
(pages numbered 1–38; Appendix B, Section B.4, p. 15, completes the proof of Theorem 3.1;
Appendix C, from p. 23, proves Theorems 3.3–3.6).

## The paper's results

Data `Yᵢ = f₀(Xᵢ) + ξᵢ`, `ξᵢ` i.i.d. `N(0, σ²)` (display (1), p. 2791), with `f₀` convex on a
convex body `Ω ⊆ ℝᵈ` normalized by `r_d B_d ⊆ Ω ⊆ B_d` (display (3), p. 2792). The least squares
estimator over a class `𝓕` is any minimizer of `∑ (Yᵢ − f(Xᵢ))²` over `𝓕` (display (2)). The
classes (p. 2792) are `C(Ω)` (convex), `C^B(Ω)` (convex, bounded by `B`), `C_L(Ω)` (convex,
`L`-Lipschitz) and `C^B_L(Ω)` (both).

* **Random design** (`Xᵢ` i.i.d. uniform on `Ω`, loss `ℓ²_P(f, g) = ∫ (f − g)² dP`, display (4)).
  **Theorem 3.1** (p. 2800): for `d ≥ 5` the supremum risk of the LSE over `C^B_L(Ω)` (`B ≥ L`)
  and over `C_L(Ω)` is at least `c_d σ L n^{−2/d} (log n)^{−4(d+1)/d}` (display (19)); for a
  polytope `Ω` with a bounded number of facets the same holds for `C^B(Ω)` with `L` replaced by
  `B` (display (20)). The minimax rate over these classes is `n^{−4/(d+4)}` (Table 2, p. 2793:
  Proposition 2.1 of the paper for `C_L`, and Han and Wellner's Theorems 2.3–2.4 for `C^B` on
  polytopes). Since `2/d < 4/(d+4)` exactly when `d > 4`, the LSE is minimax suboptimal for
  `d ≥ 5`. The LSE lower bound is of order `n^{−2/d}` up to logarithms (p. 2800).
* **Fixed design** (`X₁, …, Xₙ` the points of a `δ`-grid in a polytope `Ω` of the form (14),
  loss `ℓ²_{Pₙ}`, display (8)). **Theorem 3.3** (p. 2800): upper bounds for the unrestricted
  convex LSE over `𝓕^𝔏(Ω)` (display (9)), of order `n^{−4/(d+4)}` for `d ≤ 3`, `n^{−1/2}` for
  `d = 4` and `n^{−2/d}` for `d ≥ 5`, up to logarithms (display (21)). **Theorem 3.4**
  (p. 2801): for `d ≥ 5` the matching lower bound over `C^L_L(Ω)` (display (22)). **Theorem 3.5**
  (p. 2801): adaptive upper bounds over the piecewise affine class `𝔆_{k,h}(Ω)` (display (23)).
* The proofs (Section 4, pp. 2802–2809) start from Chatterjee's characterization of the LSE
  risk on convex classes (Theorem 4.1, p. 2802) through `t_f(𝓕) = argmax_t H_f(t, 𝓕)`, with
  `H_f(t, 𝓕) = E sup_{g ∈ 𝓕, ℓ_{Pₙ}(f, g) ≤ t} ⟨ξ, g − f⟩ₙ − t²/2`, and then bound the
  localized Gaussian supremum by new bracketing (Theorem 4.5) and metric-entropy lower
  (Lemma 4.6) bounds plus Sudakov minoration.

## What is formalized

1. **Definitions.** Empirical quantities `empSq` (`ℓ²_{Pₙ}`, display (8)), `empNorm`, `empInner`
   (`n⁻¹ ∑ ξᵢ h(Xᵢ)`), `sumSq`; least squares estimators `IsLSE` (display (2)); the classes
   `convexClass` `C(Ω)`, `boundedConvexClass` `C^B(Ω)`, `lipschitzConvexClass` `C_L(Ω)`,
   `boundedLipschitzConvexClass` `C^B_L(Ω)`, `affineBallClass` `𝓕^𝔏(Ω)` (display (9)) and
   `piecewiseAffineClass` `𝔆_{k,h}(Ω)` (p. 2801); domains (`IsNormalizedBody` for (3),
   `IsPolytopeAtMost`, `IsSlabDomain` for (14)); the grid (`gridSet`, display (15)); the
   Gaussian noise law, `lossP` (display (4)), the random- and fixed-design risks, the minimax
   risk (p. 2793), and the localized supremum `localSup` (inside `H_f`, display (32)).
2. **Convexity of the classes**: `convex_convexClass`, `convex_boundedConvexClass`,
   `convex_lipschitzConvexClass`, `convex_boundedLipschitzConvexClass`. (Chatterjee's theorem
   needs a convex class, p. 2802.)
3. **The basic inequality** of least squares, `basic_inequality`:
   `ℓ²_{Pₙ}(f̂, f₀) ≤ 2 ⟨ξ, f̂ − f₀⟩ₙ` for any LSE over any class containing `f₀`.
4. **The deterministic step behind (28)**, `empNorm_le_of_forall_empInner_le`: if the class is
   star-shaped about `f₀` and `⟨ξ, g − f₀⟩ₙ ≤ t²/2` for every `g` in the class with
   `ℓ_{Pₙ}(g, f₀) ≤ t`, then `ℓ_{Pₙ}(f̂, f₀) ≤ t`. Its probabilistic form,
   `measure_lt_empNorm_le`: `P*(ℓ_{Pₙ}(f̂, f₀) > t) ≤ E* sup_t / (t²/2)`.
5. **A rate theorem by peeling** (van der Vaart and Wellner (2023), Theorem 3.4.1, p. 430, in
   the least squares setting of their §3.4.6, pp. 445–446, with `θₙ = θ_{n,0} = f₀`),
   `measure_two_pow_mul_lt_empNorm_le`: a non-asymptotic tail bound for `ℓ_{Pₙ}(f̂, f₀)/δ`
   from a modulus `φ` of the localized supremum, without any convexity.
6. **The main theorems as `Prop`s** (not asserted): `ExistsBoundedLSELowerBound` (display (20)),
   `ExistsLipschitzLSELowerBound` (display (19)), `RiskUpperBoundAffine`, `RiskLowerBoundAffine`,
   `RiskUpperBoundPiecewiseAffine`; and the outside minimax bound `MinimaxUpperBoundedPolytope`
   (Table 2, attributed by the paper to Han and Wellner).
7. **The suboptimality conclusion**, `lse_minimax_suboptimal`: assuming `ExistsBoundedLSELowerBound`
   and `MinimaxUpperBoundedPolytope`, for `d ≥ 5` the LSE supremum risk over `C^B(Ω)` eventually
   exceeds any fixed multiple of the minimax risk, uniformly over normalized polytopes. The rate
   comparison it rests on is `eventually_mul_rpow_mul_log_le_lowerRate`.

## Encodings and deviations (the library's own conventions)

* Functions on `Ω` are functions `E → ℝ` constrained only on `Ω`; values off `Ω` never enter the
  risks (the design points lie in `Ω`, almost surely in random design, and `lossP` integrates
  against the uniform law on `Ω`).
* `ℓ²_{Pₙ}` uses the factor `n⁻¹` (for `n = 0` every quantity is `0`). The localized supremum
  `localSup` is taken in `[0, ∞]` after `ENNReal.ofReal`; since `f₀` lies in the class the true
  supremum is `≥ 0`, so this changes nothing.
* Risks are iterated lower Lebesgue integrals (`lintegral`) in `[0, ∞]`. In random design every
  estimator is required to be jointly measurable in (design, responses, point)
  (`IsMeasurableEstimator`): the minimax infimum runs over measurable estimators (without this
  restriction the lower-integral minimax risk is `0`), and `IsLSESelection` includes
  measurability, so the random-design `Prop`s use the paper's expectations. The fixed-design
  `Prop`s (Theorems 3.3–3.5) do not depend on the measurability of the selection: there the
  fitted vector of the LSE over `C(Ω)` is unique (the projection of `Y` onto a closed convex set,
  continuous in `Y`), and the risks involve only the fitted vector.
* The LSE is in general not unique: every `Prop` is stated for every (measurable, in random
  design) selection `est` of an LSE, for every design and response. Existence of an LSE and of
  a selection over `C(Ω)`, `C^B(Ω)` and `C^B_L(Ω)` (convex `Ω` containing the design) is proved
  in `ConvexRegression/Existence.lean`. Jointly measurable selections over `C^B(Ω)` and
  `C^B_L(Ω)` for compact convex `Ω` (in particular normalized bodies), as `IsLSESelection`
  requires, are constructed in `ConvexRegression/MeasurableSelection.lean`, over `C_L(Ω)` (second
  conjunct of `ExistsLipschitzLSELowerBound`) in `ConvexRegression/LipschitzSelection.lean`, and
  over `C(Ω)` in `ConvexRegression/ConvexSelection.lean`.
* The uniform law on `Ω` is `volume[|Ω]` (Lebesgue measure conditioned on `Ω`); the noise law is
  the product of `N(0, σ²)` laws. The grid design "an enumeration of `S ∩ Ω`" is an injective
  `x : Fin n → ℝᵈ` with range `S ∩ Ω` (`IsGridDesign`).
* Constants "depending on `d` alone" may depend here also on the normalizing radius `r_d` of (3)
  and the bound on the number of facets or slabs, as the paper allows (pp. 2792, 2798–2800).
  The thresholds `N_{d,σ/B}`, `N_{d,σ/L}`, `N_{d,σ/𝔏}` are functions of the ratio. The
  standing assumption `δ ≤ κ_d` of Section 2.2 (p. 2799) is an existential `κ`.
* "Polytope whose number of facets is at most `m`" is an intersection of at most `m` closed
  half-spaces (`IsPolytopeAtMost`); for a convex body these notions agree.
* In `𝔆_{k,h}(Ω)` the sets `Ωᵢ` are taken inside `Ω` (the paper says "`k` convex subsets").

## What is not done

None of Theorems 3.1, 3.3–3.6, Propositions 2.1–2.3, Lemma 3.2, Chatterjee's Theorem 4.1 or
the entropy results (Theorem 4.5, Lemma 4.6, (46)) is proved in this file; the main theorems
are only stated here. Theorem 3.6 and Lemma 3.2 (the piecewise affine approximant `f̃ₖ`) are not
stated. Elsewhere in the library, the deterministic and Gaussian parts of Theorem 4.1 and the
risk bounds conditional on bounds on `G` are in `ConvexRegression/Chatterjee.lean` and
`ConvexRegression/Risk.lean`. The classical entropy input (Bronštein's bound for
`C^B_L(Ω)`, up to a logarithm), Dudley chaining for `G`, and the resulting unconditional
`n^{−2/d} √(log n)` upper bound for the fixed-design LSE over `C^B_L(Ω)` when `d ≥ 5` are in
`ConvexRegression/Entropy.lean` and `ConvexRegression/Chaining.lean`.
Theorem 4.5 (conditional on the Gao–Wellner bound) is in `ConvexRegression/Localized.lean`, and
Theorem 4.11 on a user-chosen interior core `⋃ S_i` (strictly inside the paper's `Ω₀` in
general; conditional on lattice-counting properties of the pieces) is in
`ConvexRegression/Discrete.lean`; Lemma 4.6 is not proved. Non-asymptotic
analogues with explicit constants (no `N_{d,σ/𝔏}` bookkeeping) of Theorems 3.3 and 3.5 (all `d`,
through Lemmas 4.7 and 4.8) and of the lower bound (25) of Theorem 3.6 are in
`ConvexRegression/Rates.lean`, conditional on (46), (48) and (50) as hypotheses on the true
function. Lemma 4.9 (the bound (50)), Lemma 4.10 and a tangent-plane form of Lemma 3.2 are
proved in `ConvexRegression/LowerBound.lean`, which gives non-asymptotic forms of the lower
bounds (25) and (22) given (48); the rate forms of (22) and of (24)–(25), given (48), are in
`ConvexRegression/LowerRate.lean` and `ConvexRegression/AdaptiveLowerRate.lean`.
-/

namespace EmpiricalProcess.ConvexRegression

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal

/-! ### Empirical quantities and least squares estimators -/

section LeastSquares

variable {𝒳 : Type*} {n : ℕ}

/-- The squared empirical distance `ℓ²_{Pₙ}(f, g) = n⁻¹ ∑ᵢ (f(xᵢ) − g(xᵢ))²` (display (8),
p. 2796). -/
noncomputable def empSq (x : Fin n → 𝒳) (f g : 𝒳 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (f (x i) - g (x i)) ^ 2

/-- The empirical distance `ℓ_{Pₙ}(f, g)`. -/
noncomputable def empNorm (x : Fin n → 𝒳) (f g : 𝒳 → ℝ) : ℝ := √(empSq x f g)

/-- The empirical inner product `⟨ξ, h⟩ₙ = n⁻¹ ∑ᵢ ξᵢ h(xᵢ)` (the process in `H_f`, p. 2802). -/
noncomputable def empInner (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (h : 𝒳 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ξ i * h (x i)

/-- The least squares criterion `∑ᵢ (Yᵢ − f(xᵢ))²` (display (2), p. 2791). -/
def sumSq (x : Fin n → 𝒳) (Y : Fin n → ℝ) (f : 𝒳 → ℝ) : ℝ := ∑ i, (Y i - f (x i)) ^ 2

/-- `f` is a least squares estimator over `F` for the data `(xᵢ, Yᵢ)` (display (2)). -/
def IsLSE (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (Y : Fin n → ℝ) (f : 𝒳 → ℝ) : Prop :=
  f ∈ F ∧ ∀ g ∈ F, sumSq x Y f ≤ sumSq x Y g

/-- The responses `Yᵢ = f(xᵢ) + ξᵢ` of model (1), p. 2791. -/
def response (x : Fin n → 𝒳) (f : 𝒳 → ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ := fun i => f (x i) + ξ i

theorem empSq_nonneg (x : Fin n → 𝒳) (f g : 𝒳 → ℝ) : 0 ≤ empSq x f g :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sq_empNorm (x : Fin n → 𝒳) (f g : 𝒳 → ℝ) : empNorm x f g ^ 2 = empSq x f g :=
  Real.sq_sqrt (empSq_nonneg x f g)

/-- **The basic inequality** of least squares: for any LSE `f̂` over a class containing `f₀`,
`ℓ²_{Pₙ}(f̂, f₀) ≤ 2 ⟨ξ, f̂ − f₀⟩ₙ` (van der Vaart and Wellner (2023), §3.4.6, p. 446: `f̂`
maximizes `2Pₙ(θ − θ₀)e − Pₙ(θ − θ₀)²`, which is `0` at `θ₀`). -/
theorem basic_inequality {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {ξ : Fin n → ℝ} {f₀ f : 𝒳 → ℝ}
    (hf : IsLSE F x (response x f₀ ξ) f) (h₀ : f₀ ∈ F) :
    empSq x f f₀ ≤ 2 * empInner x ξ (fun z => f z - f₀ z) := by
  have h := hf.2 f₀ h₀
  have e1 : sumSq x (response x f₀ ξ) f = ∑ i, ξ i ^ 2 - 2 * ∑ i, ξ i * (f (x i) - f₀ (x i)) +
      ∑ i, (f (x i) - f₀ (x i)) ^ 2 := by
    simp only [sumSq, response, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : sumSq x (response x f₀ ξ) f₀ = ∑ i, ξ i ^ 2 := by
    simp only [sumSq, response]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2] at h
  have key : ∑ i, (f (x i) - f₀ (x i)) ^ 2 ≤ 2 * ∑ i, ξ i * (f (x i) - f₀ (x i)) := by linarith
  have := mul_le_mul_of_nonneg_left key (inv_nonneg.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  simp only [empSq, empInner]
  linarith

theorem empSq_starComb {x : Fin n → 𝒳} {f₀ f : 𝒳 → ℝ} {a b : ℝ} (hab : a + b = 1) :
    empSq x (a • f₀ + b • f) f₀ = b ^ 2 * empSq x f f₀ := by
  obtain rfl : a = 1 - b := by linarith
  simp only [empSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem empInner_starComb {x : Fin n → 𝒳} {ξ : Fin n → ℝ} {f₀ f : 𝒳 → ℝ} {a b : ℝ}
    (hab : a + b = 1) :
    empInner x ξ (fun z => (a • f₀ + b • f) z - f₀ z) =
      b * empInner x ξ (fun z => f z - f₀ z) := by
  obtain rfl : a = 1 - b := by linarith
  simp only [empInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The deterministic core of the upper bound (28)** (p. 2803; the paper takes it from
Chatterjee's Theorem 4.1, where `H_f(t, 𝓕) ≤ 0` gives `t_f(𝓕) ≤ t`). Let `F` be star-shaped
about `f₀` (e.g. convex and containing `f₀`) and `f̂` an LSE over `F` for `Y = f₀(x) + ξ`. If
`⟨ξ, g − f₀⟩ₙ ≤ t²/2` for every `g ∈ F` with `ℓ_{Pₙ}(g, f₀) ≤ t`, then `ℓ_{Pₙ}(f̂, f₀) ≤ t`.
This pathwise form, with no expectation, is the library's own. -/
theorem empNorm_le_of_forall_empInner_le {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {ξ : Fin n → ℝ}
    {f₀ f : 𝒳 → ℝ} {t : ℝ} (hstar : StarConvex ℝ f₀ F) (hf : IsLSE F x (response x f₀ ξ) f)
    (ht : 0 < t)
    (hloc : ∀ g ∈ F, empNorm x g f₀ ≤ t → empInner x ξ (fun z => g z - f₀ z) ≤ t ^ 2 / 2) :
    empNorm x f f₀ ≤ t := by
  have h₀ : f₀ ∈ F := by
    simpa using hstar hf.1 zero_le_one le_rfl (add_zero (1 : ℝ))
  by_contra hlt
  push Not at hlt
  set r := empNorm x f f₀ with hr_def
  have hr : 0 < r := ht.trans hlt
  set b := t / r with hb_def
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := (div_le_one hr).2 hlt.le
  have hbr : b * r = t := div_mul_cancel₀ t hr.ne'
  have hg := hstar hf.1 (by linarith : (0 : ℝ) ≤ 1 - b) hb0 (by ring)
  have hnorm : empNorm x ((1 - b) • f₀ + b • f) f₀ = t := by
    rw [empNorm, empSq_starComb (by ring), ← sq_empNorm x f f₀, ← hr_def, ← mul_pow,
      Real.sqrt_sq (by positivity), hbr]
  have h1 := hloc _ hg hnorm.le
  rw [empInner_starComb (by ring)] at h1
  have hbasic := basic_inequality hf h₀
  rw [← sq_empNorm, ← hr_def] at hbasic
  have h2 : b * r ^ 2 ≤ t ^ 2 := by nlinarith
  have h3 : t * r ≤ t * t := by nlinarith
  have := le_of_mul_le_mul_left h3 ht
  linarith

/-- The localized supremum `sup {⟨ξ, g − f₀⟩ₙ : g ∈ F, ℓ_{Pₙ}(g, f₀) ≤ t}` in `[0, ∞]`, the
quantity inside the expectation `G_f(t, 𝓕)` of display (36) (p. 2804) and inside `H_f(t, 𝓕)`
of Theorem 4.1 (p. 2802). -/
noncomputable def localSup (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ) (ξ : Fin n → ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  ⨆ (g : 𝒳 → ℝ) (_ : g ∈ F) (_ : empNorm x g f₀ ≤ t),
    ENNReal.ofReal (empInner x ξ (fun z => g z - f₀ z))

theorem ofReal_empInner_le_localSup {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ g : 𝒳 → ℝ}
    {ξ : Fin n → ℝ} {t : ℝ} (hg : g ∈ F) (hgt : empNorm x g f₀ ≤ t) :
    ENNReal.ofReal (empInner x ξ (fun z => g z - f₀ z)) ≤ localSup F x f₀ ξ t :=
  le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hgt le_rfl))

variable {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω')

/-- **Markov form of the upper bound (28)** (cf. Theorem 4.1, p. 2802): for a class star-shaped
about `f₀`, `P*(ℓ_{Pₙ}(f̂, f₀) > t) ≤ E*[sup_{g ∈ F, ℓ_{Pₙ}(g, f₀) ≤ t} ⟨ξ, g − f₀⟩ₙ] / (t²/2)`.
The design `x` and the errors `ξ` are arbitrary maps on the sample space (random or fixed
design), and no distributional or measurability assumption is made: outer probability and
outer expectation (van der Vaart and Wellner (2023), §1.2). -/
theorem measure_lt_empNorm_le [IsFiniteMeasure μ] {F : Set (𝒳 → ℝ)} {f₀ : 𝒳 → ℝ}
    (x : Ω' → Fin n → 𝒳) (ξ : Ω' → Fin n → ℝ) (f : Ω' → 𝒳 → ℝ) (hstar : StarConvex ℝ f₀ F)
    (hlse : ∀ ω, IsLSE F (x ω) (response (x ω) f₀ (ξ ω)) (f ω)) {t : ℝ} (ht : 0 < t) :
    μ {ω | t < empNorm (x ω) (f ω) f₀} ≤
      outerLIntegral μ (fun ω => localSup F (x ω) f₀ (ξ ω) t) / ENNReal.ofReal (t ^ 2 / 2) := by
  refine (measure_mono fun ω hω => ?_).trans (measure_lt_le_outerLIntegral_div μ _
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top)
  show ENNReal.ofReal (t ^ 2 / 2) < localSup F (x ω) f₀ (ξ ω) t
  by_contra hle
  push Not at hle
  exact (not_le.2 hω) (empNorm_le_of_forall_empInner_le hstar (hlse ω) ht fun g hg hgt =>
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      ((ofReal_empInner_le_localSup hg hgt).trans hle))

/-- The arithmetic of the peeling sum: with `q = 2^{α−2}` and `J = M + 1 + k`,
`2^{Jα} δ² = 8 q^J (2^{M+k} δ)²/2`. -/
theorem peel_arith (α δ : ℝ) (M k : ℕ) :
    ((2 : ℝ) ^ (M + 1 + k)) ^ α * δ ^ 2 =
      8 * ((2 : ℝ) ^ (α - 2)) ^ (M + 1 + k) * ((2 ^ (M + k) * δ) ^ 2 / 2) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  rw [← Real.rpow_mul_natCast h2.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
  have hA : (2 : ℝ) ^ ((α - 2) * ((M + 1 + k : ℕ) : ℝ)) * (2 : ℝ) ^ ((2 * (M + 1 + k) : ℕ) : ℝ) =
      (2 : ℝ) ^ (((M + 1 + k : ℕ) : ℝ) * α) := by
    rw [← Real.rpow_add h2]
    congr 1
    push_cast
    ring
  have hB : (2 : ℝ) ^ ((2 * (M + 1 + k) : ℕ) : ℝ) = 8 * (2 ^ (M + k)) ^ 2 / 2 := by
    rw [Real.rpow_natCast]
    ring
  rw [← hA, hB]
  ring

/-- **A rate theorem by peeling** (van der Vaart and Wellner (2023), Theorem 3.4.1, p. 430, and
its proof, pp. 430–431, specialized as in §3.4.6, pp. 445–446, to least squares with
`θₙ = θ_{n,0} = f₀`, `dₙ = ℓ_{Pₙ}` and criterion `2⟨ξ, θ − f₀⟩ₙ − ℓ²_{Pₙ}(θ, f₀)`).
Suppose the localized supremum has outer mean at most `φ(s)` for `s ≥ δ`, that
`s ↦ φ(s)/s^α` at `s ≥ δ` is at most its value at `δ` for some `α < 2`, and that `φ(δ) ≤ δ²`.
Then for every `M`, `P*(ℓ_{Pₙ}(f̂, f₀) > 2^M δ) ≤ 8 q^{M+1}/(1 − q)` with `q = 2^{α−2} < 1`.

Deviations from the book: this is the non-asymptotic statement for one `n` (the book's `O*_P`
conclusion follows by letting `M → ∞`), the estimator is an exact LSE (the book allows a
`−O_P(δₙ²)` slack), the modulus bounds the supremum of `⟨ξ, g − f₀⟩ₙ` itself rather than its
absolute value, and the book's normalization `φₙ(δ) ≤ √n δ²` becomes `φ(δ) ≤ δ²` up to the
constant (the book's centered process is `2√n⟨ξ, ·⟩ₙ`, and `empInner` carries the factor `n⁻¹`).
Monotonicity of `φ` is not needed when `θₙ = θ_{n,0}`. No convexity of `F` is used. The design
`x(ω)` may be random: Theorem 3.4.1 permits this (`dₙ` may be stochastic), which goes beyond the
fixed design of §3.4.6. -/
theorem measure_two_pow_mul_lt_empNorm_le [IsFiniteMeasure μ] {F : Set (𝒳 → ℝ)} {f₀ : 𝒳 → ℝ}
    (x : Ω' → Fin n → 𝒳) (ξ : Ω' → Fin n → ℝ) (f : Ω' → 𝒳 → ℝ)
    (hlse : ∀ ω, IsLSE F (x ω) (response (x ω) f₀ (ξ ω)) (f ω)) (h₀ : f₀ ∈ F)
    {δ α : ℝ} {φ : ℝ → ℝ} (hδ : 0 < δ) (hα : α < 2)
    (hmod : ∀ s, δ ≤ s →
      outerLIntegral μ (fun ω => localSup F (x ω) f₀ (ξ ω) s) ≤ ENNReal.ofReal (φ s))
    (hφα : ∀ s, δ ≤ s → φ s / s ^ α ≤ φ δ / δ ^ α) (hφδ : φ δ ≤ δ ^ 2) (M : ℕ) :
    μ {ω | 2 ^ M * δ < empNorm (x ω) (f ω) f₀} ≤
      ENNReal.ofReal (8 * ((2 : ℝ) ^ (α - 2)) ^ (M + 1) / (1 - (2 : ℝ) ^ (α - 2))) := by
  set q : ℝ := (2 : ℝ) ^ (α - 2) with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set A : ℕ → Set Ω' := fun k => {ω | ENNReal.ofReal ((2 ^ (M + k) * δ) ^ 2 / 2) <
    localSup F (x ω) f₀ (ξ ω) (2 ^ (M + 1 + k) * δ)} with hA
  -- Step 1: the event is covered by the shells.
  have hcover : {ω | 2 ^ M * δ < empNorm (x ω) (f ω) f₀} ⊆ ⋃ k, A k := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    set r := empNorm (x ω) (f ω) f₀ with hr_def
    have hex : ∃ j : ℕ, r ≤ 2 ^ j * δ := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r / δ) (one_lt_two : (1 : ℝ) < 2)
      exact ⟨j, ((div_lt_iff₀ hδ).1 hj).le⟩
    classical
    have hj : r ≤ 2 ^ Nat.find hex * δ := Nat.find_spec hex
    have hmin : ∀ i < Nat.find hex, ¬ r ≤ 2 ^ i * δ := fun i hi => Nat.find_min hex hi
    have hMj : M < Nat.find hex := by
      by_contra h
      push Not at h
      have : (2 : ℝ) ^ Nat.find hex ≤ 2 ^ M := pow_le_pow_right₀ one_le_two h
      have : (2 : ℝ) ^ Nat.find hex * δ ≤ 2 ^ M * δ := mul_le_mul_of_nonneg_right this hδ.le
      linarith
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = M + 1 + k := ⟨Nat.find hex - (M + 1), by omega⟩
    have hlow : 2 ^ (M + k) * δ < r := not_le.1 (hmin (M + k) (by omega))
    refine mem_iUnion.2 ⟨k, ?_⟩
    show ENNReal.ofReal ((2 ^ (M + k) * δ) ^ 2 / 2) <
      localSup F (x ω) f₀ (ξ ω) (2 ^ (M + 1 + k) * δ)
    have hb := basic_inequality (hlse ω) h₀
    rw [← sq_empNorm, ← hr_def] at hb
    have hpos : 0 ≤ 2 ^ (M + k) * δ := by positivity
    calc ENNReal.ofReal ((2 ^ (M + k) * δ) ^ 2 / 2) < ENNReal.ofReal (r ^ 2 / 2) := by
          refine (ENNReal.ofReal_lt_ofReal_iff
            (div_pos (pow_pos (hpos.trans_lt hlow) 2) two_pos)).2 ?_
          have := pow_lt_pow_left₀ hlow hpos two_ne_zero
          linarith
      _ ≤ ENNReal.ofReal (empInner (x ω) (ξ ω) (fun z => f ω z - f₀ z)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ localSup F (x ω) f₀ (ξ ω) (2 ^ (M + 1 + k) * δ) :=
          ofReal_empInner_le_localSup (hlse ω).1 (by rw [← hk]; exact hj)
  -- Step 2: each shell has outer probability at most `8 q^{M+1+k}`.
  have hshell : ∀ k, μ (A k) ≤ ENNReal.ofReal (8 * q ^ (M + 1 + k)) := by
    intro k
    have ha : 0 < (2 ^ (M + k) * δ) ^ 2 / 2 := by positivity
    have hs : δ ≤ 2 ^ (M + 1 + k) * δ :=
      le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)
    have hφs : φ (2 ^ (M + 1 + k) * δ) ≤ ((2 : ℝ) ^ (M + 1 + k)) ^ α * δ ^ 2 := by
      have h1 := hφα _ hs
      have hpos : 0 < (2 ^ (M + 1 + k) * δ) ^ α := by positivity
      rw [div_le_iff₀ hpos, Real.mul_rpow (by positivity) hδ.le] at h1
      have hδα : 0 < δ ^ α := by positivity
      have h2 : φ δ / δ ^ α * (((2 : ℝ) ^ (M + 1 + k)) ^ α * δ ^ α) =
          ((2 : ℝ) ^ (M + 1 + k)) ^ α * φ δ := by
        field_simp
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hφδ (by positivity))
    calc μ (A k) ≤ outerLIntegral μ (fun ω => localSup F (x ω) f₀ (ξ ω) (2 ^ (M + 1 + k) * δ))
          / ENNReal.ofReal ((2 ^ (M + k) * δ) ^ 2 / 2) :=
          measure_lt_le_outerLIntegral_div μ _ (ENNReal.ofReal_pos.2 ha).ne'
            ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (φ (2 ^ (M + 1 + k) * δ)) /
          ENNReal.ofReal ((2 ^ (M + k) * δ) ^ 2 / 2) := by gcongr; exact hmod _ hs
      _ = ENNReal.ofReal (φ (2 ^ (M + 1 + k) * δ) / ((2 ^ (M + k) * δ) ^ 2 / 2)) :=
          (ENNReal.ofReal_div_of_pos ha).symm
      _ ≤ ENNReal.ofReal (8 * q ^ (M + 1 + k)) := by
          refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ ha).2 ?_)
          rw [hq_def, ← peel_arith]
          exact hφs
  -- Step 3: sum the geometric series.
  have hfun : (fun k : ℕ => 8 * q ^ (M + 1 + k)) = fun k : ℕ => 8 * q ^ (M + 1) * q ^ k :=
    funext fun k => by rw [pow_add]; ring
  have hsum : Summable fun k : ℕ => 8 * q ^ (M + 1 + k) := by
    rw [hfun]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  calc μ {ω | 2 ^ M * δ < empNorm (x ω) (f ω) f₀} ≤ μ (⋃ k, A k) := measure_mono hcover
    _ ≤ ∑' k, μ (A k) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (8 * q ^ (M + 1 + k)) := tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' k, 8 * q ^ (M + 1 + k)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum).symm
    _ = ENNReal.ofReal (8 * q ^ (M + 1) / (1 - q)) := by
        congr 1
        rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

end LeastSquares

/-! ### Function classes and their convexity -/

section Classes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `C(Ω)`: the convex functions on `Ω` (p. 2792). -/
def convexClass (Ω : Set E) : Set (E → ℝ) := {f | ConvexOn ℝ Ω f}

/-- `C^B(Ω)`: the convex functions on `Ω` bounded by `B` in absolute value (p. 2792). -/
def boundedConvexClass (Ω : Set E) (B : ℝ) : Set (E → ℝ) :=
  {f | ConvexOn ℝ Ω f ∧ ∀ z ∈ Ω, |f z| ≤ B}

/-- `C_L(Ω)`: the convex functions on `Ω` that are `L`-Lipschitz on `Ω` (p. 2792). -/
def lipschitzConvexClass (Ω : Set E) (L : ℝ) : Set (E → ℝ) :=
  {f | ConvexOn ℝ Ω f ∧ ∀ y ∈ Ω, ∀ z ∈ Ω, |f y - f z| ≤ L * dist y z}

/-- `C^B_L(Ω)`: convex, bounded by `B` and `L`-Lipschitz on `Ω` (p. 2792). -/
def boundedLipschitzConvexClass (Ω : Set E) (B L : ℝ) : Set (E → ℝ) :=
  boundedConvexClass Ω B ∩ lipschitzConvexClass Ω L

theorem convex_convexClass (Ω : Set E) : Convex ℝ (convexClass Ω) := by
  intro f hf g hg a b ha hb _
  exact (hf.smul ha).add (hg.smul hb)

theorem convex_boundedConvexClass (Ω : Set E) (B : ℝ) : Convex ℝ (boundedConvexClass Ω B) := by
  intro f hf g hg a b ha hb hab
  refine ⟨(hf.1.smul ha).add (hg.1.smul hb), fun z hz => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * f z + b * g z| ≤ |a * f z| + |b * g z| := abs_add_le _ _
    _ = a * |f z| + b * |g z| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * B + b * B := by gcongr <;> [exact hf.2 z hz; exact hg.2 z hz]
    _ = B := by rw [← add_mul, hab, one_mul]

theorem convex_lipschitzConvexClass (Ω : Set E) (L : ℝ) :
    Convex ℝ (lipschitzConvexClass Ω L) := by
  intro f hf g hg a b ha hb hab
  refine ⟨(hf.1.smul ha).add (hg.1.smul hb), fun y hy z hz => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * f y + b * g y - (a * f z + b * g z)| = |a * (f y - f z) + b * (g y - g z)| := by
        ring_nf
    _ ≤ |a * (f y - f z)| + |b * (g y - g z)| := abs_add_le _ _
    _ = a * |f y - f z| + b * |g y - g z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (L * dist y z) + b * (L * dist y z) := by
        gcongr <;> [exact hf.2 y hy z hz; exact hg.2 y hy z hz]
    _ = L * dist y z := by rw [← add_mul, hab, one_mul]

theorem convex_boundedLipschitzConvexClass (Ω : Set E) (B L : ℝ) :
    Convex ℝ (boundedLipschitzConvexClass Ω B L) :=
  (convex_boundedConvexClass Ω B).inter (convex_lipschitzConvexClass Ω L)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Instance of `empNorm_le_of_forall_empInner_le` for a convex class: a convex class containing
`f₀` is star-shaped about `f₀`. -/
theorem starConvex_of_convex {F : Set (E → ℝ)} {f₀ : E → ℝ} (hF : Convex ℝ F) (h₀ : f₀ ∈ F) :
    StarConvex ℝ f₀ F :=
  hF.starConvex h₀

end Classes

/-! ### The paper's setting -/

section Setting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Ω` is a convex body normalized as in display (3), p. 2792: closed and convex with
`r B_d ⊆ Ω ⊆ B_d` (`B_d` the closed unit ball). -/
def IsNormalizedBody (r : ℝ) (Ω : Set E) : Prop :=
  Convex ℝ Ω ∧ IsClosed Ω ∧ Metric.closedBall 0 r ⊆ Ω ∧ Ω ⊆ Metric.closedBall 0 1

/-- `Ω` is an intersection of at most `m` closed half-spaces (a polytope with at most `m`
facets, Theorem 3.1, p. 2800). -/
def IsPolytopeAtMost (m : ℕ) (Ω : Set E) : Prop :=
  ∃ m' ≤ m, ∃ (a : Fin m' → E) (c : Fin m' → ℝ), Ω = {z | ∀ i, inner ℝ (a i) z ≤ c i}

/-- `Ω` is an intersection of `F` slabs `{aᵢ ≤ vᵢᵀ z ≤ bᵢ}` with unit vectors `vᵢ`
(display (14), p. 2798). -/
def IsSlabDomain (F : ℕ) (Ω : Set E) : Prop :=
  ∃ (v : Fin F → E) (a b : Fin F → ℝ), (∀ i, ‖v i‖ = 1) ∧
    Ω = {z | ∀ i, a i ≤ inner ℝ (v i) z ∧ inner ℝ (v i) z ≤ b i}

/-- `A` is an intersection of at most `h` slabs (the class `𝔆_{k,h}(Ω)`, p. 2801). -/
def IsSlabSetAtMost (h : ℕ) (A : Set E) : Prop := ∃ m ≤ h, IsSlabDomain m A

/-- `inf_{g affine} ℓ_{Pₙ}(f, g)` (display (9), p. 2796). -/
noncomputable def affineDist {n : ℕ} (x : Fin n → E) (f : E → ℝ) : ℝ :=
  ⨅ (a : E) (c : ℝ), empNorm x f (fun z => inner ℝ a z + c)

/-- `𝓕^𝔏(Ω)`: convex functions within `ℓ_{Pₙ}`-distance `𝔏` of the affine functions
(display (9), p. 2796). -/
def affineBallClass (Ω : Set E) {n : ℕ} (x : Fin n → E) (𝔏 : ℝ) : Set (E → ℝ) :=
  {f | ConvexOn ℝ Ω f ∧ affineDist x f ≤ 𝔏}

/-- The regular `δ`-grid `S = {(k₁δ, …, k_dδ) : kᵢ ∈ ℤ}` (display (15), p. 2798). -/
def gridSet (d : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, ∃ k : ℤ, z i = k * δ}

/-- `x₁, …, xₙ` is an enumeration of `S ∩ Ω` (Section 2.2, p. 2798). -/
def IsGridDesign {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  Function.Injective x ∧ range x = gridSet d δ ∩ Ω

/-- `𝔆_{k,h}(Ω)` (p. 2801): convex `f` with convex `Ω₁, …, Ω_k ⊆ Ω`, each an intersection of at
most `h` slabs, `f` affine on each, and `Ωᵢ ∩ S` disjoint with union `Ω ∩ S`. -/
def piecewiseAffineClass {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (k h : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ConvexOn ℝ Ω f ∧ ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin d)),
    (∀ i, Convex ℝ (A i) ∧ A i ⊆ Ω ∧ IsSlabSetAtMost h (A i) ∧
      ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ), ∀ z ∈ A i, f z = inner ℝ a z + c) ∧
    Pairwise (fun i j => Disjoint (A i ∩ gridSet d δ) (A j ∩ gridSet d δ)) ∧
    ⋃ i, (A i ∩ gridSet d δ) = Ω ∩ gridSet d δ}

/-- The law of `(ξ₁, …, ξₙ)`, i.i.d. `N(0, σ²)` (display (1), p. 2791). -/
noncomputable def noiseLaw (n : ℕ) (σ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 (Real.toNNReal (σ ^ 2))

variable [MeasurableSpace E]

/-- The loss `ℓ²_P(f, g) = ∫ (f − g)² dP` (display (4), p. 2792), in `[0, ∞]`. -/
noncomputable def lossP (P : Measure E) (f g : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((f z - g z) ^ 2) ∂P

/-- The random-design risk `E_f ℓ²_P(f̂ₙ, f)` with `X₁, …, Xₙ` i.i.d. `P` and Gaussian errors
(p. 2793), for an estimator `est` given as a map from design and responses to functions. -/
noncomputable def randomDesignRisk {n : ℕ} (P : Measure E) (σ : ℝ)
    (est : (Fin n → E) → (Fin n → ℝ) → E → ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ ξ, lossP P (est x (response x f ξ)) f ∂noiseLaw n σ ∂Measure.pi fun _ => P

/-- A random-design estimator is jointly measurable in (design, responses, point). -/
def IsMeasurableEstimator {n : ℕ} (est : (Fin n → E) → (Fin n → ℝ) → E → ℝ) : Prop :=
  Measurable fun p : (Fin n → E) × (Fin n → ℝ) × E => est p.1 p.2.1 p.2.2

/-- `est` is a measurable selection of a least squares estimator over `F`, for every design and
response. -/
def IsLSESelection {n : ℕ} (F : Set (E → ℝ)) (est : (Fin n → E) → (Fin n → ℝ) → E → ℝ) :
    Prop :=
  IsMeasurableEstimator est ∧ ∀ x Y, IsLSE F x Y (est x Y)

/-- The minimax risk `R^random_n(𝓕) = inf_{f̆} sup_{f ∈ 𝓕} E_f ℓ²_P(f̆ₙ, f)` (p. 2793). The
infimum is over measurable estimators; without this restriction the lower-integral minimax risk
is `0`. -/
noncomputable def minimaxRiskRandom (P : Measure E) (σ : ℝ) (F : Set (E → ℝ)) (n : ℕ) :
    ℝ≥0∞ :=
  ⨅ (est : (Fin n → E) → (Fin n → ℝ) → E → ℝ) (_ : IsMeasurableEstimator est),
    ⨆ f ∈ F, randomDesignRisk P σ est f

/-- The fixed-design risk `E_f ℓ²_{Pₙ}(f̂ₙ, f)` (displays (10), (11), p. 2796). -/
noncomputable def fixedDesignRisk {n : ℕ} (x : Fin n → E) (σ : ℝ) (est : (Fin n → ℝ) → E → ℝ)
    (f : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (empSq x (est (response x f ξ)) f) ∂noiseLaw n σ

end Setting

/-! ### The main theorems, stated as `Prop`s -/

/-- The LSE rate `n^{−2/d} (log n)^{−4(d+1)/d}` of Theorems 3.1 and 3.4. -/
noncomputable def lowerRate (d n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(2 / d : ℝ)) * Real.log n ^ (-(4 * (d + 1) / d : ℝ))

/-- **Theorem 3.1, display (20)** (p. 2800), as a statement. For `d ≥ 5` and a polytope `Ω` with
a bounded number of facets satisfying (3), every LSE over `C^B(Ω)` in random design has
`sup_{f ∈ C^B(Ω)} E_f ℓ²_P(f̂ₙ, f) ≥ c_d σ B n^{−2/d} (log n)^{−4(d+1)/d}` for
`n ≥ N_{d,σ/B}`. Proved in the Supplement, Section B.4, p. 15. Not proved here. -/
def ExistsBoundedLSELowerBound : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ r : ℝ, 0 < r → ∀ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℝ → ℕ,
    ∀ σ B : ℝ, 0 < σ → 0 < B → ∀ n : ℕ, N (σ / B) ≤ n →
    ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsPolytopeAtMost m Ω →
    ∀ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLSESelection (boundedConvexClass Ω B) est →
      ENNReal.ofReal (c * σ * B * lowerRate d n) ≤
        ⨆ f ∈ boundedConvexClass Ω B, randomDesignRisk (volume[|Ω]) σ est f

/-- **Theorem 3.1, display (19)** (p. 2800), as a statement: for `d ≥ 5`, any convex body `Ω`
satisfying (3), and `F = C^B_L(Ω)` with `B ≥ L` or `F = C_L(Ω)`, every LSE over `F` has
`sup_{f ∈ F} E_f ℓ²_P(f̂ₙ(F), f) ≥ c_d σ L n^{−2/d} (log n)^{−4(d+1)/d}` for `n ≥ N_{d,σ/L}`.
Not proved here. -/
def ExistsLipschitzLSELowerBound : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ ∃ N : ℝ → ℕ,
    ∀ σ L : ℝ, 0 < σ → 0 < L → ∀ n : ℕ, N (σ / L) ≤ n →
    ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω →
    (∀ B : ℝ, L ≤ B →
      ∀ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLSESelection (boundedLipschitzConvexClass Ω B L) est →
      ENNReal.ofReal (c * σ * L * lowerRate d n) ≤
        ⨆ f ∈ boundedLipschitzConvexClass Ω B L, randomDesignRisk (volume[|Ω]) σ est f) ∧
    (∀ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLSESelection (lipschitzConvexClass Ω L) est →
      ENNReal.ofReal (c * σ * L * lowerRate d n) ≤
        ⨆ f ∈ lipschitzConvexClass Ω L, randomDesignRisk (volume[|Ω]) σ est f)

/-- The right side of display (21) (Theorem 3.3, p. 2800), with `F` the number of slabs. -/
noncomputable def affineRiskRate (d : ℕ) (C 𝔏 σ : ℝ) (n F : ℕ) : ℝ :=
  if d ≤ 3 then
    C * 𝔏 ^ (2 * d / (4 + d) : ℝ) * (σ ^ 2 / n * Real.log n ^ F) ^ (4 / (d + 4) : ℝ)
  else if d = 4 then C * σ * 𝔏 / √n * Real.log n ^ (1 + F / 2 : ℝ)
  else C * σ * 𝔏 * (Real.log n ^ F / n) ^ (2 / d : ℝ)

/-- **Theorem 3.3** (p. 2800), as a statement: for a polytope `Ω` of the form (14) with `F`
slabs satisfying (3) and the grid design of Section 2.2, every unrestricted convex LSE has
`sup_{f ∈ 𝓕^𝔏(Ω)} E_f ℓ²_{Pₙ}(f̂ₙ(C(Ω)), f) ≤` display (21) for `n ≥ N_{d,σ/𝔏}`. Proved in the
Supplement, Section C.1, p. 24. Not proved here. -/
def RiskUpperBoundAffine : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ, 0 < r → ∀ Fmax : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧
    ∃ N : ℝ → ℕ, ∀ 𝔏 σ : ℝ, 0 < 𝔏 → 0 < σ → ∀ F : ℕ, 1 ≤ F → F ≤ Fmax →
    ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsSlabDomain F Ω →
    ∀ δ : ℝ, 0 < δ → δ ≤ κ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      IsGridDesign Ω δ x → N (σ / 𝔏) ≤ n →
    ∀ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ Y, IsLSE (convexClass Ω) x Y (est Y)) →
      ⨆ f ∈ affineBallClass Ω x 𝔏, fixedDesignRisk x σ est f ≤
        ENNReal.ofReal (affineRiskRate d C 𝔏 σ n F)

/-- **Theorem 3.4** (p. 2801), as a statement: for `d ≥ 5`, in the fixed-design setting of
Theorem 3.3, every unrestricted convex LSE has
`sup_{f ∈ C^L_L(Ω)} E_f ℓ²_{Pₙ}(f̂ₙ(C(Ω)), f) ≥ c_d σ L n^{−2/d} (log n)^{−4(d+1)/d}` for
`n ≥ C_{d,σ/L}`. Proved in the Supplement, Section C.3, p. 26. Not proved here. -/
def RiskLowerBoundAffine : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ r : ℝ, 0 < r → ∀ Fmax : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧
    ∃ N : ℝ → ℕ, ∀ L σ : ℝ, 0 < L → 0 < σ → ∀ F : ℕ, 1 ≤ F → F ≤ Fmax →
    ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsSlabDomain F Ω →
    ∀ δ : ℝ, 0 < δ → δ ≤ κ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      IsGridDesign Ω δ x → N (σ / L) ≤ n →
    ∀ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ Y, IsLSE (convexClass Ω) x Y (est Y)) →
      ENNReal.ofReal (c * σ * L * lowerRate d n) ≤
        ⨆ f ∈ boundedLipschitzConvexClass Ω L L, fixedDesignRisk x σ est f

/-- The right side of display (23) (Theorem 3.5, p. 2801). -/
noncomputable def piecewiseAffineRiskRate (d : ℕ) (C σ : ℝ) (k h n : ℕ) : ℝ :=
  if d ≤ 3 then C * σ ^ 2 * (k / n) * Real.log n ^ h
  else if d = 4 then C * σ ^ 2 * (k / n) * Real.log n ^ (h + 2)
  else C * σ ^ 2 * (k * Real.log n ^ h / n) ^ (4 / d : ℝ)

/-- **Theorem 3.5** (p. 2801), as a statement: in the fixed-design setting of Theorem 3.3, for
all `k, h ≥ 1` every unrestricted convex LSE has
`sup_{f ∈ 𝔆_{k,h}(Ω)} E_f ℓ²_{Pₙ}(f̂ₙ(C(Ω)), f) ≤` display (23). Proved in the Supplement,
Section C.2, p. 26. Not proved here. -/
def RiskUpperBoundPiecewiseAffine : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ, 0 < r → ∀ Fmax : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ k h : ℕ, 1 ≤ k → 1 ≤ h → ∀ σ : ℝ, 0 < σ → ∀ F : ℕ, 1 ≤ F → F ≤ Fmax →
    ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsSlabDomain F Ω →
    ∀ δ : ℝ, 0 < δ → δ ≤ κ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      IsGridDesign Ω δ x →
    ∀ est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ Y, IsLSE (convexClass Ω) x Y (est Y)) →
      ⨆ f ∈ piecewiseAffineClass Ω δ k h, fixedDesignRisk x σ est f ≤
        ENNReal.ofReal (piecewiseAffineRiskRate d C σ k h n)

/-- **The minimax upper bound over `C^B(Ω)` for polytopal `Ω`** (Table 2, p. 2793; the paper
attributes it to Han and Wellner, Theorems 2.3 and 2.4, and to the entropy rate of Table 3 via
(5)). An outside result, stated here in a weak form (constants may depend on `σ` and `B`, and a
logarithmic factor `(log n)^p` is allowed). Uniformity over `Ω` follows the paper's convention
on constants (p. 2798) and has not been checked in Han and Wellner. Not proved here. -/
def MinimaxUpperBoundedPolytope : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ, 0 < r → ∀ m : ℕ, ∀ σ B : ℝ, 0 < σ → 0 < B →
    ∃ C p : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsPolytopeAtMost m Ω →
      minimaxRiskRandom (volume[|Ω]) σ (boundedConvexClass Ω B) n ≤
        ENNReal.ofReal (C * ((n : ℝ) ^ (-(4 / (d + 4) : ℝ)) * Real.log n ^ p))

/-! ### The suboptimality conclusion -/

/-- **The rate comparison** (p. 2795): for `d ≥ 5`, `n^{−4/(d+4)} (log n)^p` is eventually below
`K⁻¹ n^{−2/d} (log n)^{−4(d+1)/d}` for every `K` and `p`, because `2/d < 4/(d+4)` when
`d > 4`. -/
theorem eventually_mul_rpow_mul_log_le_lowerRate {d : ℕ} (hd : 5 ≤ d) (K p : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ) ^ (-(4 / (d + 4) : ℝ)) * Real.log n ^ p) ≤ lowerRate d n := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  set a : ℝ := 4 / (d + 4) with ha
  set b : ℝ := 2 / d with hb
  set c : ℝ := 4 * (d + 1) / d with hc
  set ε : ℝ := a - b with hε
  have hεpos : 0 < ε := by
    rw [hε, ha, hb, div_sub_div _ _ (by positivity) (by positivity)]
    apply div_pos _ (by positivity)
    nlinarith
  set K' : ℝ := |K| + 1 with hK'
  have hK'pos : 0 < K' := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop (p + c) hεpos).bound (inv_pos.2 hK'pos)
  have hreal : ∀ᶠ m : ℝ in atTop,
      K * (m ^ (-a) * Real.log m ^ p) ≤ m ^ (-b) * Real.log m ^ (-c) := by
    filter_upwards [hlo, eventually_gt_atTop (1 : ℝ)] with m hm hm1
    have hm0 : 0 < m := one_pos.trans hm1
    have hL : 0 < Real.log m := Real.log_pos hm1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hm
    have h1 : K' * Real.log m ^ (p + c) ≤ m ^ ε := by
      have := mul_le_mul_of_nonneg_left hm hK'pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK'pos.ne', one_mul] at this
    have h2 : K' * Real.log m ^ (p + c) * (m ^ (-a) * Real.log m ^ (-c)) ≤
        m ^ ε * (m ^ (-a) * Real.log m ^ (-c)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have e1 : K' * Real.log m ^ (p + c) * (m ^ (-a) * Real.log m ^ (-c)) =
        K' * (m ^ (-a) * Real.log m ^ p) := by
      rw [Real.rpow_add hL]
      have : Real.log m ^ c * Real.log m ^ (-c) = 1 := by
        rw [← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero]
      calc K' * (Real.log m ^ p * Real.log m ^ c) * (m ^ (-a) * Real.log m ^ (-c))
          = K' * (m ^ (-a) * Real.log m ^ p) * (Real.log m ^ c * Real.log m ^ (-c)) := by ring
        _ = K' * (m ^ (-a) * Real.log m ^ p) := by rw [this, mul_one]
    have e2 : m ^ ε * (m ^ (-a) * Real.log m ^ (-c)) = m ^ (-b) * Real.log m ^ (-c) := by
      rw [← mul_assoc, ← Real.rpow_add hm0]
      congr 2
      rw [hε]; ring
    rw [e1, e2] at h2
    have hK : K ≤ K' := by rw [hK']; linarith [le_abs_self K]
    exact (mul_le_mul_of_nonneg_right hK (by positivity)).trans h2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hreal] with n hn
  simpa [lowerRate, ha, hb, hc] using hn

/-- **Minimax suboptimality of the bounded convex LSE for `d ≥ 5`** (Theorem 3.1 with Table 2,
p. 2795), conditional on the statements `ExistsBoundedLSELowerBound` and
`MinimaxUpperBoundedPolytope`: for every finite `K`, eventually in `n`, uniformly over normalized
polytopes `Ω` with at most `m` facets and over LSE selections, the supremum risk of the LSE over
`C^B(Ω)` is at least `K` times the minimax risk. -/
theorem lse_minimax_suboptimal (h31 : ExistsBoundedLSELowerBound)
    (hmm : MinimaxUpperBoundedPolytope)
    {d : ℕ} (hd : 5 ≤ d) {r : ℝ} (hr : 0 < r) (m : ℕ) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsNormalizedBody r Ω → IsPolytopeAtMost m Ω →
    ∀ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLSESelection (boundedConvexClass Ω B) est →
      K * minimaxRiskRandom (volume[|Ω]) σ (boundedConvexClass Ω B) n ≤
        ⨆ f ∈ boundedConvexClass Ω B, randomDesignRisk (volume[|Ω]) σ est f := by
  obtain ⟨c, hc, N₁, h1⟩ := h31 d hd r hr m
  obtain ⟨C, p, N₂, h2⟩ := hmm d (by omega) r hr m σ B hσ hB
  have hcσB : 0 < c * σ * B := by positivity
  obtain ⟨N₃, h3⟩ := eventually_atTop.1
    (eventually_mul_rpow_mul_log_le_lowerRate hd (K.toReal * C / (c * σ * B)) p)
  refine ⟨max (N₁ (σ / B)) (max N₂ N₃), fun n hn Ω hΩ hpoly est hest => ?_⟩
  have hn1 : N₁ (σ / B) ≤ n := le_of_max_le_left hn
  have hn2 : N₂ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn3 : N₃ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  refine le_trans ?_ (h1 σ B hσ hB n hn1 Ω hΩ hpoly est hest)
  have hb := h3 n hn3
  set u : ℝ := (n : ℝ) ^ (-(4 / (d + 4) : ℝ)) * Real.log n ^ p
  have hkey : K.toReal * (C * u) ≤ c * σ * B * lowerRate d n := by
    have := mul_le_mul_of_nonneg_left hb hcσB.le
    rw [← mul_assoc, mul_div_cancel₀ _ hcσB.ne'] at this
    linarith
  calc K * minimaxRiskRandom (volume[|Ω]) σ (boundedConvexClass Ω B) n
      ≤ K * ENNReal.ofReal (C * u) := by gcongr; exact h2 n hn2 Ω hΩ hpoly
    _ = ENNReal.ofReal (K.toReal) * ENNReal.ofReal (C * u) := by rw [ENNReal.ofReal_toReal hK]
    _ = ENNReal.ofReal (K.toReal * (C * u)) := (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
    _ ≤ ENNReal.ofReal (c * σ * B * lowerRate d n) := ENNReal.ofReal_le_ofReal hkey

end EmpiricalProcess.ConvexRegression
