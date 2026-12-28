/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimators
import EmpiricalProcess.Bracketing.Maximal
import EmpiricalProcess.ConvexRegression.Basic
import EmpiricalProcess.Statistics.MaximumLikelihood.Counterexample
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sieved and penalized M-estimators: rates of convergence

van der Vaart and Wellner (2023), §3.4 "Sieved and Penalized M-Estimators" (pp. 428–474):
§3.4.1 "Sieved Maximum Contrast Estimators" (pp. 429–432), §3.4.2 "Continuity Modulus"
(pp. 432–434), §3.4.3 "Penalized Maximum Contrast Estimators" (pp. 434–438), and the
least-squares sections §3.4.6 "Least-Squares Regression with Fixed Design" (pp. 445–449) and
§3.4.7 "Least-Squares Regression with Random Design" (pp. 449–450). §3.4.4 (maximum
likelihood) is `EmpiricalProcess/Statistics/MaximumLikelihood/`. This file continues the rate
theory of `EmpiricalProcess/Statistics/MEstimators.lean` (Theorem 3.2.5).

## Main results (from most to least general)

* `measure_penalized_le`: **Theorem 3.4.6 for one `n`**, an explicit non-asymptotic tail bound
  (peeling over the shells `rⁱδ ≤ (d² + λ̂²J²)^{1/2} < r^{i+1}δ`).
* `penalized_rate`: **Theorem 3.4.6** (p. 434).
* `penalized_rate_of_centered`: **Addendum 3.4.7** (p. 434).
* `boundedOuterProb_sieve_rate`: **Theorem 3.4.1** (p. 430), proved through Addendum 3.4.7.
* `boundedOuterProb_sieve_rate_of_shift`: **Addendum 3.4.3** (p. 432).
* `boundedOuterProb_sieve_rate_bracketing`: §3.4.2 (pp. 432–433), Theorem 3.4.1 with the
  modulus discharged by the package's Theorem 2.14.18′ (bracketing in the Bernstein "norm"); the
  book's `≲` are the constants `K_B` (Bernstein norm vs. `dₙ`) and `C₀` (rate condition
  `J̃_[](δₙ, 𝓜ₙ,δ) ≤ C₀ √n δₙ²`, p. 433).
* `boundedOuterProb_leastSquares`: least squares (§§3.4.6–3.4.7) with arbitrary (possibly
  random) design and errors, via Theorem 3.4.1; `boundedOuterProb_leastSquares_fixedDesign`:
  the fixed-design case of §3.4.6 (only the multiplier modulus is needed).
* Non-vacuity: `sieve_rate_nonvacuous`, `penalized_rate_nonvacuous`,
  `sieve_rate_of_shift_nonvacuous`, `sieve_rate_bracketing_nonvacuous` (a nondegenerate
  two-point model with a random empirical maximizer), `leastSquares_nonvacuous`.

## Generality relative to the book

* Everything may be random: the centring `M̄ₙ`, the discrepancy `dₙ`, the penalty `Jₙ`, the
  smoothing parameter `λ̂ₙ`; the sieve `Sₙ` is an arbitrary subset of an arbitrary index type;
  `θ̂ₙ` is an arbitrary (nonmeasurable) map; outer probabilities and outer expectations
  throughout; the measures are only finite.
* The modulus enters only at radii `δ > δₙ` (the book: `δ > δ̄ₙ`), only through the scaling
  bound `φₙ(tδₙ) ≤ t^α φₙ(δₙ)`, `t > 1` (implied by the book's "`φₙ(δ)/δ^α` decreasing",
  `le_rpow_mul_of_antitone`); `φₙ` need not be increasing; the suprema are over `dₙ < δ`
  (smaller than the book's `dₙ ≤ δ`). The drift is required as `M̄ₙ(θ) − M̄ₙ(θₙ,₀) ≤ −dₙ²(θ)` on
  `{dₙ > δ̄ₙ}`, which the book's `sup_{δ/2 < dₙ ≤ δ} (M̄ₙ(θ) − M̄ₙ(θₙ,₀)) ≤ −δ²` implies. All
  asymptotic hypotheses are required only for large `n`; the normalizer `sₙ` (`√n` in the book)
  is arbitrary.
* Theorem 3.4.6: `λₙ ≥ 0` (the book: `> 0`); the conclusion is stated jointly for
  `max(dₙ(θ̂ₙ), λ̂ₙJₙ(θ̂ₙ))`, which for `λ̂ₙ ≥ λₙ > 0` is the book's two `O*_P` statements.
  Addendum 3.4.7: the book's hypothesis `dₙ(θₙ, θₙ,₀) < δₙ` follows from the other ones and is
  dropped; the events `Eₙ` are kept.
* The bracketing corollary needs no separate maximal-inequality hypothesis: the scaling bound
  for `φₙ(δ) = 80 ψₙ(δ)(1 + ψₙ(δ)/((K_B δ)²√n))` is derived from `ψₙ(tδₙ) ≤ t^β ψₙ(δₙ)`, `β < 2`
  (cf. the footnote ‡ on p. 433).
* Least squares: no assumption on the errors is used in the deduction; the design may be random
  and the loss `Lₙ` arbitrary with `Lₙ(θ₀) = 0`; `θₙ ∈ Sₙ` need only approximate `θ₀`.

## Encodings and constants (the library's own)

* `O_P(δₙ²)` near-maximization: `(slack/δₙ²)⁺ = O*_P(1)` (`BoundedOuterProb`), as in
  `MEstimators.lean`. `J(θ) < δ/λ` is `λ J(θ) < δ`. The penalty enters as `λ̂² J²`.
* The book's `≲` are explicit constants: in `measure_penalized_le`, the base `r > 1` and `a > 0`
  with `c + a ≤ r⁻²` and the tail `(4C/a) q^{M+1}/(1 − q)`, `q = r^α/r²`; in the asymptotic
  theorems `r = √(2/(1 + c))`, `a = (1 − c)/2` (`exists_base`); the modulus factor `2` in
  `shiftModSup_zero_le_two_mul`; the constant `80` of the package's Theorem 2.14.18′ and
  `C = 80 C₀ (1 + C₀)` in the bracketing corollary; `C ↦ 3C` in the least-squares theorem.
* `shiftModSup` (Theorem 3.4.6, Addendum 3.4.3) and `penLocSup` (Theorem 3.4.1, Addendum 3.4.7)
  are the moduli; `multSup` and `devSup` are the two parts of the least-squares modulus.

## Simplifications in the book's proofs, and terms not displayed

* Theorem 3.4.1's proof assumes, as a simplification ("for simplicity"), that the `O_P(δₙ²)`
  slack is bounded with probability one; here it is handled (Theorem 3.4.6's proof, with
  `K + 1 ≤ (a/4) r^{2M}`).
* §3.4.7 (p. 450) displays only the multiplier part `sup |n^{-1/2} ∑ (θ − θ₀)(Xᵢ)eᵢ|` of the
  modulus. The centered random-design criterion also contains `𝔾ₙ(θ − θ₀)²`; it is not
  displayed in the book and is of the same order by the same bracketing argument
  (`|(θ − θ₀)²| ≤ 2M|θ − θ₀|` for classes bounded by `M`). `boundedOuterProb_leastSquares`
  takes both parts as hypotheses; with the random centring `Lₙ = ℙₙ(θ − θ₀)²` the deviation
  part vanishes (`devSup = 0`) and the rate is in `L₂(ℙₙ)`.

## Not formalized

* (3.4.2) as a separate statement (it is Theorem 3.4.1 with `δₙ² := δₙ² + M̄ₙ(θₙ,₀) − M̄ₙ(θₙ)`,
  provided the scaling bound holds at that radius); the moment version (Problem 3.4.1); the
  version with probability bounds instead of expectations (p. 432).
* §3.4.2: the uniform-entropy form of (3.4.4) and the shifted bracketing integral via
  Lemma 2.14.19 (the bracketing form, Theorem 2.14.18′, is used).
* §3.4.3.1 (the smoothing-parameter discussion) beyond the covering-number identity for
  homogeneous penalties (`PenalizedSmoothingParameter.lean`). §3.4.3.2 and Lemma 3.4.8
  (posterior modes for Gaussian priors) are in `GaussianPosteriorMode.lean`, with the Gaussian
  facts (decentering inequalities (3.4.9), compactness of the RKHS ball) as a hypothesis.
* §3.4.6: the concrete maximal inequalities (Corollary 2.2.9 for sub-Gaussian errors,
  Theorem 2.2.4 for sub-exponential errors, symmetrization under uniform entropy), Example 3.4.18
  and the finite-dimensional sieves of Examples 3.4.19–3.4.20 (their `δ√Nₙ` modulus bound).
  §3.4.7: the Bernstein-norm and bracket computations for the products `(θ − θ₀)e` (p. 450),
  and the bracketing bound for the deviation term above. These enter
  `boundedOuterProb_leastSquares` as the modulus hypotheses.
-/

namespace EmpiricalProcess.SievedMEstimators

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MEstimators (BoundedOuterProb)

variable {Θ : Type*}

/-! ### Moduli -/

/-- The shifted one-sided modulus of Theorem 3.4.6 (p. 434):
`sup {s (W(θ) − W(θ₁) − c δ²) : θ ∈ S, d θ < δ, λ J θ < δ}⁺` in `[0, ∞]`, with `W = Mₙ − M̄ₙ`,
`θ₁ = θₙ`, `s = √n` in the book and `λ J θ < δ` the book's `J(θ) < δ/λ` (for `λ > 0`; for
`λ ≤ 0` no penalty restriction). The book takes `d θ ≤ δ`; the strict inequality gives a
smaller set, hence a weaker hypothesis. -/
noncomputable def shiftModSup (S : Set Θ) (d J : Θ → ℝ) (lam c s : ℝ) (W : Θ → ℝ) (θ1 : Θ)
    (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (θ : Θ) (_ : θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ), ENNReal.ofReal (s * (W θ - W θ1 - c * δ ^ 2))

/-- The two-sided modulus centered at `θ₀ = θₙ,₀` of Theorem 3.4.1 (p. 430) and Addendum 3.4.7
(p. 434): `sup {|W(θ) − W(θ₀)| : θ ∈ S, d θ < δ, λ J θ < δ}` in `[0, ∞]`. With `λ = 0` the
penalty restriction is void (Theorem 3.4.1). -/
noncomputable def penLocSup (S : Set Θ) (d J : Θ → ℝ) (lam : ℝ) (W : Θ → ℝ) (θ0 : Θ)
    (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (θ : Θ) (_ : θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ), ENNReal.ofReal |W θ - W θ0|

theorem ofReal_le_shiftModSup {S : Set Θ} {d J : Θ → ℝ} {lam c s : ℝ} {W : Θ → ℝ}
    {θ1 θ : Θ} {δ : ℝ} (h : θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ) :
    ENNReal.ofReal (s * (W θ - W θ1 - c * δ ^ 2)) ≤ shiftModSup S d J lam c s W θ1 δ :=
  le_iSup₂_of_le (f := fun θ (_ : θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ) =>
    ENNReal.ofReal (s * (W θ - W θ1 - c * δ ^ 2))) θ h le_rfl

theorem ofReal_le_penLocSup {S : Set Θ} {d J : Θ → ℝ} {lam : ℝ} {W : Θ → ℝ}
    {θ0 θ : Θ} {δ : ℝ} (h : θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ) :
    ENNReal.ofReal |W θ - W θ0| ≤ penLocSup S d J lam W θ0 δ :=
  le_iSup₂_of_le (f := fun θ (_ : θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ) =>
    ENNReal.ofReal |W θ - W θ0|) θ h le_rfl

/-- Recentring (the footnote ♭ on p. 436 and the proof of Addendum 3.4.7): if `θ₁` itself is
eligible at radius `δ`, the unshifted one-sided modulus at `θ₁` is at most twice the
two-sided modulus at `θ₀`. -/
theorem shiftModSup_zero_le_two_mul {S : Set Θ} {d J : Θ → ℝ} {lam s : ℝ} (hs : 0 ≤ s)
    {W : Θ → ℝ} {θ0 θ1 : Θ} {δ : ℝ} (h1 : θ1 ∈ S ∧ d θ1 < δ ∧ lam * J θ1 < δ) :
    shiftModSup S d J lam 0 s W θ1 δ ≤
      2 * (ENNReal.ofReal s * penLocSup S d J lam W θ0 δ) := by
  refine iSup₂_le fun θ hθ => ?_
  have e1 := ofReal_le_penLocSup (W := W) (θ0 := θ0) hθ
  have e2 := ofReal_le_penLocSup (W := W) (θ0 := θ0) h1
  have key : s * (W θ - W θ1 - 0 * δ ^ 2) ≤ s * |W θ - W θ0| + s * |W θ1 - W θ0| := by
    rw [zero_mul, sub_zero, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hs
    have := le_abs_self (W θ - W θ0)
    have := neg_abs_le (W θ1 - W θ0)
    linarith
  calc ENNReal.ofReal (s * (W θ - W θ1 - 0 * δ ^ 2))
      ≤ ENNReal.ofReal (s * |W θ - W θ0| + s * |W θ1 - W θ0|) := ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal s * ENNReal.ofReal |W θ - W θ0| +
          ENNReal.ofReal s * ENNReal.ofReal |W θ1 - W θ0| := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hs,
          ENNReal.ofReal_mul hs]
    _ ≤ ENNReal.ofReal s * penLocSup S d J lam W θ0 δ +
          ENNReal.ofReal s * penLocSup S d J lam W θ0 δ := by gcongr
    _ = 2 * (ENNReal.ofReal s * penLocSup S d J lam W θ0 δ) := by rw [two_mul]

/-! ### The peeling bound for one `n` -/

/-- Locating the shell: if `R² δ² < x` with `R = r^M`, `r > 1`, there is `i ≥ M` with
`(r^i)² δ² ≤ x < (r^{i+1})² δ²`. -/
theorem exists_sq_shell {r δ x : ℝ} (hr : 1 < r) (hδ : 0 < δ) (M : ℕ)
    (hx : (r ^ M) ^ 2 * δ ^ 2 < x) :
    ∃ i : ℕ, M ≤ i ∧ (r ^ i) ^ 2 * δ ^ 2 ≤ x ∧ x < (r ^ (i + 1)) ^ 2 * δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hex : ∃ j : ℕ, x < (r ^ j) ^ 2 * δ ^ 2 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (x / δ ^ 2) (one_lt_pow₀ hr two_ne_zero)
    refine ⟨j, ?_⟩
    rw [← pow_mul, mul_comm j 2, pow_mul]
    rwa [div_lt_iff₀ hδ2] at hj
  classical
  set j := Nat.find hex with hj_def
  have hjspec : x < (r ^ j) ^ 2 * δ ^ 2 := Nat.find_spec hex
  have hMj : M < j := by
    by_contra h
    push Not at h
    have : (r ^ j) ^ 2 ≤ (r ^ M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hr.le h) 2
    nlinarith
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine ⟨i, by omega, ?_, hi ▸ hjspec⟩
  exact not_lt.1 (Nat.find_min hex (by omega : i < j))

/-- The deterministic core of the proof of Theorem 3.4.6 (p. 435) at one sample point: on the
shell `(rⁱ)² δ² ≤ ρ² < (r^{i+1})² δ²`, `ρ² = d² + (λ̂ J(θ̂))²`, with
`ρ² > R² max(δ², (λ̂ J(θ₁))²)`, `R = r^M`, `M ≤ i`, the increment of the centered criterion
exceeds the shift by `(a/2) (r^{i+1})² δ²`. -/
theorem shell_increment {Wh W1 Mh M1 Mbh Mb0 Mb1 dd lJh lJ1 δ K c a r : ℝ} {M i : ℕ}
    (hr : 1 < r) (hδ : 0 < δ) (ha : 0 < a) (hca : c + a ≤ 1 / r ^ 2)
    (hMr : 1 / (r ^ 2 * (r ^ M) ^ 2) ≤ a / 4) (hK : K + 1 ≤ a / 4 * (r ^ M) ^ 2) (hMi : M ≤ i)
    (hW : Wh - W1 = (Mh - M1) - (Mbh - Mb1))
    (hslack : (M1 - lJ1 ^ 2) - (Mh - lJh ^ 2) ≤ K * δ ^ 2)
    (hdrift : Mbh - Mb0 ≤ -dd ^ 2) (hdisc : Mb0 - Mb1 ≤ δ ^ 2)
    (hR : (r ^ M) ^ 2 * max (δ ^ 2) (lJ1 ^ 2) < dd ^ 2 + lJh ^ 2)
    (hlow : (r ^ i) ^ 2 * δ ^ 2 ≤ dd ^ 2 + lJh ^ 2) :
    a / 2 * ((r ^ (i + 1)) ^ 2 * δ ^ 2) ≤ Wh - W1 - c * ((r ^ (i + 1)) ^ 2 * δ ^ 2) := by
  set X := dd ^ 2 + lJh ^ 2 with hX
  set R2 := (r ^ M) ^ 2 with hR2
  set u := (r ^ (i + 1)) ^ 2 with hu
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hR2pos : 1 ≤ R2 := one_le_pow₀ (one_le_pow₀ hr.le)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hRi : R2 ≤ (r ^ i) ^ 2 := pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ hr.le hMi) 2
  have hui : u = r ^ 2 * (r ^ i) ^ 2 := by rw [hu, pow_succ]; ring
  have hRu : R2 ≤ u := by
    rw [hui]; nlinarith [one_le_pow₀ (n := 2) hr.le]
  -- `λ̂² J(θ₁)² ≤ X / R²`
  have hT : lJ1 ^ 2 * R2 ≤ X := by
    have : R2 * lJ1 ^ 2 ≤ R2 * max (δ ^ 2) (lJ1 ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    linarith
  -- `X (1 − 1/R²) ≥ A (1 − 1/R²)`, `A = (rⁱ)² δ²`
  set A := (r ^ i) ^ 2 * δ ^ 2 with hA
  have hXT : A - A / R2 ≤ X - lJ1 ^ 2 := by
    have h1 : lJ1 ^ 2 ≤ X / R2 := by rw [le_div_iff₀ (by positivity)]; exact hT
    have h2 : A - A / R2 ≤ X - X / R2 := by
      have : A - A / R2 = A * (1 - 1 / R2) := by ring
      have h' : X - X / R2 = X * (1 - 1 / R2) := by ring
      rw [this, h']
      refine mul_le_mul_of_nonneg_right hlow ?_
      rw [sub_nonneg, div_le_one (by positivity)]; exact hR2pos
    linarith
  -- `A / R² ≤ (a/4) u δ²`
  have hAR : A / R2 ≤ a / 4 * (u * δ ^ 2) := by
    have : A / R2 = 1 / (r ^ 2 * R2) * (u * δ ^ 2) := by
      rw [hA, hui]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hMr (by positivity)
  -- `A ≥ (c + a) u δ²`
  have hAc : (c + a) * (u * δ ^ 2) ≤ A := by
    have : A = 1 / r ^ 2 * (u * δ ^ 2) := by rw [hA, hui]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hca (by positivity)
  -- `(K + 1) δ² ≤ (a/4) u δ²`
  have hKu : (K + 1) * δ ^ 2 ≤ a / 4 * (u * δ ^ 2) := by
    have : (K + 1) ≤ a / 4 * u := hK.trans (mul_le_mul_of_nonneg_left hRu (by positivity))
    nlinarith
  nlinarith

/-- `(rᵏ)^α = (r^α)ᵏ` for `r ≥ 0`. -/
theorem pow_rpow_eq {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (α : ℝ) : (r ^ k) ^ α = (r ^ α) ^ k := by
  rw [← Real.rpow_natCast_mul hr, mul_comm, Real.rpow_mul_natCast hr]

/-- **Theorem 3.4.6 for one `n`, non-asymptotic form** (proof on pp. 434–435). Let `Mₙ, M̄ₙ` be
arbitrary (also random) criteria on `Θ`, `W = Mₙ − M̄ₙ`, `S` a sieve, `θ̂ ∈ S` an arbitrary map,
`θ₀, θ₁ ∈ Θ`, `d` and `J ≥ 0` arbitrary (random) discrepancy and penalty, `λ ∈ ℝ`, `λ̂` random,
`E` an event, `r > 1`, `a > 0` with `c + a ≤ r⁻²`, and `M` with `r⁻²R⁻² ≤ a/4`,
`K + 1 ≤ (a/4)R²`, `R = r^M`. If `M̄(θ) − M̄(θ₀) ≤ −d²(θ)` on `S ∩ {d > δ̄}`,
`M̄(θ₀) − M̄(θ₁) ≤ δ²`, and for every `t > 1` the shifted modulus satisfies
`E* 1_E sup … ≤ C t^α s δ²` at radius `tδ`, then
`P*(λ ≤ λ̂, δ̄ < d(θ̂), R² max(δ², (λ̂J(θ₁))²) < d²(θ̂) + (λ̂J(θ̂))²)` is at most
`P*(slack > Kδ²) + P*(Eᶜ) + (4C/a) q^{M+1}/(1 − q)`, `q = r^α/r² < 1`, where the slack is
`(Mₙ(θ₁) − λ̂²J²(θ₁)) − (Mₙ(θ̂) − λ̂²J²(θ̂))`.

The constants `4/a`, the base `r` and the event form are the library's own. -/
theorem measure_penalized_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (S : Set Θ) (θ0 θ1 : Θ) (θh : Ω → Θ) (hθh : ∀ ω, θh ω ∈ S)
    (Mn Mbar d J : Ω → Θ → ℝ) (hJ : ∀ ω θ, 0 ≤ J ω θ) (lam : ℝ) (lamh : Ω → ℝ) (E : Set Ω)
    {δbar δ s c r a α C K : ℝ} (M : ℕ) (hδ : 0 < δ) (hs : 0 < s) (hr : 1 < r) (ha : 0 < a)
    (hca : c + a ≤ 1 / r ^ 2) (hα : α < 2) (hC : 0 ≤ C)
    (hMr : 1 / (r ^ 2 * (r ^ M) ^ 2) ≤ a / 4) (hK : K + 1 ≤ a / 4 * (r ^ M) ^ 2)
    (hdrift : ∀ ω, ∀ θ ∈ S, δbar < d ω θ → Mbar ω θ - Mbar ω θ0 ≤ -d ω θ ^ 2)
    (hdisc : ∀ ω, Mbar ω θ0 - Mbar ω θ1 ≤ δ ^ 2)
    (hmod : ∀ t, 1 < t → outerLIntegral μ (E.indicator fun ω => shiftModSup S (d ω) (J ω) lam c s
      (fun θ => Mn ω θ - Mbar ω θ) θ1 (t * δ)) ≤ ENNReal.ofReal (C * t ^ α * s * δ ^ 2)) :
    μ {ω | lam ≤ lamh ω ∧ δbar < d ω (θh ω) ∧ (r ^ M) ^ 2 * max (δ ^ 2) ((lamh ω * J ω θ1) ^ 2) <
        d ω (θh ω) ^ 2 + (lamh ω * J ω (θh ω)) ^ 2} ≤
      μ {ω | K * δ ^ 2 < (Mn ω θ1 - lamh ω ^ 2 * J ω θ1 ^ 2) -
          (Mn ω (θh ω) - lamh ω ^ 2 * J ω (θh ω) ^ 2)} + μ Eᶜ +
        ENNReal.ofReal (4 * C / a * ((r ^ α / r ^ 2) ^ (M + 1) / (1 - r ^ α / r ^ 2))) := by
  have hr0 : 0 < r := by linarith
  set q : ℝ := r ^ α / r ^ 2 with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq_def, div_lt_one (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num; linarith)
  set W : Ω → Θ → ℝ := fun ω θ => Mn ω θ - Mbar ω θ with hW
  set Z : ℕ → Ω → ℝ≥0∞ := fun i => E.indicator fun ω =>
    shiftModSup S (d ω) (J ω) lam c s (W ω) θ1 (r ^ (i + 1) * δ) with hZ
  set th : ℕ → ℝ := fun i => s * (a / 4) * ((r ^ (i + 1)) ^ 2 * δ ^ 2) with hth
  have hthpos : ∀ i, 0 < th i := fun i => by simp only [hth]; positivity
  set A : ℕ → Set Ω := fun i => {ω | ENNReal.ofReal (th i) < Z i ω} with hA
  set B := {ω | lam ≤ lamh ω ∧ δbar < d ω (θh ω) ∧ (r ^ M) ^ 2 * max (δ ^ 2)
    ((lamh ω * J ω θ1) ^ 2) < d ω (θh ω) ^ 2 + (lamh ω * J ω (θh ω)) ^ 2}
  set Sl := {ω | K * δ ^ 2 < (Mn ω θ1 - lamh ω ^ 2 * J ω θ1 ^ 2) -
    (Mn ω (θh ω) - lamh ω ^ 2 * J ω (θh ω) ^ 2)}
  have hcover : B ⊆ (Sl ∪ Eᶜ) ∪ ⋃ i', A (M + i') := by
    rintro ω ⟨hlam, hdb, hR⟩
    by_cases h1 : ω ∈ Sl
    · exact Or.inl (Or.inl h1)
    by_cases h2 : ω ∈ Eᶜ
    · exact Or.inl (Or.inr h2)
    right
    have hE : ω ∈ E := not_not.1 h2
    have hsl : (Mn ω θ1 - (lamh ω * J ω θ1) ^ 2) - (Mn ω (θh ω) - (lamh ω * J ω (θh ω)) ^ 2)
        ≤ K * δ ^ 2 := by
      have : ¬ (K * δ ^ 2 < _) := h1
      rw [mul_pow, mul_pow]; exact not_lt.1 this
    have hδR : (r ^ M) ^ 2 * δ ^ 2 < d ω (θh ω) ^ 2 + (lamh ω * J ω (θh ω)) ^ 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hR
    obtain ⟨i, hMi, hlow, hup⟩ := exists_sq_shell hr hδ M hδR
    have hinc := shell_increment (Wh := W ω (θh ω)) (W1 := W ω θ1) (Mbh := Mbar ω (θh ω))
      (Mb0 := Mbar ω θ0) (Mb1 := Mbar ω θ1) hr hδ ha hca hMr hK hMi (by simp only [hW]; ring)
      hsl (hdrift ω _ (hθh ω) hdb) (hdisc ω) hR hlow
    obtain ⟨i', rfl⟩ : ∃ i', i = M + i' := ⟨i - M, by omega⟩
    refine mem_iUnion.2 ⟨i', ?_⟩
    have hpos : 0 < r ^ (M + i' + 1) * δ := by positivity
    have hsq : (r ^ (M + i' + 1) * δ) ^ 2 = (r ^ (M + i' + 1)) ^ 2 * δ ^ 2 := mul_pow _ _ _
    have helig : θh ω ∈ S ∧ d ω (θh ω) < r ^ (M + i' + 1) * δ ∧
        lam * J ω (θh ω) < r ^ (M + i' + 1) * δ := by
      refine ⟨hθh ω, ?_, ?_⟩
      · refine lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq ?_ hpos.le)
        rw [hsq]; nlinarith [sq_nonneg (lamh ω * J ω (θh ω))]
      · have h3 : lam * J ω (θh ω) ≤ lamh ω * J ω (θh ω) :=
          mul_le_mul_of_nonneg_right hlam (hJ ω _)
        refine lt_of_le_of_lt (h3.trans (le_abs_self _)) (abs_lt_of_sq_lt_sq ?_ hpos.le)
        rw [hsq]; nlinarith [sq_nonneg (d ω (θh ω))]
    show ENNReal.ofReal (th (M + i')) < Z (M + i') ω
    simp only [hZ, Set.indicator_of_mem hE]
    refine lt_of_lt_of_le ?_ (ofReal_le_shiftModSup helig)
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hthpos _).le]
    rw [hsq]
    have hu : 0 < (r ^ (M + i' + 1)) ^ 2 * δ ^ 2 := by positivity
    simp only [hth]
    have : s * (a / 2 * ((r ^ (M + i' + 1)) ^ 2 * δ ^ 2)) ≤
        s * (W ω (θh ω) - W ω θ1 - c * ((r ^ (M + i' + 1)) ^ 2 * δ ^ 2)) :=
      mul_le_mul_of_nonneg_left hinc hs.le
    nlinarith [mul_pos hs (mul_pos ha hu)]
  have hshell : ∀ i, μ (A i) ≤ ENNReal.ofReal (4 * C / a * q ^ (i + 1)) := by
    intro i
    have h1 : 1 < r ^ (i + 1) := one_lt_pow₀ hr (Nat.succ_ne_zero i)
    calc μ (A i) ≤ outerLIntegral μ (Z i) / ENNReal.ofReal (th i) :=
          measure_lt_le_outerLIntegral_div μ _ (ENNReal.ofReal_pos.2 (hthpos i)).ne'
            ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * (r ^ (i + 1)) ^ α * s * δ ^ 2) / ENNReal.ofReal (th i) := by
          gcongr; exact hmod _ h1
      _ = ENNReal.ofReal (C * (r ^ (i + 1)) ^ α * s * δ ^ 2 / th i) :=
          (ENNReal.ofReal_div_of_pos (hthpos i)).symm
      _ = ENNReal.ofReal (4 * C / a * q ^ (i + 1)) := by
          congr 1
          rw [pow_rpow_eq hr0.le, hq_def, div_pow, hth]
          have : ((r ^ 2) ^ (i + 1)) = (r ^ (i + 1)) ^ 2 := by
            rw [← pow_mul, ← pow_mul, mul_comm]
          rw [this]
          field_simp
  have hcst : 0 ≤ 4 * C / a := by positivity
  have hfun : (fun i' : ℕ => 4 * C / a * q ^ (M + i' + 1)) =
      fun i' : ℕ => 4 * C / a * q ^ (M + 1) * q ^ i' :=
    funext fun i' => by rw [show M + i' + 1 = M + 1 + i' by omega, pow_add]; ring
  have hsum : Summable fun i' : ℕ => 4 * C / a * q ^ (M + i' + 1) := by
    rw [hfun]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  calc μ B ≤ μ ((Sl ∪ Eᶜ) ∪ ⋃ i', A (M + i')) := measure_mono hcover
    _ ≤ μ (Sl ∪ Eᶜ) + μ (⋃ i', A (M + i')) := measure_union_le _ _
    _ ≤ μ Sl + μ Eᶜ + ∑' i', μ (A (M + i')) :=
        add_le_add (measure_union_le _ _) (measure_iUnion_le _)
    _ ≤ μ Sl + μ Eᶜ + ∑' i', ENNReal.ofReal (4 * C / a * q ^ (M + i' + 1)) := by
        gcongr with i'; exact hshell _
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
        congr 2
        rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        ring

/-- The book's power condition "`δ ↦ φ(δ)/δ^α` is decreasing" (Theorems 3.4.1 and 3.4.6) implies
the scaling bound `φ(tδ) ≤ t^α φ(δ)`, `t ≥ 1`, which is all the proofs use. -/
theorem le_rpow_mul_of_antitone {φ : ℝ → ℝ} {α δ : ℝ} (hδ : 0 < δ)
    (hφ : ∀ δ₁ δ₂, δ ≤ δ₁ → δ₁ ≤ δ₂ → φ δ₂ / δ₂ ^ α ≤ φ δ₁ / δ₁ ^ α) {t : ℝ} (ht : 1 ≤ t) :
    φ (t * δ) ≤ t ^ α * φ δ := by
  have h1 := hφ δ (t * δ) le_rfl (by nlinarith)
  have ht0 : 0 < t := by linarith
  rw [Real.mul_rpow ht0.le hδ.le, div_le_div_iff₀ (by positivity) (by positivity)] at h1
  have hpos : 0 < δ ^ α := by positivity
  nlinarith [h1, hpos]

/-! ### Theorem 3.4.6 -/

/-- The choice of the base `r = √(2/(1 + c))` and of `a = (1 − c)/2` for a shift constant
`0 ≤ c < 1` (proof of Theorem 3.4.6: "fix `r > 1` with `r² c < 1`"). -/
theorem exists_base {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ r a : ℝ, 1 < r ∧ 0 < a ∧ c + a ≤ 1 / r ^ 2 := by
  refine ⟨Real.sqrt (2 / (1 + c)), (1 - c) / 2, ?_, by linarith, ?_⟩
  · rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by linarith)]; linarith
  · rw [Real.sq_sqrt (by positivity), one_div_div]; linarith

/-- The tail parameters of the peeling bound can be chosen: for `r > 1`, `a > 0`, `α < 2`,
`C ≥ 0`, `K` and `e > 0` there is `M` with `r⁻²R⁻² ≤ a/4`, `K + 1 ≤ (a/4)R²` (`R = r^M`) and
`(4C/a) q^{M+1}/(1 − q) ≤ e`, `q = r^α/r²`. -/
theorem exists_shell_start {r a α C K e : ℝ} (hr : 1 < r) (ha : 0 < a) (hα : α < 2)
    (he : 0 < e) :
    ∃ M : ℕ, 1 / (r ^ 2 * (r ^ M) ^ 2) ≤ a / 4 ∧ K + 1 ≤ a / 4 * (r ^ M) ^ 2 ∧
      4 * C / a * ((r ^ α / r ^ 2) ^ (M + 1) / (1 - r ^ α / r ^ 2)) ≤ e := by
  have hr0 : 0 < r := by linarith
  set q : ℝ := r ^ α / r ^ 2 with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq_def, div_lt_one (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num; linarith)
  have hRM : Tendsto (fun M : ℕ => (r ^ M) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun M => ?_) (tendsto_pow_atTop_atTop_of_one_lt hr)
    have : 1 ≤ r ^ M := one_le_pow₀ hr.le
    nlinarith
  have htail : Tendsto (fun M : ℕ => 4 * C / a * (q ^ (M + 1) / (1 - q))) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - q) |>.const_mul (4 * C / a)
    simpa using h0
  have h1 : ∀ᶠ M : ℕ in atTop, 1 / (r ^ 2 * (r ^ M) ^ 2) ≤ a / 4 := by
    filter_upwards [hRM.eventually_ge_atTop (4 / (a * r ^ 2))] with M hM
    have hX : 0 < (r ^ M) ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hM
    nlinarith
  have h2 : ∀ᶠ M : ℕ in atTop, K + 1 ≤ a / 4 * (r ^ M) ^ 2 := by
    filter_upwards [hRM.eventually_ge_atTop (4 * (K + 1) / a)] with M hM
    rw [div_le_iff₀ ha] at hM
    linarith
  have h3 : ∀ᶠ M : ℕ in atTop, 4 * C / a * (q ^ (M + 1) / (1 - q)) ≤ e :=
    ((tendsto_order.1 htail).2 e he).mono fun _ h => h.le
  exact (h1.and (h2.and h3)).exists.imp fun M h => ⟨h.1, h.2.1, h.2.2⟩

/-- An elementary inequality for the event of Theorem 3.4.6: if
`R (δ + λ̂J(θ₁)) < max(d(θ̂), λ̂J(θ̂))` with `R, δ, λ̂J(θ₁) ≥ 0`, then
`R² max(δ², (λ̂J(θ₁))²) < d²(θ̂) + (λ̂J(θ̂))²`. -/
theorem sq_event_of_lt_max {R δ y dd z : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hy : 0 ≤ y)
    (h : R * (δ + y) < max dd z) : R ^ 2 * max (δ ^ 2) (y ^ 2) < dd ^ 2 + z ^ 2 := by
  have hm : max (δ ^ 2) (y ^ 2) ≤ (δ + y) ^ 2 :=
    max_le (by nlinarith) (by nlinarith)
  have hx : 0 ≤ R * (δ + y) := by positivity
  have h1 : (R * (δ + y)) ^ 2 < (max dd z) ^ 2 := pow_lt_pow_left₀ h hx two_ne_zero
  have h2 : (max dd z) ^ 2 ≤ dd ^ 2 + z ^ 2 := by
    rcases max_choice dd z with h' | h' <;> rw [h'] <;> nlinarith [sq_nonneg dd, sq_nonneg z]
  calc R ^ 2 * max (δ ^ 2) (y ^ 2) ≤ R ^ 2 * (δ + y) ^ 2 :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (R * (δ + y)) ^ 2 := by ring
    _ < _ := lt_of_lt_of_le h1 h2

/-- **Theorem 3.4.6** (rate of convergence, penalized; p. 434, proof pp. 434–435). For each `n`
let `Mₙ, M̄ₙ` be arbitrary (possibly random) criteria on `Θ`, `Sₙ ⊆ Θ` a sieve, `θ̂ₙ ∈ Sₙ` an
arbitrary map, `θₙ,₀, θₙ ∈ Θ`, `dₙ` and `Jₙ ≥ 0` arbitrary (possibly random) discrepancy and
penalty, `λₙ ≥ 0` and `λ̂ₙ` random. Suppose, for all large `n`:
* `M̄ₙ(θ) − M̄ₙ(θₙ,₀) ≤ −dₙ²(θ)` for `θ ∈ Sₙ` with `dₙ(θ) > δ̄ₙ`;
* `M̄ₙ(θₙ,₀) − M̄ₙ(θₙ) ≤ δₙ²`, `δₙ > 0`, `sₙ > 0`;
* for `δ > δₙ`:
  `E* 1_{Eₙ} sup_{θ ∈ Sₙ, dₙ(θ) < δ, λₙJₙ(θ) < δ} (sₙ(Wₙ(θ) − Wₙ(θₙ) − cδ²))⁺ ≤ φₙ(δ)`,
  `Wₙ = Mₙ − M̄ₙ`, with `P*(Eₙᶜ) → 0` and `0 ≤ c < 1`;
* `φₙ(tδₙ) ≤ t^α φₙ(δₙ)` for `t > 1` (some `α < 2`) and `φₙ(δₙ) ≤ C sₙ δₙ²`.
If `Mₙ(θ̂ₙ) − λ̂ₙ²Jₙ²(θ̂ₙ) ≥ Mₙ(θₙ) − λ̂ₙ²Jₙ²(θₙ) − O*_P(δₙ²)` (3.4.5), then on the event
`{λ̂ₙ ≥ λₙ, dₙ(θ̂ₙ) > δ̄ₙ}`, `max(dₙ(θ̂ₙ), λ̂ₙJₙ(θ̂ₙ)) = O*_P(δₙ + λ̂ₙJₙ(θₙ))`: for every
`ε > 0` there is `R` with the displayed outer probability eventually at most `ε`. For `λₙ > 0`
this is the book's `dₙ(θ̂ₙ, θₙ,₀) = O*_P(δₙ + λ̂ₙJₙ(θₙ))` and
`Jₙ(θ̂ₙ) = O*_P(δₙ/λ̂ₙ + Jₙ(θₙ))`.

Specialization and generalizations: `sₙ = √n`, the book's `≲` is the constant `C` (the modulus
constant is absorbed in `φₙ`). The book's hypotheses "`δ ↦ φₙ(δ)/δ^α` decreasing on
`(δ̄ₙ, ∞)`", "modulus for `δ > δ̄ₙ`", `δₙ ≥ δ̄ₙ`, "`φₙ` increasing", and the drift
`sup_{δ/2 < dₙ ≤ δ} (M̄ₙ(θ) − M̄ₙ(θₙ,₀)) ≤ −δ²` imply the ones here
(`le_rpow_mul_of_antitone`; the drift form implies `≤ −dₙ²`). The penalty `Jₙ`, the centring
`M̄ₙ` and `dₙ` may be random; `λₙ = 0` and `λ̂ₙ` arbitrary are allowed. The modulus uses strict
inequalities `dₙ < δ`, which gives a smaller supremum than the book's `dₙ ≤ δ`. No
measurability is assumed. -/
theorem penalized_rate {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsFiniteMeasure (μ n)] (S : ℕ → Set Θ) (θ0 θ1 : ℕ → Θ) (θh : ∀ n, Ω n → Θ)
    (hθh : ∀ n ω, θh n ω ∈ S n) (Mn Mbar d J : ∀ n, Ω n → Θ → ℝ) (hJ : ∀ n ω θ, 0 ≤ J n ω θ)
    (lam : ℕ → ℝ) (hlam : ∀ n, 0 ≤ lam n) (lamh : ∀ n, Ω n → ℝ) (E : ∀ n, Set (Ω n))
    (δbar δ s : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) {c α C : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hα : α < 2)
    (hC : 0 ≤ C) (hδ : ∀ᶠ n in atTop, 0 < δ n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hdrift : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ S n, δbar n < d n ω θ →
      Mbar n ω θ - Mbar n ω (θ0 n) ≤ -d n ω θ ^ 2)
    (hdisc : ∀ᶠ n in atTop, ∀ ω, Mbar n ω (θ0 n) - Mbar n ω (θ1 n) ≤ δ n ^ 2)
    (hE : Tendsto (fun n => μ n (E n)ᶜ) atTop (𝓝 0))
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) ((E n).indicator fun ω =>
      shiftModSup (S n) (d n ω) (J n ω) (lam n) c (s n) (fun θ => Mn n ω θ - Mbar n ω θ) (θ1 n)
        δ') ≤ ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * s n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0
      (((Mn n ω (θ1 n) - lamh n ω ^ 2 * J n ω (θ1 n) ^ 2) -
        (Mn n ω (θh n ω) - lamh n ω ^ 2 * J n ω (θh n ω) ^ 2)) / δ n ^ 2)) :
    ∀ ε, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      μ n {ω | lam n ≤ lamh n ω ∧ δbar n < d n ω (θh n ω) ∧
        R * (δ n + lamh n ω * J n ω (θ1 n)) <
          max (d n ω (θh n ω)) (lamh n ω * J n ω (θh n ω))} ≤ ENNReal.ofReal ε := by
  intro ε hε
  set e := ε / 3 with he_def
  have he : 0 < e := by positivity
  obtain ⟨K0, hK0⟩ := hnear e he
  set K := max K0 0 with hK_def
  obtain ⟨r, a, hr, ha, hca⟩ := exists_base hc0 hc1
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_shell_start (C := C) (K := K) hr ha hα he
  refine ⟨r ^ M, ?_⟩
  filter_upwards [hK0, MEstimators.eventually_le_ofReal_of_tendsto hE he, hδ, hs, hdrift,
    hdisc, hmod, hφ, hrate] with n hn1 hn2 hδn hsn hdn hdin hmn hφn hrn
  have hmod' : ∀ t, 1 < t → outerLIntegral (μ n) ((E n).indicator fun ω =>
      shiftModSup (S n) (d n ω) (J n ω) (lam n) c (s n) (fun θ => Mn n ω θ - Mbar n ω θ) (θ1 n)
        (t * δ n)) ≤ ENNReal.ofReal (C * t ^ α * s n * δ n ^ 2) := by
    intro t ht
    refine (hmn _ (by nlinarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    have htα : 0 ≤ t ^ α := by positivity
    calc φ n (t * δ n) ≤ t ^ α * φ n (δ n) := hφn t ht
      _ ≤ t ^ α * (C * s n * δ n ^ 2) := mul_le_mul_of_nonneg_left hrn htα
      _ = C * t ^ α * s n * δ n ^ 2 := by ring
  have key := measure_penalized_le (μ n) (S n) (θ0 n) (θ1 n) (θh n) (hθh n) (Mn n) (Mbar n)
    (d n) (J n) (hJ n) (lam n) (lamh n) (E n) (δbar := δbar n) M hδn hsn hr ha hca hα hC hM1 hM2
    hdn hdin hmod'
  have hsub : {ω | lam n ≤ lamh n ω ∧ δbar n < d n ω (θh n ω) ∧
      r ^ M * (δ n + lamh n ω * J n ω (θ1 n)) <
        max (d n ω (θh n ω)) (lamh n ω * J n ω (θh n ω))} ⊆
      {ω | lam n ≤ lamh n ω ∧ δbar n < d n ω (θh n ω) ∧ (r ^ M) ^ 2 * max (δ n ^ 2)
        ((lamh n ω * J n ω (θ1 n)) ^ 2) <
          d n ω (θh n ω) ^ 2 + (lamh n ω * J n ω (θh n ω)) ^ 2} := by
    rintro ω ⟨h1, h2, h3⟩
    refine ⟨h1, h2, sq_event_of_lt_max (by positivity) hδn.le ?_ h3⟩
    exact mul_nonneg ((hlam n).trans h1) (hJ n ω _)
  have hslack : μ n {ω | K * δ n ^ 2 < (Mn n ω (θ1 n) - lamh n ω ^ 2 * J n ω (θ1 n) ^ 2) -
      (Mn n ω (θh n ω) - lamh n ω ^ 2 * J n ω (θh n ω) ^ 2)} ≤ ENNReal.ofReal e := by
    refine (measure_mono fun ω hω => ?_).trans hn1
    simp only [mem_ofPred_eq] at hω ⊢
    have hδ2 : 0 < δ n ^ 2 := by positivity
    have hx : K < ((Mn n ω (θ1 n) - lamh n ω ^ 2 * J n ω (θ1 n) ^ 2) -
        (Mn n ω (θh n ω) - lamh n ω ^ 2 * J n ω (θh n ω) ^ 2)) / δ n ^ 2 := by
      rw [lt_div_iff₀ hδ2]; exact hω
    have hx0 : 0 < ((Mn n ω (θ1 n) - lamh n ω ^ 2 * J n ω (θ1 n) ^ 2) -
        (Mn n ω (θh n ω) - lamh n ω ^ 2 * J n ω (θh n ω) ^ 2)) / δ n ^ 2 :=
      lt_of_le_of_lt (le_max_right _ _) hx
    rw [max_eq_right hx0.le, abs_of_pos hx0]
    exact lt_of_le_of_lt (le_max_left _ _) hx
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := key
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e :=
        add_le_add (add_le_add hslack hn2) (ENNReal.ofReal_le_ofReal hM3)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add (by positivity) he.le]
        congr 1; rw [he_def]; ring

/-- `d(θ₁) ≤ δ` follows from the drift and discrepancy conditions when `δ̄ ≤ δ` (proof of
Theorem 3.4.1, p. 431: "`d²ₙ(θₙ, θₙ,₀) ≤ M̄ₙ(θₙ,₀) − M̄ₙ(θₙ) ≤ δₙ²` if `dₙ(θₙ, θₙ,₀) > δ̄ₙ`"). -/
theorem dist_le_of_drift {Mb0 Mb1 dd δbar δ : ℝ} (hδ : 0 < δ) (hδbar : δbar ≤ δ)
    (hdrift : δbar < dd → Mb1 - Mb0 ≤ -dd ^ 2) (hdisc : Mb0 - Mb1 ≤ δ ^ 2) : dd ≤ δ := by
  by_cases h : δbar < dd
  · have := hdrift h
    nlinarith
  · linarith [not_lt.1 h]

/-- **Addendum 3.4.7** (p. 434): Theorem 3.4.6 with the modulus centered at `θₙ,₀` and taken in
absolute value, `E* 1_{Eₙ} sₙ sup_{θ ∈ Sₙ, dₙ(θ) < δ, λₙJₙ(θ) < δ} |Wₙ(θ) − Wₙ(θₙ,₀)| ≤ φₙ(δ)`
for `δ > δₙ`, provided `θₙ ∈ Sₙ`, `λₙJₙ(θₙ) ≤ δₙ` and `δ̄ₙ ≤ δₙ`.

The book also assumes `dₙ(θₙ, θₙ,₀) < δₙ`; this follows here from the drift and discrepancy
conditions and `δ̄ₙ ≤ δₙ` (`dist_le_of_drift`), so it is not a hypothesis. The modulus over
`dₙ < δ` (strict) suffices. The events `Eₙ` (absent from the book's addendum) are kept. -/
theorem penalized_rate_of_centered {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (S : ℕ → Set Θ) (θ0 θ1 : ℕ → Θ)
    (θh : ∀ n, Ω n → Θ) (hθh : ∀ n ω, θh n ω ∈ S n) (Mn Mbar d J : ∀ n, Ω n → Θ → ℝ)
    (hJ : ∀ n ω θ, 0 ≤ J n ω θ) (lam : ℕ → ℝ) (hlam : ∀ n, 0 ≤ lam n) (lamh : ∀ n, Ω n → ℝ)
    (E : ∀ n, Set (Ω n)) (δbar δ s : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) {α C : ℝ} (hα : α < 2)
    (hC : 0 ≤ C) (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hs : ∀ᶠ n in atTop, 0 < s n) (hδbar : ∀ᶠ n in atTop, δbar n ≤ δ n)
    (hpen1 : ∀ᶠ n in atTop, ∀ ω, lam n * J n ω (θ1 n) ≤ δ n)
    (hdrift : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ S n, δbar n < d n ω θ →
      Mbar n ω θ - Mbar n ω (θ0 n) ≤ -d n ω θ ^ 2)
    (hdisc : ∀ᶠ n in atTop, ∀ ω, Mbar n ω (θ0 n) - Mbar n ω (θ1 n) ≤ δ n ^ 2)
    (hE : Tendsto (fun n => μ n (E n)ᶜ) atTop (𝓝 0))
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) ((E n).indicator fun ω =>
      ENNReal.ofReal (s n) * penLocSup (S n) (d n ω) (J n ω) (lam n)
        (fun θ => Mn n ω θ - Mbar n ω θ) (θ0 n) δ') ≤ ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * s n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0
      (((Mn n ω (θ1 n) - lamh n ω ^ 2 * J n ω (θ1 n) ^ 2) -
        (Mn n ω (θh n ω) - lamh n ω ^ 2 * J n ω (θh n ω) ^ 2)) / δ n ^ 2)) :
    ∀ ε, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      μ n {ω | lam n ≤ lamh n ω ∧ δbar n < d n ω (θh n ω) ∧
        R * (δ n + lamh n ω * J n ω (θ1 n)) <
          max (d n ω (θh n ω)) (lamh n ω * J n ω (θh n ω))} ≤ ENNReal.ofReal ε := by
  refine penalized_rate μ S θ0 θ1 θh hθh Mn Mbar d J hJ lam hlam lamh E δbar δ s
    (fun n δ' => 2 * φ n δ') le_rfl one_pos hα (C := 2 * C) (by positivity) hδ hs hdrift hdisc
    hE ?_ ?_ ?_ hnear
  · filter_upwards [hmod, h1, hδ, hs, hδbar, hpen1, hdrift, hdisc] with n hmn h1n hδn hsn hδbn
      hpn hdn hdin
    intro δ' hδ'
    set G : Ω n → ℝ≥0∞ := (E n).indicator fun ω => ENNReal.ofReal (s n) *
      penLocSup (S n) (d n ω) (J n ω) (lam n) (fun θ => Mn n ω θ - Mbar n ω θ) (θ0 n) δ' with hG
    refine le_trans (outerLIntegral_mono fun ω => ?_) ((outerLIntegral_const_mul_le 2 G).trans ?_)
    · simp only [hG]
      by_cases hω : ω ∈ E n
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        refine shiftModSup_zero_le_two_mul hsn.le ⟨h1n, ?_, lt_of_le_of_lt (hpn ω) hδ'⟩
        exact lt_of_le_of_lt (dist_le_of_drift hδn hδbn (hdn ω _ h1n) (hdin ω)) hδ'
      · rw [Set.indicator_of_notMem hω]; exact zero_le
    · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      gcongr; exact hmn δ' hδ'
  · filter_upwards [hφ] with n hφn t ht
    have := hφn t ht
    linarith
  · filter_upwards [hrate] with n hrn
    linarith

/-- The book's form of an `O*_P(δₙ)` conclusion: `dₙ(θ̂ₙ)/δₙ = O*_P(1)` follows from the
event form `P*(δ̄ₙ < dₙ(θ̂ₙ), R δₙ < dₙ(θ̂ₙ)) ≤ ε` when `0 ≤ δ̄ₙ ≤ δₙ`. -/
theorem boundedOuterProb_div_of_event {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} (hX : ∀ n ω, 0 ≤ X n ω) {δbar δ : ℕ → ℝ}
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδbar : ∀ᶠ n in atTop, δbar n ≤ δ n)
    (h : ∀ ε, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      μ n {ω | δbar n < X n ω ∧ R * δ n < X n ω} ≤ ENNReal.ofReal ε) :
    BoundedOuterProb μ fun n ω => X n ω / δ n := by
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨max R 1, ?_⟩
  filter_upwards [hR, hδ, hδbar] with n hn hδn hδbn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (div_nonneg (hX n ω) hδn.le), lt_div_iff₀ hδn] at hω
  have h1 : δ n ≤ max R 1 * δ n := le_mul_of_one_le_left hδn.le (le_max_right _ _)
  have h2 : R * δ n ≤ max R 1 * δ n := mul_le_mul_of_nonneg_right (le_max_left _ _) hδn.le
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 3.4.1** (rate of convergence, sieved; p. 430, proof pp. 430–431). For each `n`
let `Mₙ, M̄ₙ` be arbitrary (possibly random) criteria on `Θ`, `Sₙ ⊆ Θ` a sieve, `θ̂ₙ ∈ Sₙ` an
arbitrary map, `θₙ,₀ ∈ Θ`, `θₙ ∈ Sₙ`, `dₙ ≥ 0` an arbitrary (possibly random) discrepancy, and
`0 < δₙ`, `δ̄ₙ ≤ δₙ`. Suppose, for all large `n`, that `M̄ₙ(θ) − M̄ₙ(θₙ,₀) ≤ −dₙ²(θ)` for
`θ ∈ Sₙ` with `dₙ(θ) > δ̄ₙ`; that `M̄ₙ(θₙ,₀) − M̄ₙ(θₙ) ≤ δₙ²`; that for `δ > δₙ`
`E* sₙ sup_{θ ∈ Sₙ, dₙ(θ) < δ} |Wₙ(θ) − Wₙ(θₙ,₀)| ≤ φₙ(δ)`, `Wₙ = Mₙ − M̄ₙ`; and that
`φₙ(tδₙ) ≤ t^α φₙ(δₙ)` (`t > 1`, some `α < 2`) and `φₙ(δₙ) ≤ C sₙ δₙ²`. If
`Mₙ(θ̂ₙ) ≥ Mₙ(θₙ) − O*_P(δₙ²)`, then `dₙ(θ̂ₙ, θₙ,₀) = O*_P(δₙ)`.

Specialization: `sₙ = √n`; the book's "`φₙ(δ)/δ^α` decreasing" gives the scaling bound by
`le_rpow_mul_of_antitone`; the book's drift form implies the one here. Generalizations: the
modulus is needed only for `δ > δₙ` (not for all `δ > δ̄ₙ`), over `dₙ < δ`, `φₙ` need not be
increasing, and all hypotheses are required only for large `n`. Proved from Theorem 3.4.6
(Addendum 3.4.7) with `λₙ = λ̂ₙ = 0`, `Jₙ = 0`, `Eₙ = Ωₙ`, which handles the discrepancy
between `θₙ` and `θₙ,₀` exactly as on p. 431. -/
theorem boundedOuterProb_sieve_rate {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (S : ℕ → Set Θ) (θ0 θ1 : ℕ → Θ)
    (θh : ∀ n, Ω n → Θ) (hθh : ∀ n ω, θh n ω ∈ S n) (Mn Mbar d : ∀ n, Ω n → Θ → ℝ)
    (hd : ∀ n ω θ, 0 ≤ d n ω θ) (δbar δ s : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) {α C : ℝ} (hα : α < 2)
    (hC : 0 ≤ C) (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hs : ∀ᶠ n in atTop, 0 < s n) (hδbar : ∀ᶠ n in atTop, δbar n ≤ δ n)
    (hdrift : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ S n, δbar n < d n ω θ →
      Mbar n ω θ - Mbar n ω (θ0 n) ≤ -d n ω θ ^ 2)
    (hdisc : ∀ᶠ n in atTop, ∀ ω, Mbar n ω (θ0 n) - Mbar n ω (θ1 n) ≤ δ n ^ 2)
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) (fun ω =>
      ENNReal.ofReal (s n) * penLocSup (S n) (d n ω) (fun _ => 0) 0
        (fun θ => Mn n ω θ - Mbar n ω θ) (θ0 n) δ') ≤ ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * s n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((Mn n ω (θ1 n) - Mn n ω (θh n ω)) / δ n ^ 2)) :
    BoundedOuterProb μ fun n ω => d n ω (θh n ω) / δ n := by
  have key := penalized_rate_of_centered μ S θ0 θ1 θh hθh Mn Mbar d (fun _ _ _ => 0)
    (fun _ _ _ => le_rfl) (fun _ => 0) (fun _ => le_rfl) (fun _ _ => 0) (fun _ => univ) δbar δ s
    φ hα hC h1 hδ hs hδbar (hδ.mono fun n hn ω => by simpa using hn.le) hdrift hdisc
    (by simp) (by simpa only [indicator_univ] using hmod) hφ hrate
    (by simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] using hnear)
  refine boundedOuterProb_div_of_event (fun n ω => hd n ω _) hδ hδbar fun ε hε => ?_
  obtain ⟨R, hR⟩ := key ε hε
  refine ⟨R, hR.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  obtain ⟨h1, h2⟩ := hω
  refine ⟨le_rfl, h1, ?_⟩
  simpa [max_eq_left (hd n ω _)] using h2

/-- **Addendum 3.4.3** (p. 432): Theorem 3.4.1 with the modulus replaced by the shifted
one-sided modulus at `θₙ` on events `Eₙ` with `P*(Eₙᶜ) → 0`,
`E* 1_{Eₙ} sup_{θ ∈ Sₙ, dₙ(θ) < δ} (sₙ(Wₙ(θ) − Wₙ(θₙ) − cδ²))⁺ ≤ φₙ(δ)`, `0 ≤ c < 1`. The
book's "precise proof can follow the lines of Theorem 3.4.6": it is Theorem 3.4.6 with
`Jₙ = 0`. Here `θₙ ∈ Sₙ` is not needed. -/
theorem boundedOuterProb_sieve_rate_of_shift {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (S : ℕ → Set Θ) (θ0 θ1 : ℕ → Θ)
    (θh : ∀ n, Ω n → Θ) (hθh : ∀ n ω, θh n ω ∈ S n) (Mn Mbar d : ∀ n, Ω n → Θ → ℝ)
    (hd : ∀ n ω θ, 0 ≤ d n ω θ) (E : ∀ n, Set (Ω n)) (δbar δ s : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    {c α C : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hα : α < 2) (hC : 0 ≤ C)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hδbar : ∀ᶠ n in atTop, δbar n ≤ δ n)
    (hdrift : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ S n, δbar n < d n ω θ →
      Mbar n ω θ - Mbar n ω (θ0 n) ≤ -d n ω θ ^ 2)
    (hdisc : ∀ᶠ n in atTop, ∀ ω, Mbar n ω (θ0 n) - Mbar n ω (θ1 n) ≤ δ n ^ 2)
    (hE : Tendsto (fun n => μ n (E n)ᶜ) atTop (𝓝 0))
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) ((E n).indicator fun ω =>
      shiftModSup (S n) (d n ω) (fun _ => 0) 0 c (s n) (fun θ => Mn n ω θ - Mbar n ω θ) (θ1 n) δ') ≤
        ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * s n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((Mn n ω (θ1 n) - Mn n ω (θh n ω)) / δ n ^ 2)) :
    BoundedOuterProb μ fun n ω => d n ω (θh n ω) / δ n := by
  have key := penalized_rate μ S θ0 θ1 θh hθh Mn Mbar d (fun _ _ _ => 0)
    (fun _ _ _ => le_rfl) (fun _ => 0) (fun _ => le_rfl) (fun _ _ => 0) E δbar δ s φ hc0 hc1 hα
    hC hδ hs hdrift hdisc hE hmod hφ hrate
    (by simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] using hnear)
  refine boundedOuterProb_div_of_event (fun n ω => hd n ω _) hδ hδbar fun ε hε => ?_
  obtain ⟨R, hR⟩ := key ε hε
  refine ⟨R, hR.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  obtain ⟨h1, h2⟩ := hω
  refine ⟨le_rfl, h1, ?_⟩
  simpa [max_eq_left (hd n ω _)] using h2

/-! ### §3.4.2: the modulus through the empirical process and bracketing -/

/-- `√n` times the two-sided modulus of the centered empirical criterion is at most
`‖𝔾ₙ‖_{𝓜ₙ,δ}`, `𝓜ₙ,δ = {m_θ − m_θ₀ : θ ∈ S, d θ < δ, λ J θ < δ}` (§3.4.2, p. 432): with
`Mₙ(θ) = ℙₙ m_θ` and `M̄ₙ(θ) = P m_θ`,
`√n ((Mₙ − M̄ₙ)(θ) − (Mₙ − M̄ₙ)(θ₀)) = 𝔾ₙ(m_θ − m_θ₀)`. Integrability is needed only on `S`
and at `θ₀`. -/
theorem ofReal_sqrt_mul_penLocSup_le {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    (m : Θ → 𝒳 → ℝ) (S : Set Θ) (hint : ∀ θ ∈ S, Integrable (m θ) P) (d J : Θ → ℝ) (lam : ℝ)
    (θ0 : Θ) (hint0 : Integrable (m θ0) P) {n : ℕ} (y : Fin n → 𝒳) (δ : ℝ) :
    ENNReal.ofReal (Real.sqrt n) *
        penLocSup S d J lam (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i) - ∫ z, m θ z ∂P) θ0 δ ≤
      empProcSup P ((fun θ z => m θ z - m θ0 z) '' {θ | θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ}) y := by
  unfold penLocSup
  rw [ENNReal.mul_iSup]
  refine iSup_le fun θ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hθ => ?_
  have heq : Real.sqrt n * |((n : ℝ)⁻¹ * ∑ i, m θ (y i) - ∫ z, m θ z ∂P) -
      ((n : ℝ)⁻¹ * ∑ i, m θ0 (y i) - ∫ z, m θ0 z ∂P)| =
      |empProc P (fun z => m θ z - m θ0 z) y| := by
    rw [empProc_eq_sqrt_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      Finset.sum_sub_distrib, integral_sub (hint θ hθ.1) hint0]
    congr 2
    ring
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), heq]
  exact le_iSup₂_of_le (f := fun f (_ : f ∈ (fun θ z => m θ z - m θ0 z) ''
    {θ | θ ∈ S ∧ d θ < δ ∧ lam * J θ < δ}) => ENNReal.ofReal |empProc P f y|) _
    (mem_image_of_mem _ hθ) le_rfl

/-- The bound of Theorem 2.14.18′ in real form: if `J̃ ≤ ψ`, `ψ ≥ 0`, then
`80 J̃ (1 + J̃/D) ≤ 80 ψ (1 + ψ/D)`. -/
theorem bracketing_bound_le_ofReal {Jt : ℝ≥0∞} {ψ D : ℝ} (hψ : 0 ≤ ψ) (hD : 0 < D)
    (hJ : Jt ≤ ENNReal.ofReal ψ) :
    ((80 : NNReal) : ℝ≥0∞) * Jt * (1 + Jt / ENNReal.ofReal D) ≤
      ENNReal.ofReal (80 * ψ * (1 + ψ / D)) := by
  calc ((80 : NNReal) : ℝ≥0∞) * Jt * (1 + Jt / ENNReal.ofReal D)
      ≤ ((80 : NNReal) : ℝ≥0∞) * ENNReal.ofReal ψ * (1 + ENNReal.ofReal ψ / ENNReal.ofReal D) := by
        gcongr
    _ = ENNReal.ofReal (80 * ψ * (1 + ψ / D)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_div_of_pos hD]
        norm_num

/-- **The rate of a sieved M-estimator under a bracketing entropy bound** (§3.4.2, pp. 432–433:
Theorem 3.4.1 with the modulus given by Theorem 2.14.18′ and the rate condition
`J̃_[](δₙ, 𝓜ₙ,δ) ≲ √n δₙ²`). Let `X₀, X₁, …` be i.i.d. with law `P` on a probability space,
`Mₙ(θ) = ℙₙ m_{n,θ}` (the first `n` observations), `M̄ₙ(θ) = P m_{n,θ}`, `Sₙ` sieves,
`θ̂ₙ ∈ Sₙ` arbitrary, `θₙ ∈ Sₙ`, `dₙ ≥ 0` deterministic with
`‖m_{n,θ} − m_{n,θₙ,₀}‖_{P,B} ≤ K_B dₙ(θ)` (Bernstein "norm", measurable differences, a
constant `K_B ≥ 1`: the book's `‖m_{n,θ} − m_{n,θₙ,₀}‖ ≲ dₙ(θ, θₙ,₀)`, p. 433) on `Sₙ` for
large `n`. If for `δ > δₙ`, `J̃_[](K_B δ, 𝓜ₙ,δ, ‖·‖_{P,B}) ≤ ψₙ(δ)` with
`𝓜ₙ,δ = {m_{n,θ} − m_{n,θₙ,₀} : θ ∈ Sₙ, dₙ(θ) < δ}`, `ψₙ ≥ 0`, `ψₙ(tδₙ) ≤ t^β ψₙ(δₙ)`
(`t > 1`, `β < 2`) and `ψₙ(δₙ) ≤ C₀ √n δₙ²` (the book's `J(δₙ, 𝓜ₙ,δ) ≲ √n δₙ²`), together
with the drift and discrepancy conditions of Theorem 3.4.1 and
`ℙₙ m_{n,θ̂ₙ} ≥ ℙₙ m_{n,θₙ} − O*_P(δₙ²)`, then `dₙ(θ̂ₙ, θₙ,₀) = O*_P(δₙ)`.

The maximal inequality is the package's proof of Theorem 2.14.18′
(`outerLIntegral_sample_empProcSup_le`, with the package's own constant `80`), not a
hypothesis; the modulus is then `φₙ(δ) = 80 ψₙ(δ)(1 + ψₙ(δ)/((K_B δ)²√n))`, which satisfies the
scaling bound with `α = β` (this replaces the book's footnote ‡ on p. 433 about the
monotonicity of the right side of (3.4.4)), and the rate constant is `80 C₀ (1 + C₀)`.
Integrability of `m_{n,θ}` is assumed, for large `n`, on `Sₙ` and at `θₙ,₀`. -/
theorem boundedOuterProb_sieve_rate_bracketing {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hind : ProbabilityTheory.iIndepFun X Pr) (hlaw : ∀ i, Pr.map (X i) = P)
    (m : ℕ → Θ → 𝒳 → ℝ) (S : ℕ → Set Θ) (θ0 θ1 : ℕ → Θ)
    (hint : ∀ᶠ n in atTop, (∀ θ ∈ S n, Integrable (m n θ) P) ∧ Integrable (m n (θ0 n)) P)
    (θh : ℕ → Ω → Θ) (hθh : ∀ n ω, θh n ω ∈ S n) (d : ℕ → Θ → ℝ)
    (hd : ∀ n θ, 0 ≤ d n θ) (δbar δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ')
    {β K_B C₀ : ℝ} (hβ : β < 2) (hKB : 1 ≤ K_B) (hC₀ : 0 ≤ C₀)
    (hB : ∀ᶠ n in atTop, ∀ θ ∈ S n, Measurable (fun z => m n θ z - m n (θ0 n) z) ∧
      bernsteinFun P (fun z => m n θ z - m n (θ0 n) z) ≤ ENNReal.ofReal (K_B * d n θ))
    (hbr : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → bBracketingIntegral P (K_B * δ')
      ((fun θ z => m n θ z - m n (θ0 n) z) '' {θ | θ ∈ S n ∧ d n θ < δ'}) ≤
        ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hδbar : ∀ᶠ n in atTop, δbar n ≤ δ n)
    (hdrift : ∀ᶠ n in atTop, ∀ θ ∈ S n, δbar n < d n θ →
      ∫ z, m n θ z ∂P - ∫ z, m n (θ0 n) z ∂P ≤ -d n θ ^ 2)
    (hdisc : ∀ᶠ n in atTop, ∫ z, m n (θ0 n) z ∂P - ∫ z, m n (θ1 n) z ∂P ≤ δ n ^ 2)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, m n (θ1 n) (X i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, m n (θh n ω) (X i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω => d n (θh n ω) / δ n := by
  have hKB0 : 0 < K_B := by linarith
  refine boundedOuterProb_sieve_rate (fun _ => Pr) S θ0 θ1 θh hθh
    (fun n ω θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω)) (fun n _ θ => ∫ z, m n θ z ∂P)
    (fun n _ θ => d n θ) (fun n _ θ => hd n θ) δbar δ (fun n => Real.sqrt n)
    (fun n δ' => 80 * ψ n δ' * (1 + ψ n δ' / ((K_B * δ') ^ 2 * Real.sqrt n))) hβ
    (C := 80 * C₀ * (1 + C₀)) (by positivity) h1 hδ ?_ hδbar (hdrift.mono fun n h _ => h)
    (hdisc.mono fun n h _ => h) ?_ ?_ ?_ hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [hbr, hδ, hB, hint, eventually_ge_atTop 1] with n hbn hδn hBn hin hn
    intro δ' hδ'
    have hδ'0 : 0 < δ' := hδn.trans hδ'
    have hn0 : 0 < n := hn
    set F := (fun θ z => m n θ z - m n (θ0 n) z) '' {θ | θ ∈ S n ∧ d n θ < δ'} with hF
    have hset : {θ | θ ∈ S n ∧ d n θ < δ' ∧ (0 : ℝ) * (fun _ : Θ => (0 : ℝ)) θ < δ'} =
        {θ | θ ∈ S n ∧ d n θ < δ'} := by
      ext θ; simp [hδ'0]
    have hFB : ∀ f ∈ F, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal (K_B * δ') := by
      rintro f ⟨θ, ⟨hθS, hθd⟩, rfl⟩
      exact ⟨(hBn θ hθS).1, (hBn θ hθS).2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hθd.le hKB0.le))⟩
    calc outerLIntegral Pr (fun ω => ENNReal.ofReal (Real.sqrt n) *
          penLocSup (S n) (d n) (fun _ => 0) 0
          (fun θ => (n : ℝ)⁻¹ * ∑ i : Fin n, m n θ (X i ω) - ∫ z, m n θ z ∂P) (θ0 n) δ')
        ≤ outerLIntegral Pr (fun ω => empProcSup P F fun i : Fin n => X i ω) := by
          refine outerLIntegral_mono fun ω => ?_
          have := ofReal_sqrt_mul_penLocSup_le P (m n) (S n) hin.1 (d n) (fun _ => 0) 0 (θ0 n)
            hin.2 (fun i : Fin n => X i ω) δ'
          rwa [hset] at this
      _ ≤ ((80 : NNReal) : ℝ≥0∞) * bBracketingIntegral P (K_B * δ') F *
            (1 + bBracketingIntegral P (K_B * δ') F /
              ENNReal.ofReal ((K_B * δ') ^ 2 * Real.sqrt n)) :=
          outerLIntegral_sample_empProcSup_le hX hind hlaw F hn0 (by positivity) hFB
      _ ≤ _ := bracketing_bound_le_ofReal (hψ0 n δ')
            (by have := Real.sqrt_pos.2 (show (0 : ℝ) < n by exact_mod_cast hn0); positivity)
            (hbn δ' hδ')
  · filter_upwards [hψ, hδ, eventually_ge_atTop 1] with n hψn hδn hn
    intro t ht
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    set p := ψ n (δ n)
    set p' := ψ n (t * δ n)
    set D := (K_B * δ n) ^ 2 * Real.sqrt n with hD
    have hDpos : 0 < D := by positivity
    have hp := hψ0 n (δ n)
    have hp' := hψ0 n (t * δ n)
    have ht0 : 0 < t := by linarith
    set T := t ^ β with hT
    have hTpos : 0 < T := by positivity
    have hTt : T ≤ t ^ 2 := by
      rw [hT, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num; linarith)
    have hpp : p' ≤ T * p := hψn t ht
    have hD' : (K_B * (t * δ n)) ^ 2 * Real.sqrt n = t ^ 2 * D := by rw [hD]; ring
    rw [hD']
    have ht2 : 0 < t ^ 2 := by positivity
    have hsq : p' ^ 2 ≤ T ^ 2 * p ^ 2 := by
      have := mul_le_mul hpp hpp hp' (by positivity); nlinarith
    have key : p' ^ 2 / (t ^ 2 * D) ≤ T * (p ^ 2 / D) := by
      rw [div_le_iff₀ (by positivity)]
      have : T * (p ^ 2 / D) * (t ^ 2 * D) = T * t ^ 2 * p ^ 2 := by field_simp
      rw [this]
      have h3 : T ^ 2 * p ^ 2 ≤ T * t ^ 2 * p ^ 2 := by
        have : T * T ≤ T * t ^ 2 := mul_le_mul_of_nonneg_left hTt hTpos.le
        nlinarith [sq_nonneg p]
      linarith
    have e1 : 80 * p' * (1 + p' / (t ^ 2 * D)) = 80 * p' + 80 * (p' ^ 2 / (t ^ 2 * D)) := by ring
    have e2 : T * (80 * p * (1 + p / D)) = 80 * (T * p) + 80 * (T * (p ^ 2 / D)) := by ring
    rw [e1, e2]
    linarith
  · filter_upwards [hrate, hδ, eventually_ge_atTop 1] with n hrn hδn hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hD : 0 < (K_B * δ n) ^ 2 * Real.sqrt n := by positivity
    have hp := hψ0 n (δ n)
    have hKD : δ n ^ 2 * Real.sqrt n ≤ (K_B * δ n) ^ 2 * Real.sqrt n := by
      have : δ n ^ 2 ≤ (K_B * δ n) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (δ n), one_le_pow₀ (n := 2) hKB]
      exact mul_le_mul_of_nonneg_right this hsn.le
    have h1 : ψ n (δ n) / ((K_B * δ n) ^ 2 * Real.sqrt n) ≤ C₀ := by
      rw [div_le_iff₀ hD]; nlinarith
    have h2 : 80 * ψ n (δ n) * (1 + ψ n (δ n) / ((K_B * δ n) ^ 2 * Real.sqrt n)) ≤
        80 * ψ n (δ n) * (1 + C₀) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 80 * ψ n (δ n) * (1 + C₀) ≤ 80 * (C₀ * Real.sqrt n * δ n ^ 2) * (1 + C₀) := by
      gcongr
    nlinarith

/-! ### Least-squares regression (§3.4.6 fixed design, §3.4.7 random design) -/

section LeastSquares

open ConvexRegression

variable {𝒳 : Type*} {n : ℕ}

/-- The least-squares criterion in centered form (§3.4.6, p. 446): with `Yᵢ = θ₀(xᵢ) + eᵢ`,
`2ℙₙ(θ − θ₀)e − ℙₙ(θ − θ₀)² = ℙₙe² − ℙₙ(Y − θ)²`, so minimizing the sum of squares maximizes the
left side. -/
theorem lsCrit_eq (x : Fin n → 𝒳) (e : Fin n → ℝ) (θ0 θ : 𝒳 → ℝ) :
    2 * empInner x e (fun z => θ z - θ0 z) - empSq x θ θ0 =
      (n : ℝ)⁻¹ * (∑ i, e i ^ 2 - sumSq x (response x θ0 e) θ) := by
  simp only [empInner, empSq, sumSq, response, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem empInner_sub_self (x : Fin n → 𝒳) (e : Fin n → ℝ) (θ0 : 𝒳 → ℝ) :
    empInner x e (fun z => θ0 z - θ0 z) = 0 := by
  simp [empInner]

theorem empSq_self (x : Fin n → 𝒳) (θ0 : 𝒳 → ℝ) : empSq x θ0 θ0 = 0 := by
  simp [empSq]

/-- The supremum of the scaled multiplier process `sup |s ⟨e, θ − θ₀⟩ₙ|` over
`{θ ∈ S : d(θ) < δ}`, `⟨e, h⟩ₙ = n⁻¹ ∑ eᵢ h(xᵢ)`; for `s = √n` it is the book's
`sup |n^{-1/2} ∑ (θ − θ₀)(xᵢ) eᵢ|` (§3.4.6, p. 446). -/
noncomputable def multSup (S : Set (𝒳 → ℝ)) (d : (𝒳 → ℝ) → ℝ) (s : ℝ) (x : Fin n → 𝒳)
    (e : Fin n → ℝ) (θ0 : 𝒳 → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (θ : 𝒳 → ℝ) (_ : θ ∈ S ∧ d θ < δ), ENNReal.ofReal (s * |empInner x e (fun z => θ z - θ0 z)|)

/-- The supremum of the scaled deviation `sup s |ℙₙ(θ − θ₀)² − L(θ)|` over `{θ ∈ S : d(θ) < δ}`;
for random design and `L(θ) = P(θ − θ₀)²` it is `sup |𝔾ₙ(θ − θ₀)²|` (`s = √n`). -/
noncomputable def devSup (S : Set (𝒳 → ℝ)) (d : (𝒳 → ℝ) → ℝ) (s : ℝ) (x : Fin n → 𝒳)
    (L : (𝒳 → ℝ) → ℝ) (θ0 : 𝒳 → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (θ : 𝒳 → ℝ) (_ : θ ∈ S ∧ d θ < δ), ENNReal.ofReal (s * |empSq x θ θ0 - L θ|)

/-- The modulus of the least-squares criterion splits into the multiplier and deviation
parts: with `Mₙ(θ) = 2ℙₙ(θ − θ₀)e − ℙₙ(θ − θ₀)²` and `M̄ₙ(θ) = −L(θ)`, `L(θ₀) = 0`,
`s sup |Wₙ(θ) − Wₙ(θ₀)| ≤ 2 sup s|⟨e, θ − θ₀⟩ₙ| + sup s|ℙₙ(θ − θ₀)² − L(θ)|`. -/
theorem ofReal_mul_penLocSup_ls_le (S : Set (𝒳 → ℝ)) (d : (𝒳 → ℝ) → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x : Fin n → 𝒳) (e : Fin n → ℝ) (L : (𝒳 → ℝ) → ℝ) (θ0 : 𝒳 → ℝ) (hL0 : L θ0 = 0)
    (δ : ℝ) :
    ENNReal.ofReal s * penLocSup S d (fun _ => 0) 0
        (fun θ => (2 * empInner x e (fun z => θ z - θ0 z) - empSq x θ θ0) - -L θ) θ0 δ ≤
      2 * multSup S d s x e θ0 δ + devSup S d s x L θ0 δ := by
  unfold penLocSup
  rw [ENNReal.mul_iSup]
  refine iSup_le fun θ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hθ => ?_
  have hθ' : θ ∈ S ∧ d θ < δ := ⟨hθ.1, hθ.2.1⟩
  have h1 : ENNReal.ofReal (s * |empInner x e (fun z => θ z - θ0 z)|) ≤ multSup S d s x e θ0 δ :=
    le_iSup₂_of_le (f := fun θ (_ : θ ∈ S ∧ d θ < δ) =>
      ENNReal.ofReal (s * |empInner x e (fun z => θ z - θ0 z)|)) θ hθ' le_rfl
  have h2 : ENNReal.ofReal (s * |empSq x θ θ0 - L θ|) ≤ devSup S d s x L θ0 δ :=
    le_iSup₂_of_le (f := fun θ (_ : θ ∈ S ∧ d θ < δ) =>
      ENNReal.ofReal (s * |empSq x θ θ0 - L θ|)) θ hθ' le_rfl
  beta_reduce
  rw [← ENNReal.ofReal_mul hs, empInner_sub_self, empSq_self, hL0]
  have key : s * |(2 * empInner x e (fun z => θ z - θ0 z) - empSq x θ θ0 - -L θ) -
      (2 * 0 - 0 - -0)| ≤
      2 * (s * |empInner x e (fun z => θ z - θ0 z)|) + s * |empSq x θ θ0 - L θ| := by
    have : |(2 * empInner x e (fun z => θ z - θ0 z) - empSq x θ θ0 - -L θ) - (2 * 0 - 0 - -0)|
        ≤ 2 * |empInner x e (fun z => θ z - θ0 z)| + |empSq x θ θ0 - L θ| := by
      have e1 : (2 * empInner x e (fun z => θ z - θ0 z) - empSq x θ θ0 - -L θ) -
          (2 * 0 - 0 - -0) = 2 * empInner x e (fun z => θ z - θ0 z) - (empSq x θ θ0 - L θ) := by
        ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]
    nlinarith [mul_le_mul_of_nonneg_left this hs]
  calc ENNReal.ofReal (s * |(2 * empInner x e (fun z => θ z - θ0 z) - empSq x θ θ0 - -L θ) -
        (2 * 0 - 0 - -0)|)
      ≤ ENNReal.ofReal (2 * (s * |empInner x e (fun z => θ z - θ0 z)|) +
          s * |empSq x θ θ0 - L θ|) := ENNReal.ofReal_le_ofReal key
    _ = 2 * ENNReal.ofReal (s * |empInner x e (fun z => θ z - θ0 z)|) +
          ENNReal.ofReal (s * |empSq x θ θ0 - L θ|) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]
    _ ≤ _ := by gcongr

/-- **Least-squares regression: rate of convergence** (§3.4.6, pp. 445–446, fixed design, and
§3.4.7, pp. 449–450, random design; both via Theorem 3.4.1). Observations `Yᵢ = θ₀(xᵢ) + eᵢ`,
`i < n`, with an arbitrary (possibly random) design `xₙ` and arbitrary errors `eₙ`; `θ̂ₙ ∈ Sₙ`
nearly minimizes the sum of squares relative to `θₙ ∈ Sₙ`:
`n⁻¹(∑(Yᵢ − θ̂ₙ(xᵢ))² − ∑(Yᵢ − θₙ(xᵢ))²) = O*_P(δₙ²)`. Let `Lₙ ≥ 0` be the centring loss
(`Lₙ(θ) = ℙₙ(θ − θ₀)²` for fixed design, `P(θ − θ₀)²` for random design), `Lₙ(θ₀) = 0`,
`dₙ = √Lₙ`, `Lₙ(θₙ) ≤ δₙ²`. If for `δ > δₙ`
`E* sup_{θ ∈ Sₙ, dₙ(θ) < δ} sₙ|⟨e, θ − θ₀⟩ₙ| ≤ φ₁ₙ(δ)` and
`E* sup_{θ ∈ Sₙ, dₙ(θ) < δ} sₙ|ℙₙ(θ − θ₀)² − Lₙ(θ)| ≤ φ₂ₙ(δ)`, with `φᵢₙ ≥ 0`,
`φᵢₙ(tδₙ) ≤ t^α φᵢₙ(δₙ)` (`t > 1`, `α < 2`) and `φᵢₙ(δₙ) ≤ C sₙ δₙ²`, then
`dₙ(θ̂ₙ) = O*_P(δₙ)`.

For random design the book's display on p. 450 bounds only the multiplier term; the deviation
term `𝔾ₙ(θ − θ₀)²` of the centered criterion is not displayed there (it is of the same order by
the same bracketing argument for bounded classes) and is a hypothesis here. With the random
centring `Lₙ = ℙₙ(θ − θ₀)²` it vanishes and the rate is in `L₂(ℙₙ)`.
No distributional assumption on the errors (mean zero, tails) is needed for this deduction; it
enters only through the maximal inequalities. -/
theorem boundedOuterProb_leastSquares {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (x : ∀ n, Ω n → Fin n → 𝒳)
    (e : ∀ n, Ω n → Fin n → ℝ) (θ0 : 𝒳 → ℝ) (S : ℕ → Set (𝒳 → ℝ)) (θ1 : ℕ → 𝒳 → ℝ)
    (θh : ∀ n, Ω n → 𝒳 → ℝ) (hθh : ∀ n ω, θh n ω ∈ S n) (L : ∀ n, Ω n → (𝒳 → ℝ) → ℝ)
    (hL : ∀ n ω θ, 0 ≤ L n ω θ) (hL0 : ∀ n ω, L n ω θ0 = 0) (δ s : ℕ → ℝ)
    (φ₁ φ₂ : ℕ → ℝ → ℝ) (hφ₁0 : ∀ n δ', 0 ≤ φ₁ n δ') (hφ₂0 : ∀ n δ', 0 ≤ φ₂ n δ') {α C : ℝ}
    (hα : α < 2) (hC : 0 ≤ C) (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hs : ∀ᶠ n in atTop, 0 < s n) (hdisc : ∀ᶠ n in atTop, ∀ ω, L n ω (θ1 n) ≤ δ n ^ 2)
    (hmod₁ : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) (fun ω =>
      multSup (S n) (fun θ => Real.sqrt (L n ω θ)) (s n) (x n ω) (e n ω) θ0 δ') ≤
        ENNReal.ofReal (φ₁ n δ'))
    (hmod₂ : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) (fun ω =>
      devSup (S n) (fun θ => Real.sqrt (L n ω θ)) (s n) (x n ω) (L n ω) θ0 δ') ≤
        ENNReal.ofReal (φ₂ n δ'))
    (hφ₁ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ₁ n (t * δ n) ≤ t ^ α * φ₁ n (δ n))
    (hφ₂ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ₂ n (t * δ n) ≤ t ^ α * φ₂ n (δ n))
    (hrate₁ : ∀ᶠ n in atTop, φ₁ n (δ n) ≤ C * s n * δ n ^ 2)
    (hrate₂ : ∀ᶠ n in atTop, φ₂ n (δ n) ≤ C * s n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((n : ℝ)⁻¹ *
      (sumSq (x n ω) (response (x n ω) θ0 (e n ω)) (θh n ω) -
        sumSq (x n ω) (response (x n ω) θ0 (e n ω)) (θ1 n)) / δ n ^ 2)) :
    BoundedOuterProb μ fun n ω => Real.sqrt (L n ω (θh n ω)) / δ n := by
  refine boundedOuterProb_sieve_rate μ S (fun _ => θ0) θ1 θh hθh
    (fun n ω θ => 2 * empInner (x n ω) (e n ω) (fun z => θ z - θ0 z) - empSq (x n ω) θ θ0)
    (fun n ω θ => -L n ω θ) (fun n ω θ => Real.sqrt (L n ω θ)) (fun _ _ _ => Real.sqrt_nonneg _)
    (fun _ => 0) δ s (fun n δ' => 2 * φ₁ n δ' + φ₂ n δ') hα (C := 3 * C) (by positivity) h1 hδ hs
    (hδ.mono fun n h => h.le) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n ω θ _ _ => ?_
    rw [hL0, Real.sq_sqrt (hL n ω θ)]; ring_nf; rfl
  · filter_upwards [hdisc] with n hn ω
    rw [hL0]; linarith [hn ω]
  · filter_upwards [hmod₁, hmod₂, hs] with n hm1 hm2 hsn
    intro δ' hδ'
    calc outerLIntegral (μ n) (fun ω => ENNReal.ofReal (s n) * penLocSup (S n)
          (fun θ => Real.sqrt (L n ω θ)) (fun _ => 0) 0 (fun θ => (2 * empInner (x n ω) (e n ω)
            (fun z => θ z - θ0 z) - empSq (x n ω) θ θ0) - -L n ω θ) θ0 δ')
        ≤ outerLIntegral (μ n) (fun ω => 2 * multSup (S n) (fun θ => Real.sqrt (L n ω θ)) (s n)
            (x n ω) (e n ω) θ0 δ' + devSup (S n) (fun θ => Real.sqrt (L n ω θ)) (s n) (x n ω)
            (L n ω) θ0 δ') :=
          outerLIntegral_mono fun ω => ofReal_mul_penLocSup_ls_le _ _ hsn.le _ _ _ _ (hL0 n ω) _
      _ ≤ outerLIntegral (μ n) (fun ω => 2 * multSup (S n) (fun θ => Real.sqrt (L n ω θ)) (s n)
            (x n ω) (e n ω) θ0 δ') + outerLIntegral (μ n) (fun ω => devSup (S n)
            (fun θ => Real.sqrt (L n ω θ)) (s n) (x n ω) (L n ω) θ0 δ') :=
          outerLIntegral_add_le _ _
      _ ≤ 2 * ENNReal.ofReal (φ₁ n δ') + ENNReal.ofReal (φ₂ n δ') :=
          add_le_add ((outerLIntegral_const_mul_le _ _).trans (by gcongr; exact hm1 δ' hδ'))
            (hm2 δ' hδ')
      _ = ENNReal.ofReal (2 * φ₁ n δ' + φ₂ n δ') := by
          rw [ENNReal.ofReal_add (by linarith [hφ₁0 n δ']) (hφ₂0 n δ'),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · filter_upwards [hφ₁, hφ₂] with n h1n h2n t ht
    have := h1n t ht; have := h2n t ht
    nlinarith
  · filter_upwards [hrate₁, hrate₂] with n h1n h2n
    nlinarith
  · refine hnear.of_abs_le_mul zero_le_one fun n ω => ?_
    rw [one_mul, lsCrit_eq, lsCrit_eq]
    apply le_of_eq
    congr 3
    ring

/-- **Least squares with fixed design** (§3.4.6, p. 446): the design `xₙ` is deterministic,
`dₙ(θ) = ‖θ − θ₀‖_{ℙₙ,2}` (`empNorm`), and only the multiplier modulus
`E* sup_{θ ∈ Sₙ, ‖θ − θ₀‖ₙ < δ} sₙ|⟨e, θ − θ₀⟩ₙ| ≤ φₙ(δ)` is needed (the book's display on
p. 446 with `sₙ = √n`). If `θ̂ₙ` nearly minimizes the sum of squares relative to `θₙ ∈ Sₙ` and
`‖θₙ − θ₀‖ₙ ≤ δₙ` (approximation error of the sieve; `θₙ = θ₀ ∈ Sₙ` in the book), then
`‖θ̂ₙ − θ₀‖ₙ = O*_P(δₙ)`. -/
theorem boundedOuterProb_leastSquares_fixedDesign {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (x : ∀ n, Fin n → 𝒳)
    (e : ∀ n, Ω n → Fin n → ℝ) (θ0 : 𝒳 → ℝ) (S : ℕ → Set (𝒳 → ℝ)) (θ1 : ℕ → 𝒳 → ℝ)
    (θh : ∀ n, Ω n → 𝒳 → ℝ) (hθh : ∀ n ω, θh n ω ∈ S n) (δ s : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (hφ0 : ∀ n δ', 0 ≤ φ n δ') {α C : ℝ} (hα : α < 2) (hC : 0 ≤ C)
    (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hs : ∀ᶠ n in atTop, 0 < s n) (hdisc : ∀ᶠ n in atTop, empNorm (x n) (θ1 n) θ0 ≤ δ n)
    (hmod : ∀ᶠ n in atTop, ∀ δ', δ n < δ' → outerLIntegral (μ n) (fun ω =>
      multSup (S n) (fun θ => empNorm (x n) θ θ0) (s n) (x n) (e n ω) θ0 δ') ≤
        ENNReal.ofReal (φ n δ'))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * δ n) ≤ t ^ α * φ n (δ n))
    (hrate : ∀ᶠ n in atTop, φ n (δ n) ≤ C * s n * δ n ^ 2)
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((n : ℝ)⁻¹ *
      (sumSq (x n) (response (x n) θ0 (e n ω)) (θh n ω) -
        sumSq (x n) (response (x n) θ0 (e n ω)) (θ1 n)) / δ n ^ 2)) :
    BoundedOuterProb μ fun n ω => empNorm (x n) (θh n ω) θ0 / δ n := by
  have hdev : ∀ n δ' (ω : Ω n), devSup (S n) (fun θ => Real.sqrt (empSq (x n) θ θ0)) (s n)
      (x n) (fun θ => empSq (x n) θ θ0) θ0 δ' = 0 := by
    intro n δ' ω
    simp [devSup]
  refine boundedOuterProb_leastSquares μ (fun n _ => x n) e θ0 S θ1 θh hθh
    (fun n _ θ => empSq (x n) θ θ0) (fun n _ θ => empSq_nonneg _ _ _)
    (fun n _ => empSq_self _ _) δ s φ (fun _ _ => 0) hφ0 (fun _ _ => le_rfl) hα hC h1 hδ hs
    ?_ (by simpa only [empNorm] using hmod) ?_ hφ (Eventually.of_forall fun n t _ => by simp)
    hrate ?_ hnear
  · filter_upwards [hdisc] with n hn ω
    rw [← sq_empNorm]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
  · refine Eventually.of_forall fun n δ' _ => ?_
    refine (outerLIntegral_le_lintegral (U := fun _ => 0) measurable_const
      fun ω => (hdev n δ' ω).le).trans ?_
    simp
  · filter_upwards [hs] with n hn
    positivity

end LeastSquares

/-! ### Non-vacuity -/

section NonVacuity

/-- A sequence bounded by a constant is `O*_P(1)`. -/
theorem boundedOuterProb_of_abs_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} (K : ℝ) (h : ∀ n ω, |X n ω| ≤ K) :
    BoundedOuterProb μ X := fun _ _ => ⟨K, Eventually.of_forall fun n => by
  have : {ω | K < |X n ω|} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact h n ω
  rw [this, measure_empty]; exact zero_le⟩

/-- An outer integral of a function bounded by a constant, under a probability measure. -/
theorem outerLIntegral_le_ofReal_of_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Ω → ℝ≥0∞} {c : ℝ} (h : ∀ ω, T ω ≤ ENNReal.ofReal c) :
    outerLIntegral μ T ≤ ENNReal.ofReal c :=
  (outerLIntegral_le_lintegral (U := fun _ => ENNReal.ofReal c) measurable_const h).trans
    (by simp)

/-- The toy model of the examples: `Mₙ(θ) = −θ² + 2θξₙ`, `M̄ₙ(θ) = −θ²`, `ξₙ = Z/√n`, `|Z| ≤ 1`;
the centered increment is `√n (Wₙ(θ) − Wₙ(0)) = 2θZ`. -/
theorem toy_increment {Z θ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * (((-θ ^ 2 + 2 * θ * (Z / Real.sqrt n)) - -θ ^ 2) -
      ((-(0 : ℝ) ^ 2 + 2 * 0 * (Z / Real.sqrt n)) - -(0 : ℝ) ^ 2)) = 2 * θ * Z := by
  have : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  field_simp
  ring

theorem toy_rate {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * (1 / Real.sqrt n) ^ 2 = 1 / Real.sqrt n := by
  have : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  field_simp

/-- **Non-vacuity of Theorem 3.4.1** (`boundedOuterProb_sieve_rate`): on any probability space,
for any `Z` with `|Z| ≤ 1`, the exact maximizer `θ̂ₙ = Z/√n` of `Mₙ(θ) = −θ² + 2θZ/√n` over
`Θ = ℝ` satisfies all hypotheses with `M̄ₙ(θ) = −θ²`, `dₙ(θ) = |θ|`, `θₙ = θₙ,₀ = 0`,
`δₙ = 1/√n`, `φₙ(δ) = 2δ`, `α = 1`, `C = 2`, `δ̄ₙ = 0`, and the theorem gives
`√n |θ̂ₙ| = O*_P(1)`. -/
theorem sieve_rate_nonvacuous {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (Z : Ω → ℝ) (hZ : ∀ ω, |Z ω| ≤ 1) :
    BoundedOuterProb (fun _ => Pr) fun n ω => |Z ω / Real.sqrt n| / (1 / Real.sqrt n) := by
  refine boundedOuterProb_sieve_rate (fun _ => Pr) (fun _ => (univ : Set ℝ)) (fun _ => 0)
    (fun _ => 0) (fun n ω => Z ω / Real.sqrt n) (fun _ _ => mem_univ _)
    (fun n ω θ => -θ ^ 2 + 2 * θ * (Z ω / Real.sqrt n)) (fun _ _ θ => -θ ^ 2)
    (fun _ _ θ => |θ|) (fun _ _ _ => abs_nonneg _) (fun _ => 0) (fun n => 1 / Real.sqrt n)
    (fun n => Real.sqrt n) (fun _ δ' => 2 * δ') (α := 1) (C := 2) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ => mem_univ _) ?_ ?_ ?_
    (Eventually.of_forall fun n ω θ _ _ => by simp [sq_abs])
    (Eventually.of_forall fun n ω => by simp) ?_
    (Eventually.of_forall fun n t _ => by rw [Real.rpow_one]; ring_nf; rfl) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos one_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn δ' hδ'
    have hδ'0 : 0 < δ' := lt_trans (by positivity) hδ'
    refine outerLIntegral_le_ofReal_of_le Pr fun ω => ?_
    unfold penLocSup
    rw [ENNReal.mul_iSup]
    refine iSup_le fun θ => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hθ => ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)),
      ← abs_mul, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)), toy_increment hn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul, abs_two]
    have := hZ ω
    have h2 := hθ.2.1
    nlinarith [abs_nonneg θ, abs_nonneg (Z ω)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [mul_assoc, toy_rate hn]
  · refine boundedOuterProb_of_abs_le 0 fun n ω => ?_
    rw [max_eq_left, abs_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith [sq_nonneg (Z ω / Real.sqrt n)]

/-- **Non-vacuity of Theorem 3.4.6** (`penalized_rate`): the toy model of
`sieve_rate_nonvacuous` with the penalty `J(θ) = |θ|`, `λₙ = λ̂ₙ = 1/√n`, shift `c = 0`,
`Eₙ = Ωₙ`, and the exact maximizer `θ̂ₙ = ξₙ/(1 + λₙ²)` of the penalized criterion
`−θ² + 2θξₙ − λₙ²θ²`. -/
theorem penalized_rate_nonvacuous {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (Z : Ω → ℝ) (hZ : ∀ ω, |Z ω| ≤ 1) :
    ∀ ε, 0 < ε → ∃ R : ℝ, ∀ᶠ (n : ℕ) in atTop,
      Pr {ω | 1 / Real.sqrt n ≤ 1 / Real.sqrt n ∧
        0 < |Z ω / Real.sqrt n / (1 + (1 / Real.sqrt n) ^ 2)| ∧
        R * (1 / Real.sqrt n + 1 / Real.sqrt n * |(0 : ℝ)|) <
          max |Z ω / Real.sqrt n / (1 + (1 / Real.sqrt n) ^ 2)|
            (1 / Real.sqrt n * |Z ω / Real.sqrt n / (1 + (1 / Real.sqrt n) ^ 2)|)} ≤
        ENNReal.ofReal ε := by
  refine penalized_rate (fun _ => Pr) (fun _ => (univ : Set ℝ)) (fun _ => 0) (fun _ => 0)
    (fun n ω => Z ω / Real.sqrt n / (1 + (1 / Real.sqrt n) ^ 2)) (fun _ _ => mem_univ _)
    (fun n ω θ => -θ ^ 2 + 2 * θ * (Z ω / Real.sqrt n)) (fun _ _ θ => -θ ^ 2)
    (fun _ _ θ => |θ|) (fun _ _ θ => |θ|) (fun _ _ _ => abs_nonneg _)
    (fun n => 1 / Real.sqrt n) (fun _ => by positivity) (fun n _ => 1 / Real.sqrt n)
    (fun _ => univ) (fun _ => 0) (fun n => 1 / Real.sqrt n) (fun n => Real.sqrt n)
    (fun _ δ' => 2 * δ') le_rfl one_pos (α := 1) (C := 2) (by norm_num) (by norm_num) ?_ ?_
    (Eventually.of_forall fun n ω θ _ _ => by simp [sq_abs])
    (Eventually.of_forall fun n ω => by simp) (by simp) ?_
    (Eventually.of_forall fun n t _ => by rw [Real.rpow_one]; ring_nf; rfl) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos one_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [eventually_ge_atTop 1] with n hn δ' hδ'
    have hδ'0 : 0 < δ' := lt_trans (by positivity) hδ'
    refine outerLIntegral_le_ofReal_of_le Pr fun ω => ?_
    rw [indicator_univ]
    refine iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_
    rw [zero_mul, sub_zero, toy_increment hn]
    have := hZ ω
    have h2 := hθ.2.1
    have h3 : θ * Z ω ≤ |θ| * |Z ω| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg θ, abs_nonneg (Z ω)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [mul_assoc, toy_rate hn]
  · refine boundedOuterProb_of_abs_le 0 fun n ω => ?_
    rw [max_eq_left, abs_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    set l := 1 / Real.sqrt n
    set ξ := Z ω / Real.sqrt n
    have hl : 0 < 1 + l ^ 2 := by positivity
    set th := ξ / (1 + l ^ 2) with hth
    have key : (1 + l ^ 2) * th = ξ := by rw [hth]; field_simp
    have k2 : (1 + l ^ 2) * th ^ 2 = th * ξ := by rw [← key]; ring
    simp only [abs_zero, sq_abs]
    nlinarith [k2, sq_nonneg th, mul_nonneg (sq_nonneg l) (sq_nonneg th)]

/-- **Non-vacuity of Addendum 3.4.3** (`boundedOuterProb_sieve_rate_of_shift`): the toy model of
`sieve_rate_nonvacuous` with `J = 0`, `c = 0`, `Eₙ = Ωₙ`. -/
theorem sieve_rate_of_shift_nonvacuous {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (Z : Ω → ℝ) (hZ : ∀ ω, |Z ω| ≤ 1) :
    BoundedOuterProb (fun _ => Pr) fun n ω => |Z ω / Real.sqrt n| / (1 / Real.sqrt n) := by
  refine boundedOuterProb_sieve_rate_of_shift (fun _ => Pr) (fun _ => (univ : Set ℝ))
    (fun _ => 0) (fun _ => 0) (fun n ω => Z ω / Real.sqrt n) (fun _ _ => mem_univ _)
    (fun n ω θ => -θ ^ 2 + 2 * θ * (Z ω / Real.sqrt n)) (fun _ _ θ => -θ ^ 2)
    (fun _ _ θ => |θ|) (fun _ _ _ => abs_nonneg _) (fun _ => univ) (fun _ => 0)
    (fun n => 1 / Real.sqrt n) (fun n => Real.sqrt n) (fun _ δ' => 2 * δ') le_rfl one_pos
    (α := 1) (C := 2) (by norm_num) (by norm_num) ?_ ?_
    (Eventually.of_forall fun n => by positivity)
    (Eventually.of_forall fun n ω θ _ _ => by simp [sq_abs])
    (Eventually.of_forall fun n ω => by simp) (by simp) ?_
    (Eventually.of_forall fun n t _ => by rw [Real.rpow_one]; ring_nf; rfl) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos one_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · filter_upwards [eventually_ge_atTop 1] with n hn δ' hδ'
    refine outerLIntegral_le_ofReal_of_le Pr fun ω => ?_
    rw [indicator_univ]
    refine iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_
    rw [zero_mul, sub_zero, toy_increment hn]
    have := hZ ω
    have h2 := hθ.2.1
    have h3 : θ * Z ω ≤ |θ| * |Z ω| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg θ, abs_nonneg (Z ω)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [mul_assoc, toy_rate hn]
  · refine boundedOuterProb_of_abs_le 0 fun n ω => ?_
    rw [max_eq_left, abs_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith [sq_nonneg (Z ω / Real.sqrt n)]

/-- The Bernstein "norm" of a function bounded by `b`: `‖f‖²_{P,B} ≤ 2(e^b − 1 − b)` under a
probability measure. -/
theorem bernsteinFunSq_le_of_abs_le {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] {f : 𝒳 → ℝ} {b : ℝ} (hf : ∀ z, |f z| ≤ b) :
    bernsteinFunSq P f ≤ ENNReal.ofReal (2 * (Real.exp b - 1 - b)) := by
  have hk : ∀ z, bernsteinKernel 1 (f z) ≤ 2 * (Real.exp b - 1 - b) := by
    intro z
    rw [bernsteinKernel, one_mul]
    set a := |f z|
    have ha : 0 ≤ a := abs_nonneg _
    have hab : a ≤ b := hf z
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : 1 ≤ Real.exp a := Real.one_le_exp ha
    nlinarith
  calc bernsteinFunSq P f ≤ ∫⁻ _, ENNReal.ofReal (2 * (Real.exp b - 1 - b)) ∂P :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hk z)
    _ = _ := by simp

/-- `√(1 + log N) ≤ 2` for `N ≤ 2` brackets. -/
theorem entropyIntegrand_le_two {N : ℕ∞} (hN : N ≤ 2) : entropyIntegrand N ≤ ENNReal.ofReal 2 := by
  have hne : N ≠ ⊤ := ne_top_of_le_ne_top (by decide) hN
  have hle : N.toNat ≤ 2 := by
    have := ENat.toNat_le_toNat hN (by decide)
    simpa using this
  have hlog : Real.log (N.toNat : ℝ) ≤ 1 := by
    interval_cases h : N.toNat
    · simp
    · simp
    · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢; linarith
  simp only [entropyIntegrand, hne, ite_false]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_le_left (by norm_num)]
  linarith

/-- **A nondegenerate witness for the bracketing form of Theorem 3.4.1**
(`boundedOuterProb_sieve_rate_bracketing`): i.i.d. data (here uniform on `[0, 1)`), two
candidate criteria on `Θ = Bool`, `m_true = 0` and `m_false(z) = cos z − P cos − 1`, so that
`P m_false − P m_true = −1`; `θ̂ₙ` is the exact empirical maximizer (random), `θₙ = θₙ,₀ = true`,
`dₙ(true) = 0`, `dₙ(false) = 1`, `δₙ = 1/√n`, `K_B = 7` (`|m_false| ≤ 3`), at most two
zero-width brackets, `ψₙ(δ) = 14δ`, `β = 1`, `C₀ = 14`. The conclusion
`√n 1{θ̂ₙ = false} = O*_P(1)` is not automatic. -/
theorem sieve_rate_bracketing_nonvacuous : ∃ (Ω : Type) (_ : MeasurableSpace Ω)
    (Pr : Measure Ω) (X : ℕ → Ω → ℝ), BoundedOuterProb (fun _ => Pr) fun n ω =>
      (if (n : ℝ)⁻¹ * ∑ i : Fin n,
          (Real.cos (X i ω) - ∫ z, Real.cos z ∂(Pr.map (X 0)) - 1) ≤ 0 then (0 : ℝ) else 1) /
        (1 / Real.sqrt n) := by
  obtain ⟨Ω, mΩ, Pr, X, hM⟩ := MaximumLikelihood.OneRadius.exists_iidModel
  have := hM.probability
  set P := Pr.map (X 0) with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hM.measurable_obs 0).aemeasurable).2 inferInstance
  have hlaw : ∀ i, Pr.map (X i) = P := fun i => by rw [hP, hM.law_obs i, hM.law_obs 0]
  set c := ∫ z, Real.cos z ∂P with hc
  have hcos : Integrable Real.cos P :=
    Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one z)
  have hc1 : |c| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := Real.cos) (C := 1)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one z)
    simpa using this
  set g : ℝ → ℝ := fun z => Real.cos z - c - 1 with hg
  have hgm : Measurable g := (Real.continuous_cos.measurable.sub_const _).sub_const _
  have hgi : Integrable g P := (hcos.sub (integrable_const c)).sub (integrable_const 1)
  have hgint : ∫ z, g z ∂P = -1 := by
    have h1 : Integrable (fun z => Real.cos z - c) P := hcos.sub (integrable_const c)
    simp only [hg]
    rw [integral_sub h1 (integrable_const 1), integral_sub hcos (integrable_const c)]
    simp [← hc]
  have hg3 : ∀ z, |g z| ≤ 3 := by
    intro z
    have := Real.abs_cos_le_one z
    simp only [hg]
    rw [abs_le] at this hc1 ⊢
    constructor <;> linarith
  have hgB : bernsteinFun P g ≤ ENNReal.ofReal 7 := by
    rw [bernsteinFun_le_ofReal_iff P g (by norm_num)]
    refine (bernsteinFunSq_le_of_abs_le P hg3).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h3 := Real.exp_one_lt_three
    have h0 := Real.exp_pos 1
    have : Real.exp 1 ^ 3 < 27 := by
      have := pow_lt_pow_left₀ h3 h0.le (by norm_num : (3 : ℕ) ≠ 0); norm_num at this; linarith
    rw [he]; linarith
  have hgfin : bernsteinFun P g < ⊤ := lt_of_le_of_lt hgB ENNReal.ofReal_lt_top
  have hB0 : bernsteinFun P (0 : ℝ → ℝ) = 0 := by
    rw [bernsteinFun, BracketChain.bernsteinFunSq_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  set m : ℕ → Bool → ℝ → ℝ := fun _ θ z => if θ then 0 else g z with hm
  have hmt : ∀ n, m n true = 0 := fun n => by funext z; simp [hm]
  have hmf : ∀ n, m n false = g := fun n => by funext z; simp [hm]
  have hdiff : ∀ n θ, (fun z => m n θ z - m n true z) = m n θ := fun n θ => by
    funext z; simp [hm]
  set θh : ℕ → Ω → Bool := fun n ω =>
    if (n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω) ≤ 0 then true else false with hθh
  refine ⟨Ω, mΩ, Pr, X, ?_⟩
  suffices key : BoundedOuterProb (fun _ => Pr) fun n ω =>
      (if θh n ω then (0 : ℝ) else 1) / (1 / Real.sqrt n) by
    refine key.of_abs_le_mul zero_le_one fun n ω => le_of_eq ?_
    rw [one_mul]
    congr 2
    simp only [hθh, hg]
    split_ifs <;> simp_all
  refine boundedOuterProb_sieve_rate_bracketing hM.measurable_obs hM.indep hlaw m
    (fun _ => (univ : Set Bool)) (fun _ => true) (fun _ => true)
    (Eventually.of_forall fun n => ⟨fun θ _ => by
      cases θ
      · simp only [hmf]; exact hgi
      · simp only [hmt]; exact integrable_const 0, by simp only [hmt]; exact integrable_const 0⟩)
    θh (fun _ _ => mem_univ _) (fun _ θ => if θ then 0 else 1)
    (fun _ θ => by cases θ <;> simp) (fun _ => 0) (fun n => 1 / Real.sqrt n)
    (fun _ δ' => 14 * max δ' 0) (fun _ _ => by positivity) (β := 1) (K_B := 7) (C₀ := 14)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    (Eventually.of_forall fun _ => mem_univ _) ?_ (Eventually.of_forall fun _ => by positivity)
    ?_ (Eventually.of_forall fun _ => by rw [sub_self]; positivity) ?_
  · refine Eventually.of_forall fun n θ _ => ?_
    rw [hdiff n θ]
    cases θ
    · simp only [hmf]; exact ⟨hgm, by simpa using hgB⟩
    · simp only [hmt]; exact ⟨measurable_const, by rw [hB0]; exact zero_le⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn δ' hδ'
    have hδ'0 : 0 < δ' := lt_trans (by positivity) hδ'
    have hN : ∀ ε ∈ Ioc (0 : ℝ) (7 * δ'), entropyIntegrand (bracketingNumber
        (BernsteinAdmissible P) (bernsteinBracketSize P) (ENNReal.ofReal ε)
        ((fun θ z => m n θ z - m n true z) '' {θ | θ ∈ (univ : Set Bool) ∧
          (if θ then (0 : ℝ) else 1) < δ'})) ≤ ENNReal.ofReal 2 := by
      intro ε hε
      apply entropyIntegrand_le_two
      refine iInf₂_le_of_le 2 ⟨fun i => (m n (decide (i = 0)), m n (decide (i = 0))),
        fun i => ⟨⟨?_, ?_, ?_, ?_⟩, le_rfl, ?_⟩, fun f hf => ?_⟩ (by norm_num)
      · by_cases h : i = 0 <;> simp [h, hmt, hmf, hgm, measurable_zero]
      · by_cases h : i = 0 <;> simp [h, hmt, hmf, hgm, measurable_zero]
      · by_cases h : i = 0 <;> simp [h, hmt, hmf, hB0, hgfin]
      · by_cases h : i = 0 <;> simp [h, hmt, hmf, hB0, hgfin]
      · rw [bernsteinBracketSize, sub_self, hB0]; exact ENNReal.ofReal_pos.2 hε.1
      · obtain ⟨θ, -, rfl⟩ := hf
        beta_reduce
        rw [hdiff n θ]
        cases θ
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
    calc bBracketingIntegral P (7 * δ') _
        ≤ ∫⁻ _ in Ioc (0 : ℝ) (7 * δ'), ENNReal.ofReal 2 :=
          setLIntegral_mono measurable_const hN
      _ = ENNReal.ofReal (14 * max δ' 0) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num),
            max_eq_left hδ'0.le]
          ring_nf
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have h0 : 0 < 1 / Real.sqrt n := by positivity
    rw [Real.rpow_one, max_eq_left (by positivity), max_eq_left h0.le]
    exact le_of_eq (by ring)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : 0 < 1 / Real.sqrt n := by positivity
    rw [max_eq_left h0.le, mul_assoc, toy_rate hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos one_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · refine Eventually.of_forall fun n θ _ hθ => ?_
    cases θ
    · simp only [hmf, hmt]; rw [hgint]; simp
    · simp at hθ
  · refine boundedOuterProb_of_abs_le 0 fun n ω => ?_
    rw [max_eq_left, abs_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    simp only [hθh]
    split_ifs with h
    · simp
    · simp only [hmt, hmf]
      simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, zero_sub, neg_nonpos]
      exact (not_le.1 h).le

end NonVacuity

section LSNonVacuity

open ConvexRegression

theorem empSq_unit {n : ℕ} (hn : 1 ≤ n) (θ : Unit → ℝ) :
    empSq (fun _ : Fin n => ()) θ 0 = θ () ^ 2 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [empSq, Pi.zero_apply, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem empInner_unit {n : ℕ} (e : Fin n → ℝ) (θ : Unit → ℝ) :
    empInner (fun _ : Fin n => ()) e (fun z => θ z - (0 : Unit → ℝ) z) =
      θ () * ((n : ℝ)⁻¹ * ∑ i, e i) := by
  simp only [empInner, Pi.zero_apply, sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Non-vacuity of the least-squares theorems** (`boundedOuterProb_leastSquares_fixedDesign`,
hence `boundedOuterProb_leastSquares`): location model on the one-point design space
`𝒳 = Unit` (every regression function is a constant), `θ₀ = 0`, errors `eₙ` with
`|∑ eᵢ| ≤ √n` (for example a single error bounded by `1`), and `θ̂ₙ` the exact least-squares
estimator (the sample mean of the errors); `δₙ = 1/√n`, `φₙ(δ) = δ`, `α = 1`, `C = 1`. -/
theorem leastSquares_nonvacuous {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (e : ∀ n, Ω → Fin n → ℝ)
    (he : ∀ n ω, |∑ i, e n ω i| ≤ Real.sqrt n) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      empNorm (fun _ : Fin n => ()) (fun _ => (n : ℝ)⁻¹ * ∑ i, e n ω i) 0 / (1 / Real.sqrt n) := by
  refine boundedOuterProb_leastSquares_fixedDesign (fun _ => Pr) (fun n _ => ()) e 0
    (fun _ => univ) (fun _ => 0) (fun n ω _ => (n : ℝ)⁻¹ * ∑ i, e n ω i)
    (fun _ _ => mem_univ _) (fun n => 1 / Real.sqrt n) (fun n => Real.sqrt n)
    (fun _ δ' => max δ' 0) (fun _ _ => le_max_right _ _) (α := 1) (C := 1) (by norm_num)
    zero_le_one (Eventually.of_forall fun _ => mem_univ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos one_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  · refine Eventually.of_forall fun n => ?_
    simp [empNorm, empSq]
  · filter_upwards [eventually_ge_atTop 1] with n hn δ' hδ'
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    refine outerLIntegral_le_ofReal_of_le Pr fun ω => ?_
    refine iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_
    have hd : |θ ()| < δ' := by
      have h : empNorm (fun _ : Fin n => ()) θ 0 < δ' := hθ.2
      unfold empNorm at h
      rwa [empSq_unit hn, Real.sqrt_sq_eq_abs] at h
    show Real.sqrt n * |empInner (fun _ : Fin n => ()) (e n ω) (fun z => θ z - (0 : Unit → ℝ) z)|
      ≤ max δ' 0
    rw [empInner_unit, abs_mul, abs_mul,
      abs_of_nonneg (a := (n : ℝ)⁻¹) (inv_nonneg.2 (Nat.cast_nonneg n))]
    have hnn : Real.sqrt n * (n : ℝ)⁻¹ * |∑ i, e n ω i| ≤ 1 := by
      have h1 := he n ω
      have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have h3 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, div_le_one h3]
      nlinarith
    have := abs_nonneg (θ ())
    calc Real.sqrt n * (|θ ()| * ((n : ℝ)⁻¹ * |∑ i, e n ω i|))
        = |θ ()| * (Real.sqrt n * (n : ℝ)⁻¹ * |∑ i, e n ω i|) := by ring
      _ ≤ |θ ()| * 1 := mul_le_mul_of_nonneg_left hnn this
      _ ≤ max δ' 0 := by rw [mul_one]; exact hd.le.trans (le_max_left _ _)
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have : 0 ≤ 1 / Real.sqrt n := by positivity
    rw [Real.rpow_one, max_eq_left (by positivity), max_eq_left this]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [max_eq_left (by positivity), one_mul, toy_rate hn]
  · refine boundedOuterProb_of_abs_le 0 fun n ω => ?_
    rw [max_eq_left, abs_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have h3 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    set c := (n : ℝ)⁻¹ * ∑ i, e n ω i with hc
    have hsum : ∑ i, e n ω i = n * c := by rw [hc]; field_simp
    have key : sumSq (fun _ : Fin n => ()) (response (fun _ => ()) 0 (e n ω)) (fun _ => c) -
        sumSq (fun _ : Fin n => ()) (response (fun _ => ()) 0 (e n ω)) 0 = -(n * c ^ 2) := by
      simp only [sumSq, response, Pi.zero_apply, zero_add, sub_zero]
      rw [← Finset.sum_sub_distrib]
      have : ∀ i, (e n ω i - c) ^ 2 - e n ω i ^ 2 = c ^ 2 - 2 * c * e n ω i := fun i => by ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum]
      ring
    rw [key]
    have : 0 ≤ (n : ℝ)⁻¹ * (n * c ^ 2) := by positivity
    linarith

end LSNonVacuity

end EmpiricalProcess.SievedMEstimators
