/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.Defs
import EmpiricalProcess.Bracketing.L2Aux

/-!
# Rate of convergence and linearization of M-estimators

van der Vaart and Wellner (2023), §3.2.2 "Rate of Convergence" (pp. 397–401), §3.2.3
"Examples" (pp. 402–407) and §3.2.4 "Linearization" (pp. 407–415). This file continues
`EmpiricalProcess/Weak/Argmax.lean` (§3.2.1).

## Encodings (the library's own conventions)

* **Stochastic order symbols in outer probability.** Outer probability is the measure of an
  arbitrary set. `BoundedOuterProb μ X` is `Xₙ = O*_P(1)` in the `limsup` form ("for every
  `ε > 0` there is `K` with `P*(|Xₙ| > K) ≤ ε` eventually"); `TendstoZeroOuterProb μ X` is
  `Xₙ → 0` in outer probability (Definition 1.9.1 (i), p. 52); `LittleOOuterProb μ X a` is
  `Xₙ = o*_P(aₙ)` (`P*(|Xₙ| > η aₙ) → 0` for every `η > 0`). Random elements are arbitrary
  maps on probability spaces `(Ωₙ, μₙ)`; no measurability is assumed anywhere.
* **Distance to `θ₀`.** In Theorem 3.2.5 the semimetric enters only through `d θ = d(θ, θ₀) ≥ 0`;
  by the footnote on p. 397 `d²(·, θ₀)` may be any nonnegative function, which this covers.
* **Modulus.** The book's `E* sup_{d(θ,θ₀)<δ} |(Mₙ − M)(θ) − (Mₙ − M)(θ₀)| ≲ φₙ(δ)/√n` is stated
  with `√n` moved to the left (`locSup`), with an explicit constant `C ≥ 0`.
* **Near maximization.** In Theorem 3.2.5, `Mₙ(θ̂ₙ) ≥ Mₙ(θ₀) − O_P(rₙ⁻²)` is
  `(rₙ²(Mₙ(θ₀) − Mₙ(θ̂ₙ)))⁺ = O*_P(1)`. In Theorem 3.2.16, `Mₙ(θ̂ₙ) ≥ sup_Θ Mₙ − o_P(rₙ⁻²)` is
  `P*(∃ θ ∈ Θ, Mₙ(θ̂ₙ) + η rₙ⁻² < Mₙ(θ)) → 0` for every `η > 0`, as in `Argmax.lean`.
* **Euclidean structure (§3.2.4).** The parameter lies in a real inner product space `E`; `h'Z`
  is `⟪h, Z⟫`; the second-derivative matrix is a continuous linear `V : E → E` that is symmetric
  (`⟪Vx, y⟫ = ⟪x, Vy⟫`) and strictly negative definite in the coercive form `⟪Vh, h⟫ ≤ −c‖h‖²`
  (in finite dimension this is equivalent to negative definiteness); `V⁻¹` is any right inverse
  `Vinv` (`V (Vinv z) = z`), which exists in finite dimension. "Twice continuously
  differentiable at θ₀" is replaced by the two-term expansion
  `M(θ₀ + h) = M(θ₀) + ½ h'Vh + o(‖h‖²)`, which the footnote on p. 407 says suffices.
* **The remainder** of the stochastic differentiability condition of Theorem 3.2.16 is
  `linRem`, and its rate `‖θ − θ₀‖ + rₙ‖θ − θ₀‖² + rₙ⁻¹` is `linRate`.

## Numbered items: status

* **Theorem 3.2.5** (p. 397): proved. The general form is
  `boundedOuterProb_rate_mul_dist_general`: general normalizer `sₙ` in place of `√n`; random,
  `n`-dependent centring `M̄ₙ`, discrepancy `dₙ` and centre `θₙ,₀`; modulus only at radii
  `δ > 1/rₙ`; the power condition only through the scaling bound `φₙ(t/rₙ) ≤ t^α φₙ(1/rₙ)`;
  all hypotheses only for large `n`. Its non-asymptotic form for one `n` is
  `measure_two_pow_lt_le_of_scaling` (built from `measure_shell_le_of_scaling` and
  `exists_shell`, the peeling of p. 398 in the style of
  `ConvexRegression.measure_two_pow_mul_lt_empNorm_le`, here for general criteria). The book's
  statement is the special case `boundedOuterProb_rate_mul_dist`, its last assertion
  (no consistency needed when the conditions hold for every `θ` and `δ`)
  `boundedOuterProb_rate_mul_dist_of_global`; `measure_two_pow_lt_le` and `measure_shell_le`
  are the book-form one-`n` statements. The book's proof assumes exact maximization "for
  simplicity"; here the `O_P(rₙ⁻²)` slack is handled.
* **Relation to Theorem 3.4.1** (p. 430). The book (p. 397) calls Theorem 3.2.5 a special case
  of the theorems of Chapter 3.4. This holds for its last assertion: the whole `η₀ = ∞` case of
  `boundedOuterProb_rate_mul_dist_general` (with `dₙ ≥ 0` for every `n`) is a direct instance
  of the library's `SievedMEstimators.boundedOuterProb_sieve_rate` with `Sₙ = Θ`,
  `θₙ = θₙ,₀`, `δₙ = 1/rₙ`, the criteria divided by `c` (`Mₙ/c`, `M̄ₙ/c`), modulus bound
  `φₙ' = C φₙ / c`, rate constant `C/c`, and that statement's lower radius `δ̄ₙ = 0`. The
  localized first assertion is not a direct instance: Theorem 3.4.1 requires the drift on the
  whole sieve and has no consistency hypothesis, so the general form here proves it directly.
  Since `SievedMEstimators.lean` imports this file, nothing here is derived from
  `SievedMEstimators.boundedOuterProb_sieve_rate`.
* **Corollary 3.2.6** (p. 399): proved, `boundedOuterProb_rate_mul_dist_iid`, for
  `Mₙ = ℙₙ m_θ`, `M = P m_θ`, with integrable `m_θ` and the modulus `E*‖𝔾ₙ‖_{𝓜_δ} ≤ C φ(δ)`
  (`empProcSup`); the sample maps are arbitrary. General form
  `boundedOuterProb_rate_mul_dist_iid_general` (`m_{n,θ}`, `θₙ,₀`, `dₙ`, `φₙ` depending on `n`,
  scaling bound at `1/rₙ`, eventual hypotheses, neighborhood `η₀ ∈ (0, ∞]`).
* **Theorem 3.2.10** (pp. 400–401): proved in `Statistics/ArgmaxLimits.lean` from the
  convergence of the centered localized process, uniqueness of the maximizer and tightness as
  hypotheses: `ArgmaxLimits.weakConv_argmax_of_quadExpansion`,
  `ArgmaxLimits.weakConv_argmax_of_rate_of_quadExpansion` (with the rate of Theorem 3.2.5 here
  as input) and the general `ArgmaxLimits.weakConv_localCrit_argmax_add_drift`. That convergence
  is derived from the hypotheses of Theorem 2.11.24 (`Statistics/ArgmaxChangingClasses.lean`) or
  Theorem 2.11.25 (`Statistics/ArgmaxChangingClassesBracketing.lean`) on the localized classes.
  Not formalized: (3.2.7)–(3.2.9) and the derivation of those hypotheses from them, and
  Proposition A.2.25 (unique maximizers of Gaussian processes).
* **Example 3.2.12** (p. 402): the statement of its penultimate paragraph, the maximizer
  `−V⁻¹Δ` of `h ↦ h'Δ + ½ h'Vh` with quadratic separation, `quad_add_le_quad_max`. For `α = 1`
  the bracketing, envelope and `L₂` conditions and the conclusion of Theorem 3.2.22 are in
  `Statistics/MEstimatorsNormalityLipschitz.lean`; the case `α < 1` and the limit law through
  Theorem 3.2.10 are not formalized.
* **Examples 3.2.13–3.2.15** (pp. 402–407): the cube-root argmax step of Example 3.2.13 is
  `ArgmaxLimits.weakConv_cubeRoot_argmax`; Example 3.2.14 fits
  `ArgmaxLimits.weakConv_localCrit_argmax_add_drift`. The Brownian-motion limits come from
  Theorems 2.11.24 and 2.11.25, both proved (`Donsker/ChangingClasses.lean`,
  `Donsker/BracketingArrays.lean`); for the localized classes of Examples 3.2.13–3.2.15 the
  bracketing route is used (`weakConv_localCrit_of_changingClassBracketing`, and
  `weakConv_of_changingClassBracketing` for classes depending on `n`). Examples 3.2.14 and 3.2.15
  are `MonotoneDensity.weakConv_switchingArgmax_of_antitoneOn_Ici` and
  `CurrentStatus.weakConv_currentStatusArgmax_prod`, with every input of the argmax argument
  derived. Not formalized: Problem 3.2.5 and the switching relations.
* **Theorem 3.2.16** (p. 407): proved, `tendstoZero_linearization`; its last assertion (the
  condition only along `θ̃ₙ = θ₀ + O*_P(rₙ⁻¹)` when `rₙ(θ̂ₙ − θ₀)` is uniformly tight) is
  `tendstoZero_linearization_of_rate`. The book's proof: `boundedOuterProb_rate_of_linearization`
  (rate by completing the square) and `tendstoZero_linearization_core` (comparison with
  `θ₀ − rₙ⁻¹V⁻¹Zₙ`), with the expansion (3.2.17) at one sample point `abs_expansion_le`.
* **Example 3.2.18** (p. 409): `tendstoZero_mul_sub_add_of_concaveOn` in
  `Statistics/MEstimatorsConcave.lean`, proved in the form of Problem 3.2.4.
* **(3.2.19) and Theorem 3.2.20** (p. 410): in `Statistics/MEstimatorsNormality.lean`
  (`littleO_empProc_linDiff_of_isDonsker`, `tendstoZero_sqrt_mul_sub_add_of_isDonsker` and the
  `IsDonskerL2` forms).
* **(3.2.21), Theorem 3.2.22 and Corollary 3.2.24** (pp. 411–413): in
  `Statistics/MEstimatorsNormalityLocal.lean` (`tendstoZero_localRem`,
  `tendstoZero_sqrt_mul_sub_add_localScore`) and `Statistics/MEstimatorsNormalityCLT.lean`
  (`weakConv_localScoreCoords`, `weakConv_sqrt_mul_sub`); the asymptotic tightness of the
  localized processes and the `√n`-rate enter as hypotheses there. Non-vacuity:
  `Statistics/MEstimatorsNormalityExamples.lean`. Both hypotheses are derived from the
  bracketing condition (3.2.9) in `Statistics/MEstimatorsNormalityBracketing.lean`
  (`tendstoZero_sqrt_mul_sub_add_localScore_of_bracketing`,
  `weakConv_sqrt_mul_sub_of_bracketing`).
* **Examples 3.2.25–3.2.27** (pp. 413–415): Example 3.2.25 up to its last step (the
  replacement of `𝔾ₙṁ_{n,θ₀}` by `𝔾ₙṁ_θ₀`) is
  `tendstoZero_sqrt_mul_sub_add_localScore_of_lipschitz` in
  `Statistics/MEstimatorsNormalityLipschitz.lean`. There the covariance condition `hcov`
  (`P(√n(m_{θ₀+g/√n} − m_{θ₀+h/√n}))² → ⟪Σ(g − h), g − h⟫`) is an extra hypothesis: the book
  derives it, with `Σ = P ṁ_θ₀ ṁ_θ₀'`, from differentiability in quadratic mean
  `P(m_θ − m_θ₀ − (θ − θ₀)'ṁ_θ₀)² = o(‖θ − θ₀‖²)`, and that derivation is not formalized.
  Examples 3.2.26–3.2.27 are not formalized.
* **Problems 3.2.1–3.2.6** (pp. 415–416): not formalized (the separation part of
  Problem 3.2.2 is `exists_sep_of_upperSemicontinuous` in `Argmax.lean`; Problem 3.2.4 is the
  form of Example 3.2.18 in `Statistics/MEstimatorsConcave.lean`; Problem 3.2.5 is used in
  Examples 3.2.14–3.2.15).

## Deviations

* Theorem 3.2.16: the book's implicit `rₙ → ∞` is an explicit hypothesis (the proof applies the
  differentiability condition to `θ₀ − rₙ⁻¹V⁻¹Zₙ`, which must be `o*_P(1)`). `Θ` is any set with
  `θ₀` in its interior (the book: open); the comparison point is replaced by `θ₀` when it falls
  outside `Θ` (`barTheta`), an event of vanishing outer probability. The stochastic
  differentiability condition is required for `Θ`-valued sequences only.
* Theorem 3.2.5: the drift condition `M(θ) − M(θ₀) ≲ −d²(θ, θ₀)` is required on
  `{d(θ, θ₀) < η}` and the modulus for `0 < δ < η`, a concrete form of "a neighborhood" and
  "sufficiently small δ". In the book-form statements the power condition on `φₙ` is used for
  all `0 < δ ≤ δ'` and the modulus and rate conditions are imposed for `n ≥ 1` only; the
  general form `boundedOuterProb_rate_mul_dist_general` needs them only as described above.
* Theorems 3.2.5 and 3.2.16 use the `limsup` form of `O*_P` (`BoundedOuterProb`), weaker than
  uniform tightness for `Zₙ`; the `sup` form is not equivalent for outer measures. The measures
  `μₙ` are only assumed finite.
* Corollary 3.2.6 assumes every `m_θ` is `P`-integrable and leaves the sample maps arbitrary.
* Theorem 3.2.16: `θ₀` need not be a global maximizer of `M`; the two-term expansion with
  negative definite `V` makes it a local one, which is all that is used.
-/

namespace EmpiricalProcess.MEstimators

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

/-! ### Stochastic order symbols in outer probability -/

section Order

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))

/-- `Xₙ = O*_P(1)` (the library's encoding of "bounded in outer probability", §1.9 and p. 397):
for every `ε > 0` there is `K` with `P*(|Xₙ| > K) ≤ ε` for all large `n`. This is the `limsup`
form; it is what the proofs on pp. 398 and 408 use. -/
def BoundedOuterProb (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop, μ n {ω | K < |X n ω|} ≤ ENNReal.ofReal ε

/-- `Xₙ → 0` in outer probability (Definition 1.9.1 (i), p. 52, for real maps), that is
`Xₙ = o*_P(1)`. -/
def TendstoZeroOuterProb (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |X n ω|}) atTop (𝓝 0)

/-- `Xₙ = o*_P(aₙ)` for nonnegative random rates `aₙ`: `P*(|Xₙ| > η aₙ) → 0` for every `η > 0`.
For `aₙ > 0` this is `Xₙ / aₙ → 0` in outer probability. -/
def LittleOOuterProb (X a : ∀ n, Ω n → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | η * a n ω < |X n ω|}) atTop (𝓝 0)

variable {μ}

theorem eventually_le_ofReal_of_tendsto {A : ∀ n, Set (Ω n)}
    (h : Tendsto (fun n => μ n (A n)) atTop (𝓝 0)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, μ n (A n) ≤ ENNReal.ofReal e :=
  (ENNReal.tendsto_nhds_zero.1 h) _ (ENNReal.ofReal_pos.2 he)

theorem tendsto_of_forall_eventually_le {A : ∀ n, Set (Ω n)}
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, μ n (A n) ≤ ENNReal.ofReal e) :
    Tendsto (fun n => μ n (A n)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he0, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  exact (h e (ENNReal.ofReal_pos.1 he)).mono fun n hn => hn.trans heε.le

end Order

/-! ### §3.2.2: the rate theorem -/

section Rate

variable {Θ : Type*}

/-- The localized modulus `sup_{d(θ, θ₀) < δ} |W(θ) − W(θ₀)|` in `[0, ∞]`, with `d θ` standing for
`d(θ, θ₀)` (Theorem 3.2.5, p. 397, applied to `W = Mₙ − M`). -/
noncomputable def locSup (W : Θ → ℝ) (d : Θ → ℝ) (θ0 : Θ) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (θ : Θ) (_ : d θ < δ), ENNReal.ofReal |W θ - W θ0|

theorem ofReal_le_locSup {W : Θ → ℝ} {d : Θ → ℝ} {θ0 θ : Θ} {δ : ℝ} (h : d θ < δ) :
    ENNReal.ofReal |W θ - W θ0| ≤ locSup W d θ0 δ :=
  le_iSup₂_of_le (f := fun θ (_ : d θ < δ) => ENNReal.ofReal |W θ - W θ0|) θ h le_rfl

/-- The power identity behind the shell bound: `(2^{j+1})^α = 2^α q^j 4^j` with `q = 2^{α−2}`. -/
theorem two_pow_succ_rpow (α : ℝ) (j : ℕ) :
    ((2 : ℝ) ^ (j + 1)) ^ α = (2 : ℝ) ^ α * ((2 : ℝ) ^ (α - 2)) ^ j * 4 ^ j := by
  have h2 : (0 : ℝ) < 2 := two_pos
  rw [← Real.rpow_mul_natCast h2.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le,
    show (4 : ℝ) ^ j = (2 : ℝ) ^ ((2 * j : ℕ) : ℝ) by
      rw [Real.rpow_natCast, pow_mul]; norm_num,
    ← Real.rpow_add h2, ← Real.rpow_add h2]
  congr 1
  push_cast
  ring

/-- The book's power condition "`δ ↦ φ(δ)/δ^α` is decreasing" (Theorem 3.2.5, p. 397), used
only from a base point `δ`, gives the scaling bound `φ(tδ) ≤ t^α φ(δ)` for `t ≥ 1` (p. 398:
"`φₙ(cδ) ≤ c^α φₙ(δ)` for every `c > 1`"), which is all the proof of Theorem 3.2.5 uses. -/
theorem rpow_scaling_of_antitone {φ : ℝ → ℝ} {α δ : ℝ} (hδ : 0 < δ)
    (hφ : ∀ δ', δ ≤ δ' → φ δ' / δ' ^ α ≤ φ δ / δ ^ α) {t : ℝ} (ht : 1 ≤ t) :
    φ (t * δ) ≤ t ^ α * φ δ := by
  have h1 := hφ (t * δ) (by nlinarith)
  have ht0 : 0 < t := by linarith
  rw [Real.mul_rpow ht0.le hδ.le, div_le_div_iff₀ (by positivity) (by positivity)] at h1
  have hpos : 0 < δ ^ α := by positivity
  nlinarith [h1, hpos]

/-- **Shell bound** in the proof of Theorem 3.2.5 (p. 398), general form: by Markov's
inequality for outer probabilities, the modulus hypothesis at `δ = 2^{j+1}/r`, the scaling bound
`φ(t/r) ≤ t^α φ(1/r)` (`t > 1`) and the rate condition `r² φ(1/r) ≤ s`,
`P*(sup_{d(θ, θ₀) < 2^{j+1}/r} |W(θ) − W(θ₀)| > c 4^j/(8 r²)) ≤ (8 C 2^α / c) q^j`,
`q = 2^{α−2}`. The normalizing factor `s` is `√n` in the book; the discrepancy `d` may be random
(as in Theorem 3.4.1, p. 430). -/
theorem measure_shell_le_of_scaling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (W d : Ω → Θ → ℝ) (θ0 : Θ) {s C c rr α : ℝ} {φ : ℝ → ℝ} (hs : 0 < s)
    (hC : 0 ≤ C) (hc : 0 < c) (hrr : 0 < rr)
    (hφ : ∀ t, 1 < t → φ (t * (1 / rr)) ≤ t ^ α * φ (1 / rr))
    (hrate : rr ^ 2 * φ (1 / rr) ≤ s) (j : ℕ)
    (hmod : outerLIntegral μ (fun ω => ENNReal.ofReal s *
        locSup (W ω) (d ω) θ0 (2 ^ (j + 1) / rr)) ≤ ENNReal.ofReal (C * φ (2 ^ (j + 1) / rr))) :
    μ {ω | ENNReal.ofReal (c * 4 ^ j / (8 * rr ^ 2)) <
        locSup (W ω) (d ω) θ0 (2 ^ (j + 1) / rr)} ≤
      ENNReal.ofReal (8 * C * 2 ^ α / c * ((2 : ℝ) ^ (α - 2)) ^ j) := by
  set t : ℝ := c * 4 ^ j / (8 * rr ^ 2) with ht_def
  have ht : 0 < t := by positivity
  have hst : 0 < s * t := mul_pos hs ht
  -- the power bound `φ(2^{j+1}/r) ≤ (2^{j+1})^α φ(1/r)`
  have hpow : φ (2 ^ (j + 1) / rr) ≤ ((2 : ℝ) ^ (j + 1)) ^ α * φ (1 / rr) := by
    have h1 := hφ (2 ^ (j + 1)) (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero j))
    rwa [show (2 : ℝ) ^ (j + 1) * (1 / rr) = 2 ^ (j + 1) / rr by ring] at h1
  have hreal : C * φ (2 ^ (j + 1) / rr) / (s * t) ≤
      8 * C * 2 ^ α / c * ((2 : ℝ) ^ (α - 2)) ^ j := by
    rw [div_le_iff₀ hst]
    have hφ1 : φ (1 / rr) ≤ s / rr ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have key := two_pow_succ_rpow α j
    calc C * φ (2 ^ (j + 1) / rr) ≤ C * (((2 : ℝ) ^ (j + 1)) ^ α * (s / rr ^ 2)) := by
          gcongr
          exact hpow.trans (mul_le_mul_of_nonneg_left hφ1 (by positivity))
      _ = 8 * C * 2 ^ α / c * ((2 : ℝ) ^ (α - 2)) ^ j * (s * t) := by
          rw [key, ht_def]
          field_simp
  calc μ {ω | ENNReal.ofReal t < locSup (W ω) (d ω) θ0 (2 ^ (j + 1) / rr)}
      ≤ μ {ω | ENNReal.ofReal (s * t) <
          ENNReal.ofReal s * locSup (W ω) (d ω) θ0 (2 ^ (j + 1) / rr)} := by
        refine measure_mono fun ω (hω : ENNReal.ofReal t < _) => ?_
        show ENNReal.ofReal (s * t) < _
        rw [ENNReal.ofReal_mul hs.le]
        simpa only [mul_comm (ENNReal.ofReal s)] using
          ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top hω
    _ ≤ outerLIntegral μ (fun ω => ENNReal.ofReal s *
          locSup (W ω) (d ω) θ0 (2 ^ (j + 1) / rr)) / ENNReal.ofReal (s * t) :=
        measure_lt_le_outerLIntegral_div μ _ (ENNReal.ofReal_pos.2 hst).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * φ (2 ^ (j + 1) / rr)) / ENNReal.ofReal (s * t) := by gcongr
    _ = ENNReal.ofReal (C * φ (2 ^ (j + 1) / rr) / (s * t)) :=
        (ENNReal.ofReal_div_of_pos hst).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- **Shell bound** in the proof of Theorem 3.2.5 (p. 398), in the book's form: deterministic
`d` and the power condition "`φ(δ)/δ^α` decreasing". A special case of
`measure_shell_le_of_scaling` (via `rpow_scaling_of_antitone`). -/
theorem measure_shell_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : Ω → Θ → ℝ) (d : Θ → ℝ) (θ0 : Θ) {s C c rr α : ℝ} {φ : ℝ → ℝ} (hs : 0 < s)
    (hC : 0 ≤ C) (hc : 0 < c) (hrr : 0 < rr)
    (hφ : ∀ δ δ', 0 < δ → δ ≤ δ' → φ δ' / δ' ^ α ≤ φ δ / δ ^ α)
    (hrate : rr ^ 2 * φ (1 / rr) ≤ s) (j : ℕ)
    (hmod : outerLIntegral μ (fun ω => ENNReal.ofReal s * locSup (W ω) d θ0 (2 ^ (j + 1) / rr))
      ≤ ENNReal.ofReal (C * φ (2 ^ (j + 1) / rr))) :
    μ {ω | ENNReal.ofReal (c * 4 ^ j / (8 * rr ^ 2)) < locSup (W ω) d θ0 (2 ^ (j + 1) / rr)} ≤
      ENNReal.ofReal (8 * C * 2 ^ α / c * ((2 : ℝ) ^ (α - 2)) ^ j) :=
  measure_shell_le_of_scaling μ W (fun _ => d) θ0 hs hC hc hrr
    (fun _ ht => rpow_scaling_of_antitone (one_div_pos.2 hrr)
      (fun _ h => hφ _ _ (one_div_pos.2 hrr) h) ht.le) hrate j hmod

/-- **Locating the shell** (proof of Theorem 3.2.5, p. 398, with the `O_P(r⁻²)` slack of the
near-maximizer absorbed): if `r d > 2^k`, the drift satisfies `M(θ̂) − M(θ₀) ≤ −c d²` and the
slack `Mₙ(θ₀) − Mₙ(θ̂)` is at most `K/r²` with `2K ≤ c 4^k`, then for the shell index `j > k`
with `2^{j−1} < r d ≤ 2^j` the increment `W(θ̂) − W(θ₀) = −slack − drift` of the centered
process exceeds `c 4^j/(8 r²)`, and `d < 2^{j+1}/r < 4d`. -/
theorem exists_shell {rr dd K c gap slack : ℝ} (k : ℕ) (hrr : 0 < rr) (hc : 0 < c)
    (hk : 2 ^ k < rr * dd) (hgap : gap ≤ -c * dd ^ 2) (hslack : slack ≤ K / rr ^ 2)
    (hK : 2 * K ≤ c * 4 ^ k) :
    ∃ j : ℕ, k < j ∧ dd < 2 ^ (j + 1) / rr ∧ 2 ^ (j + 1) / rr < 4 * dd ∧
      c * 4 ^ j / (8 * rr ^ 2) < -slack - gap := by
  have hex : ∃ j : ℕ, rr * dd ≤ 2 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (rr * dd) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨j, hj.le⟩
  classical
  set j := Nat.find hex with hj_def
  have hjspec : rr * dd ≤ 2 ^ j := Nat.find_spec hex
  have hkj : k < j := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ one_le_two h
    linarith
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hlow : (2 : ℝ) ^ i < rr * dd := not_le.1 (Nat.find_min hex (by omega : i < j))
  have ha : (0 : ℝ) < 2 ^ i := by positivity
  have hdd : 0 < dd := by
    by_contra h; push Not at h; nlinarith
  have hki : k ≤ i := by omega
  have h4k : (4 : ℝ) ^ k ≤ (2 ^ i) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have h4j : (4 : ℝ) ^ j = 4 * (2 ^ i) ^ 2 := by
    rw [hi, pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm i 2]
    ring
  have h2j : (2 : ℝ) ^ (j + 1) = 4 * 2 ^ i := by rw [hi]; ring
  refine ⟨j, hkj, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hrr]
    have : (2 : ℝ) ^ j < 2 ^ (j + 1) := pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self j)
    linarith
  · rw [div_lt_iff₀ hrr, h2j]; nlinarith
  · have hsq : (2 ^ i : ℝ) ^ 2 < rr ^ 2 * dd ^ 2 := by
      rw [← mul_pow]; exact pow_lt_pow_left₀ hlow ha.le two_ne_zero
    have hrr2 : 0 < rr ^ 2 := by positivity
    have e1 : c * 4 ^ j / (8 * rr ^ 2) = c * (2 ^ i) ^ 2 / (2 * rr ^ 2) := by
      rw [h4j]; field_simp; ring
    have e2 : slack ≤ c * (2 ^ i) ^ 2 / (2 * rr ^ 2) := by
      refine hslack.trans ?_
      rw [div_le_div_iff₀ hrr2 (by positivity)]
      have h5 : 2 * K ≤ c * (2 ^ i) ^ 2 := hK.trans (mul_le_mul_of_nonneg_left h4k hc.le)
      nlinarith [mul_le_mul_of_nonneg_right h5 hrr2.le]
    have e3 : c * (2 ^ i) ^ 2 / rr ^ 2 < c * dd ^ 2 := by
      rw [div_lt_iff₀ hrr2]; nlinarith
    have e4 : c * (2 ^ i) ^ 2 / rr ^ 2 = 2 * (c * (2 ^ i) ^ 2 / (2 * rr ^ 2)) := by
      field_simp
    rw [e1]
    linarith

/-- **Theorem 3.2.5 for one `n`, non-asymptotic form, general version** (proof on p. 398). The
criterion `Mₙ`, the centring `M̄ₙ` and the discrepancy `d(·, θ₀)` may all be random (as in
Theorem 3.4.1, p. 430), the normalizer `s > 0` is arbitrary (`√n` in the book), the modulus is
needed only at radii `δ > 1/r` (it is used at `δ = 2^{j+1}/r ≥ 4/r`), and the power condition
on `φ` only through the scaling bound `φ(t/r) ≤ t^α φ(1/r)`, `t > 1`. The neighborhood of `θ₀` is
`{θ : d(θ, θ₀) < η₀}` with
`η₀ ∈ (0, ∞]`. For every `k` and every `K` with `2K ≤ c 4^k`,
`P*(r d(θ̂, θ₀) > 2^k) ≤ P*(4 d(θ̂, θ₀) ≥ η₀) + P*(r² (Mₙ(θ₀) − Mₙ(θ̂)) > K)
  + (8 C 2^α / c) q^{k+1} / (1 − q)`, `q = 2^{α−2} < 1`. -/
theorem measure_two_pow_lt_le_of_scaling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (Mn Mbar d : Ω → Θ → ℝ) (θ0 : Θ)
    (θh : Ω → Θ) {s C c rr α : ℝ} {φ : ℝ → ℝ} {η0 : ℝ≥0∞}
    (hs : 0 < s) (hC : 0 ≤ C) (hc : 0 < c) (hrr : 0 < rr) (hα : α < 2)
    (hM : ∀ ω θ, ENNReal.ofReal (d ω θ) < η0 → Mbar ω θ - Mbar ω θ0 ≤ -c * d ω θ ^ 2)
    (hmod : ∀ δ, 1 / rr < δ → ENNReal.ofReal δ < η0 →
      outerLIntegral μ (fun ω => ENNReal.ofReal s *
        locSup (fun θ => Mn ω θ - Mbar ω θ) (d ω) θ0 δ) ≤ ENNReal.ofReal (C * φ δ))
    (hφ : ∀ t, 1 < t → φ (t * (1 / rr)) ≤ t ^ α * φ (1 / rr))
    (hrate : rr ^ 2 * φ (1 / rr) ≤ s) {K : ℝ} (k : ℕ) (hK : 2 * K ≤ c * 4 ^ k) :
    μ {ω | 2 ^ k < rr * d ω (θh ω)} ≤
      μ {ω | η0 ≤ ENNReal.ofReal (4 * d ω (θh ω))} +
        μ {ω | K < rr ^ 2 * (Mn ω θ0 - Mn ω (θh ω))} +
        ENNReal.ofReal (8 * C * 2 ^ α / c *
          (((2 : ℝ) ^ (α - 2)) ^ (k + 1) / (1 - (2 : ℝ) ^ (α - 2)))) := by
  set q : ℝ := (2 : ℝ) ^ (α - 2) with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set W : Ω → Θ → ℝ := fun ω θ => Mn ω θ - Mbar ω θ with hW
  set A : ℕ → Set Ω := fun j => {ω | ENNReal.ofReal (2 ^ (j + 1) / rr) < η0 ∧
    ENNReal.ofReal (c * 4 ^ j / (8 * rr ^ 2)) < locSup (W ω) (d ω) θ0 (2 ^ (j + 1) / rr)}
    with hA
  have hcover : {ω | 2 ^ k < rr * d ω (θh ω)} ⊆
      ({ω | η0 ≤ ENNReal.ofReal (4 * d ω (θh ω))} ∪
        {ω | K < rr ^ 2 * (Mn ω θ0 - Mn ω (θh ω))}) ∪ ⋃ i, A (k + 1 + i) := by
    intro ω (hω : 2 ^ k < rr * d ω (θh ω))
    by_cases h1 : η0 ≤ ENNReal.ofReal (4 * d ω (θh ω))
    · exact Or.inl (Or.inl h1)
    by_cases h2 : K < rr ^ 2 * (Mn ω θ0 - Mn ω (θh ω))
    · exact Or.inl (Or.inr h2)
    right
    push Not at h1 h2
    have hd0 : 0 < d ω (θh ω) := by
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have hdη : ENNReal.ofReal (d ω (θh ω)) < η0 :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) h1
    have hslack : Mn ω θ0 - Mn ω (θh ω) ≤ K / rr ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    obtain ⟨j, hkj, hd1, hd2, hgap⟩ :=
      exists_shell k hrr hc hω (hM ω _ hdη) hslack hK
    obtain ⟨i, rfl⟩ : ∃ i, j = k + 1 + i := ⟨j - (k + 1), by omega⟩
    refine mem_iUnion.2 ⟨i, ?_, ?_⟩
    · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hd2.le) h1
    · have hpos : 0 < c * 4 ^ (k + 1 + i) / (8 * rr ^ 2) := by positivity
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpos.le).2
        (lt_of_lt_of_le hgap (le_abs_self _))) ?_
      have := ofReal_le_locSup (W := W ω) (θ0 := θ0) hd1
      convert this using 3
      simp only [hW]
      ring
  have hshell : ∀ i, μ (A (k + 1 + i)) ≤
      ENNReal.ofReal (8 * C * 2 ^ α / c * q ^ (k + 1 + i)) := by
    intro i
    by_cases hδ : ENNReal.ofReal (2 ^ (k + 1 + i + 1) / rr) < η0
    · have hlt : 1 / rr < 2 ^ (k + 1 + i + 1) / rr := by
        rw [div_lt_div_iff_of_pos_right hrr]
        exact one_lt_pow₀ one_lt_two (Nat.succ_ne_zero _)
      refine le_trans (measure_mono ?_) (measure_shell_le_of_scaling μ W d θ0 hs hC hc
        hrr hφ hrate (k + 1 + i) (hmod _ hlt hδ))
      exact fun _ hω => hω.2
    · have : A (k + 1 + i) = ∅ := by
        ext ω; simp only [hA, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hδ
      simp [this]
  have hcst : 0 ≤ 8 * C * 2 ^ α / c := by positivity
  have hfun : (fun i : ℕ => 8 * C * 2 ^ α / c * q ^ (k + 1 + i)) =
      fun i : ℕ => 8 * C * 2 ^ α / c * q ^ (k + 1) * q ^ i :=
    funext fun i => by rw [pow_add]; ring
  have hsum : Summable fun i : ℕ => 8 * C * 2 ^ α / c * q ^ (k + 1 + i) := by
    rw [hfun]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  calc μ {ω | 2 ^ k < rr * d ω (θh ω)}
      ≤ μ (({ω | η0 ≤ ENNReal.ofReal (4 * d ω (θh ω))} ∪
          {ω | K < rr ^ 2 * (Mn ω θ0 - Mn ω (θh ω))}) ∪ ⋃ i, A (k + 1 + i)) :=
        measure_mono hcover
    _ ≤ μ ({ω | η0 ≤ ENNReal.ofReal (4 * d ω (θh ω))} ∪
          {ω | K < rr ^ 2 * (Mn ω θ0 - Mn ω (θh ω))}) + μ (⋃ i, A (k + 1 + i)) :=
        measure_union_le _ _
    _ ≤ μ {ω | η0 ≤ ENNReal.ofReal (4 * d ω (θh ω))} +
          μ {ω | K < rr ^ 2 * (Mn ω θ0 - Mn ω (θh ω))} + ∑' i, μ (A (k + 1 + i)) :=
        add_le_add (measure_union_le _ _) (measure_iUnion_le _)
    _ ≤ μ {ω | η0 ≤ ENNReal.ofReal (4 * d ω (θh ω))} +
          μ {ω | K < rr ^ 2 * (Mn ω θ0 - Mn ω (θh ω))} +
          ∑' i, ENNReal.ofReal (8 * C * 2 ^ α / c * q ^ (k + 1 + i)) := by
        gcongr with i; exact hshell i
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
        congr 2
        rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        ring

/-- **Theorem 3.2.5 for one `n`, non-asymptotic form** (proof on p. 398), in the book's setting
(deterministic `M` and `d`, modulus for all `0 < δ` in the neighborhood, `φ(δ)/δ^α`
decreasing). The neighborhood of `θ₀` is `{θ : d(θ, θ₀) < η₀}` with `η₀ ∈ (0, ∞]` (`η₀ = ∞`:
the conditions hold for every `θ` and `δ`). A special case of
`measure_two_pow_lt_le_of_scaling`. For every `k` and every `K` with `2K ≤ c 4^k`,
`P*(r d(θ̂, θ₀) > 2^k) ≤ P*(4 d(θ̂, θ₀) ≥ η₀) + P*(r² (Mₙ(θ₀) − Mₙ(θ̂)) > K)
  + (8 C 2^α / c) q^{k+1} / (1 − q)`, `q = 2^{α−2} < 1`. -/
theorem measure_two_pow_lt_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (Mn : Ω → Θ → ℝ) (M : Θ → ℝ) (θ0 : Θ) (d : Θ → ℝ)
    (_hd : ∀ θ, 0 ≤ d θ) (θh : Ω → Θ) {s C c rr α : ℝ} {φ : ℝ → ℝ} {η0 : ℝ≥0∞}
    (hs : 0 < s) (hC : 0 ≤ C) (hc : 0 < c) (hrr : 0 < rr) (hα : α < 2)
    (hM : ∀ θ, ENNReal.ofReal (d θ) < η0 → M θ - M θ0 ≤ -c * d θ ^ 2)
    (hmod : ∀ δ, 0 < δ → ENNReal.ofReal δ < η0 →
      outerLIntegral μ (fun ω => ENNReal.ofReal s * locSup (fun θ => Mn ω θ - M θ) d θ0 δ) ≤
        ENNReal.ofReal (C * φ δ))
    (hφ : ∀ δ δ', 0 < δ → δ ≤ δ' → φ δ' / δ' ^ α ≤ φ δ / δ ^ α)
    (hrate : rr ^ 2 * φ (1 / rr) ≤ s) {K : ℝ} (k : ℕ) (hK : 2 * K ≤ c * 4 ^ k) :
    μ {ω | 2 ^ k < rr * d (θh ω)} ≤
      μ {ω | η0 ≤ ENNReal.ofReal (4 * d (θh ω))} +
        μ {ω | K < rr ^ 2 * (Mn ω θ0 - Mn ω (θh ω))} +
        ENNReal.ofReal (8 * C * 2 ^ α / c *
          (((2 : ℝ) ^ (α - 2)) ^ (k + 1) / (1 - (2 : ℝ) ^ (α - 2)))) :=
  measure_two_pow_lt_le_of_scaling μ Mn (fun _ => M) (fun _ => d) θ0 θh hs hC hc
    hrr hα (fun _ => hM)
    (fun δ hδ h => hmod δ (lt_trans (one_div_pos.2 hrr) hδ) h)
    (fun _ ht => rpow_scaling_of_antitone (one_div_pos.2 hrr)
      (fun _ h => hφ _ _ (one_div_pos.2 hrr) h) ht.le) hrate k hK

/-- **Theorem 3.2.5, general form** (p. 397; proof p. 398). For each `n` let `Mₙ`, `M̄ₙ` be
arbitrary (possibly random) criteria on a set `Θ`, `θₙ,₀ ∈ Θ`, `dₙ(·, θₙ,₀) ≥ 0` an arbitrary
(possibly random) discrepancy, `θ̂ₙ` an arbitrary map, `rₙ` rates and `sₙ` normalizers.
Suppose, for all large `n`, that `dₙ ≥ 0`, `rₙ, sₙ > 0`; that `M̄ₙ(θ) − M̄ₙ(θₙ,₀) ≤ −c dₙ²(θ)` on
`{dₙ(θ) < η₀}`; that `E* sₙ sup_{dₙ(θ) < δ} |Wₙ(θ) − Wₙ(θₙ,₀)| ≤ C φₙ(δ)`, `Wₙ = Mₙ − M̄ₙ`, for
`1/rₙ < δ` with `δ < η₀`; that `φₙ(t/rₙ) ≤ t^α φₙ(1/rₙ)` for `t > 1`, with `α < 2` fixed; and
that `rₙ² φₙ(1/rₙ) ≤ sₙ`. If `(rₙ²(Mₙ(θₙ,₀) − Mₙ(θ̂ₙ)))⁺ = O*_P(1)` and
`P*(4 dₙ(θ̂ₙ) ≥ η₀) → 0`, then `rₙ dₙ(θ̂ₙ, θₙ,₀) = O*_P(1)`.

Specialization to the book: `sₙ = √n`, `M̄ₙ = M`, `dₙ = d`, `θₙ,₀ = θ₀` deterministic and
fixed; `η₀ = ofReal η` with consistency gives the first assertion
(`boundedOuterProb_rate_mul_dist`), `η₀ = ∞` the last one
(`boundedOuterProb_rate_mul_dist_of_global`). Book hypotheses dropped or weakened: the
modulus is needed only at radii `δ > 1/rₙ` (the book: every sufficiently small `δ`); "`φₙ(δ)/δ^α`
decreasing" is replaced by the scaling bound at the single base point `1/rₙ` (which it implies,
`rpow_scaling_of_antitone`); `√n` is a general normalizer `sₙ`; every hypothesis is required
only for large `n` (the book: every `n`); the centring may be random and depend on `n`.

Relation to Theorem 3.4.1 (p. 430, `SievedMEstimators.boundedOuterProb_sieve_rate`): the book
says Theorem 3.2.5 "is a special case of theorems derived in Chapter 3.4". That holds for its
last assertion: the whole `η₀ = ∞` case of this theorem (with `dₙ ≥ 0` for every `n`) is a
direct instance of the library's `boundedOuterProb_sieve_rate` with sieve `Sₙ = Θ`,
`θₙ = θₙ,₀`, `δₙ = 1/rₙ`, the criteria divided by `c` (`Mₙ/c`, `M̄ₙ/c`, so the drift becomes
`−dₙ²`), modulus bound `φₙ' = C φₙ / c`, rate constant `C/c`, and that statement's lower
radius `δ̄ₙ = 0` (the drift there is imposed on `{dₙ > δ̄ₙ}`). The book's Theorem 3.4.1 also
assumes `φₙ` increasing, which is not needed here. Theorem 3.4.1 imposes the drift on the
whole sieve and has no consistency hypothesis, so the localized first assertion is not a
direct instance of it; this theorem proves the local form directly by the peeling of p. 398.
(`SievedMEstimators.lean` imports this file, so the derivation cannot run the other way here.)
In the proof the modulus is used only at the radii `2^{j+1}/rₙ ≥ 4/rₙ`. -/
theorem boundedOuterProb_rate_mul_dist_general {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (Mn Mbar d : ∀ n, Ω n → Θ → ℝ)
    (θ0 : ℕ → Θ) (hd : ∀ᶠ n in atTop, ∀ ω θ, 0 ≤ d n ω θ) (θh : ∀ n, Ω n → Θ) (r s : ℕ → ℝ)
    (φ : ℕ → ℝ → ℝ) {α c C : ℝ} {η0 : ℝ≥0∞} (hα : α < 2) (hc : 0 < c) (hC : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hM : ∀ᶠ n in atTop, ∀ ω θ, ENNReal.ofReal (d n ω θ) < η0 →
      Mbar n ω θ - Mbar n ω (θ0 n) ≤ -c * d n ω θ ^ 2)
    (hmod : ∀ᶠ n in atTop, ∀ δ, 1 / r n < δ → ENNReal.ofReal δ < η0 →
      outerLIntegral (μ n) (fun ω => ENNReal.ofReal (s n) *
        locSup (fun θ => Mn n ω θ - Mbar n ω θ) (d n ω) (θ0 n) δ) ≤ ENNReal.ofReal (C * φ n δ))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * (1 / r n)) ≤ t ^ α * φ n (1 / r n))
    (hrate : ∀ᶠ n in atTop, r n ^ 2 * φ n (1 / r n) ≤ s n)
    (hnear : BoundedOuterProb μ fun n ω =>
      max 0 (r n ^ 2 * (Mn n ω (θ0 n) - Mn n ω (θh n ω))))
    (hcons : ∀ e : ℝ, 0 < e →
      ∀ᶠ n in atTop, μ n {ω | η0 ≤ ENNReal.ofReal (4 * d n ω (θh n ω))} ≤ ENNReal.ofReal e) :
    BoundedOuterProb μ fun n ω => r n * d n ω (θh n ω) := by
  intro ε hε
  set e := ε / 3 with he_def
  have he : 0 < e := by positivity
  obtain ⟨K0, hK0⟩ := hnear e he
  set K := max K0 0
  set q : ℝ := (2 : ℝ) ^ (α - 2) with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set A : ℝ := 8 * C * 2 ^ α / c
  have htail : Tendsto (fun k : ℕ => A * (q ^ (k + 1) / (1 - q))) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - q) |>.const_mul A
    simpa using h0
  have hbig : Tendsto (fun k : ℕ => c * (4 : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).const_mul_atTop hc
  obtain ⟨k, hk1, hk2⟩ :=
    ((hbig.eventually_ge_atTop (2 * K)).and ((tendsto_order.1 htail).2 e he)).exists
  refine ⟨2 ^ k, ?_⟩
  filter_upwards [hK0, hcons e he, hr, hs, hM, hmod, hφ, hrate, hd] with n hn1 hn2 hrn hsn hMn hmn
    hφn hrtn hdn
  have key := measure_two_pow_lt_le_of_scaling (μ n) (Mn n) (Mbar n) (d n) (θ0 n)
    (θh n) hsn hC hc hrn hα hMn hmn hφn hrtn k hk1
  have hslack : μ n {ω | K < r n ^ 2 * (Mn n ω (θ0 n) - Mn n ω (θh n ω))} ≤
      ENNReal.ofReal e := by
    refine le_trans (measure_mono ?_) hn1
    intro ω hω
    have hx0 : 0 < r n ^ 2 * (Mn n ω (θ0 n) - Mn n ω (θh n ω)) :=
      lt_of_le_of_lt (le_max_right _ _) hω
    change K0 < |max 0 (r n ^ 2 * (Mn n ω (θ0 n) - Mn n ω (θh n ω)))|
    rw [max_eq_right hx0.le, abs_of_pos hx0]
    exact lt_of_le_of_lt (le_max_left _ _) hω
  calc μ n {ω | 2 ^ k < |r n * d n ω (θh n ω)|} = μ n {ω | 2 ^ k < r n * d n ω (θh n ω)} := by
        congr 1; ext ω; simp only [mem_ofPred_eq]
        rw [abs_of_nonneg (mul_nonneg hrn.le (hdn _ _))]
    _ ≤ _ := key
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e :=
        add_le_add (add_le_add hn2 hslack) (ENNReal.ofReal_le_ofReal hk2.le)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add (by positivity) he.le]
        congr 1; rw [he_def]; ring

/-- Theorem 3.2.5 with the neighborhood `{d(θ, θ₀) < η₀}`, `η₀ ∈ (0, ∞]`, and the consistency
requirement in the form `P*(4 d(θ̂ₙ, θ₀) ≥ η₀) → 0` (the common core of
`boundedOuterProb_rate_mul_dist` and `boundedOuterProb_rate_mul_dist_of_global`). A special
case of `boundedOuterProb_rate_mul_dist_general` (`sₙ = √n`, fixed `M`, `d`, `θ₀`). -/
theorem boundedOuterProb_rate_mul_dist_aux {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (Mn : ∀ n, Ω n → Θ → ℝ) (M : Θ → ℝ)
    (θ0 : Θ) (d : Θ → ℝ) (hd : ∀ θ, 0 ≤ d θ) (θh : ∀ n, Ω n → Θ) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (φ : ℕ → ℝ → ℝ) {α c C : ℝ} {η0 : ℝ≥0∞} (hα : α < 2) (hc : 0 < c)
    (hC : 0 ≤ C)
    (hM : ∀ θ, ENNReal.ofReal (d θ) < η0 → M θ - M θ0 ≤ -c * d θ ^ 2)
    (hmod : ∀ n, 1 ≤ n → ∀ δ, 0 < δ → ENNReal.ofReal δ < η0 →
      outerLIntegral (μ n) (fun ω => ENNReal.ofReal (Real.sqrt n) *
        locSup (fun θ => Mn n ω θ - M θ) d θ0 δ) ≤ ENNReal.ofReal (C * φ n δ))
    (hφ : ∀ n δ δ', 0 < δ → δ ≤ δ' → φ n δ' / δ' ^ α ≤ φ n δ / δ ^ α)
    (hrate : ∀ n, 1 ≤ n → r n ^ 2 * φ n (1 / r n) ≤ Real.sqrt n)
    (hnear : BoundedOuterProb μ fun n ω => max 0 (r n ^ 2 * (Mn n ω θ0 - Mn n ω (θh n ω))))
    (hcons : ∀ e : ℝ, 0 < e →
      ∀ᶠ n in atTop, μ n {ω | η0 ≤ ENNReal.ofReal (4 * d (θh n ω))} ≤ ENNReal.ofReal e) :
    BoundedOuterProb μ fun n ω => r n * d (θh n ω) :=
  boundedOuterProb_rate_mul_dist_general μ Mn (fun _ _ => M) (fun _ _ => d) (fun _ => θ0)
    (Eventually.of_forall fun _ _ => hd) θh r (fun n => Real.sqrt n) φ hα hc hC
    (Eventually.of_forall hr)
    ((eventually_ge_atTop 1).mono fun _ hn => Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
    (Eventually.of_forall fun _ _ => hM)
    ((eventually_ge_atTop 1).mono fun n hn δ hδ h =>
      hmod n hn δ (lt_trans (one_div_pos.2 (hr n)) hδ) h)
    (Eventually.of_forall fun n _ ht => rpow_scaling_of_antitone (one_div_pos.2 (hr n))
      (fun _ h => hφ n _ _ (one_div_pos.2 (hr n)) h) ht.le)
    ((eventually_ge_atTop 1).mono hrate) hnear hcons

/-- **Theorem 3.2.5** (M-estimator — rate of convergence, p. 397; proof p. 398). Let `Mₙ` be
stochastic processes indexed by a set `Θ`, `M : Θ → ℝ` deterministic, and `d θ ≥ 0` play the
role of `d(θ, θ₀)` (by the footnote on p. 397, `d²` may be any nonnegative function). Suppose
that for `d(θ, θ₀) < η`, `M(θ) − M(θ₀) ≤ −c d²(θ, θ₀)`; that for every `n ≥ 1` and `0 < δ < η`,
`E* √n sup_{d(θ, θ₀) < δ} |(Mₙ − M)(θ) − (Mₙ − M)(θ₀)| ≤ C φₙ(δ)`; that `δ ↦ φₙ(δ)/δ^α` is
decreasing for some `α < 2` not depending on `n`; and that `rₙ² φₙ(1/rₙ) ≤ √n` for `n ≥ 1`.
If `Mₙ(θ̂ₙ) ≥ Mₙ(θ₀) − O_P(rₙ⁻²)` and `θ̂ₙ → θ₀` in outer probability, then
`rₙ d(θ̂ₙ, θ₀) = O*_P(1)`.

Encodings: the book's `≲` are the explicit constants `c > 0`, `C ≥ 0`; the near-maximization
is `(rₙ² (Mₙ(θ₀) − Mₙ(θ̂ₙ)))⁺ = O*_P(1)`; the modulus hypothesis is stated for `√n` times the
supremum (the book's form multiplied by `√n`, equivalent for `n ≥ 1`); the modulus and rate
conditions are imposed for `n ≥ 1` only (at `n = 0` the rate condition `r₀² φ₀(1/r₀) ≤ √0`
would force `φ₀(1/r₀) ≤ 0`). The book's proof assumes
for simplicity that `θ̂ₙ` maximizes exactly; the `O_P(rₙ⁻²)` slack is handled here by starting
the shells at an index `k` with `2K ≤ c 4^k`. No measurability is assumed.

This is the special case `sₙ = √n`, fixed `M`, `d`, `θ₀`, `η₀ = η` of
`boundedOuterProb_rate_mul_dist_general`, which states the most general form. -/
theorem boundedOuterProb_rate_mul_dist {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (Mn : ∀ n, Ω n → Θ → ℝ) (M : Θ → ℝ)
    (θ0 : Θ) (d : Θ → ℝ) (hd : ∀ θ, 0 ≤ d θ) (θh : ∀ n, Ω n → Θ) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (φ : ℕ → ℝ → ℝ) {α c C η : ℝ} (hα : α < 2) (hc : 0 < c) (hC : 0 ≤ C)
    (hη : 0 < η) (hM : ∀ θ, d θ < η → M θ - M θ0 ≤ -c * d θ ^ 2)
    (hmod : ∀ n, 1 ≤ n → ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ n) (fun ω => ENNReal.ofReal (Real.sqrt n) *
        locSup (fun θ => Mn n ω θ - M θ) d θ0 δ) ≤ ENNReal.ofReal (C * φ n δ))
    (hφ : ∀ n δ δ', 0 < δ → δ ≤ δ' → φ n δ' / δ' ^ α ≤ φ n δ / δ ^ α)
    (hrate : ∀ n, 1 ≤ n → r n ^ 2 * φ n (1 / r n) ≤ Real.sqrt n)
    (hnear : BoundedOuterProb μ fun n ω => max 0 (r n ^ 2 * (Mn n ω θ0 - Mn n ω (θh n ω))))
    (hcons : TendstoZeroOuterProb μ fun n ω => d (θh n ω)) :
    BoundedOuterProb μ fun n ω => r n * d (θh n ω) := by
  refine boundedOuterProb_rate_mul_dist_aux μ Mn M θ0 d hd θh r hr φ (η0 := ENNReal.ofReal η)
    hα hc hC (fun θ h => hM θ ((ENNReal.ofReal_lt_ofReal_iff hη).1 h))
    (fun n hn δ hδ h => hmod n hn δ hδ ((ENNReal.ofReal_lt_ofReal_iff hη).1 h)) hφ hrate hnear
    ?_
  intro e he
  refine (eventually_le_ofReal_of_tendsto (hcons (η / 8) (by positivity)) he).mono
    fun n hn => le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by linarith [hd (θh n ω)])).1 hω
  show η / 8 < |d (θh n ω)|
  rw [abs_of_nonneg (hd _)]
  linarith

/-- **Theorem 3.2.5, last assertion** (p. 397): if the drift and modulus conditions hold for
every `θ` and every `δ > 0`, consistency of `θ̂ₙ` is unnecessary. The special case `η₀ = ∞`
of `boundedOuterProb_rate_mul_dist_general`. -/
theorem boundedOuterProb_rate_mul_dist_of_global {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] (Mn : ∀ n, Ω n → Θ → ℝ) (M : Θ → ℝ)
    (θ0 : Θ) (d : Θ → ℝ) (hd : ∀ θ, 0 ≤ d θ) (θh : ∀ n, Ω n → Θ) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (φ : ℕ → ℝ → ℝ) {α c C : ℝ} (hα : α < 2) (hc : 0 < c) (hC : 0 ≤ C)
    (hM : ∀ θ, M θ - M θ0 ≤ -c * d θ ^ 2)
    (hmod : ∀ n, 1 ≤ n → ∀ δ, 0 < δ →
      outerLIntegral (μ n) (fun ω => ENNReal.ofReal (Real.sqrt n) *
        locSup (fun θ => Mn n ω θ - M θ) d θ0 δ) ≤ ENNReal.ofReal (C * φ n δ))
    (hφ : ∀ n δ δ', 0 < δ → δ ≤ δ' → φ n δ' / δ' ^ α ≤ φ n δ / δ ^ α)
    (hrate : ∀ n, 1 ≤ n → r n ^ 2 * φ n (1 / r n) ≤ Real.sqrt n)
    (hnear : BoundedOuterProb μ fun n ω => max 0 (r n ^ 2 * (Mn n ω θ0 - Mn n ω (θh n ω)))) :
    BoundedOuterProb μ fun n ω => r n * d (θh n ω) := by
  refine boundedOuterProb_rate_mul_dist_aux μ Mn M θ0 d hd θh r hr φ (η0 := ⊤)
    hα hc hC (fun θ _ => hM θ) (fun n hn δ hδ _ => hmod n hn δ hδ) hφ hrate hnear ?_
  intro e he
  refine Eventually.of_forall fun n => ?_
  have : {ω | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (4 * d (θh n ω))} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, top_le_iff, ENNReal.ofReal_ne_top, mem_empty_iff_false]
  rw [this, measure_empty]
  exact bot_le

/-! #### The i.i.d. case: Corollary 3.2.6 -/

/-- `√n` times the modulus of the centered empirical criterion is at most
`‖𝔾ₙ‖_{𝓜_δ}`, `𝓜_δ = {m_θ − m_θ₀ : d(θ, θ₀) < δ}` (p. 398, before Corollary 3.2.6): with
`Mₙ(θ) = ℙₙ m_θ` and `M(θ) = P m_θ`, `√n (Mₙ − M)(θ) − √n (Mₙ − M)(θ₀) = 𝔾ₙ(m_θ − m_θ₀)`. -/
theorem ofReal_sqrt_mul_locSup_le {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    (m : Θ → 𝒳 → ℝ) (hint : ∀ θ, Integrable (m θ) P) (θ0 : Θ) (d : Θ → ℝ) {n : ℕ}
    (y : Fin n → 𝒳) (δ : ℝ) :
    ENNReal.ofReal (Real.sqrt n) *
        locSup (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (y i) - ∫ z, m θ z ∂P) d θ0 δ ≤
      empProcSup P ((fun θ z => m θ z - m θ0 z) '' {θ | d θ < δ}) y := by
  unfold locSup
  rw [ENNReal.mul_iSup]
  refine iSup_le fun θ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hθ => ?_
  have heq : Real.sqrt n * |((n : ℝ)⁻¹ * ∑ i, m θ (y i) - ∫ z, m θ z ∂P) -
      ((n : ℝ)⁻¹ * ∑ i, m θ0 (y i) - ∫ z, m θ0 z ∂P)| =
      |empProc P (fun z => m θ z - m θ0 z) y| := by
    rw [empProc_eq_sqrt_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      Finset.sum_sub_distrib, integral_sub (hint θ) (hint θ0)]
    congr 2
    ring
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), heq]
  exact le_iSup₂_of_le (f := fun f (_ : f ∈ (fun θ z => m θ z - m θ0 z) '' {θ | d θ < δ}) =>
    ENNReal.ofReal |empProc P f y|) _ (mem_image_of_mem _ hθ) le_rfl

/-- **Corollary 3.2.6** (p. 399). In the i.i.d. case (`Mₙ(θ) = ℙₙ m_θ`, `M(θ) = P m_θ`, with
`ℙₙ` the empirical measure of the sample `xₙ`), assume `P(m_θ − m_θ₀) ≤ −c d²(θ, θ₀)` for
`d(θ, θ₀) < η`, and `E*‖𝔾ₙ‖_{𝓜_δ} ≤ C φ(δ)` for `n ≥ 1` and `0 < δ < η` with
`δ ↦ φ(δ)/δ^α` decreasing, `α < 2`. If `ℙₙ m_θ̂ₙ ≥ ℙₙ m_θ₀ − O_P(rₙ⁻²)` and `θ̂ₙ → θ₀` in
outer probability, then
`rₙ d(θ̂ₙ, θ₀) = O*_P(1)` for every `rₙ > 0` with `rₙ² φ(1/rₙ) ≤ √n` for `n ≥ 1`.

The sample maps `xₙ : Ωₙ → 𝒳ⁿ` are arbitrary: the i.i.d. structure is needed only to verify
the modulus hypothesis (for example by Theorems 2.14.1–2.14.2), not for the deduction.
Integrability of every `m_θ` is assumed so that `P m_θ` is the Bochner integral and
`𝔾ₙ` is additive. For the general form (everything depending on `n`, scaling bound,
eventual hypotheses) see `boundedOuterProb_rate_mul_dist_iid_general`. -/
theorem boundedOuterProb_rate_mul_dist_iid {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)] {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (x : ∀ n, Ω n → Fin n → 𝒳) (m : Θ → 𝒳 → ℝ)
    (hint : ∀ θ, Integrable (m θ) P) (θ0 : Θ) (d : Θ → ℝ) (hd : ∀ θ, 0 ≤ d θ)
    (θh : ∀ n, Ω n → Θ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (φ : ℝ → ℝ) {α c C η : ℝ}
    (hα : α < 2) (hc : 0 < c) (hC : 0 ≤ C) (hη : 0 < η)
    (hM : ∀ θ, d θ < η → ∫ z, m θ z ∂P - ∫ z, m θ0 z ∂P ≤ -c * d θ ^ 2)
    (hmod : ∀ n, 1 ≤ n → ∀ δ, 0 < δ → δ < η →
      outerLIntegral (μ n) (fun ω => empProcSup P ((fun θ z => m θ z - m θ0 z) '' {θ | d θ < δ})
        (x n ω)) ≤ ENNReal.ofReal (C * φ δ))
    (hφ : ∀ δ δ', 0 < δ → δ ≤ δ' → φ δ' / δ' ^ α ≤ φ δ / δ ^ α)
    (hrate : ∀ n, 1 ≤ n → r n ^ 2 * φ (1 / r n) ≤ Real.sqrt n)
    (hnear : BoundedOuterProb μ fun n ω => max 0 (r n ^ 2 *
      ((n : ℝ)⁻¹ * ∑ i, m θ0 (x n ω i) - (n : ℝ)⁻¹ * ∑ i, m (θh n ω) (x n ω i))))
    (hcons : TendstoZeroOuterProb μ fun n ω => d (θh n ω)) :
    BoundedOuterProb μ fun n ω => r n * d (θh n ω) :=
  boundedOuterProb_rate_mul_dist μ (fun n ω θ => (n : ℝ)⁻¹ * ∑ i, m θ (x n ω i))
    (fun θ => ∫ z, m θ z ∂P) θ0 d hd θh r hr (fun _ => φ) hα hc hC hη hM
    (fun n hn δ hδ hδη => (outerLIntegral_mono fun ω =>
      ofReal_sqrt_mul_locSup_le P m hint θ0 d (x n ω) δ).trans (hmod n hn δ hδ hδη))
    (fun _ => hφ) hrate hnear hcons

/-- **Corollary 3.2.6, general form** (p. 399), the i.i.d. case of
`boundedOuterProb_rate_mul_dist_general`: `Mₙ(θ) = ℙₙ m_{n,θ}`, `M̄ₙ(θ) = P m_{n,θ}`, with
criterion functions, centre `θₙ,₀` and discrepancy `dₙ` allowed to depend on `n` (as in
§3.4.2, p. 432). Assume, for all large `n`, that `dₙ ≥ 0`, that every `m_{n,θ}` is
`P`-integrable, that
`P(m_{n,θ} − m_{n,θₙ,₀}) ≤ −c dₙ²(θ)` on `{dₙ(θ) < η₀}`, that `E*‖𝔾ₙ‖_{𝓜ₙ,δ} ≤ C φₙ(δ)` for
`1/rₙ < δ` with `δ < η₀` (`𝓜ₙ,δ = {m_{n,θ} − m_{n,θₙ,₀} : dₙ(θ) < δ}`), that
`φₙ(t/rₙ) ≤ t^α φₙ(1/rₙ)` for `t > 1` (`α < 2` fixed), and that `rₙ > 0`,
`rₙ² φₙ(1/rₙ) ≤ √n`. If `ℙₙ m_{n,θ̂ₙ} ≥ ℙₙ m_{n,θₙ,₀} − O_P(rₙ⁻²)` and
`P*(4 dₙ(θ̂ₙ) ≥ η₀) → 0`, then `rₙ dₙ(θ̂ₙ) = O*_P(1)`.

Book hypotheses dropped or weakened relative to Corollary 3.2.6: `φ` may depend on `n`; the
modulus is needed only at radii `δ > 1/rₙ`; "`φ(δ)/δ^α` decreasing" is replaced by the scaling
bound at `1/rₙ` (`rpow_scaling_of_antitone`); all conditions only for large `n`; `η₀ = ∞` needs
no consistency. The sample maps are arbitrary. -/
theorem boundedOuterProb_rate_mul_dist_iid_general {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) (x : ∀ n, Ω n → Fin n → 𝒳)
    (m : ℕ → Θ → 𝒳 → ℝ) (θ0 : ℕ → Θ) (d : ℕ → Θ → ℝ) (hd : ∀ᶠ n in atTop, ∀ θ, 0 ≤ d n θ)
    (θh : ∀ n, Ω n → Θ) (r : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) {α c C : ℝ} {η0 : ℝ≥0∞}
    (hα : α < 2) (hc : 0 < c) (hC : 0 ≤ C)
    (hint : ∀ᶠ n in atTop, ∀ θ, Integrable (m n θ) P) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hM : ∀ᶠ n in atTop, ∀ θ, ENNReal.ofReal (d n θ) < η0 →
      ∫ z, m n θ z ∂P - ∫ z, m n (θ0 n) z ∂P ≤ -c * d n θ ^ 2)
    (hmod : ∀ᶠ n in atTop, ∀ δ, 1 / r n < δ → ENNReal.ofReal δ < η0 →
      outerLIntegral (μ n) (fun ω => empProcSup P
        ((fun θ z => m n θ z - m n (θ0 n) z) '' {θ | d n θ < δ}) (x n ω)) ≤
        ENNReal.ofReal (C * φ n δ))
    (hφ : ∀ᶠ n in atTop, ∀ t, 1 < t → φ n (t * (1 / r n)) ≤ t ^ α * φ n (1 / r n))
    (hrate : ∀ᶠ n in atTop, r n ^ 2 * φ n (1 / r n) ≤ Real.sqrt n)
    (hnear : BoundedOuterProb μ fun n ω => max 0 (r n ^ 2 *
      ((n : ℝ)⁻¹ * ∑ i, m n (θ0 n) (x n ω i) - (n : ℝ)⁻¹ * ∑ i, m n (θh n ω) (x n ω i))))
    (hcons : ∀ e : ℝ, 0 < e →
      ∀ᶠ n in atTop, μ n {ω | η0 ≤ ENNReal.ofReal (4 * d n (θh n ω))} ≤ ENNReal.ofReal e) :
    BoundedOuterProb μ fun n ω => r n * d n (θh n ω) :=
  boundedOuterProb_rate_mul_dist_general μ (fun n ω θ => (n : ℝ)⁻¹ * ∑ i, m n θ (x n ω i))
    (fun n _ θ => ∫ z, m n θ z ∂P) (fun n _ => d n) θ0 (hd.mono fun _ h _ => h) θh r
    (fun n => Real.sqrt n) φ hα hc hC hr
    ((eventually_ge_atTop 1).mono fun _ hn => Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
    (hM.mono fun _ hn _ => hn)
    ((hmod.and hint).mono fun n hn δ hδ hδη => (outerLIntegral_mono fun ω =>
      ofReal_sqrt_mul_locSup_le P (m n) hn.2 (θ0 n) (d n) (x n ω) δ).trans (hn.1 δ hδ hδη))
    hφ hrate hnear hcons

end Rate

/-! ### Auxiliary facts on the stochastic order symbols -/

section OrderFacts

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

theorem BoundedOuterProb.of_abs_le_mul {X Y : ∀ n, Ω n → ℝ} (hY : BoundedOuterProb μ Y) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ n ω, |X n ω| ≤ a * |Y n ω|) : BoundedOuterProb μ X := by
  intro ε hε
  obtain ⟨K, hK⟩ := hY ε hε
  refine ⟨a * K, hK.mono fun n hn => le_trans (measure_mono fun ω (hω : a * K < _) => ?_) hn⟩
  show K < |Y n ω|
  by_contra hle
  push Not at hle
  exact (not_lt_of_ge ((h n ω).trans (mul_le_mul_of_nonneg_left hle ha))) hω

/-- `rₙ Yₙ = O*_P(1)` with `rₙ → ∞` and `Yₙ ≥ 0` gives `Yₙ → 0` in outer probability. -/
theorem tendstoZero_of_boundedOuterProb_mul {r : ℕ → ℝ} (hrtop : Tendsto r atTop atTop)
    {Y : ∀ n, Ω n → ℝ} (hY : ∀ n ω, 0 ≤ Y n ω)
    (hB : BoundedOuterProb μ fun n ω => r n * Y n ω) : TendstoZeroOuterProb μ Y := by
  intro ε hε
  refine tendsto_of_forall_eventually_le fun e he => ?_
  obtain ⟨K, hK⟩ := hB e he
  filter_upwards [hK, hrtop.eventually_gt_atTop (max K 0 / ε)] with n h1 h2
  refine le_trans (measure_mono fun ω (hω : ε < |Y n ω|) => ?_) h1
  show K < |r n * Y n ω|
  rw [abs_of_nonneg (hY n ω)] at hω
  rw [div_lt_iff₀ hε] at h2
  have hr0 : 0 < r n := by
    by_contra h; push Not at h; nlinarith [le_max_right K 0]
  rw [abs_of_nonneg (mul_nonneg hr0.le (hY n ω))]
  nlinarith [le_max_left K 0]

theorem measure_union6_le {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (A B C D E F : Set Ω') :
    ν (A ∪ B ∪ C ∪ D ∪ E ∪ F) ≤ ν A + ν B + ν C + ν D + ν E + ν F := by
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact measure_union_le _ _

theorem ofReal_add6 {e : ℝ} (he : 0 ≤ e) :
    ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e +
      ENNReal.ofReal e + ENNReal.ofReal e = ENNReal.ofReal (6 * e) := by
  rw [show 6 * e = e + e + e + e + e + e by ring]
  repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]

theorem ofReal_add4 {e : ℝ} (he : 0 ≤ e) :
    ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e =
      ENNReal.ofReal (4 * e) := by
  rw [show 4 * e = e + e + e + e by ring]
  repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]

end OrderFacts

/-! ### §3.2.4: linearization -/

section Linearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The remainder in the stochastic differentiability condition of Theorem 3.2.16 (p. 407):
`rₙ (Mₙ − M)(θ) − rₙ (Mₙ − M)(θ₀) − (θ − θ₀)'Zₙ`. -/
def linRem (Mn M : E → ℝ) (θ0 Z : E) (r : ℝ) (θ : E) : ℝ :=
  r * ((Mn θ - M θ) - (Mn θ0 - M θ0)) - ⟪θ - θ0, Z⟫

/-- The rate of the remainder in Theorem 3.2.16 (p. 407):
`‖θ − θ₀‖ + rₙ ‖θ − θ₀‖² + rₙ⁻¹`. -/
noncomputable def linRate (θ0 : E) (r : ℝ) (θ : E) : ℝ :=
  ‖θ - θ0‖ + r * ‖θ - θ0‖ ^ 2 + r⁻¹

/-- **Completing the square** (Example 3.2.12, p. 402; proof of Theorem 3.2.16, p. 408): for a
symmetric `V` and `V w = Z`, `(u'Z + ½ u'Vu) − ((−w)'Z + ½ (−w)'V(−w)) = ½ (u + w)'V(u + w)`. -/
theorem quad_sub_quad (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {w Z : E}
    (hw : V w = Z) (u : E) :
    (⟪u, Z⟫ + 1 / 2 * ⟪V u, u⟫) - (⟪-w, Z⟫ + 1 / 2 * ⟪V (-w), -w⟫) =
      1 / 2 * ⟪V (u + w), u + w⟫ := by
  subst hw
  simp only [map_add, map_neg, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right]
  have h1 := hV u w
  have h3 := real_inner_comm (V u) w
  have h4 := real_inner_comm (V w) w
  have h5 := real_inner_comm (V w) u
  linarith

/-- A coercive `V` (`h'Vh ≤ −c‖h‖²`) with `V w = Z` has `c ‖w‖ ≤ ‖Z‖`. -/
theorem mul_norm_le_of_coercive (V : E →L[ℝ] E) {c : ℝ}
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) {w Z : E} (hw : V w = Z) : c * ‖w‖ ≤ ‖Z‖ := by
  have h1 := hVneg w
  rw [hw] at h1
  have h2 := real_inner_le_norm (-Z) w
  rw [inner_neg_left, norm_neg] at h2
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · nlinarith

/-- **Example 3.2.12, penultimate paragraph** (p. 402): for symmetric, strictly negative
definite `V` (`h'Vh ≤ −c‖h‖²`) the map `h ↦ h'Δ + ½ h'Vh` is maximized at `ĥ = −V⁻¹Δ`,
uniquely, with quadratic separation `c/2 ‖h − ĥ‖²`. Here `V⁻¹Δ` is any `w` with `V w = Δ`. -/
theorem quad_add_le_quad_max (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ}
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) {w Δ : E} (hw : V w = Δ) (h : E) :
    ⟪h, Δ⟫ + 1 / 2 * ⟪V h, h⟫ + c / 2 * ‖h - (-w)‖ ^ 2 ≤ ⟪-w, Δ⟫ + 1 / 2 * ⟪V (-w), -w⟫ := by
  have := quad_sub_quad V hV hw h
  have h2 := hVneg (h + w)
  rw [sub_neg_eq_add]
  linarith

/-- **The expansion (3.2.17)** at one sample point (proof of Theorem 3.2.16, p. 408): if the
two-term Taylor expansion of `M` holds at `θ` up to `η ‖θ − θ₀‖²` and the remainder of the
stochastic differentiability condition is at most `η (‖θ − θ₀‖ + r‖θ − θ₀‖² + r⁻¹)`, then with
`u = r(θ − θ₀)`, `|r² (Mₙ(θ) − Mₙ(θ₀)) − (u'Z + ½ u'Vu)| ≤ η (2‖u‖² + ‖u‖ + 1)`. -/
theorem abs_expansion_le (V : E →L[ℝ] E) (Mn M : E → ℝ) (θ0 θ Z : E) {r η : ℝ} (hr : 0 < r)
    (hT : |M θ - M θ0 - 1 / 2 * ⟪V (θ - θ0), θ - θ0⟫| ≤ η * ‖θ - θ0‖ ^ 2)
    (hX : |linRem Mn M θ0 Z r θ| ≤ η * linRate θ0 r θ) :
    |r ^ 2 * (Mn θ - Mn θ0) -
        (⟪r • (θ - θ0), Z⟫ + 1 / 2 * ⟪V (r • (θ - θ0)), r • (θ - θ0)⟫)| ≤
      η * (2 * (r * ‖θ - θ0‖) ^ 2 + r * ‖θ - θ0‖ + 1) := by
  unfold linRem linRate at hX
  set T := M θ - M θ0 - 1 / 2 * ⟪V (θ - θ0), θ - θ0⟫
  set X := r * ((Mn θ - M θ) - (Mn θ0 - M θ0)) - ⟪θ - θ0, Z⟫
  have heq : r ^ 2 * (Mn θ - Mn θ0) -
      (⟪r • (θ - θ0), Z⟫ + 1 / 2 * ⟪V (r • (θ - θ0)), r • (θ - θ0)⟫) = r ^ 2 * T + r * X := by
    simp only [T, X, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [heq]
  have hr2 : 0 ≤ r ^ 2 := by positivity
  calc |r ^ 2 * T + r * X| ≤ |r ^ 2 * T| + |r * X| := abs_add_le _ _
    _ = r ^ 2 * |T| + r * |X| := by rw [abs_mul, abs_mul, abs_of_nonneg hr2, abs_of_pos hr]
    _ ≤ r ^ 2 * (η * ‖θ - θ0‖ ^ 2) + r * (η * (‖θ - θ0‖ + r * ‖θ - θ0‖ ^ 2 + r⁻¹)) := by
        gcongr
    _ = η * (2 * (r * ‖θ - θ0‖) ^ 2 + r * ‖θ - θ0‖ + 1) := by
        field_simp
        ring

/-- From `x² ≤ a x + b` with `a, b, x ≥ 0`: `x ≤ a + √b` (completing the square, p. 408). -/
theorem le_add_sqrt_of_sq_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 2 ≤ a * x + b) : x ≤ a + Real.sqrt b := by
  by_contra hlt
  push Not at hlt
  have hs := Real.sq_sqrt hb
  have hs0 := Real.sqrt_nonneg b
  nlinarith [mul_le_mul_of_nonneg_left hlt.le hs0]

/-- The comparison point `θ₀ − rₙ⁻¹ V⁻¹ Zₙ` of the proof of Theorem 3.2.16 (p. 408), replaced by
`θ₀` when it falls outside `Θ` (an event of vanishing probability). -/
noncomputable def barTheta (Θ : Set E) (θ0 : E) (Vinv : E → E) (r : ℝ) (Z : E) : E := by
  classical
  exact if θ0 - r⁻¹ • Vinv Z ∈ Θ then θ0 - r⁻¹ • Vinv Z else θ0

theorem barTheta_mem {Θ : Set E} {θ0 : E} (h0 : θ0 ∈ Θ) (Vinv : E → E) (r : ℝ) (Z : E) :
    barTheta Θ θ0 Vinv r Z ∈ Θ := by
  unfold barTheta; split_ifs with h
  · exact h
  · exact h0

theorem mul_norm_barTheta_sub_le (Θ : Set E) (θ0 : E) (Vinv : E → E) {r : ℝ} (hr : 0 < r)
    (Z : E) : r * ‖barTheta Θ θ0 Vinv r Z - θ0‖ ≤ ‖Vinv Z‖ := by
  unfold barTheta; split_ifs with h
  · rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · simp

end Linearization

/-! #### Theorem 3.2.16 -/

section Theorem3216

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- **Second half of the proof of Theorem 3.2.16** (p. 408), given the rate: if
`rₙ ‖θ̂ₙ − θ₀‖ = O*_P(1)`, `‖Zₙ‖ = O*_P(1)`, the expansion remainders at `θ̂ₙ` and at a
comparison sequence `θ̄ₙ` are `o*_P(‖θ − θ₀‖ + rₙ‖θ − θ₀‖² + rₙ⁻¹)`, `θ̄ₙ = θ₀ − rₙ⁻¹V⁻¹Zₙ` with
outer probability tending to one, and `Mₙ(θ̂ₙ) ≥ Mₙ(θ̄ₙ) − o_P(rₙ⁻²)`, then
`rₙ(θ̂ₙ − θ₀) = −V⁻¹Zₙ + o*_P(1)`. -/
theorem tendstoZero_linearization_core (Mn : ∀ n, Ω n → E → ℝ) (M : E → ℝ) (θ0 : E)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E) (hVinv : ∀ z, V (Vinv z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |M (θ0 + h) - M θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrtop : Tendsto r atTop atTop) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖) (θh θb : ∀ n, Ω n → E)
    (hrate : BoundedOuterProb μ fun n ω => r n * ‖θh n ω - θ0‖)
    (hRh : LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θh n ω))
      (fun n ω => linRate θ0 (r n) (θh n ω)))
    (hRb : LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θb n ω))
      (fun n ω => linRate θ0 (r n) (θb n ω)))
    (hθb : Tendsto (fun n => μ n {ω | θb n ω ≠ θ0 - (r n)⁻¹ • Vinv (Z n ω)}) atTop (𝓝 0))
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n
      {ω | Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω (θb n ω)}) atTop (𝓝 0)) :
    TendstoZeroOuterProb μ fun n ω => ‖r n • (θh n ω - θ0) + Vinv (Z n ω)‖ := by
  intro ε hε
  refine tendsto_of_forall_eventually_le fun e he => ?_
  set e' := e / 6 with he'_def
  have he' : 0 < e' := by positivity
  obtain ⟨K, hK⟩ := hZ e' he'
  obtain ⟨B, hB⟩ := hrate e' he'
  set K' := max K 0
  set B' := max B 0
  set Bb := K' / c
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hBb0 : 0 ≤ Bb := by positivity
  set L := 1 + (2 * B' ^ 2 + B' + 1) + (2 * Bb ^ 2 + Bb + 1) with hL_def
  have hL : 0 < L := by positivity
  set η := c * ε ^ 2 / (4 * L) with hη_def
  have hη : 0 < η := by positivity
  have hηL : η * L = c * ε ^ 2 / 4 := by rw [hη_def]; field_simp
  obtain ⟨δT, hδT, hT⟩ := hTaylor η hη
  filter_upwards [hK, hB, eventually_le_ofReal_of_tendsto (hnear η hη) he',
    eventually_le_ofReal_of_tendsto (hRh η hη) he', eventually_le_ofReal_of_tendsto (hRb η hη) he',
    eventually_le_ofReal_of_tendsto hθb he', hrtop.eventually_gt_atTop ((B' + Bb + 1) / δT)]
    with n h1 h2 h3 h4 h5 h6 h7
  have hrr := hr n
  have hδr : B' + Bb + 1 < r n * δT := by rwa [div_lt_iff₀ hδT] at h7
  have hcover : {ω | ε < |‖r n • (θh n ω - θ0) + Vinv (Z n ω)‖|} ⊆
      {ω | K < |‖Z n ω‖|} ∪ {ω | B < |r n * ‖θh n ω - θ0‖|} ∪
        {ω | Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω (θb n ω)} ∪
        {ω | η * linRate θ0 (r n) (θh n ω) < |linRem (Mn n ω) M θ0 (Z n ω) (r n) (θh n ω)|} ∪
        {ω | η * linRate θ0 (r n) (θb n ω) < |linRem (Mn n ω) M θ0 (Z n ω) (r n) (θb n ω)|} ∪
        {ω | θb n ω ≠ θ0 - (r n)⁻¹ • Vinv (Z n ω)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_not, abs_norm] at hnot hω
    obtain ⟨⟨⟨⟨⟨hZ1, hB1⟩, hn1⟩, hR1⟩, hR2⟩, hb⟩ := hnot
    set z := Z n ω
    set th := θh n ω
    set tb := θb n ω
    set rr := r n
    have hx0 : 0 ≤ rr * ‖th - θ0‖ := by positivity
    rw [abs_of_nonneg hx0] at hB1
    have hxB : rr * ‖th - θ0‖ ≤ B' := hB1.trans (le_max_left _ _)
    have hzK : ‖z‖ ≤ K' := hZ1.trans (le_max_left _ _)
    have hVb : ‖Vinv z‖ ≤ Bb := by
      rw [le_div_iff₀ hc, mul_comm]
      exact (mul_norm_le_of_coercive V hVneg (hVinv z)).trans hzK
    have hub : rr • (tb - θ0) = -Vinv z := by
      rw [hb, sub_sub_cancel_left, smul_neg, smul_smul, mul_inv_cancel₀ hrr.ne', one_smul]
    have hxb : rr * ‖tb - θ0‖ = ‖Vinv z‖ := by
      rw [← norm_neg (Vinv z), ← hub, norm_smul, Real.norm_of_nonneg hrr.le]
    have hdh : ‖th - θ0‖ < δT := by nlinarith [norm_nonneg (th - θ0)]
    have hdb : ‖tb - θ0‖ < δT := by nlinarith [norm_nonneg (tb - θ0), norm_nonneg (Vinv z)]
    have hT1 := hT (th - θ0) hdh
    have hT2 := hT (tb - θ0) hdb
    rw [add_sub_cancel] at hT1 hT2
    have e1 := abs_expansion_le V (Mn n ω) M θ0 th z hrr hT1 hR1
    have e2 := abs_expansion_le V (Mn n ω) M θ0 tb z hrr hT2 hR2
    rw [hub] at e2
    have b1 : η * (2 * (rr * ‖th - θ0‖) ^ 2 + rr * ‖th - θ0‖ + 1) ≤
        η * (2 * B' ^ 2 + B' + 1) := by gcongr
    have b2 : η * (2 * (rr * ‖tb - θ0‖) ^ 2 + rr * ‖tb - θ0‖ + 1) ≤
        η * (2 * Bb ^ 2 + Bb + 1) := by
      rw [hxb]; gcongr
    have hnear' : rr ^ 2 * (Mn n ω tb - Mn n ω θ0) ≤ rr ^ 2 * (Mn n ω th - Mn n ω θ0) + η := by
      calc rr ^ 2 * (Mn n ω tb - Mn n ω θ0) ≤ rr ^ 2 * (Mn n ω th + η / rr ^ 2 - Mn n ω θ0) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg rr)
        _ = rr ^ 2 * (Mn n ω th - Mn n ω θ0) + η := by field_simp; ring
    have hq := quad_sub_quad V hV (hVinv z) (rr • (th - θ0))
    have hneg := hVneg (rr • (th - θ0) + Vinv z)
    have hε2 : ε ^ 2 < ‖rr • (th - θ0) + Vinv z‖ ^ 2 := pow_lt_pow_left₀ hω hε.le two_ne_zero
    have a1 := (abs_le.1 e1)
    have a2 := (abs_le.1 e2)
    have hcε := mul_lt_mul_of_pos_left hε2 hc
    have hηL' : η + η * (2 * B' ^ 2 + B' + 1) + η * (2 * Bb ^ 2 + Bb + 1) = c * ε ^ 2 / 4 := by
      rw [← hηL, hL_def]; ring
    have hcε0 : 0 < c * ε ^ 2 := by positivity
    linarith
  calc μ n {ω | ε < |‖r n • (θh n ω - θ0) + Vinv (Z n ω)‖|}
      ≤ _ := measure_mono hcover
    _ ≤ _ := measure_union6_le _ _ _ _ _ _ _
    _ ≤ ENNReal.ofReal e' + ENNReal.ofReal e' + ENNReal.ofReal e' + ENNReal.ofReal e' +
          ENNReal.ofReal e' + ENNReal.ofReal e' := by gcongr
    _ = ENNReal.ofReal e := by rw [ofReal_add6 he'.le, he'_def]; congr 1; ring

/-- **First half of the proof of Theorem 3.2.16** (p. 408): consistency, the expansion at
`θ̂ₙ`, `‖Zₙ‖ = O*_P(1)` and `Mₙ(θ̂ₙ) ≥ Mₙ(θ₀) − o_P(rₙ⁻²)` give `rₙ ‖θ̂ₙ − θ₀‖ = O*_P(1)`. -/
theorem boundedOuterProb_rate_of_linearization (Mn : ∀ n, Ω n → E → ℝ) (M : E → ℝ) (θ0 : E)
    (V : E →L[ℝ] E) {c : ℝ} (hc : 0 < c) (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |M (θ0 + h) - M θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖) (θh : ∀ n, Ω n → E)
    (hcons : TendstoZeroOuterProb μ fun n ω => ‖θh n ω - θ0‖)
    (hRh : LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θh n ω))
      (fun n ω => linRate θ0 (r n) (θh n ω)))
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n
      {ω | Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω θ0}) atTop (𝓝 0)) :
    BoundedOuterProb μ fun n ω => r n * ‖θh n ω - θ0‖ := by
  intro e he
  set e' := e / 4 with he'_def
  have he' : 0 < e' := by positivity
  obtain ⟨K, hK⟩ := hZ e' he'
  set K' := max K 0
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hη : (0 : ℝ) < c / 8 := by positivity
  obtain ⟨δT, hδT, hT⟩ := hTaylor (c / 8) hη
  set a := 4 * (K' + c / 8) / c
  set b := 4 * (c / 8 + 1) / c
  refine ⟨a + Real.sqrt b, ?_⟩
  filter_upwards [hK, eventually_le_ofReal_of_tendsto (hcons (δT / 2) (by positivity)) he',
    eventually_le_ofReal_of_tendsto (hnear 1 one_pos) he',
    eventually_le_ofReal_of_tendsto (hRh (c / 8) hη) he'] with n h1 h2 h3 h4
  have hrr := hr n
  have hcover : {ω | a + Real.sqrt b < |r n * ‖θh n ω - θ0‖|} ⊆
      {ω | K < |‖Z n ω‖|} ∪ {ω | δT / 2 < |‖θh n ω - θ0‖|} ∪
        {ω | Mn n ω (θh n ω) + 1 / r n ^ 2 < Mn n ω θ0} ∪
        {ω | c / 8 * linRate θ0 (r n) (θh n ω) <
          |linRem (Mn n ω) M θ0 (Z n ω) (r n) (θh n ω)|} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, abs_norm] at hnot hω
    obtain ⟨⟨⟨hZ1, hc1⟩, hn1⟩, hR1⟩ := hnot
    set z := Z n ω
    set th := θh n ω
    set rr := r n
    have hx0 : 0 ≤ rr * ‖th - θ0‖ := by positivity
    rw [abs_of_nonneg hx0] at hω
    have hzK : ‖z‖ ≤ K' := hZ1.trans (le_max_left _ _)
    have hT1 := hT (th - θ0) (by linarith)
    rw [add_sub_cancel] at hT1
    have e1 := abs_expansion_le V (Mn n ω) M θ0 th z hrr hT1 hR1
    set x := rr * ‖th - θ0‖ with hx_def
    have hnx : ‖rr • (th - θ0)‖ = x := by rw [norm_smul, Real.norm_of_nonneg hrr.le]
    have hlin : ⟪rr • (th - θ0), z⟫ ≤ x * K' := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [hnx]; exact mul_le_mul_of_nonneg_left hzK hx0
    have hquad := hVneg (rr • (th - θ0))
    rw [hnx] at hquad
    have hnear' : -1 ≤ rr ^ 2 * (Mn n ω th - Mn n ω θ0) := by
      have : rr ^ 2 * (1 / rr ^ 2) = 1 := by field_simp
      nlinarith [sq_nonneg rr]
    have a1 := (abs_le.1 e1).2
    have hsq : x ^ 2 ≤ a * x + b := by
      have : c / 4 * x ^ 2 ≤ (K' + c / 8) * x + (c / 8 + 1) := by nlinarith
      have ha : a * x + b = 4 / c * ((K' + c / 8) * x + (c / 8 + 1)) := by
        simp only [a, b]; field_simp
      rw [ha, ← div_le_iff₀' (by positivity : (0 : ℝ) < 4 / c)]
      calc x ^ 2 / (4 / c) = c / 4 * x ^ 2 := by field_simp
        _ ≤ _ := this
    exact absurd (le_add_sqrt_of_sq_le (by positivity) (by positivity) hsq) (not_le.2 hω)
  calc μ n {ω | a + Real.sqrt b < |r n * ‖θh n ω - θ0‖|}
      ≤ _ := measure_mono hcover
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal e' + ENNReal.ofReal e' + ENNReal.ofReal e' + ENNReal.ofReal e' := by
        gcongr
    _ = ENNReal.ofReal e := by rw [ofReal_add4 he'.le, he'_def]; congr 1; ring

/-- Facts on the comparison sequence `θ̄ₙ = barTheta Θ θ₀ V⁻¹ rₙ Zₙ`: it lies in `Θ`,
`rₙ ‖θ̄ₙ − θ₀‖ = O*_P(1)`, and it equals `θ₀ − rₙ⁻¹ V⁻¹ Zₙ` with outer probability tending to one
(`θ₀` interior to `Θ`, `rₙ → ∞`). -/
theorem barTheta_facts (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0) (V : E →L[ℝ] E) {c : ℝ}
    (hc : 0 < c) (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E)
    (hVinv : ∀ z, V (Vinv z) = z) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hrtop : Tendsto r atTop atTop) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖) :
    BoundedOuterProb μ (fun n ω => r n * ‖barTheta Θ θ0 Vinv (r n) (Z n ω) - θ0‖) ∧
    Tendsto (fun n => μ n {ω | barTheta Θ θ0 Vinv (r n) (Z n ω) ≠
      θ0 - (r n)⁻¹ • Vinv (Z n ω)}) atTop (𝓝 0) := by
  have hVZ : ∀ z, ‖Vinv z‖ ≤ c⁻¹ * ‖z‖ := fun z => by
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact mul_norm_le_of_coercive V hVneg (hVinv z)
  have hbdV : BoundedOuterProb μ fun n ω => r n * ((r n)⁻¹ * ‖Vinv (Z n ω)‖) := by
    refine hZ.of_abs_le_mul (inv_nonneg.2 hc.le) fun n ω => ?_
    rw [← mul_assoc, mul_inv_cancel₀ (hr n).ne', one_mul, abs_norm, abs_norm]
    exact hVZ _
  refine ⟨hbdV.of_abs_le_mul zero_le_one fun n ω => ?_, ?_⟩
  · rw [one_mul, ← mul_assoc, mul_inv_cancel₀ (hr n).ne', one_mul, abs_norm,
      abs_of_nonneg (mul_nonneg (hr n).le (norm_nonneg _))]
    exact mul_norm_barTheta_sub_le Θ θ0 Vinv (hr n) _
  · obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hΘ
    have h0 := tendstoZero_of_boundedOuterProb_mul hrtop
      (fun n ω => mul_nonneg (inv_nonneg.2 (hr n).le) (norm_nonneg _)) hbdV (ρ / 2)
      (by positivity)
    refine tendsto_of_forall_eventually_le fun e he => ?_
    refine (eventually_le_ofReal_of_tendsto h0 he).mono fun n hn =>
      le_trans (measure_mono fun ω hω => ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (hr n).le) (norm_nonneg _))]
    by_contra hle
    push Not at hle
    apply hω
    have hmem : θ0 - (r n)⁻¹ • Vinv (Z n ω) ∈ Θ := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hr n).le)]
      linarith
    unfold barTheta
    simp [hmem]

/-- **Theorem 3.2.16** (M-estimator — asymptotic normality, p. 407; proof p. 408). Let `Mₙ` be
stochastic processes indexed by `Θ ⊆ E` with `θ₀` interior, and `M : E → ℝ` with the two-term
expansion `M(θ₀ + h) = M(θ₀) + ½ h'Vh + o(‖h‖²)` at `θ₀` (footnote, p. 407; `θ₀` need not be a
global maximizer of `M`, the expansion makes it a local one),
`V` symmetric with `h'Vh ≤ −c‖h‖²`, and `V⁻¹` a right inverse of `V`. Suppose that for every
`Θ`-valued `θ̃ₙ = θ₀ + o*_P(1)`,
`rₙ(Mₙ − M)(θ̃ₙ) − rₙ(Mₙ − M)(θ₀) = (θ̃ₙ − θ₀)'Zₙ + o*_P(‖θ̃ₙ − θ₀‖ + rₙ‖θ̃ₙ − θ₀‖² + rₙ⁻¹)`
with `‖Zₙ‖ = O*_P(1)`. If `θ̂ₙ ∈ Θ`, `θ̂ₙ → θ₀` in outer probability and
`Mₙ(θ̂ₙ) ≥ sup_Θ Mₙ − o_P(rₙ⁻²)`, then `rₙ(θ̂ₙ − θ₀) = −V⁻¹Zₙ + o*_P(1)`.

Encodings and deviations: `E` is any real inner product space (the book: Euclidean space; in
finite dimension a coercive `V` is invertible, so `V⁻¹` exists); twice continuous
differentiability is replaced by the two-term expansion, which the book's footnote allows; the
book's implicit `rₙ → ∞` is an explicit hypothesis; near-maximization is
`P*(∃ θ ∈ Θ, Mₙ(θ̂ₙ) + η rₙ⁻² < Mₙ(θ)) → 0` for every `η > 0` (as in `Argmax.lean`). -/
theorem tendstoZero_linearization (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0)
    (Mn : ∀ n, Ω n → E → ℝ) (M : E → ℝ) (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫)
    {c : ℝ} (hc : 0 < c) (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E)
    (hVinv : ∀ z, V (Vinv z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |M (θ0 + h) - M θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrtop : Tendsto r atTop atTop) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖)
    (hdiff : ∀ θt : ∀ n, Ω n → E, (∀ n ω, θt n ω ∈ Θ) →
      TendstoZeroOuterProb μ (fun n ω => ‖θt n ω - θ0‖) →
      LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θt n ω))
        (fun n ω => linRate θ0 (r n) (θt n ω)))
    (θh : ∀ n, Ω n → E) (hθhΘ : ∀ n ω, θh n ω ∈ Θ)
    (hcons : TendstoZeroOuterProb μ fun n ω => ‖θh n ω - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n
      {ω | ∃ θ ∈ Θ, Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω θ}) atTop (𝓝 0)) :
    TendstoZeroOuterProb μ fun n ω => ‖r n • (θh n ω - θ0) + Vinv (Z n ω)‖ := by
  have h0 : θ0 ∈ Θ := mem_of_mem_nhds hΘ
  set θb : ∀ n, Ω n → E := fun n ω => barTheta Θ θ0 Vinv (r n) (Z n ω)
  obtain ⟨hbd, heq⟩ := barTheta_facts Θ θ0 hΘ V hc hVneg Vinv hVinv r hr hrtop Z hZ
  have hRh := hdiff θh hθhΘ hcons
  have hrate := boundedOuterProb_rate_of_linearization Mn M θ0 V hc hVneg hTaylor r hr Z hZ θh
    hcons hRh fun η hη => tendsto_of_forall_eventually_le fun e he =>
      (eventually_le_ofReal_of_tendsto (hnear η hη) he).mono fun n hn =>
        le_trans (measure_mono fun ω hω => by exact ⟨θ0, h0, hω⟩) hn
  refine tendstoZero_linearization_core Mn M θ0 V hV hc hVneg Vinv hVinv hTaylor r hr hrtop Z hZ
    θh θb hrate hRh (hdiff θb (fun n ω => barTheta_mem h0 _ _ _)
      (tendstoZero_of_boundedOuterProb_mul hrtop (fun _ _ => norm_nonneg _) hbd)) heq
    fun η hη => tendsto_of_forall_eventually_le fun e he =>
      (eventually_le_ofReal_of_tendsto (hnear η hη) he).mono fun n hn =>
        le_trans (measure_mono fun ω hω => by exact ⟨θb n ω, barTheta_mem h0 _ _ _, hω⟩) hn

/-- **Theorem 3.2.16, last assertion** (p. 408): if `rₙ(θ̂ₙ − θ₀)` is uniformly tight
(`rₙ ‖θ̂ₙ − θ₀‖ = O*_P(1)`), the stochastic differentiability condition is needed only for
`Θ`-valued sequences `θ̃ₙ = θ₀ + O*_P(rₙ⁻¹)`, and consistency is not needed separately. -/
theorem tendstoZero_linearization_of_rate (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0)
    (Mn : ∀ n, Ω n → E → ℝ) (M : E → ℝ) (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫)
    {c : ℝ} (hc : 0 < c) (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E)
    (hVinv : ∀ z, V (Vinv z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |M (θ0 + h) - M θ0 - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrtop : Tendsto r atTop atTop) (Z : ∀ n, Ω n → E)
    (hZ : BoundedOuterProb μ fun n ω => ‖Z n ω‖)
    (hdiff : ∀ θt : ∀ n, Ω n → E, (∀ n ω, θt n ω ∈ Θ) →
      BoundedOuterProb μ (fun n ω => r n * ‖θt n ω - θ0‖) →
      LittleOOuterProb μ (fun n ω => linRem (Mn n ω) M θ0 (Z n ω) (r n) (θt n ω))
        (fun n ω => linRate θ0 (r n) (θt n ω)))
    (θh : ∀ n, Ω n → E) (hθhΘ : ∀ n ω, θh n ω ∈ Θ)
    (hrate : BoundedOuterProb μ fun n ω => r n * ‖θh n ω - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n
      {ω | ∃ θ ∈ Θ, Mn n ω (θh n ω) + η / r n ^ 2 < Mn n ω θ}) atTop (𝓝 0)) :
    TendstoZeroOuterProb μ fun n ω => ‖r n • (θh n ω - θ0) + Vinv (Z n ω)‖ := by
  have h0 : θ0 ∈ Θ := mem_of_mem_nhds hΘ
  set θb : ∀ n, Ω n → E := fun n ω => barTheta Θ θ0 Vinv (r n) (Z n ω)
  obtain ⟨hbd, heq⟩ := barTheta_facts Θ θ0 hΘ V hc hVneg Vinv hVinv r hr hrtop Z hZ
  exact tendstoZero_linearization_core Mn M θ0 V hV hc hVneg Vinv hVinv hTaylor r hr hrtop Z hZ
    θh θb hrate (hdiff θh hθhΘ hrate) (hdiff θb (fun n ω => barTheta_mem h0 _ _ _) hbd) heq
    fun η hη => tendsto_of_forall_eventually_le fun e he =>
      (eventually_le_ofReal_of_tendsto (hnear η hη) he).mono fun n hn =>
        le_trans (measure_mono fun ω hω => by exact ⟨θb n ω, barTheta_mem h0 _ _ _, hω⟩) hn

end Theorem3216

end EmpiricalProcess.MEstimators
