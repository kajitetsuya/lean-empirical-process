/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.ConvexRegression.Chaining

/-!
# Kur, Gao, Guntuboyina and Sen (2024): fixed-design rates from local entropy bounds

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815, and its Supplementary Material
(Appendix C, pp. 23–38). In the fixed-design model `Yᵢ = f₀(xᵢ) + ξᵢ`, `ξ ~ N(0, σ² I)`, the
paper derives its risk bounds for the unrestricted convex least squares estimator (Theorems 3.3,
3.5 and 3.6, pp. 2800–2802) in two steps: a *local* metric entropy bound for the class in the
discrete metric `ℓ_{Pₙ}`,
`log N(ε, {g : ℓ_{Pₙ}(f₀, g) ≤ t}, ℓ_{Pₙ}) ≤ A (s(t)/ε)^{d/2}`,
namely (46) (`s(t) = t + 𝔏`, `A = C_d (log n)^F`) and (48) (`s(t) = t`,
`A = k (c_d log n)^h`) on p. 2807, is turned by Dudley's entropy bound into the bounds on
`G_{f₀}(t) = E sup {⟨ξ, g − f₀⟩ₙ : g ∈ 𝓕, ℓ_{Pₙ}(g, f₀) ≤ t}` of Lemmas 4.7 and 4.8 (displays
(45), (47)) and (49); these are then fed into Chatterjee's Theorem 4.1 through (28)–(29).
This file proves the second step, for an arbitrary class and design and every entropy exponent
`α`, with explicit constants.

## Main results

* `HasLocalEntropy F x f₀ t s A α`: for every `0 < ε ≤ s` the `t`-ball of `F` about `f₀`
  in `ℓ_{Pₙ}` has a finite `ε`-net (not necessarily inside `F`) of log-cardinality at most
  `A (s/ε)^α`. The paper's (46) and (48) are this property with `α = d/2`.
* `expectedLocalSup_le_of_hasLocalEntropy`: Dudley's chaining bound for `G` under
  `HasLocalEntropy`, with the geometric ratio `r = 2^{α/2}/2` (`entropyRatio`).
* **`α > 2`** (`d ≥ 5`): `expectedLocalSup_le_rpow_of_hasLocalEntropy`:
  `G(t) ≤ c_α σ (A/n)^{1/α} (t + s)` (Lemmas 4.7 and 4.8 for `d ≥ 5`, and (49));
  `fixedDesignRisk_le_of_hasLocalEntropy_of_two_lt`: the risk bound
  `E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M² + 8 M L + 16 π² σ²/n` with `M = 2 c_α σ (A/n)^{1/α}`, i.e. the
  `d ≥ 5` cases of Theorem 3.3 (from (46), `L = 𝔏`) and of Theorem 3.5 (from (48), `L = 0`).
* **`α = 2`** (`d = 4`): `fixedDesignRisk_le_of_hasLocalEntropy_two`:
  `E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M² + 8 M L + 16 π² σ²/n` with
  `M = σ (6√A + 9√(2A) (⌊log₂ n⌋ + 1) + 1)/√n` (the `d = 4` cases of Theorems 3.3 and 3.5).
* **`α < 2`** (`d ≤ 3`): `fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two`:
  `E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c² + (8 c L^{α/2})^{4/(2+α)} + 16 π² σ²/n` with `c = c'_α σ √(A/n)`
  for a convex class (the `d ≤ 3` cases of Theorems 3.3 and 3.5; with `α = d/2` the middle
  term is `(σ² A/n)^{4/(d+4)} L^{2d/(d+4)}` up to a constant, the first rate of (21)).
* **The lower bound of Theorem 3.6** (`α > 2`), `ofReal_le_fixedDesignRisk_of_hasLocalEntropy`:
  from the entropy bound (48) at `f₀` and a linear lower bound `G(t) ≥ b t` on `(0, t₁]`
  (Lemma 4.9, display (50)),
  `E ℓ²_{Pₙ}(f̂, f₀) ≥ (B²/(8M))² (1 − 4 exp(−n B²/(32 π² σ²)))`, `B = min(t₁, b)`.
* Corollaries for the convex least squares estimator on a grid design in a polytope
  (`fixedDesignRisk_convexClass_le_of_localEntropy_add`,
  `fixedDesignRisk_convexClass_le_of_localEntropy`,
  `ofReal_le_fixedDesignRisk_convexClass_of_localEntropy`), with the paper's (46), (48) and (50) as
  hypotheses on the true function.
* Non-vacuity: `hasLocalEntropy_univ_fin_one` (a one-dimensional class satisfies the entropy
  hypothesis with `A = 1` and every `α ≥ 1`) and examples.

## Relation to the paper, and deviations

* With `α = d/2`, `A = C_d (log n)^F`, `L = 𝔏`, the bound for `α > 2` reads
  `32 M² + 8 M 𝔏 + 16π²σ²/n` with `M ≍ σ ((log n)^F/n)^{2/d}`; the term `8 M 𝔏` is the `d ≥ 5`
  rate `σ 𝔏 ((log n)^F/n)^{2/d}` of (21), and the other two terms are of smaller order for
  `n ≥ N_{d, σ/𝔏}`. For `d = 4`, `8 M 𝔏 ≍ σ 𝔏 (log n)^{1 + F/2}/√n`, as in (21). The same
  computations with (48) give the three cases of (23). The final asymptotic bookkeeping into
  the exact shape of (21) and (23) (the thresholds `N_{d,σ/𝔏}`) is not carried out; the bounds
  here are non-asymptotic analogues with explicit constants, valid for every `n ≥ 1`.
* The paper's Lemma 4.7 uses Dudley's integral; here a discrete chain at the scales
  `s 2^{−k}` is used (`ConvexRegression.expectedLocalSup_le_chaining`), with explicit constants.
  For `α > 2` and `A ≤ n` the depth of the chain is `K = ⌊log₂ ⌊(n/A)^{1/α}⌋⌋`; for `A > n`
  the trivial bound `G(t) ≤ σ t` (Cauchy–Schwarz) suffices.
* The entropy bounds (46) and (48) themselves are **not proved**: the paper derives them from
  Theorem 4.11 (Supplement, Section C.6), which this library proves only on an interior core
  (`ConvexRegression/Discrete.lean`). They enter only as the hypothesis `HasLocalEntropy` on the
  given `f₀`, so no unproved statement is asserted. In this file Lemma 4.9 ((50); proved in the
  paper from the metric-entropy lower bound of Lemma 4.10 and Sudakov minoration) also enters
  as a hypothesis; it is proved, together with Lemma 4.10 and a tangent-plane form of the
  piecewise affine `f̃ₖ` of Lemma 3.2, in `ConvexRegression/LowerBound.lean`, which derives
  non-asymptotic forms of the lower bounds (25) and (22) given (48); the rate forms, given
  (48), are in `ConvexRegression/LowerRate.lean` ((22)) and
  `ConvexRegression/AdaptiveLowerRate.lean` ((24)–(25)).
  `ConvexRegression/Boundary.lean` derives (46) and (48) for every design
  admitting a decomposition into flat pieces (`FlatDecomposition`), and (46) unconditionally
  for the equispaced design on an interval (there the decomposition of
  `ConvexRegression/Boundary.lean` gives (48) only for affine `f₀`, since every piece domain is
  the whole interval; (48) for piecewise affine `f₀` on interval grids is in
  `ConvexRegression/PiecewiseRate.lean`). The statements `RiskUpperBoundAffine`,
  `RiskLowerBoundAffine` and `RiskUpperBoundPiecewiseAffine` of `ConvexRegression/Basic.lean` are
  not derived in this file; special cases (`d = 1`, and the reduction to `F ≥ d` slabs, the cases
  `F < d` being vacuous in the paper as in the library since no domain (14) with `F < d` satisfies
  (3)) are in `ConvexRegression/IntervalRate.lean` and `ConvexRegression/PiecewiseRate.lean`.
* As elsewhere in the library, the risk is the lower Lebesgue integral (`fixedDesignRisk`),
  so the least squares selection need not be measurable.
-/

namespace EmpiricalProcess.ConvexRegression

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

/-! ### Local entropy -/

section LocalEntropy

variable {𝒳 : Type*} {n : ℕ}

/-- **Local metric entropy in `ℓ_{Pₙ}`**: for every `0 < ε ≤ s` the set
`{g ∈ F : ℓ_{Pₙ}(g, f₀) ≤ t}` has a finite `ε`-net `S` in `ℓ_{Pₙ}` (the net need not lie in
`F`) with `log #S ≤ A (s/ε)^α`. The entropy bounds (46) and (48) of Kur, Gao, Guntuboyina and
Sen (2024), p. 2807, are this property for `F = C(Ω)` with `α = d/2` and `s = t + 𝔏`,
`A = C_d (log n)^F` (46), respectively `s = t`, `A = k (c_d log n)^h` (48); for bounded `h`
(e.g. `h = d + 1`) the latter is `C_d k (log n)^h`, the form used in (23). -/
def HasLocalEntropy (F : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) (f₀ : 𝒳 → ℝ) (t s A α : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε ≤ s → ∃ S : Finset (𝒳 → ℝ),
    (∀ g ∈ F, empNorm x g f₀ ≤ t → ∃ c ∈ S, empNorm x g c ≤ ε) ∧
      Real.log S.card ≤ A * (s / ε) ^ α

variable {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ : 𝒳 → ℝ}

/-- Rescaling the reference scale: `A (s/ε)^α = A (s/u)^α (u/ε)^α`. -/
theorem HasLocalEntropy.rescale {t s A α u : ℝ} (h : HasLocalEntropy F x f₀ t s A α)
    (hu : 0 < u) (hus : u ≤ s) :
    HasLocalEntropy F x f₀ t u (A * (s / u) ^ α) α := by
  intro ε hε hεu
  obtain ⟨S, hS, hcard⟩ := h ε hε (hεu.trans hus)
  refine ⟨S, hS, hcard.trans_eq ?_⟩
  have hs : 0 < s := hu.trans_le hus
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  field_simp

end LocalEntropy

/-! ### Chaining under a local entropy bound -/

section Chaining

private theorem two_rpow_half_pow_sq (α : ℝ) (j : ℕ) :
    (((2 : ℝ) ^ (α / 2)) ^ j) ^ 2 = ((2 : ℝ) ^ j) ^ α := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [← pow_mul, ← Real.rpow_mul_natCast h2, ← Real.rpow_natCast_mul h2]
  congr 1
  push_cast
  ring

private theorem log_natCast_mul_le_add (m m' : ℕ) :
    Real.log ((m * m' : ℕ) : ℝ) ≤ Real.log m + Real.log m' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.log_natCast_nonneg]
  rcases Nat.eq_zero_or_pos m' with rfl | hm'
  · simp [Real.log_natCast_nonneg]
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

/-- The geometric ratio `r = 2^{α/2}/2` of the chaining sum under an entropy exponent `α`:
`r > 1` iff `α > 2`, `r = 1` iff `α = 2`. For `α = d/2` it is `2^{d/4}/2`, the ratio
`ConvexRegression.chainRatio d` of the chaining bound for `C^B_L(Ω)`. -/
noncomputable def entropyRatio (α : ℝ) : ℝ := (2 : ℝ) ^ (α / 2) / 2

theorem one_lt_entropyRatio {α : ℝ} (hα : 2 < α) : 1 < entropyRatio α := by
  unfold entropyRatio
  rw [lt_div_iff₀ two_pos, one_mul]
  calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ < 2 ^ (α / 2) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

theorem entropyRatio_lt_one {α : ℝ} (hα : α < 2) : entropyRatio α < 1 := by
  unfold entropyRatio
  rw [div_lt_iff₀ two_pos, one_mul]
  calc (2 : ℝ) ^ (α / 2) < 2 ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    _ = 2 := Real.rpow_one 2

theorem entropyRatio_nonneg (α : ℝ) : 0 ≤ entropyRatio α := by
  unfold entropyRatio
  positivity

theorem entropyRatio_two : entropyRatio 2 = 1 := by
  simp [entropyRatio]

variable {𝒳 : Type*} {n : ℕ} {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ : 𝒳 → ℝ} {σ : ℝ}

/-- **Dudley's chaining bound under a local entropy bound** (the step from the entropy bounds
(46), (48) to Lemmas 4.7 and 4.8 of Kur, Gao, Guntuboyina and Sen (2024), p. 2807, done there
with Dudley's integral). If `f₀ ∈ F`, `σ > 0`, `n > 0`, `t ≥ 0`, `s > 0`, `A ≥ 1`, `α ≥ 0`
and `HasLocalEntropy F x f₀ t s A α`, then for every depth `K ∈ ℕ`, with `r = 2^{α/2}/2`,
`G_{f₀}(t, F) ≤ σ/√n (3√A (t + s) + 9 s √(2A) ∑_{k<K} r^{k+1}) + σ s 2^{−K}`. -/
theorem expectedLocalSup_le_of_hasLocalEntropy (h₀ : f₀ ∈ F) (hσ : 0 < σ) (hn : 0 < n)
    {t s A α : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hA : 1 ≤ A) (hα : 0 ≤ α)
    (hent : HasLocalEntropy F x f₀ t s A α) (K : ℕ) :
    expectedLocalSup F x f₀ σ t ≤
      σ / √n * (3 * √A * (t + s) +
        9 * s * √(2 * A) * ∑ k ∈ Finset.range K, entropyRatio α ^ (k + 1)) +
      σ * (s / 2 ^ K) := by
  set b : ℝ := (2 : ℝ) ^ (α / 2) with hb
  have hb1 : 1 ≤ b := Real.one_le_rpow (by norm_num) (by positivity)
  have hnets : ∀ k : ℕ, ∃ S : Finset (𝒳 → ℝ),
      (∀ g ∈ F, empNorm x g f₀ ≤ t → ∃ c ∈ S, empNorm x g c ≤ s / 2 ^ k) ∧
        Real.log S.card ≤ A * (b ^ k) ^ 2 := by
    intro k
    obtain ⟨S, hS, hcard⟩ := hent (s / 2 ^ k) (by positivity)
      (div_le_self hs.le (one_le_pow₀ (by norm_num)))
    refine ⟨S, hS, hcard.trans_eq ?_⟩
    rw [hb, two_rpow_half_pow_sq]
    congr 2
    field_simp
  choose S hSnet hScard using hnets
  have hΛ₀ : gaussMaxFactor (S 0).card ≤ 3 * √A :=
    gaussMaxFactor_le_of_log_le hA (by simpa using hScard 0)
  have hΛ : ∀ k, gaussMaxFactor ((S (k + 1)).card * (S k).card) ≤
      3 * √(2 * A) * b ^ (k + 1) := by
    intro k
    have hbk : (b ^ k) ^ 2 ≤ (b ^ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb1 (Nat.le_succ k)) 2
    have h1 : 1 ≤ (b ^ (k + 1)) ^ 2 := one_le_pow₀ (one_le_pow₀ hb1)
    have h2 : A * (b ^ k) ^ 2 ≤ A * (b ^ (k + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left hbk (by linarith)
    have h3 := gaussMaxFactor_le_of_log_le (m := (S (k + 1)).card * (S k).card)
      (h := 2 * A * (b ^ (k + 1)) ^ 2) (by nlinarith)
      ((log_natCast_mul_le_add _ _).trans (by linarith [hScard (k + 1), hScard k]))
    refine h3.trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have hch := expectedLocalSup_le_chaining h₀ hσ hn ht hs K S
    (fun k _ g hg hgt => hSnet k g hg hgt)
  refine hch.trans ?_
  have hsum : ∑ k ∈ Finset.range K, 3 * s / 2 ^ (k + 1) *
      gaussMaxFactor ((S (k + 1)).card * (S k).card) ≤
      9 * s * √(2 * A) * ∑ k ∈ Finset.range K, entropyRatio α ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    refine (mul_le_mul_of_nonneg_left (hΛ k) (by positivity)).trans_eq ?_
    rw [entropyRatio, ← hb, div_pow]
    field_simp
    ring
  have e1 : (t + s) * gaussMaxFactor (S 0).card ≤ 3 * √A * (t + s) := by
    have := mul_le_mul_of_nonneg_left hΛ₀ (by positivity : 0 ≤ t + s)
    linarith
  have hσn : 0 ≤ σ / √(n : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add e1 hsum) hσn
  linarith

/-- **The chaining bound for `α > 2`** (`d ≥ 5` in the paper): under the hypotheses of
`expectedLocalSup_le_of_hasLocalEntropy` with `α > 2`, for every depth `K` with
`2^{Kα/2} √A ≤ √n`,
`G_{f₀}(t, F) ≤ 3σ√A (t + s)/√n + (9√2 r/(r − 1) + 1) σ s 2^{−K}`, `r = 2^{α/2}/2 > 1`. -/
theorem expectedLocalSup_le_of_hasLocalEntropy_of_two_lt (h₀ : f₀ ∈ F) (hσ : 0 < σ)
    (hn : 0 < n) {t s A α : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hA : 1 ≤ A) (hα : 2 < α)
    (hent : HasLocalEntropy F x f₀ t s A α) {K : ℕ}
    (hK : ((2 : ℝ) ^ (α / 2)) ^ K * √A ≤ √n) :
    expectedLocalSup F x f₀ σ t ≤
      3 * σ * √A * (t + s) / √n +
        (9 * √2 * (entropyRatio α / (entropyRatio α - 1)) + 1) * σ * s / 2 ^ K := by
  set r := entropyRatio α with hr
  have hr1 : 1 < r := one_lt_entropyRatio hα
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  refine (expectedLocalSup_le_of_hasLocalEntropy h₀ hσ hn ht hs hA (by linarith) hent K).trans
    ?_
  rw [← hr]
  have hgeom : ∑ k ∈ Finset.range K, r ^ (k + 1) ≤ r * r ^ K / (r - 1) := by
    have e : ∑ k ∈ Finset.range K, r ^ (k + 1) = r * ((r ^ K - 1) / (r - 1)) := by
      rw [← geom_sum_eq hr1.ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, mul_div_assoc']
    gcongr
    linarith
  have hrK : √A * r ^ K / √n ≤ 1 / 2 ^ K := by
    have e : √A * r ^ K = ((2 : ℝ) ^ (α / 2)) ^ K * √A / 2 ^ K := by
      rw [hr, entropyRatio, div_pow]
      field_simp
    rw [e, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [mul_comm (2 ^ K : ℝ)]
    exact mul_le_mul_of_nonneg_right hK (by positivity)
  have hsA : √(2 * A) = √2 * √A := Real.sqrt_mul (by norm_num) A
  have hr0 : 0 < r - 1 := by linarith
  have h1 : σ / √n * (9 * s * √(2 * A) * ∑ k ∈ Finset.range K, r ^ (k + 1)) ≤
      9 * √2 * (r / (r - 1)) * σ * s * (√A * r ^ K / √n) := by
    calc σ / √n * (9 * s * √(2 * A) * ∑ k ∈ Finset.range K, r ^ (k + 1))
        ≤ σ / √n * (9 * s * √(2 * A) * (r * r ^ K / (r - 1))) := by gcongr
      _ = 9 * √2 * (r / (r - 1)) * σ * s * (√A * r ^ K / √n) := by
          rw [hsA]; field_simp
  have h2 : 9 * √2 * (r / (r - 1)) * σ * s * (√A * r ^ K / √n) ≤
      9 * √2 * (r / (r - 1)) * σ * s * (1 / 2 ^ K) :=
    mul_le_mul_of_nonneg_left hrK (by positivity)
  have e3 : σ / √n * (3 * √A * (t + s)) = 3 * σ * √A * (t + s) / √n := by ring
  have e4 : (9 * √2 * (r / (r - 1)) + 1) * σ * s / 2 ^ K =
      9 * √2 * (r / (r - 1)) * σ * s * (1 / 2 ^ K) + σ * (s / 2 ^ K) := by ring
  rw [mul_add, e3, e4]
  linarith

/-- The constant `c_α = 3 + 2 (9√2 r/(r − 1) + 1)`, `r = 2^{α/2}/2`, of the `α > 2` bound
`G(t) ≤ c_α σ (A/n)^{1/α} (t + s)`. -/
noncomputable def entropyRateConst (α : ℝ) : ℝ :=
  3 + 2 * (9 * √2 * (entropyRatio α / (entropyRatio α - 1)) + 1)

theorem entropyRateConst_pos {α : ℝ} (hα : 2 < α) : 0 < entropyRateConst α := by
  have := one_lt_entropyRatio hα
  have : 0 < entropyRatio α - 1 := by linarith
  unfold entropyRateConst
  positivity

private theorem expectedLocalSup_le_rpow_of_hasLocalEntropy_of_le (h₀ : f₀ ∈ F) (hσ : 0 < σ)
    (hn : 0 < n) {t s A α : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hA : 1 ≤ A) (hα : 2 < α)
    (hAn : A ≤ n) (hent : HasLocalEntropy F x f₀ t s A α) :
    expectedLocalSup F x f₀ σ t ≤ entropyRateConst α * σ * (A / n) ^ (1 / α) * (t + s) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hA0 : 0 < A := by linarith
  have hα0 : 0 < α := by linarith
  set y : ℝ := ((n : ℝ) / A) ^ (1 / α) with hy
  have hnA : 1 ≤ (n : ℝ) / A := by rw [le_div_iff₀ hA0, one_mul]; exact hAn
  have hy1 : 1 ≤ y := Real.one_le_rpow hnA (by positivity)
  set K := Nat.log 2 ⌊y⌋₊ with hK
  have hfl : ⌊y⌋₊ ≠ 0 := (Nat.floor_pos.2 hy1).ne'
  have h2K : (2 : ℝ) ^ K ≤ y := by
    have h := Nat.pow_log_le_self 2 hfl
    have h' : ((2 ^ K : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'.trans (Nat.floor_le (by linarith))
  have h2K' : y < (2 : ℝ) ^ (K + 1) := by
    have h := Nat.lt_pow_succ_log_self one_lt_two ⌊y⌋₊
    have h' : ⌊y⌋₊ + 1 ≤ 2 ^ (K + 1) := h
    have h'' : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at h''
    exact (Nat.lt_floor_add_one y).trans_le h''
  -- the depth condition
  have hbK : ((2 : ℝ) ^ (α / 2)) ^ K * √A ≤ √n := by
    have e : ((2 : ℝ) ^ (α / 2)) ^ K = ((2 : ℝ) ^ K) ^ (α / 2) := by
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num),
        mul_comm]
    have hyα : y ^ (α / 2) = √((n : ℝ) / A) := by
      rw [hy, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
      congr 1
      field_simp
    have h1 : ((2 : ℝ) ^ K) ^ (α / 2) ≤ √((n : ℝ) / A) :=
      hyα ▸ Real.rpow_le_rpow (by positivity) h2K (by positivity)
    calc ((2 : ℝ) ^ (α / 2)) ^ K * √A ≤ √((n : ℝ) / A) * √A := by
          rw [e]; exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = √n := by
          rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hA0.ne']
  have hmain := expectedLocalSup_le_of_hasLocalEntropy_of_two_lt h₀ hσ hn ht hs hA hα hent hbK
  -- the two scale bounds
  set q : ℝ := (A / n) ^ (1 / α) with hq
  have hyq : y⁻¹ = q := by
    rw [hy, hq, ← Real.inv_rpow (by positivity), inv_div]
  have hinv : 1 / (2 : ℝ) ^ K ≤ 2 * q := by
    have e : 1 / (2 : ℝ) ^ K = 2 / 2 ^ (K + 1) := by rw [pow_succ]; field_simp
    rw [e, ← hyq, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) h2K'.le
  have hsq : √A / √n ≤ q := by
    have hAn' : A / n ≤ 1 := by rw [div_le_one hn']; exact hAn
    rw [← Real.sqrt_div' A hn'.le, Real.sqrt_eq_rpow, hq]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hAn'
      (by rw [div_le_div_iff₀ hα0 two_pos]; linarith)
  set Q := 9 * √2 * (entropyRatio α / (entropyRatio α - 1)) + 1 with hQ
  have hr1 := one_lt_entropyRatio hα
  have hQ0 : 0 ≤ Q := by
    have : 0 < entropyRatio α - 1 := by linarith
    positivity
  refine hmain.trans ?_
  have t1 : 3 * σ * √A * (t + s) / √n ≤ 3 * σ * q * (t + s) := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 * σ * (t + s))
    calc 3 * σ * √A * (t + s) / √n = 3 * σ * (t + s) * (√A / √n) := by ring
      _ ≤ 3 * σ * (t + s) * q := this
      _ = _ := by ring
  have t2 : Q * σ * s / 2 ^ K ≤ 2 * Q * σ * q * (t + s) := by
    have := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ Q * σ * s)
    have hq0 : 0 ≤ q := by positivity
    have : Q * σ * s * (2 * q) ≤ 2 * Q * σ * q * (t + s) := by
      have := mul_le_mul_of_nonneg_left (by linarith : s ≤ t + s)
        (by positivity : 0 ≤ 2 * Q * σ * q)
      linarith
    calc Q * σ * s / 2 ^ K = Q * σ * s * (1 / 2 ^ K) := by ring
      _ ≤ Q * σ * s * (2 * q) := by gcongr
      _ ≤ _ := this
  have e : entropyRateConst α * σ * q * (t + s) =
      3 * σ * q * (t + s) + 2 * Q * σ * q * (t + s) := by
    rw [entropyRateConst, ← hQ]; ring
  rw [e]
  linarith

/-- **The local Gaussian supremum for `α > 2`** (Lemma 4.7 for `d ≥ 5`, display (45), and
Lemma 4.8 for `d ≥ 5`, display (47), and (49), of Kur, Gao, Guntuboyina and Sen (2024),
pp. 2807–2808, from (46) and (48), with `α = d/2`). If `f₀ ∈ F`, `σ > 0`, `t ≥ 0`, `s > 0`,
`A ≥ 1`, `α > 2` and `HasLocalEntropy F x f₀ t s A α`, then
`G_{f₀}(t, F) ≤ c_α σ (A/n)^{1/α} (t + s)` with `c_α = entropyRateConst α`. (For `A > n` this
is the trivial bound `G(t) ≤ σ t`, since `c_α ≥ 3` and `(A/n)^{1/α} ≥ 1`.)
With `A = C_d (log n)^F`, `s = t + 𝔏` this is the `d ≥ 5` case of (45); with
`A = k (c_d log n)^h`, `s = t` it is the `d ≥ 5` case of (47) (and (49) for `f̃ₖ`). -/
theorem expectedLocalSup_le_rpow_of_hasLocalEntropy (h₀ : f₀ ∈ F) (hσ : 0 < σ) (hn : 0 < n)
    {t s A α : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hA : 1 ≤ A) (hα : 2 < α)
    (hent : HasLocalEntropy F x f₀ t s A α) :
    expectedLocalSup F x f₀ σ t ≤ entropyRateConst α * σ * (A / n) ^ (1 / α) * (t + s) := by
  rcases le_or_gt A n with hAn | hAn
  · exact expectedLocalSup_le_rpow_of_hasLocalEntropy_of_le h₀ hσ hn ht hs hA hα hAn hent
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hq : 1 ≤ (A / n) ^ (1 / α) :=
    Real.one_le_rpow (by rw [le_div_iff₀ hn', one_mul]; exact hAn.le) (by positivity)
  have hc : 3 ≤ entropyRateConst α := by
    have := one_lt_entropyRatio hα
    have : 0 < entropyRatio α - 1 := by linarith
    have : 0 ≤ 9 * √2 * (entropyRatio α / (entropyRatio α - 1)) := by positivity
    unfold entropyRateConst
    linarith
  have h2 : 1 ≤ entropyRateConst α * (A / n) ^ (1 / α) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ σ * (t + s))
  calc expectedLocalSup F x f₀ σ t ≤ (∫ ξ, noiseNorm ξ ∂noiseLaw n σ) * t :=
        expectedLocalSup_le_mul h₀ ht
    _ ≤ σ * t := mul_le_mul_of_nonneg_right (integral_noiseNorm_le hσ) ht
    _ ≤ σ * (t + s) := by nlinarith
    _ ≤ entropyRateConst α * σ * (A / n) ^ (1 / α) * (t + s) := by nlinarith

end Chaining

/-! ### Risk bounds -/

section Risk

variable {𝒳 : Type*} {n : ℕ} {F : Set (𝒳 → ℝ)} {x : Fin n → 𝒳} {f₀ : 𝒳 → ℝ} {σ : ℝ}
  {est : (Fin n → ℝ) → 𝒳 → ℝ}

private theorem mem_of_starConvex_of_isLSE (hstar : StarConvex ℝ f₀ F)
    (hlse : ∀ Y, IsLSE F x Y (est Y)) : f₀ ∈ F := by
  simpa using hstar (hlse 0).1 zero_le_one le_rfl (add_zero (1 : ℝ))

private theorem sq_four_mul_add_le {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) :
    (4 * M + 2 * √(M * L)) ^ 2 ≤ 32 * M ^ 2 + 8 * M * L := by
  have hsq : √(M * L) ^ 2 = M * L := Real.sq_sqrt (mul_nonneg hM hL)
  nlinarith [sq_nonneg (4 * M - 2 * √(M * L))]

/-- **Risk bound for `α > 2`** (conditional non-asymptotic forms of the `d ≥ 5` cases of
Theorem 3.3, display (21), and
Theorem 3.5, display (23), of Kur, Gao, Guntuboyina and Sen (2024), pp. 2800–2801, from the
entropy bounds (46) and (48) via Lemmas 4.7–4.8 and Theorem 4.1). Let `F` be star-shaped about
`f₀`, `est` any least squares selection over `F`, `σ > 0`, `n > 0`, `A ≥ 1`, `α > 2`,
`L ≥ 0`, and suppose `HasLocalEntropy F x f₀ t (t + L) A α` for every `t > 0`. Then, with
`M = 2 c_α σ (A/n)^{1/α}` (`c_α = entropyRateConst α`),
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M² + 8 M L + 16 π² σ²/n`.

For the convex LSE on a grid in a polytope with `F` slabs, (46) is this hypothesis with
`α = d/2`, `A = C_d (log n)^F` and `L = 𝔏 ≥ inf_{g affine} ℓ_{Pₙ}(f₀, g)`; then
`8 M L ≍ σ 𝔏 ((log n)^F/n)^{2/d}` is the `d ≥ 5` rate of (21). (48) is the case `L = 0`,
`A = k (c_d log n)^h`, giving, for bounded `h`, `32 M² ≍ σ² (k (log n)^h/n)^{4/d}`, the
`d ≥ 5` rate of (23). The paper's constants are unspecified; here they are explicit, and the
bound holds for every `n ≥ 1`; the bookkeeping into (21) and (23) with the thresholds
`N_{d,σ/𝔏}` is not carried out. -/
theorem fixedDesignRisk_le_of_hasLocalEntropy_of_two_lt (hstar : StarConvex ℝ f₀ F)
    (hlse : ∀ Y, IsLSE F x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {A α L : ℝ} (hA : 1 ≤ A)
    (hα : 2 < α) (hL : 0 ≤ L)
    (hent : ∀ t, 0 < t → HasLocalEntropy F x f₀ t (t + L) A α) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (2 * entropyRateConst α * σ * (A / n) ^ (1 / α)) ^ 2 +
        8 * (2 * entropyRateConst α * σ * (A / n) ^ (1 / α)) * L + 16 * π ^ 2 * σ ^ 2 / n) := by
  have h₀ := mem_of_starConvex_of_isLSE hstar hlse
  set M := 2 * entropyRateConst α * σ * (A / n) ^ (1 / α) with hM
  have hc := entropyRateConst_pos hα
  have hM0 : 0 ≤ M := by positivity
  have hG : ∀ t, 0 < t → expectedLocalSup F x f₀ σ t ≤ M * (t + L) := by
    intro t ht
    refine (expectedLocalSup_le_rpow_of_hasLocalEntropy h₀ hσ hn ht.le (by linarith) hA hα
      (hent t ht)).trans ?_
    have hq : 0 ≤ entropyRateConst α * σ * (A / n) ^ (1 / α) := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : t + (t + L) ≤ 2 * (t + L)) hq
    rw [hM]
    linarith
  refine (fixedDesignRisk_le_of_le_mul_add hstar hlse hσ hn hM0 hL hG).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have := sq_four_mul_add_le hM0 hL
  linarith

/-- **Risk bound for `α = 2`** (conditional non-asymptotic forms of the `d = 4` cases of
Theorem 3.3, display (21), and Theorem 3.5,
display (23), of Kur, Gao, Guntuboyina and Sen (2024), pp. 2800–2801). Let `F` be star-shaped
about `f₀`, `est` any least squares selection over `F`, `σ > 0`, `n > 0`, `A ≥ 1`, `L ≥ 0`, and
suppose `HasLocalEntropy F x f₀ t (t + L) A 2` for every `t > 0`. Then, with
`M = σ (6√A + 9√(2A) (⌊log₂ n⌋ + 1) + 1)/√n`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M² + 8 M L + 16 π² σ²/n`.

With `A = C_4 (log n)^F` and `L = 𝔏`, `8 M L ≍ σ 𝔏 (log n)^{1 + F/2}/√n`, the `d = 4` rate of
(21); with `L = 0` and `A = k (c_4 log n)^h` (`h` bounded), `32 M² ≍ σ² k (log n)^{h + 2}/n`,
the `d = 4`
rate of (23). The chain has depth `⌊log₂ n⌋ + 1`, so that its last scale is below `s/√n`. -/
theorem fixedDesignRisk_le_of_hasLocalEntropy_two (hstar : StarConvex ℝ f₀ F)
    (hlse : ∀ Y, IsLSE F x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {A L : ℝ} (hA : 1 ≤ A)
    (hL : 0 ≤ L) (hent : ∀ t, 0 < t → HasLocalEntropy F x f₀ t (t + L) A 2) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (σ * (6 * √A + 9 * √(2 * A) * (Nat.log 2 n + 1) + 1) / √n) ^ 2 +
        8 * (σ * (6 * √A + 9 * √(2 * A) * (Nat.log 2 n + 1) + 1) / √n) * L +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have h₀ := mem_of_starConvex_of_isLSE hstar hlse
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  set K := Nat.log 2 n + 1 with hK
  set M := σ * (6 * √A + 9 * √(2 * A) * (Nat.log 2 n + 1) + 1) / √n with hM
  have hM0 : 0 ≤ M := by positivity
  have hKn : 1 / (2 : ℝ) ^ K ≤ 1 / √n := by
    have h := Nat.lt_pow_succ_log_self one_lt_two n
    have h' : (n : ℝ) < 2 ^ K := by exact_mod_cast h
    have hsq : √(n : ℝ) ≤ n := by
      rw [Real.sqrt_le_left]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      · exact hn'.le
    exact one_div_le_one_div_of_le hsn (hsq.trans h'.le)
  have hG : ∀ t, 0 < t → expectedLocalSup F x f₀ σ t ≤ M * (t + L) := by
    intro t ht
    have hs : 0 < t + L := by linarith
    have h := expectedLocalSup_le_of_hasLocalEntropy h₀ hσ hn ht.le hs hA (by norm_num)
      (hent t ht) K
    rw [entropyRatio_two] at h
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    refine h.trans ?_
    have hKc : ((K : ℕ) : ℝ) = (Nat.log 2 n : ℝ) + 1 := by rw [hK]; push_cast; ring
    rw [hKc]
    have e1 : σ * ((t + L) / 2 ^ K) ≤ σ * (t + L) / √n := by
      have := mul_le_mul_of_nonneg_left hKn (by positivity : 0 ≤ σ * (t + L))
      calc σ * ((t + L) / 2 ^ K) = σ * (t + L) * (1 / 2 ^ K) := by ring
        _ ≤ σ * (t + L) * (1 / √n) := this
        _ = _ := by ring
    have e2 : 3 * √A * (t + (t + L)) ≤ 6 * √A * (t + L) := by
      have := Real.sqrt_nonneg A
      nlinarith
    have e3 : σ / √n * (3 * √A * (t + (t + L)) + 9 * (t + L) * √(2 * A) *
        ((Nat.log 2 n : ℝ) + 1)) ≤ σ / √n * (6 * √A * (t + L) + 9 * (t + L) * √(2 * A) *
        ((Nat.log 2 n : ℝ) + 1)) := by gcongr
    have e4 : M * (t + L) = σ / √n * (6 * √A * (t + L) + 9 * (t + L) * √(2 * A) *
        ((Nat.log 2 n : ℝ) + 1)) + σ * (t + L) / √n := by
      rw [hM]; field_simp
    linarith
  refine (fixedDesignRisk_le_of_le_mul_add hstar hlse hσ hn hM0 hL hG).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have := sq_four_mul_add_le hM0 hL
  linarith

/-- The constant `c'_α = 6 + 9√2 r/(1 − r)`, `r = 2^{α/2}/2 < 1`, of the `α < 2` bound
`G(t) ≤ c'_α σ √(A/n) t^{1 − α/2} (t + L)^{α/2}`. -/
noncomputable def entropyRateConstOfLtTwo (α : ℝ) : ℝ :=
  6 + 9 * √2 * (entropyRatio α / (1 - entropyRatio α))

theorem entropyRateConstOfLtTwo_pos {α : ℝ} (hα : α < 2) : 0 < entropyRateConstOfLtTwo α := by
  have := entropyRatio_lt_one hα
  have := entropyRatio_nonneg α
  have : 0 < 1 - entropyRatio α := by linarith
  unfold entropyRateConstOfLtTwo
  positivity

/-- **Risk bound for `α < 2`** (conditional non-asymptotic forms of the `d ≤ 3` cases of
Theorem 3.3, display (21), and
Theorem 3.5, display (23), of Kur, Gao, Guntuboyina and Sen (2024), pp. 2800–2801, via the
`d ≤ 3` cases of Lemmas 4.7–4.8, displays (45) and (47)). Let `F` be convex with `f₀ ∈ F`,
`est` any least squares selection over `F`, `σ > 0`, `n > 0`, `A ≥ 1`, `0 ≤ α < 2`, `L ≥ 0`,
and suppose `HasLocalEntropy F x f₀ t (t + L) A α` for every `t > 0`. Then, with
`c = c'_α σ √A/√n` (`c'_α = entropyRateConstOfLtTwo α`),
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 64 c² + (8 c L^{α/2})^{4/(2+α)} + 16 π² σ²/n`.

The proof chains from the scale `t` (the radius of the local set) with infinitely many levels:
`G(t) ≤ c t^{1 − α/2} (t + L)^{α/2} ≤ c (t + L^{α/2} t^{1 − α/2})`, which is (45) for `d ≤ 3`
(`α = d/2`, `A = C_d (log n)^F`, `L = 𝔏`), and then applies (28) at one radius. With these
values the middle term is `≍ 𝔏^{2d/(d+4)} (σ² (log n)^F/n)^{4/(d+4)}`, the `d ≤ 3` rate of
(21); with `L = 0` and `A = k (c_d log n)^h` (`h` bounded) the bound is
`≍ σ² k (log n)^h/n`, the `d ≤ 3` rate of (23). These are non-asymptotic analogues with
explicit constants; the bookkeeping into (21) and (23) with the thresholds `N_{d,σ/𝔏}` is not
carried out. -/
theorem fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (hF : Convex ℝ F) (h₀ : f₀ ∈ F)
    (hlse : ∀ Y, IsLSE F x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {A α L : ℝ} (hA : 1 ≤ A)
    (hα0 : 0 ≤ α) (hα : α < 2) (hL : 0 ≤ L)
    (hent : ∀ t, 0 < t → HasLocalEntropy F x f₀ t (t + L) A α) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (64 * (entropyRateConstOfLtTwo α * σ * √A / √n) ^ 2 +
        (8 * (entropyRateConstOfLtTwo α * σ * √A / √n) * L ^ (α / 2)) ^ (4 / (2 + α)) +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  set r := entropyRatio α with hr
  have hr1 : r < 1 := entropyRatio_lt_one hα
  have hr0 : 0 ≤ r := entropyRatio_nonneg α
  have h1r : 0 < 1 - r := by linarith
  set c₃ := entropyRateConstOfLtTwo α with hc₃
  have hc₃0 : 0 < c₃ := entropyRateConstOfLtTwo_pos hα
  set c := c₃ * σ * √A / √n with hc
  have hA0 : 0 < A := by linarith
  have hc0 : 0 < c := by
    have : 0 < √A := Real.sqrt_pos.2 hA0
    positivity
  have hp0 : 0 ≤ α / 2 := by positivity
  have hp1 : α / 2 ≤ 1 := by linarith
  -- step 1: the bound on `G(t)`
  have hG1 : ∀ t, 0 < t →
      expectedLocalSup F x f₀ σ t ≤ c * (t + L ^ (α / 2) * t ^ (1 - α / 2)) := by
    intro t ht
    set y := (t + L) / t with hy
    have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ ht]; linarith
    set A' := A * y ^ α with hA'
    have hA'1 : 1 ≤ A' := by
      have : 1 ≤ y ^ α := Real.one_le_rpow hy1 hα0
      nlinarith
    have hent' : HasLocalEntropy F x f₀ t t A' α := (hent t ht).rescale ht (by linarith)
    have hgeom : ∀ K : ℕ, ∑ k ∈ Finset.range K, r ^ (k + 1) ≤ r / (1 - r) := by
      intro K
      have e : ∑ k ∈ Finset.range K, r ^ (k + 1) = r * ∑ k ∈ Finset.range K, r ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => pow_succ' r k
      have e2 : ∑ k ∈ Finset.range K, r ^ k = (1 - r ^ K) / (1 - r) := by
        rw [geom_sum_eq hr1.ne K, div_eq_div_iff (by linarith) h1r.ne']
        ring
      rw [e, e2, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ h1r.le
      have : 0 ≤ r ^ K := pow_nonneg hr0 K
      nlinarith
    set X := c₃ * σ * √A' * t / √n with hX
    have hK : ∀ K : ℕ, expectedLocalSup F x f₀ σ t ≤ X + σ * t * (1 / 2) ^ K := by
      intro K
      refine (expectedLocalSup_le_of_hasLocalEntropy h₀ hσ hn ht.le ht hA'1 hα0 hent' K).trans
        ?_
      rw [← hr]
      have hs2 : √(2 * A') = √2 * √A' := Real.sqrt_mul (by norm_num) A'
      have e1 : σ / √n * (3 * √A' * (t + t) + 9 * t * √(2 * A') * (r / (1 - r))) = X := by
        rw [hX, hc₃, entropyRateConstOfLtTwo, ← hr, hs2]
        field_simp
        ring
      have e2 : σ * (t / 2 ^ K) = σ * t * (1 / 2) ^ K := by rw [one_div_pow]; ring
      have h3 : σ / √n * (3 * √A' * (t + t) + 9 * t * √(2 * A') *
          ∑ k ∈ Finset.range K, r ^ (k + 1)) ≤
          σ / √n * (3 * √A' * (t + t) + 9 * t * √(2 * A') * (r / (1 - r))) := by
        gcongr
        exact hgeom K
      rw [e2]
      linarith
    have hT : Tendsto (fun K : ℕ => X + σ * t * (1 / 2) ^ K) atTop (𝓝 (X + σ * t * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    have hGX : expectedLocalSup F x f₀ σ t ≤ X := by
      have := ge_of_tendsto' hT hK
      simpa using this
    refine hGX.trans ?_
    -- `√A' t = √A (t + L)^{α/2} t^{1 − α/2} ≤ √A (t + L^{α/2} t^{1 − α/2})`
    have hsA' : √A' = √A * y ^ (α / 2) := by
      rw [hA', Real.sqrt_mul hA0.le, Real.sqrt_eq_rpow (y ^ α), ← Real.rpow_mul (by positivity)]
      congr 2
      ring
    have hyt : y ^ (α / 2) * t = (t + L) ^ (α / 2) * t ^ (1 - α / 2) := by
      rw [hy, Real.div_rpow (by linarith) ht.le, Real.rpow_sub ht, Real.rpow_one]
      have : 0 < t ^ (α / 2) := Real.rpow_pos_of_pos ht _
      field_simp
    have hadd : (t + L) ^ (α / 2) ≤ t ^ (α / 2) + L ^ (α / 2) :=
      Real.rpow_add_le_add_rpow ht.le hL hp0 hp1
    have htt : t ^ (α / 2) * t ^ (1 - α / 2) = t := by
      rw [← Real.rpow_add ht]
      simp
    have hX' : X = c * (y ^ (α / 2) * t) := by
      rw [hX, hc, hsA']
      ring
    rw [hX', hyt]
    have hpos : 0 ≤ t ^ (1 - α / 2) := by positivity
    have := mul_le_mul_of_nonneg_right hadd hpos
    have e : (t ^ (α / 2) + L ^ (α / 2)) * t ^ (1 - α / 2) =
        t + L ^ (α / 2) * t ^ (1 - α / 2) := by rw [add_mul, htt]
    rw [e] at this
    exact mul_le_mul_of_nonneg_left this hc0.le
  -- step 2: the radius
  set w := 8 * c * L ^ (α / 2) with hw
  have hw0 : 0 ≤ w := by positivity
  set τ := max (8 * c) (w ^ (2 / (2 + α))) with hτ
  have hτ0 : 0 < τ := lt_max_of_lt_left (by positivity)
  have hτ1 : 8 * c ≤ τ := le_max_left _ _
  have hτ2 : w ^ (2 / (2 + α)) ≤ τ := le_max_right _ _
  have hwτ : w ≤ τ ^ ((2 + α) / 2) := by
    have h := Real.rpow_le_rpow (by positivity) hτ2 (by positivity : 0 ≤ (2 + α) / 2)
    rwa [← Real.rpow_mul hw0, show 2 / (2 + α) * ((2 + α) / 2) = 1 by field_simp,
      Real.rpow_one] at h
  have hGτ : expectedLocalSup F x f₀ σ τ ≤ τ ^ 2 / 4 := by
    refine (hG1 τ hτ0).trans ?_
    have hτsq : τ ^ ((2 + α) / 2) * τ ^ (1 - α / 2) = τ ^ 2 := by
      rw [← Real.rpow_add hτ0, show (2 + α) / 2 + (1 - α / 2) = ((2 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    have hp : 0 ≤ τ ^ (1 - α / 2) := by positivity
    have h2 : c * (L ^ (α / 2) * τ ^ (1 - α / 2)) ≤ τ ^ 2 / 8 := by
      have := mul_le_mul_of_nonneg_right hwτ hp
      rw [hτsq, hw] at this
      nlinarith
    have h1 : c * τ ≤ τ ^ 2 / 8 := by nlinarith
    nlinarith
  refine (fixedDesignRisk_le_of_le hF h₀ hlse hσ hn hτ0 hGτ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsq : τ ^ 2 ≤ (8 * c) ^ 2 + (w ^ (2 / (2 + α))) ^ 2 := by
    rcases max_cases (8 * c) (w ^ (2 / (2 + α))) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hτ, h]; nlinarith [sq_nonneg (w ^ (2 / (2 + α)))]
    · rw [hτ, h]; nlinarith [sq_nonneg (8 * c)]
  have e : (w ^ (2 / (2 + α))) ^ 2 = w ^ (4 / (2 + α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw0]
    congr 1
    push_cast
    ring
  rw [e] at hsq
  nlinarith

/-- **Conditional non-asymptotic form of the lower bound of Theorem 3.6** (Kur, Gao, Guntuboyina
and Sen (2024), p. 2802, display
(25); Supplement, Section C.4, pp. 26–27), from the entropy bound (48) and the lower bound (50).
Let `f₀ ∈ F` (no convexity is needed), `est` any least squares selection over `F`, `σ > 0`,
`n > 0`, `A ≥ 1`, `α > 2`, and suppose `HasLocalEntropy F x f₀ t t A α` for every `t > 0`
and `G_{f₀}(t, F) ≥ b t` for `0 < t ≤ t₁` (`b, t₁ > 0`). Then, with `B = min(t₁, b)` and
`M = 2 c_α σ (A/n)^{1/α}`,
`E ℓ²_{Pₙ}(f̂, f₀) ≥ (B²/(8M))² (1 − 4 exp(−n B²/(32 π² σ²)))`.

In the paper, `f₀ = f̃ₖ` (Lemma 3.2) lies in `𝔆_{m, d+1}(Ω)` with `m ≤ C_d k`, so (48) holds
with `α = d/2` and `A = C_d k (c_d log n)^{d+1}`, and Lemma 4.9 gives
`b = c_d σ (k/n)^{2/d}` and `t₁ = c_d k^{−2/d}`; then `B = b` exactly when `b ≤ t₁`, i.e.
`k ≤ √n σ^{−d/4}` (up to the constants), the first constraint of (24) (p. 2802:
`1 ≤ k ≤ min(√n σ^{−d/4}, c_d n)`; the second is the range of Lemma 4.9). Then
`B²/(8M) ≍ σ (k/n)^{2/d} (log n)^{−2(d+1)/d}`, and the conclusion is (25) once
`n B²/σ² → ∞`. The paper's Theorem 4.1 is replaced by the
pathwise argument of `ofReal_le_fixedDesignRisk_of_linear`. -/
theorem ofReal_le_fixedDesignRisk_of_hasLocalEntropy (h₀ : f₀ ∈ F)
    (hlse : ∀ Y, IsLSE F x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {A α b t₁ : ℝ} (hA : 1 ≤ A)
    (hα : 2 < α) (hent : ∀ t, 0 < t → HasLocalEntropy F x f₀ t t A α)
    (hb : 0 < b) (ht₁ : 0 < t₁)
    (hlow : ∀ t, 0 < t → t ≤ t₁ → b * t ≤ expectedLocalSup F x f₀ σ t) :
    ENNReal.ofReal
        ((min t₁ b ^ 2 / (8 * (2 * entropyRateConst α * σ * (A / n) ^ (1 / α)))) ^ 2 *
          (1 - 4 * Real.exp (-(n * min t₁ b ^ 2 / (32 * π ^ 2 * σ ^ 2)))))
      ≤ fixedDesignRisk x σ est f₀ := by
  set B := min t₁ b with hBdef
  have hB : 0 < B := lt_min ht₁ hb
  refine ofReal_le_fixedDesignRisk_of_linear h₀ hlse hσ hn hB ?_ ?_
  · have h1 := hlow B hB (min_le_left _ _)
    have h2 : B * B ≤ b * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
    linarith
  · intro t ht _
    rcases eq_or_lt_of_le ht with h | ht'
    · rw [← h, expectedLocalSup_zero h₀, mul_zero]
    · refine (expectedLocalSup_le_rpow_of_hasLocalEntropy h₀ hσ hn ht'.le ht' hA hα
        (hent t ht')).trans_eq ?_
      ring

end Risk

/-! ### The convex least squares estimator -/

section Convex

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : Fin n → EuclideanSpace ℝ (Fin d)}
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {σ : ℝ}
  {est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}

private theorem two_lt_half {d : ℕ} (hd : 5 ≤ d) : 2 < (d / 2 : ℝ) := by
  have : (5 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

private theorem one_div_half_eq {d : ℕ} (hd : 5 ≤ d) : (1 : ℝ) / (d / 2) = 2 / d := by
  have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  field_simp

/-- **Conditional non-asymptotic form of Theorem 3.3 (`d ≥ 5`), given (46)** (Kur, Gao, Guntuboyina
and Sen
(2024), p. 2800, display (21), and (46), p. 2807). For `d ≥ 5`, any design `x`, any convex
`f₀` on `Ω`, any least squares selection over `C(Ω)`, `σ > 0`, `n > 0`, `𝔏 ≥ 0`, and a
constant `A ≥ 1` such that the local entropy bound (46)
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A ((t + 𝔏)/ε)^{d/2}` holds for all
`t > 0` and `0 < ε ≤ t + 𝔏`: with `M = 2 c_{d/2} σ (A/n)^{2/d}`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 M² + 8 M 𝔏 + 16 π² σ²/n`.
In the paper `A = C_d (log n)^F` for a grid design in a polytope with `F` slabs and
`𝔏 ≥ inf_{g affine} ℓ_{Pₙ}(f₀, g)`, and (46) is proved from Theorem 4.11 (Supplement,
Section C.6); here (46) is a hypothesis. -/
theorem fixedDesignRisk_convexClass_le_of_localEntropy_add (hd : 5 ≤ d) (hf₀ : f₀ ∈ convexClass Ω)
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {A 𝔏 : ℝ}
    (hA : 1 ≤ A) (h𝔏 : 0 ≤ 𝔏)
    (h46 : ∀ t, 0 < t → HasLocalEntropy (convexClass Ω) x f₀ t (t + 𝔏) A (d / 2)) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (2 * entropyRateConst (d / 2) * σ * (A / n) ^ (2 / d : ℝ)) ^ 2 +
        8 * (2 * entropyRateConst (d / 2) * σ * (A / n) ^ (2 / d : ℝ)) * 𝔏 +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have h := fixedDesignRisk_le_of_hasLocalEntropy_of_two_lt
    ((convex_convexClass Ω).starConvex hf₀) hlse hσ hn hA (two_lt_half hd) h𝔏 h46
  rwa [one_div_half_eq hd] at h

/-- **Conditional non-asymptotic form of Theorem 3.5 (`d ≥ 5`), given (48)** (Kur, Gao, Guntuboyina
and Sen
(2024), p. 2801, display (23), and (48), p. 2807): the case `𝔏 = 0` of
`fixedDesignRisk_convexClass_le_of_localEntropy_add`. Under (48),
`log N(ε, {g ∈ C(Ω) : ℓ_{Pₙ}(g, f₀) ≤ t}, ℓ_{Pₙ}) ≤ A (t/ε)^{d/2}` with `A ≥ 1`,
`E ℓ²_{Pₙ}(f̂, f₀) ≤ 32 (2 c_{d/2} σ (A/n)^{2/d})² + 16 π² σ²/n`; in the paper
`A = k (c_d log n)^h` for `f₀ ∈ 𝔆_{k,h}(Ω)`, giving, for bounded `h`,
`σ² (k (log n)^h/n)^{4/d}`. -/
theorem fixedDesignRisk_convexClass_le_of_localEntropy (hd : 5 ≤ d) (hf₀ : f₀ ∈ convexClass Ω)
    (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ) (hn : 0 < n) {A : ℝ}
    (hA : 1 ≤ A)
    (h48 : ∀ t, 0 < t → HasLocalEntropy (convexClass Ω) x f₀ t t A (d / 2)) :
    fixedDesignRisk x σ est f₀ ≤ ENNReal.ofReal
      (32 * (2 * entropyRateConst (d / 2) * σ * (A / n) ^ (2 / d : ℝ)) ^ 2 +
        16 * π ^ 2 * σ ^ 2 / n) := by
  have h := fixedDesignRisk_convexClass_le_of_localEntropy_add (𝔏 := 0) hd hf₀ hlse hσ hn hA
    le_rfl (fun t ht => by simpa using h48 t ht)
  simpa using h

/-- **Conditional non-asymptotic form of Theorem 3.6 (`d ≥ 5`), given (48) and (50)** (Kur, Gao,
Guntuboyina and Sen (2024), p. 2802, display
(25)): for `d ≥ 5`, any design, any `f₀ ∈ C(Ω)` satisfying the entropy bound (48) with
`A ≥ 1` and the lower bound (50), `G_{f₀}(t, C(Ω)) ≥ b t` on `(0, t₁]`, every least
squares selection over `C(Ω)` has
`E ℓ²_{Pₙ}(f̂, f₀) ≥ (B²/(8M))² (1 − 4 exp(−n B²/(32 π² σ²)))`, `B = min(t₁, b)`,
`M = 2 c_{d/2} σ (A/n)^{2/d}`. See `ofReal_le_fixedDesignRisk_of_hasLocalEntropy` for the
paper's values of `A`, `b` and `t₁` at `f₀ = f̃ₖ`, which are not derived here. -/
theorem ofReal_le_fixedDesignRisk_convexClass_of_localEntropy (hd : 5 ≤ d)
    (hf₀ : f₀ ∈ convexClass Ω) (hlse : ∀ Y, IsLSE (convexClass Ω) x Y (est Y)) (hσ : 0 < σ)
    (hn : 0 < n) {A b t₁ : ℝ} (hA : 1 ≤ A)
    (h48 : ∀ t, 0 < t → HasLocalEntropy (convexClass Ω) x f₀ t t A (d / 2))
    (hb : 0 < b) (ht₁ : 0 < t₁)
    (h50 : ∀ t, 0 < t → t ≤ t₁ → b * t ≤ expectedLocalSup (convexClass Ω) x f₀ σ t) :
    ENNReal.ofReal
        ((min t₁ b ^ 2 / (8 * (2 * entropyRateConst (d / 2) * σ * (A / n) ^ (2 / d : ℝ)))) ^ 2
          * (1 - 4 * Real.exp (-(n * min t₁ b ^ 2 / (32 * π ^ 2 * σ ^ 2)))))
      ≤ fixedDesignRisk x σ est f₀ := by
  have h := ofReal_le_fixedDesignRisk_of_hasLocalEntropy hf₀ hlse hσ hn hA (two_lt_half hd)
    h48 hb ht₁ h50
  rwa [one_div_half_eq hd] at h

end Convex

/-! ### Non-vacuity -/

section Examples

private theorem empNorm_id_fin_one (g c : Fin 1 → ℝ) :
    empNorm (id : Fin 1 → Fin 1) g c = |g 0 - c 0| := by
  simp [empNorm, empSq, Real.sqrt_sq_eq_abs]

/-- **A class with the local entropy property**: on one design point, the saturated class
`ℝ^{Fin 1}` satisfies `HasLocalEntropy univ id f₀ t s 1 α` for all `0 < t ≤ s` and `α ≥ 1`
(the interval `[f₀ − t, f₀ + t]` is covered by `⌈t/ε⌉` intervals of radius `ε`, and
`log ⌈t/ε⌉ ≤ t/ε ≤ (s/ε)^α`). -/
theorem hasLocalEntropy_univ_fin_one (f₀ : Fin 1 → ℝ) {t s α : ℝ} (ht : 0 < t) (hts : t ≤ s)
    (hα : 1 ≤ α) : HasLocalEntropy (univ : Set (Fin 1 → ℝ)) id f₀ t s 1 α := by
  intro ε hε hεs
  set m := ⌈t / ε⌉₊ with hm
  have htε : 0 < t / ε := div_pos ht hε
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 htε).ne'
  have hmle : t / ε ≤ m := Nat.le_ceil _
  have hmlt : (m : ℝ) < t / ε + 1 := Nat.ceil_lt_add_one htε.le
  set ctr : ℕ → Fin 1 → ℝ := fun j _ => f₀ 0 - t + (2 * j + 1) * ε with hctr
  refine ⟨(Finset.range m).image ctr, fun g _ hg => ?_, ?_⟩
  · rw [empNorm_id_fin_one] at hg
    set u := g 0 - f₀ 0 + t with hu
    have hu0 : 0 ≤ u := by have := (abs_le.1 hg).1; linarith
    have hu2 : u ≤ 2 * t := by have := (abs_le.1 hg).2; linarith
    set j := min ⌊u / (2 * ε)⌋₊ (m - 1) with hj
    refine ⟨ctr j, Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)), ?_⟩
    rw [empNorm_id_fin_one]
    have hlo : 2 * j * ε ≤ u := by
      have h1 : (j : ℝ) ≤ ⌊u / (2 * ε)⌋₊ := by exact_mod_cast min_le_left _ _
      have h2 : (⌊u / (2 * ε)⌋₊ : ℝ) ≤ u / (2 * ε) := Nat.floor_le (by positivity)
      have h3 := h1.trans h2
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
    have hhi : u ≤ (2 * j + 2) * ε := by
      rcases le_total ⌊u / (2 * ε)⌋₊ (m - 1) with h | h
      · have hj' : j = ⌊u / (2 * ε)⌋₊ := min_eq_left h
        have h4 : u / (2 * ε) < ⌊u / (2 * ε)⌋₊ + 1 := Nat.lt_floor_add_one _
        rw [← hj', div_lt_iff₀ (by positivity)] at h4
        linarith
      · have hj' : j = m - 1 := min_eq_right h
        have hjc : (j : ℝ) = m - 1 := by rw [hj', Nat.cast_sub hm1, Nat.cast_one]
        have : t ≤ m * ε := by rw [div_le_iff₀ hε] at hmle; exact hmle
        rw [hjc]
        linarith
    simp only [hctr]
    rw [abs_le]
    constructor <;> linarith
  · have hcard : ((Finset.range m).image ctr).card ≤ m :=
      (Finset.card_image_le).trans (by simp)
    have hlogm : Real.log m ≤ t / ε := by
      have := Real.log_le_sub_one_of_pos (by exact_mod_cast hm1 : (0 : ℝ) < m)
      linarith
    have hlog : Real.log ((Finset.range m).image ctr).card ≤ Real.log m := by
      rcases Nat.eq_zero_or_pos ((Finset.range m).image ctr).card with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg m
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard)
    have hsε : 1 ≤ s / ε := by rw [le_div_iff₀ hε, one_mul]; exact hεs
    have hpow : s / ε ≤ (s / ε) ^ α := by
      calc s / ε = (s / ε) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (s / ε) ^ α := Real.rpow_le_rpow_of_exponent_le hsε hα
    have hts' : t / ε ≤ s / ε := div_le_div_of_nonneg_right hts hε.le
    rw [one_mul]
    linarith

/-- **Non-vacuity of the risk bounds for `α > 2`, `α = 2` and `α < 2`**
(`fixedDesignRisk_le_of_hasLocalEntropy_of_two_lt`, `fixedDesignRisk_le_of_hasLocalEntropy_two`,
`fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two`): for the saturated class on one design point
with `σ = 1`, `A = 1`, `L = 0` and `α = 3`, `2` and `1`, all hypotheses hold
(`hasLocalEntropy_univ_fin_one`), and each conclusion is a finite bound on the risk of the
least squares estimator `f̂ = Y`. -/
example : fixedDesignRisk (id : Fin 1 → Fin 1) 1 (fun Y => Y) 0 < ⊤ := by
  have h3 := fixedDesignRisk_le_of_hasLocalEntropy_of_two_lt (est := fun Y => Y) (A := 1)
    (α := 3) (L := 0) (convex_univ.starConvex (mem_univ (0 : Fin 1 → ℝ)))
    (fun Y => isLSE_univ_id Y) one_pos one_pos le_rfl (by norm_num) le_rfl
    fun t ht => hasLocalEntropy_univ_fin_one 0 ht (by linarith) (by norm_num)
  have h2 := fixedDesignRisk_le_of_hasLocalEntropy_two (est := fun Y => Y) (A := 1) (L := 0)
    (convex_univ.starConvex (mem_univ (0 : Fin 1 → ℝ))) (fun Y => isLSE_univ_id Y) one_pos
    one_pos le_rfl le_rfl
    fun t ht => hasLocalEntropy_univ_fin_one 0 ht (by linarith) (by norm_num)
  have h1 := fixedDesignRisk_le_of_hasLocalEntropy_of_lt_two (est := fun Y => Y) (A := 1)
    (α := 1) (L := 0) convex_univ (mem_univ _) (fun Y => isLSE_univ_id Y) one_pos one_pos
    le_rfl zero_le_one (by norm_num) le_rfl
    fun t ht => hasLocalEntropy_univ_fin_one 0 ht (by linarith) le_rfl
  exact lt_of_le_of_lt h1 ENNReal.ofReal_lt_top

/-- **The hypotheses of the lower bound** (`ofReal_le_fixedDesignRisk_of_hasLocalEntropy`) hold
in the one-point saturated model with `σ = 1`, `A = 1`, `α = 3`, `b = √(2/π)` and `t₁ = 1`
(`mul_le_expectedLocalSup_univ`). For this one-dimensional class the conclusion is vacuous
(`n B²/σ² ≤ 2/π`, so `1 − 4 exp(−n B²/(32π²σ²)) < 0`): a positive lower bound needs a class
with `G(t) ≥ b t` and `n b²/σ² ≫ 1`, as for `f̃ₖ` in Lemma 4.9 of the paper. The vacuity is
due to the dimension of the class, not to the size of `A`, which is unrestricted. Positive
examples (the saturated class on `n = 2000` points, and the convex class on an orthonormal
design with `n = 8000`) are in `ConvexRegression/LowerBound.lean`. -/
example : (∀ t, 0 < t → HasLocalEntropy (univ : Set (Fin 1 → ℝ)) id 0 t t 1 3) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → √(2 / π) * t ≤ expectedLocalSup univ id (0 : Fin 1 → ℝ) 1 t :=
  ⟨fun t ht => hasLocalEntropy_univ_fin_one 0 ht le_rfl (by norm_num), fun t ht _ => by
    have h := mul_le_expectedLocalSup_univ (n := 1) one_pos zero_le_one ht.le
    linarith⟩

end Examples

end EmpiricalProcess.ConvexRegression
