/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLVariance

/-!
# Double/debiased machine learning: the `O_P(ρ_N)` remainder of Theorem 3.1

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

This file proves the rate form of Theorem 3.1 (p. C26, displays (3.10)–(3.11)) for a scalar
parameter and a linear score, for the DML2 estimator (Definition 3.2, p. C23) and the DML1
estimator (Definition 3.1, p. C23): along an arbitrary sequence of laws,
`√N σ⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) = O_P(ρ_N)` with
`ρ_N = N^{-1/2} + r_N + r′_N + b_N + √N ε_N`, where `r_N` bounds the Jacobian error and
`r′_N` the `L²` score error on the realization set (Assumption 3.2(c)), `b_N` bounds the
scaled bias `√n |Pₙ ψ(·; θ₀, η)|` (the paper's `√N (λ_N + λ′_N)`), and `ε_N` is the
optimization error of (3.2) / (3.5). The setting (folds, `CrossFitSample`,
`LinearScoreAssumptions`) is that of the scalar Theorem 3.1 in `o_P(1)` form.

## Main statements

* `IsBigOInProbability μ X r`: `Xₙ = O_P(rₙ)`, i.e. for every `δ > 0` there is `M` with
  `Pr(|Xₙ| > M rₙ) ≤ δ` for all large `n`, with its calculus (sums, monotonicity, bounded
  multipliers, products with `O_P(1)`, events of probability tending to one).
* `isBigOInProbability_iff_forall_tendsto`: for positive rates this is the form
  `Pr(|Xₙ| ≥ ℓₙ rₙ) → 0` for every `ℓₙ → ∞` used in Lemma 6.1(b) (p. C50).
* `isBigOInProbability_empProc_crossFit_of_mem`: the cross-fitting Chebyshev bound in rate
  form (Lemma 6.1 applied as on pp. C55–C56): if `Pₙ hₙ(z, ·)² ≤ vₙ²` on the realization set,
  then `𝔾ₙ hₙ(η̂ₙ, ·) = O_P(vₙ)`.
* `isBigOInProbability_foldMean_sub`, `isBigOInProbability_sqrt_mul_foldMean_sub_empProc`:
  **(A.13)** `E_{n,k} ψᵃ(W; η̂_{0,k}) − J₀ = O_P(n^{-1/2} + r_N)` and **(A.15)**
  `√n (E_{n,k} ψ(W; θ₀, η̂_{0,k}) − n⁻¹ ∑_{i∈I_k} ψ(Wᵢ; θ₀, η₀)) = O_P(r′_N + n^{-1/2} + b_N)`
  (Steps 2–3, pp. C55–C56).
* `isBigOInProbability_add_inv_mul_of_mul_eq_sub`: the inversion step (A.9)–(A.12) of Step 1
  (pp. C53–C54) in rate form.
* `isBigOInProbability_sqrt_mul_dml2_sub`, `isBigOInProbability_sqrt_mul_dml1_sub`:
  **Theorem 3.1** (3.10)–(3.11), remainder `O_P(ρ_N)`, for DML2 and DML1.
* Non-vacuity: `isBigOInProbability_sqrt_mul_dml2_sub_signLaw` (known nuisance, exact
  solution) and `isBigOInProbability_sqrt_mul_dml2_sub_signLaw_approx` (an `ε_N`-approximate
  solution with `ε_N = N⁻¹`, nonzero remainder `√N ε_N = N^{-1/2}`).

## Deviations from the paper

* The rate contains `√N ε_N`. The paper's `ρ_N` omits the optimization error. Its assumption
  `ε_N = o(δ_N N^{-1/2})` in (3.2) and (3.5) gives only `√N ε_N = o(δ_N)`. Assumptions 3.1(d)
  and 3.2(c) give only `ρ_N ≲ δ_N`, so `√N ε_N` need not be `O(ρ_N)` (e.g.
  `r_N = r′_N = λ_N = λ′_N = 0`, `δ_N = N^{-1/4}`, `ε_N = N^{-3/4}/log N`, an approximate
  solution offset from the exact root by `ε_N/|Ĵ₀|`). Step 1 (p. C53) treats `θ̃` as the exact
  root. The paper's (3.10)–(3.11) holds as stated for exact solutions (`ε_N = 0`, which exist
  when `Ĵ₀ ≠ 0` since `Θ = ℝ`), or when `ε_N = O(N^{-1/2} ρ_N)`.
* `b_N` is any bound on `√n |Pₙ ψ(·; θ₀, η)|`, `η ∈ T_N` (`n = N/K` the fold size). The paper
  bounds this by `√n (λ_N + λ′_N) ≤ N^{1/2} λ_N + N^{1/2} λ′_N` (p. C56);
  `bias_le_of_gateaux` derives the bound `b_n = √n (λ_n + λ′_n)` from the Gateaux conditions of
  Assumptions 3.1(c)–(d) and 3.2(c).
* The theorem is stated along an arbitrary sequence of laws (the paper's own reduction of the
  uniform statement, p. C53). The rates `r, r′, b, ε` are only required to be nonnegative; the
  `o_P(1)` hypotheses of `LinearScoreAssumptions` (with `δₙ → 0`) are used only to place `Ĵ₀`
  away from zero with probability tending to one, as in Step 1 (where the paper uses
  `N^{-1/2} + r_N ≤ δ_N = o(1)`). The paper's `δ_N ≥ N^{-1/2}` is not used.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### Rates in probability -/

section Rates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Rate in probability** (`Xₙ = O_P(rₙ)`, the notation of Theorem 3.1, p. C26): for every
`δ > 0` there is `M` with `Pr(|Xₙ| > M rₙ) ≤ δ` for all large `n`. With `rₙ = 1` this is
`IsBoundedInProbability` (`isBigOInProbability_one_iff`); for `rₙ > 0` it is the form
`Pr(|Xₙ| ≥ ℓₙ rₙ) → 0` for all `ℓₙ → ∞` (`isBigOInProbability_iff_forall_tendsto`). A vanishing
rate is allowed: `rₙ = 0` forces `Xₙ = 0` outside events of small probability. -/
def IsBigOInProbability (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop, μ {ω | M * r n < |X n ω|} ≤ δ

/-- `O_P(1)` is boundedness in probability. -/
theorem isBigOInProbability_one_iff {X : ℕ → Ω → ℝ} :
    IsBigOInProbability μ X (fun _ => 1) ↔ IsBoundedInProbability μ X := by
  constructor
  · intro h δ hδ
    obtain ⟨M, hM⟩ := h δ hδ
    refine ⟨M + 1, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  · intro h δ hδ
    obtain ⟨M, hM⟩ := h δ hδ
    refine ⟨M, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
    simp only [Set.mem_ofPred_eq, mul_one] at hω ⊢
    exact hω.le

/-- If `|Xₙ| ≤ |Yₙ|` on events `Aₙ` with `Pr(Aₙᶜ) → 0` and `Yₙ = O_P(rₙ)`, then
`Xₙ = O_P(rₙ)`. -/
theorem IsBigOInProbability.of_abs_le_on {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {A : ℕ → Set Ω}
    (hA : Tendsto (fun n => μ (A n)ᶜ) atTop (𝓝 0)) (hY : IsBigOInProbability μ Y r)
    (hle : ∀ᶠ n in atTop, ∀ ω ∈ A n, |X n ω| ≤ |Y n ω|) : IsBigOInProbability μ X r := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨M, ?_⟩
  have hA' := (ENNReal.tendsto_nhds_zero.1 hA) (δ / 2) (ENNReal.half_pos hδ.ne')
  filter_upwards [hM, hA', hle] with n h1 h2 h3
  calc μ {ω | M * r n < |X n ω|} ≤ μ ((A n)ᶜ ∪ {ω | M * r n < |Y n ω|}) := by
        refine measure_mono fun ω hω => ?_
        by_cases hωA : ω ∈ A n
        · exact Or.inr (lt_of_lt_of_le hω (h3 ω hωA))
        · exact Or.inl hωA
    _ ≤ μ (A n)ᶜ + μ {ω | M * r n < |Y n ω|} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h2 h1
    _ = δ := ENNReal.add_halves δ

/-- If `|Xₙ| ≤ C rₙ` on events `Aₙ` with `Pr(Aₙᶜ) → 0`, then `Xₙ = O_P(rₙ)`. -/
theorem IsBigOInProbability.of_abs_le_mul_on {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} {A : ℕ → Set Ω}
    (hA : Tendsto (fun n => μ (A n)ᶜ) atTop (𝓝 0)) {C : ℝ}
    (hle : ∀ᶠ n in atTop, ∀ ω ∈ A n, |X n ω| ≤ C * r n) : IsBigOInProbability μ X r := by
  intro δ hδ
  refine ⟨C, ?_⟩
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hA) δ hδ, hle] with n h1 h2
  refine le_trans (measure_mono fun ω hω => ?_) h1
  by_contra hωA
  exact absurd (h2 ω (not_not.1 hωA)) (not_le.2 hω)

/-- A pointwise bound `|Xₙ| ≤ C rₙ` (for large `n`) gives `Xₙ = O_P(rₙ)`. -/
theorem IsBigOInProbability.of_abs_le_mul {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} {C : ℝ}
    (hle : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ C * r n) : IsBigOInProbability μ X r :=
  IsBigOInProbability.of_abs_le_mul_on (A := fun _ => Set.univ) (by simp)
    (hle.mono fun n hn ω _ => hn ω)

/-- Absolute values preserve rates. -/
theorem IsBigOInProbability.abs {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : IsBigOInProbability μ X r) : IsBigOInProbability μ (fun n ω => |X n ω|) r := by
  intro δ hδ
  simpa only [abs_abs] using hX δ hδ

/-- `O_P(aₙ) + O_P(bₙ) = O_P(aₙ + bₙ)` for nonnegative rates. -/
theorem IsBigOInProbability.add {X Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 ≤ a n) (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    (hX : IsBigOInProbability μ X a) (hY : IsBigOInProbability μ Y b) :
    IsBigOInProbability μ (fun n ω => X n ω + Y n ω) (fun n => a n + b n) := by
  intro δ hδ
  obtain ⟨M₁, h₁⟩ := hX (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨M₂, h₂⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨max M₁ M₂, ?_⟩
  filter_upwards [h₁, h₂, ha, hb] with n hn1 hn2 han hbn
  calc μ {ω | max M₁ M₂ * (a n + b n) < |X n ω + Y n ω|}
      ≤ μ ({ω | M₁ * a n < |X n ω|} ∪ {ω | M₂ * b n < |Y n ω|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        have e1 : M₁ * a n ≤ max M₁ M₂ * a n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) han
        have e2 : M₂ * b n ≤ max M₁ M₂ * b n :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hbn
        have := abs_add_le (X n ω) (Y n ω)
        nlinarith [hc.1, hc.2]
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn1 hn2
    _ = δ := ENNReal.add_halves δ

/-- Rates can be enlarged: if `Xₙ = O_P(aₙ)` with `aₙ ≥ 0` and `aₙ ≤ C bₙ`, then
`Xₙ = O_P(bₙ)`. -/
theorem IsBigOInProbability.mono {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (hX : IsBigOInProbability μ X a)
    (ha : ∀ᶠ n in atTop, 0 ≤ a n) {C : ℝ} (hab : ∀ᶠ n in atTop, a n ≤ C * b n) :
    IsBigOInProbability μ X b := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hX δ hδ
  refine ⟨max M 0 * C, ?_⟩
  filter_upwards [hM, ha, hab] with n hn han habn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have e1 : M * a n ≤ max M 0 * a n := mul_le_mul_of_nonneg_right (le_max_left _ _) han
  have e2 : max M 0 * a n ≤ max M 0 * (C * b n) :=
    mul_le_mul_of_nonneg_left habn (le_max_right _ _)
  have e3 : max M 0 * (C * b n) = max M 0 * C * b n := by ring
  linarith

/-- Rates are invariant under equality of rates for large `n`. -/
theorem IsBigOInProbability.congr_rate {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (hX : IsBigOInProbability μ X a) (hab : ∀ᶠ n in atTop, a n = b n) :
    IsBigOInProbability μ X b := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hX δ hδ
  exact ⟨M, (hM.and hab).mono fun n hn => by rw [← hn.2]; exact hn.1⟩

/-- Rates are invariant under equality of the variables for large `n`. -/
theorem IsBigOInProbability.congr_left {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : IsBigOInProbability μ X r) (hXY : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) :
    IsBigOInProbability μ Y r :=
  IsBigOInProbability.of_abs_le_on (A := fun _ => Set.univ) (by simp) hX
    (hXY.mono fun n hn ω _ => by rw [hn ω])

/-- Multiplication by a bounded deterministic sequence preserves rates. -/
theorem IsBigOInProbability.const_mul {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : IsBigOInProbability μ X r) (hr : ∀ᶠ n in atTop, 0 ≤ r n) {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ n, |c n| ≤ C) : IsBigOInProbability μ (fun n ω => c n * X n ω) r := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hX δ hδ
  refine ⟨(|C| + 1) * max M 0, ?_⟩
  filter_upwards [hM, hr] with n hn hrn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hc'
  push Not at hc'
  have hcn : |c n| ≤ |C| + 1 := (hc n).trans ((le_abs_self C).trans (by linarith))
  have h1 : |X n ω| ≤ max M 0 * r n :=
    hc'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrn)
  have h2 : |c n * X n ω| ≤ (|C| + 1) * (max M 0 * r n) := by
    rw [abs_mul]
    exact mul_le_mul hcn h1 (abs_nonneg _) (by positivity)
  linarith [show (|C| + 1) * (max M 0 * r n) = (|C| + 1) * max M 0 * r n by ring]

/-- Multiplying by deterministic factors multiplies the rate: if `Xₙ = O_P(rₙ)` then
`cₙ Xₙ = O_P(|cₙ| rₙ)`. -/
theorem IsBigOInProbability.mul_left {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : IsBigOInProbability μ X r) (c : ℕ → ℝ) :
    IsBigOInProbability μ (fun n ω => c n * X n ω) (fun n => |c n| * r n) := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hX δ hδ
  refine ⟨M, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [Set.mem_ofPred_eq, abs_mul] at hω ⊢
  rcases eq_or_lt_of_le (abs_nonneg (c n)) with h0 | hpos
  · rw [← h0] at hω; simp at hω
  · have : |c n| * (M * r n) < |c n| * |X n ω| := by linarith
    exact lt_of_mul_lt_mul_left this hpos.le

/-- `O_P(1) · O_P(rₙ) = O_P(rₙ)`. -/
theorem IsBigOInProbability.mul_of_isBoundedInProbability {L R : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hL : IsBoundedInProbability μ L) (hR : IsBigOInProbability μ R r)
    (hr : ∀ᶠ n in atTop, 0 ≤ r n) :
    IsBigOInProbability μ (fun n ω => L n ω * R n ω) r := by
  intro δ hδ
  obtain ⟨M₁, h₁⟩ := hL (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨M₂, h₂⟩ := hR (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨max M₁ 0 * max M₂ 0, ?_⟩
  filter_upwards [h₁, h₂, hr] with n hn1 hn2 hrn
  calc μ {ω | max M₁ 0 * max M₂ 0 * r n < |L n ω * R n ω|}
      ≤ μ ({ω | M₁ ≤ |L n ω|} ∪ {ω | M₂ * r n < |R n ω|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        have e1 : |L n ω| ≤ max M₁ 0 := hc.1.le.trans (le_max_left _ _)
        have e2 : |R n ω| ≤ max M₂ 0 * r n :=
          hc.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrn)
        have e3 : |L n ω * R n ω| ≤ max M₁ 0 * (max M₂ 0 * r n) := by
          rw [abs_mul]
          exact mul_le_mul e1 e2 (abs_nonneg _) (le_max_right _ _)
        linarith [show max M₁ 0 * (max M₂ 0 * r n) = max M₁ 0 * max M₂ 0 * r n by ring]
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn1 hn2
    _ = δ := ENNReal.add_halves δ

/-- Finite sums of variables with a common nonnegative rate have that rate. -/
theorem IsBigOInProbability.sum {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ r n) (hX : ∀ i ∈ s, IsBigOInProbability μ (X i) r) :
    IsBigOInProbability μ (fun n ω => ∑ i ∈ s, X i n ω) r := by
  classical
  have key : IsBigOInProbability μ (fun n ω => ∑ i ∈ s, X i n ω)
      (fun n => (s.card : ℝ) * r n) := by
    induction s using Finset.induction_on with
    | empty =>
      exact IsBigOInProbability.of_abs_le_mul (C := 0) (Eventually.of_forall fun n ω => by simp)
    | insert a s ha ih =>
      have h := (hX a (Finset.mem_insert_self a s)).add hr
        (hr.mono fun n hn => mul_nonneg (Nat.cast_nonneg _) hn)
        (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))
      refine (h.congr_rate (Eventually.of_forall fun n => ?_)).congr_left
        (Eventually.of_forall fun n ω => ?_)
      · rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      · rw [Finset.sum_insert ha]
  exact key.mono (hr.mono fun n hn => mul_nonneg (Nat.cast_nonneg _) hn)
    (C := s.card) (Eventually.of_forall fun n => le_rfl)

/-- A rate tending to zero gives convergence to zero in probability. -/
theorem IsBigOInProbability.tendstoInMeasure {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : IsBigOInProbability μ X r) (hr0 : ∀ᶠ n in atTop, 0 ≤ r n)
    (hr : Tendsto r atTop (𝓝 0)) : TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs]
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨M, hM⟩ := hX δ hδ
  have hlim : Tendsto (fun n => max M 0 * r n) atTop (𝓝 0) := by
    simpa using hr.const_mul (max M 0)
  filter_upwards [hM, hr0, hlim.eventually (gt_mem_nhds hε)] with n hn hrn hlt
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have : M * r n ≤ max M 0 * r n := mul_le_mul_of_nonneg_right (le_max_left _ _) hrn
  linarith

/-- **`O_P(rₙ)` in the form of Lemma 6.1(b)** (p. C50): for positive rates, `Xₙ = O_P(rₙ)` iff
`Pr(|Xₙ| ≥ ℓₙ rₙ) → 0` for every sequence `ℓₙ → ∞`. -/
theorem isBigOInProbability_iff_forall_tendsto {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) [IsFiniteMeasure μ] :
    IsBigOInProbability μ X r ↔ ∀ ℓ : ℕ → ℝ, Tendsto ℓ atTop atTop →
      Tendsto (fun n => μ {ω | ℓ n * r n ≤ |X n ω|}) atTop (𝓝 0) := by
  constructor
  · intro h ℓ hℓ
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨M, hM⟩ := h δ hδ
    filter_upwards [hM, hℓ.eventually_gt_atTop M] with n hn hℓn
    refine le_trans (measure_mono fun ω hω => ?_) hn
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hℓn (hr n)) hω
  · intro h
    by_contra hcon
    simp only [IsBigOInProbability, not_forall, not_exists, Filter.not_eventually,
      not_le] at hcon
    obtain ⟨δ, hδ, hfreq⟩ := hcon
    -- for each `m`, frequently `Pr(|Xₙ| > m rₙ) > δ`; pick increasing witnesses
    have hpick : ∀ m N : ℕ, ∃ n ≥ N, δ < μ {ω | (m : ℝ) * r n < |X n ω|} := fun m N =>
      ((hfreq m).and_eventually (eventually_ge_atTop N)).exists.imp fun n hn => ⟨hn.2, hn.1⟩
    choose g hg hgδ using hpick
    -- the stage `m` covers `n ∈ [t m, t (m+1))` with a witness at `t m + ...`; build `ℓ`
    set t : ℕ → ℕ := fun m => Nat.rec (g 0 0) (fun m tm => g (m + 1) (tm + 1)) m with ht
    have ht_succ : ∀ m, t (m + 1) = g (m + 1) (t m + 1) := fun m => rfl
    have ht0 : t 0 = g 0 0 := rfl
    have ht_mono : StrictMono t := strictMono_nat_of_lt_succ fun m => by
      rw [ht_succ]; exact Nat.lt_of_succ_le (hg _ _)
    have htδ : ∀ m : ℕ, δ < μ {ω | (m : ℝ) * r (t m) < |X (t m) ω|} := by
      intro m
      cases m with
      | zero => rw [ht0]; exact hgδ 0 0
      | succ m => rw [ht_succ]; exact hgδ (m + 1) (t m + 1)
    -- `ℓ n = m` on the block `[t m, t (m+1))`, i.e. `ℓ n = #{m ≥ 1 | t m ≤ n}`
    set ℓ : ℕ → ℝ := fun n => ((Finset.range (n + 1)).filter fun m => t (m + 1) ≤ n).card
      with hℓ
    have hℓt : ∀ m, ℓ (t m) = m := by
      intro m
      simp only [hℓ]
      congr 1
      have : (Finset.range (t m + 1)).filter (fun j => t (j + 1) ≤ t m) = Finset.range m := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨-, hj⟩
          exact Nat.lt_of_succ_le (ht_mono.le_iff_le.1 hj)
        · intro hj
          refine ⟨?_, ht_mono.monotone (Nat.succ_le_of_lt hj)⟩
          have h1 : m ≤ t m := ht_mono.id_le m
          omega
      rw [this, Finset.card_range]
    have hℓmono : Monotone ℓ := by
      intro a b hab
      simp only [hℓ]
      exact_mod_cast Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨by omega, hj.2.trans hab⟩
    have hℓtop : Tendsto ℓ atTop atTop := by
      refine tendsto_atTop_atTop.2 fun b => ?_
      obtain ⟨m, hm⟩ := exists_nat_ge b
      exact ⟨t m, fun n hn => hm.trans ((hℓt m).symm.le.trans (hℓmono hn))⟩
    -- along `t m`, the probabilities stay above `δ`
    have hlim := (h (fun n => ℓ n / 2) (hℓtop.atTop_div_const two_pos)).comp
      ht_mono.tendsto_atTop
    have hev := (ENNReal.tendsto_nhds_zero.1 hlim) (δ / 2) (ENNReal.half_pos hδ.ne')
    obtain ⟨m, hm⟩ := (hev.and (eventually_ge_atTop 1)).exists
    have hsub : {ω | (m : ℝ) * r (t m) < |X (t m) ω|} ⊆
        {ω | ℓ (t m) / 2 * r (t m) ≤ |X (t m) ω|} := fun ω hω => by
      simp only [Set.mem_ofPred_eq, hℓt] at hω ⊢
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have : (m : ℝ) / 2 * r (t m) ≤ m * r (t m) := by
        have := (hr (t m)).le
        nlinarith
      linarith
    have h1 := (htδ m).trans_le (measure_mono hsub)
    have h2 : μ {ω | ℓ (t m) / 2 * r (t m) ≤ |X (t m) ω|} ≤ δ / 2 := hm.1
    have : δ < δ / 2 := h1.trans_le h2
    exact absurd this (not_lt.2 ENNReal.half_le_self)

end Rates

/-! ### The cross-fitting bounds in rate form -/

section CrossFitRates

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Cross-fitting, rate form, with moments on the realization set** (Lemma 6.1 as applied
in Steps 2–3 of the proof of Theorem 3.1, pp. C55–C56: "`I_{1,k} = O_{P_N}(N^{-1/2})`",
"`I_{3,k} = O_{P_N}(r′_N)`"). Let the main sample `Sₙ` have law `(Pₙ)ⁿ`, let `η̂ₙ = Zₙ` be
independent of `Sₙ` with `Pr(η̂ₙ ∉ Tₙ) → 0`, and let `Pₙ hₙ(z, ·)² ≤ vₙ²` for `z ∈ Tₙ`, with
`vₙ > 0` for large `n`. Then `𝔾ₙ hₙ(η̂ₙ, ·) = O_P(vₙ)`. Square-integrability is required only
on `Tₙ`; the proof applies the conditional Chebyshev bound
`measure_abs_empProc_crossFit_ge_le` to `hₙ` truncated to `Tₙ`. -/
theorem isBigOInProbability_empProc_crossFit_of_mem
    {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒲}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ)
    {T : ℕ → Set 𝒵} (hT : ∀ n, MeasurableSet (T n))
    (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {h : ℕ → 𝒵 → 𝒲 → ℝ} (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (hL2 : ∀ n, ∀ z ∈ T n, MemLp (h n z) 2 (P n)) {v : ℕ → ℝ}
    (hv : ∀ᶠ n in atTop, 0 < v n) (hV : ∀ n, ∀ z ∈ T n, ∫ w, h n z w ^ 2 ∂(P n) ≤ v n ^ 2) :
    IsBigOInProbability μ (fun n ω => empProc (P n) (h n (Z n ω)) (S n ω)) v := by
  classical
  set h' : ℕ → 𝒵 → 𝒲 → ℝ := fun n z w => if z ∈ T n then h n z w else 0 with hh'
  have hh'm : ∀ n, Measurable (Function.uncurry (h' n)) := fun n => by
    have : Function.uncurry (h' n) = (T n ×ˢ Set.univ).indicator (Function.uncurry (h n)) := by
      funext ⟨z, w⟩
      by_cases hz : z ∈ T n
      · simp [hh', hz]
      · simp [hh', hz, Set.indicator, Set.mem_prod]
    rw [this]
    exact (hh n).indicator ((hT n).prod MeasurableSet.univ)
  have hL2' : ∀ n z, MemLp (h' n z) 2 (P n) := fun n z => by
    by_cases hz : z ∈ T n
    · simpa [hh', hz] using hL2 n z hz
    · simp [hh', hz]
  have hV' : ∀ n z, ∫ w, h' n z w ^ 2 ∂(P n) ≤ v n ^ 2 := fun n z => by
    by_cases hz : z ∈ T n
    · simpa [hh', hz] using hV n z hz
    · simp [hh', hz, sq_nonneg]
  have hO : IsBigOInProbability μ (fun n ω => empProc (P n) (h' n (Z n ω)) (S n ω)) v := by
    intro δ hδ
    have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal (M ^ 2)⁻¹) atTop (𝓝 0) := by
      have : Tendsto (fun M : ℝ => (M ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
      simpa using ENNReal.tendsto_ofReal this
    obtain ⟨M, hM, hMpos⟩ :=
      ((ENNReal.tendsto_nhds_zero.1 hlim δ hδ).and (eventually_gt_atTop 0)).exists
    refine ⟨M, ?_⟩
    filter_upwards [hv] with n hvn
    have hε : 0 < M * v n := mul_pos hMpos hvn
    have hb := measure_abs_empProc_crossFit_ge_le (P n) (hS n) (hlaw n) (hZ n) (hind n)
      (hh'm n) (hL2' n) hε
    calc μ {ω | M * v n < |empProc (P n) (h' n (Z n ω)) (S n ω)|}
        ≤ μ {ω | M * v n ≤ |empProc (P n) (h' n (Z n ω)) (S n ω)|} :=
          measure_mono fun ω hω => by
            simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
      _ ≤ _ := hb
      _ ≤ ∫⁻ _, ENNReal.ofReal (M ^ 2)⁻¹ ∂μ := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)
          calc (∫ w, h' n (Z n ω) w ^ 2 ∂(P n)) / (M * v n) ^ 2
              ≤ v n ^ 2 / (M * v n) ^ 2 :=
                div_le_div_of_nonneg_right (hV' n _) (by positivity)
            _ = (M ^ 2)⁻¹ := by field_simp
      _ = ENNReal.ofReal (M ^ 2)⁻¹ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ δ := hM
  refine hO.of_abs_le_on (A := fun n => {ω | Z n ω ∈ T n})
    (by simpa [Set.compl_ofPred] using hZT) (Eventually.of_forall fun n ω hω => ?_)
  have hω' : Z n ω ∈ T n := hω
  have : h' n (Z n ω) = h n (Z n ω) := by funext w; simp [hh', hω']
  rw [this]

variable {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)]

/-- **The bound (A.13)** (Step 2 of the proof of Theorem 3.1, DML2 case, p. C55), rate form, for
one fold `k`: `E_{n,k} gₙ(η̂ₙ, ·) − Jₙ = O_P(n^{-1/2} + rₙ)`, where `η̂ₙ = Zₙ` is independent of
fold `k`, `Pr(η̂ₙ ∉ Tₙ) → 0`, and for `z ∈ Tₙ`: `Pₙ gₙ(z, ·)² ≤ C` and
`|Pₙ gₙ(z, ·) − Jₙ| ≤ rₙ` (in the paper `gₙ = ψᵃ`, `Jₙ = J₀`, `rₙ = r_N`). -/
theorem isBigOInProbability_foldMean_sub (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (X n) μ) (hlaw : ∀ n j, μ.map (X n j) = P n) (k : Fin K)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n))
    (hZind : ∀ n, IndepFun (Z n) (fun ω => foldSample (fun j => X n j ω) k) μ)
    {T : ℕ → Set 𝒵} (hT : ∀ n, MeasurableSet (T n))
    (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {g : ℕ → 𝒵 → 𝒲 → ℝ} (hg : ∀ n, Measurable (Function.uncurry (g n)))
    (hL2 : ∀ n, ∀ z ∈ T n, MemLp (g n z) 2 (P n)) {C : ℝ}
    (hmom : ∀ n, ∀ z ∈ T n, ∫ w, g n z w ^ 2 ∂(P n) ≤ C)
    {J r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n)
    (hrate : ∀ n, ∀ z ∈ T n, |∫ w, g n z w ∂(P n) - J n| ≤ r n) :
    IsBigOInProbability μ (fun n ω => foldMean (fun j => X n j ω) k (g n (Z n ω)) - J n)
      (fun n => (Real.sqrt n)⁻¹ + r n) := by
  set E : ℕ → Ω → ℝ := fun n ω => empProc (P n) (fun w => (Real.sqrt n)⁻¹ * g n (Z n ω) w)
      (foldSample (fun j => X n j ω) k) with hE
  set v : ℕ → ℝ := fun n => Real.sqrt (|C| + 1) * (Real.sqrt n)⁻¹ with hv
  have hEO : IsBigOInProbability μ E v := by
    refine isBigOInProbability_empProc_crossFit_of_mem
      (S := fun n ω => foldSample (fun j => X n j ω) k)
      (fun n => measurable_foldSample (hX n) k)
      (fun n => map_foldSample_eq_pi (hX n) (hind n) (hlaw n) k)
      hZ hZind hT hZT (h := fun n z w => (Real.sqrt n)⁻¹ * g n z w)
      (fun n => measurable_const.mul (hg n)) (fun n z hz => (hL2 n z hz).const_mul _) ?_ ?_
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      positivity
    · intro n z hz
      simp_rw [mul_pow]
      rw [integral_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), hv, mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity), mul_comm (|C| + 1)]
      exact mul_le_mul_of_nonneg_left ((hmom n z hz).trans (by linarith [le_abs_self C]))
        (inv_nonneg.2 (Nat.cast_nonneg _))
  have hEO' : IsBigOInProbability μ E (fun n => (Real.sqrt n)⁻¹) :=
    hEO.mono (Eventually.of_forall fun n => by simp only [hv]; positivity)
      (C := Real.sqrt (|C| + 1)) (Eventually.of_forall fun n => le_rfl)
  have hrO : IsBigOInProbability μ (fun n (_ : Ω) => r n) r :=
    IsBigOInProbability.of_abs_le_mul (C := 1)
      (Eventually.of_forall fun n _ => by rw [abs_of_nonneg (hr0 n), one_mul])
  have hY := hEO'.abs.add (Eventually.of_forall fun n => by positivity)
    (Eventually.of_forall hr0) hrO
  refine hY.of_abs_le_on (A := fun n => {ω | Z n ω ∈ T n})
    (by simpa [Set.compl_ofPred] using hZT) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn ω hω
  have hω' : Z n ω ∈ T n := hω
  have h1 := foldMean_sub_integral_eq hn (P n) (fun j => X n j ω) k (g n (Z n ω))
  have h2 : (Real.sqrt n)⁻¹ * empProc (P n) (g n (Z n ω)) (foldSample (fun j => X n j ω) k) =
      E n ω := by
    simp only [hE, empProc, integral_const_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hXeq : foldMean (fun j => X n j ω) k (g n (Z n ω)) - J n =
      E n ω + (∫ w, g n (Z n ω) w ∂(P n) - J n) := by
    rw [← h2, ← h1]; ring
  rw [hXeq]
  calc |E n ω + (∫ w, g n (Z n ω) w ∂(P n) - J n)|
      ≤ |E n ω| + |∫ w, g n (Z n ω) w ∂(P n) - J n| := abs_add_le _ _
    _ ≤ |E n ω| + r n := add_le_add le_rfl (hrate n _ hω')
    _ ≤ _ := le_abs_self _

/-- **The bound (A.15)** (Step 3 of the proof of Theorem 3.1, DML2 case, pp. C55–C56), rate
form, for one fold `k`, scaled by `√n`:
`√n E_{n,k} gₙ(η̂ₙ, ·) − 𝔾_{n,k} gₙ(z₀ₙ, ·) = O_P(vₙ + bₙ)`, where `gₙ(z, ·) = ψ(·; θ₀, z)`,
`z₀ₙ = η₀ ∈ Tₙ`, `Pₙ gₙ(z₀ₙ, ·) = 0`, and for `z ∈ Tₙ`:
`Pₙ (gₙ(z, ·) − gₙ(z₀ₙ, ·))² ≤ vₙ²` (`vₙ > 0` for large `n`; the paper's `r′_N`) and
`√n |Pₙ gₙ(z, ·)| ≤ bₙ` (the paper's `√n (λ_N + λ′_N)`). -/
theorem isBigOInProbability_sqrt_mul_foldMean_sub_empProc (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (X n) μ) (hlaw : ∀ n j, μ.map (X n j) = P n) (k : Fin K)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n))
    (hZind : ∀ n, IndepFun (Z n) (fun ω => foldSample (fun j => X n j ω) k) μ)
    {T : ℕ → Set 𝒵} (hT : ∀ n, MeasurableSet (T n))
    (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {g : ℕ → 𝒵 → 𝒲 → ℝ} (hg : ∀ n, Measurable (Function.uncurry (g n)))
    {z₀ : ℕ → 𝒵} (hz₀ : ∀ n, z₀ n ∈ T n) (hL2 : ∀ n, ∀ z ∈ T n, MemLp (g n z) 2 (P n))
    (hmean : ∀ n, ∫ w, g n (z₀ n) w ∂(P n) = 0) {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hvpos : ∀ᶠ n in atTop, 0 < v n)
    (hV : ∀ n, ∀ z ∈ T n, ∫ w, (g n z w - g n (z₀ n) w) ^ 2 ∂(P n) ≤ v n ^ 2)
    {b : ℕ → ℝ} (hb0 : ∀ n, 0 ≤ b n)
    (hbias : ∀ n, ∀ z ∈ T n, Real.sqrt n * |∫ w, g n z w ∂(P n)| ≤ b n) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt n * foldMean (fun j => X n j ω) k (g n (Z n ω)) -
        empProc (P n) (g n (z₀ n)) (foldSample (fun j => X n j ω) k)) (fun n => v n + b n) := by
  set E : ℕ → Ω → ℝ := fun n ω => empProc (P n) (fun w => g n (Z n ω) w - g n (z₀ n) w)
      (foldSample (fun j => X n j ω) k) with hE
  have hEO : IsBigOInProbability μ E v :=
    isBigOInProbability_empProc_crossFit_of_mem
      (S := fun n ω => foldSample (fun j => X n j ω) k)
      (fun n => measurable_foldSample (hX n) k)
      (fun n => map_foldSample_eq_pi (hX n) (hind n) (hlaw n) k)
      hZ hZind hT hZT (h := fun n z w => g n z w - g n (z₀ n) w)
      (fun n => (hg n).sub ((hg n).comp (measurable_const.prodMk measurable_snd)))
      (fun n z hz => (hL2 n z hz).sub (hL2 n _ (hz₀ n))) hvpos hV
  have hbO : IsBigOInProbability μ (fun n (_ : Ω) => b n) b :=
    IsBigOInProbability.of_abs_le_mul (C := 1)
      (Eventually.of_forall fun n _ => by rw [abs_of_nonneg (hb0 n), one_mul])
  have hY := hEO.abs.add (Eventually.of_forall hv) (Eventually.of_forall hb0) hbO
  refine hY.of_abs_le_on (A := fun n => {ω | Z n ω ∈ T n})
    (by simpa [Set.compl_ofPred] using hZT) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn ω hω
  have hω' : Z n ω ∈ T n := hω
  have hint : ∫ w, (g n (Z n ω) w - g n (z₀ n) w) ∂(P n) = ∫ w, g n (Z n ω) w ∂(P n) := by
    rw [integral_sub ((hL2 n _ hω').integrable one_le_two)
      ((hL2 n _ (hz₀ n)).integrable one_le_two), hmean, sub_zero]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hXeq : Real.sqrt n * foldMean (fun j => X n j ω) k (g n (Z n ω)) -
      empProc (P n) (g n (z₀ n)) (foldSample (fun j => X n j ω) k) =
      E n ω + Real.sqrt n * ∫ w, g n (Z n ω) w ∂(P n) := by
    simp only [hE, empProc, foldMean, foldSample, hint, hmean, sub_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hs := Real.mul_self_sqrt hn'.le
    have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
    generalize Real.sqrt n = s at hs hs0 ⊢
    rw [← hs]
    field_simp
    ring
  rw [hXeq]
  calc |E n ω + Real.sqrt n * ∫ w, g n (Z n ω) w ∂(P n)|
      ≤ |E n ω| + |Real.sqrt n * ∫ w, g n (Z n ω) w ∂(P n)| := abs_add_le _ _
    _ ≤ |E n ω| + b n := by
        refine add_le_add le_rfl ?_
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hbias n _ hω'
    _ ≤ _ := le_abs_self _

end CrossFitRates

/-! ### The inversion step in rate form -/

section Inversion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The inversion step, rate form** (Step 1 of the proof of Theorem 3.1, (A.9)–(A.12),
pp. C53–C54, scalar case). Let `|Jₙ| ≥ c > 0`, `Ĵₙ − Jₙ → 0` in probability and
`Ĵₙ − Jₙ = O_P(aₙ)`, and let `Ĵₙ Dₙ = Uₙ − Sₙ` for large `n` with `Uₙ = O_P(uₙ)`,
`Sₙ − Lₙ = O_P(sₙ)` and `Lₙ = O_P(1)`. Then `Dₙ + Jₙ⁻¹ Lₙ = O_P(uₙ + sₙ + aₙ)`.

In the application `Dₙ = √N (θ̃ − θ₀)`, `aₙ = N^{-1/2} + r_N` ((A.5), (A.10)),
`sₙ = r′_N + N^{-1/2} + √N (λ_N + λ′_N)` ((A.6)) and `uₙ = √N ε_N`. -/
theorem isBigOInProbability_add_inv_mul_of_mul_eq_sub {Jh U S L D : ℕ → Ω → ℝ} {J : ℕ → ℝ}
    {c : ℝ} (hc : 0 < c) (hJ : ∀ n, c ≤ |J n|)
    (hJh0 : TendstoInMeasure μ (fun n ω => Jh n ω - J n) atTop 0)
    {a u s : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hu : ∀ n, 0 ≤ u n) (hs : ∀ n, 0 ≤ s n)
    (hJh : IsBigOInProbability μ (fun n ω => Jh n ω - J n) a)
    (hD : ∀ᶠ n in atTop, ∀ ω, Jh n ω * D n ω = U n ω - S n ω)
    (hU : IsBigOInProbability μ U u)
    (hSL : IsBigOInProbability μ (fun n ω => S n ω - L n ω) s)
    (hL : IsBoundedInProbability μ L) :
    IsBigOInProbability μ (fun n ω => D n ω + (J n)⁻¹ * L n ω)
      (fun n => u n + s n + a n) := by
  set A : ℕ → Set Ω := fun n => {ω | |Jh n ω - J n| < c / 2} with hAdef
  have hA : Tendsto (fun n => μ (A n)ᶜ) atTop (𝓝 0) := by
    have h := (tendstoInMeasure_zero_iff_abs.1 hJh0) (c / 2) (half_pos hc)
    refine h.congr fun n => ?_
    congr 1
    ext ω
    simp [hAdef]
  have hY : IsBigOInProbability μ (fun n ω => (2 / c) * |U n ω| + (2 / c) * |S n ω - L n ω| +
      (2 / c ^ 2) * |L n ω * (Jh n ω - J n)|) (fun n => u n + s n + a n) := by
    refine IsBigOInProbability.add (Eventually.of_forall fun n => add_nonneg (hu n) (hs n))
      (Eventually.of_forall ha) (IsBigOInProbability.add (Eventually.of_forall hu)
        (Eventually.of_forall hs) ?_ ?_) ?_
    · exact hU.abs.const_mul (Eventually.of_forall hu) (c := fun _ => 2 / c) (C := |2 / c|)
        fun _ => le_rfl
    · exact hSL.abs.const_mul (Eventually.of_forall hs) (c := fun _ => 2 / c) (C := |2 / c|)
        fun _ => le_rfl
    · exact (IsBigOInProbability.mul_of_isBoundedInProbability hL hJh
        (Eventually.of_forall ha)).abs.const_mul (Eventually.of_forall ha)
        (c := fun _ => 2 / c ^ 2) (C := |2 / c ^ 2|) fun _ => le_rfl
  refine hY.of_abs_le_on hA ?_
  filter_upwards [hD] with n hn ω hω
  simp only [hAdef, Set.mem_ofPred_eq] at hω
  refine le_trans ?_ (le_abs_self _)
  have hJn := hJ n
  have hJ0 : J n ≠ 0 := fun h => by rw [h, abs_zero] at hJn; linarith
  have hJh' : c / 2 ≤ |Jh n ω| := by
    have := abs_sub_abs_le_abs_sub (J n) (Jh n ω)
    rw [abs_sub_comm (J n)] at this
    linarith
  have hJh0' : Jh n ω ≠ 0 := fun h => by rw [h, abs_zero] at hJh'; linarith
  have hDeq : D n ω = (U n ω - S n ω) / Jh n ω := by
    rw [eq_div_iff hJh0', mul_comm]; exact hn ω
  have hkey : D n ω + (J n)⁻¹ * L n ω = (U n ω - (S n ω - L n ω)) * (Jh n ω)⁻¹ +
      L n ω * (Jh n ω - J n) * ((Jh n ω)⁻¹ * (J n)⁻¹) := by
    rw [hDeq]; field_simp; ring
  have hinv1 : |(Jh n ω)⁻¹| ≤ 2 / c := by
    rw [abs_inv]
    calc |Jh n ω|⁻¹ ≤ (c / 2)⁻¹ := inv_anti₀ (half_pos hc) hJh'
      _ = 2 / c := by rw [inv_div]
  have hinv2 : |(J n)⁻¹| ≤ 1 / c := by
    rw [abs_inv, one_div]; exact inv_anti₀ hc hJn
  rw [hkey]
  calc |(U n ω - (S n ω - L n ω)) * (Jh n ω)⁻¹ +
        L n ω * (Jh n ω - J n) * ((Jh n ω)⁻¹ * (J n)⁻¹)|
      ≤ |(U n ω - (S n ω - L n ω)) * (Jh n ω)⁻¹| +
        |L n ω * (Jh n ω - J n) * ((Jh n ω)⁻¹ * (J n)⁻¹)| := abs_add_le _ _
    _ = |U n ω - (S n ω - L n ω)| * |(Jh n ω)⁻¹| +
        |L n ω| * |Jh n ω - J n| * (|(Jh n ω)⁻¹| * |(J n)⁻¹|) := by
        simp only [abs_mul]
    _ ≤ (|U n ω| + |S n ω - L n ω|) * (2 / c) +
        |L n ω| * |Jh n ω - J n| * ((2 / c) * (1 / c)) := by
        gcongr
        exact abs_sub _ _
    _ = (2 / c) * |U n ω| + (2 / c) * |S n ω - L n ω| +
        (2 / c ^ 2) * |L n ω * (Jh n ω - J n)| := by rw [abs_mul (L n ω)]; ring

end Inversion

/-! ### Theorem 3.1 with the `O_P(ρ_N)` remainder -/

section Theorem31Rate

/-- The size `ρ_N = N^{-1/2} + r_N + r′_N + b_N + √N ε_N` of the remainder in (3.10)–(3.11),
`N = K n`; `b_N` plays the role of the paper's `N^{1/2} λ_N + N^{1/2} λ′_N` and `√N ε_N` is the
contribution of the optimization error (zero for an exact solution). -/
noncomputable def dmlRate (K : ℕ) (r r' b ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (K * n))⁻¹ + r n + r' n + b n + Real.sqrt (K * n) * ε n

theorem dmlRate_nonneg {K : ℕ} {r r' b ε : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, 0 ≤ r' n)
    (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n) (n : ℕ) : 0 ≤ dmlRate K r r' b ε n := by
  unfold dmlRate
  have := hr n; have := hr' n; have := hb n
  have := mul_nonneg (Real.sqrt_nonneg (K * n)) (hε n)
  have := inv_nonneg.2 (Real.sqrt_nonneg (K * n))
  linarith

/-- The rates collected in the proof are at most `(2√K + 1) ρ_N`. -/
theorem rate_le_dmlRate {K : ℕ} (hK : 0 < K) {r r' b ε : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (hr' : ∀ n, 0 ≤ r' n) (hb : ∀ n, 0 ≤ b n) (hε : ∀ n, 0 ≤ ε n) (n : ℕ) :
    Real.sqrt (K * n) * ε n + ((r' n + (Real.sqrt n)⁻¹) + b n) + ((Real.sqrt n)⁻¹ + r n) ≤
      (2 * Real.sqrt K + 1) * dmlRate K r r' b ε n := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK'
  have hs : (Real.sqrt n)⁻¹ = Real.sqrt K * (Real.sqrt (K * n))⁻¹ := by
    rw [Real.sqrt_mul hK'.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsK.ne', one_mul]
  unfold dmlRate
  rw [hs]
  set t := (Real.sqrt (K * n))⁻¹
  set a := Real.sqrt (K * n) * ε n
  have ht : 0 ≤ t := inv_nonneg.2 (Real.sqrt_nonneg _)
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (hε n)
  have := hr n; have := hr' n; have := hb n
  have h1 := mul_nonneg hsK.le (hr n)
  have h2 := mul_nonneg hsK.le (hr' n)
  have h3 := mul_nonneg hsK.le (hb n)
  have h4 := mul_nonneg hsK.le ha
  nlinarith

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa ψb : 𝒵 → 𝒲 → ℝ} {θ₀ : ℕ → ℝ} {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ}
  {δ : ℕ → ℝ}

/-- Step 2 (A.13), rate form, for fold `k` under `CrossFitSample` and `LinearScoreAssumptions`,
with `|Pₙ ψᵃ(·; η) − J₀| ≤ rₙ` on `Tₙ`. -/
theorem isBigOInProbability_foldJacobian_sub (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {r : ℕ → ℝ}
    (hr0 : ∀ n, 0 ≤ r n)
    (hr : ∀ n, ∀ z ∈ T n, |∫ w, ψa z w ∂(P n) - ∫ w, ψa (η₀ n) w ∂(P n)| ≤ r n) (k : Fin K) :
    IsBigOInProbability μ (fun n ω => foldMean (fun j => X n j ω) k (ψa (Z n k ω)) -
      trueJacobian P ψa η₀ n) (fun n => (Real.sqrt n)⁻¹ + r n) :=
  isBigOInProbability_foldMean_sub (g := fun _ => ψa) hS.measurable_sample hS.iIndepFun_sample
    hS.map_sample k (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k)
    hA.measurableSet_T (hZT k) (fun _ => hA.measurable_ψa) hA.memLp_ψa hA.integral_ψa_sq_le
    hr0 hr

/-- Step 3 (A.15), rate form, for fold `k` under `CrossFitSample` and `LinearScoreAssumptions`,
with `Pₙ (ψ(·; θ₀, η) − ψ(·; θ₀, η₀))² ≤ r′ₙ²` and `√n |Pₙ ψ(·; θ₀, η)| ≤ bₙ` on `Tₙ`. -/
theorem isBigOInProbability_foldScore_sub (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) {r' b : ℕ → ℝ}
    (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr' : ∀ n, ∀ z ∈ T n, ∫ w, (linearScore ψa ψb (θ₀ n) z w -
      linearScore ψa ψb (θ₀ n) (η₀ n) w) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n, ∀ z ∈ T n, Real.sqrt n * |∫ w, linearScore ψa ψb (θ₀ n) z w ∂(P n)| ≤ b n)
    (k : Fin K) :
    IsBigOInProbability μ (fun (n : ℕ) ω => Real.sqrt n *
      foldMean (fun j => X n j ω) k (linearScore ψa ψb (θ₀ n) (Z n k ω)) -
      empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n)) (foldSample (fun j => X n j ω) k))
      (fun n => (r' n + (Real.sqrt n)⁻¹) + b n) :=
  isBigOInProbability_sqrt_mul_foldMean_sub_empProc (g := fun n => linearScore ψa ψb (θ₀ n))
    hS.measurable_sample hS.iIndepFun_sample hS.map_sample k
    (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k)
    hA.measurableSet_T (hZT k)
    (fun n => measurable_linearScore hA.measurable_ψa hA.measurable_ψb (θ₀ n)) hA.mem_T
    hA.memLp_score hA.integral_score (v := fun n => r' n + (Real.sqrt n)⁻¹)
    (fun n => add_nonneg (hr'0 n) (inv_nonneg.2 (Real.sqrt_nonneg _)))
    (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have := hr'0 n
      positivity)
    (fun n z hz => (hr' n z hz).trans (pow_le_pow_left₀ (hr'0 n)
      (le_add_of_nonneg_right (inv_nonneg.2 (Real.sqrt_nonneg _))) 2)) hb0 hb

/-- **Theorem 3.1, DML2 case, with the `O_P(ρ_N)` remainder** (p. C26, (3.10)–(3.11); proof
pp. C53–C56), scalar parameter, along an arbitrary sequence of laws. Under the cross-fitting
scheme, Assumptions 3.1–3.2 (`LinearScoreAssumptions`), `Pr(η̂_{0,k} ∉ T_N) → 0`, and the rate
bounds on `T_N`
`|Pₙ ψᵃ(·; η) − J₀| ≤ r_N`, `Pₙ (ψ(·; θ₀, η) − ψ(·; θ₀, η₀))² ≤ r′_N²`,
`√n |Pₙ ψ(·; θ₀, η)| ≤ b_N`, every `ε_N`-approximate DML2 estimate `θ̃` satisfies
`√N σ⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) = O_P(ρ_N)`,
`ρ_N = N^{-1/2} + r_N + r′_N + b_N + √N ε_N` (`dmlRate`). With `b_N = √n (λ_N + λ′_N)`
(`bias_le_of_gateaux`) and `ε_N = 0` this is the paper's (3.11). -/
theorem isBigOInProbability_sqrt_mul_dml2_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' b : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr : ∀ n, ∀ z ∈ T n, |∫ w, ψa z w ∂(P n) - ∫ w, ψa (η₀ n) w ∂(P n)| ≤ r n)
    (hr' : ∀ n, ∀ z ∈ T n, ∫ w, (linearScore ψa ψb (θ₀ n) z w -
      linearScore ψa ψb (θ₀ n) (η₀ n) w) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n, ∀ z ∈ T n, Real.sqrt n * |∫ w, linearScore ψa ψb (θ₀ n) z w ∂(P n)| ≤ b n)
    {θh : ℕ → Ω → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n)
    (hθ : ∀ n ω, IsDML2Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω)) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω))
      (dmlRate K r r' b ε) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  set J := trueJacobian P ψa η₀ with hJdef
  set Jh : ℕ → Ω → ℝ := fun n ω => dmlJacobian ψa (fun j => X n j ω) (fun k => Z n k ω)
    with hJhdef
  set L : ℕ → Ω → ℝ := fun n ω => (Real.sqrt K)⁻¹ * ∑ k,
    empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n)) (foldSample (fun j => X n j ω) k)
    with hLdef
  set Sc : ℕ → Ω → ℝ := fun n ω => Real.sqrt (K * n) *
    dml2Score ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θ₀ n) with hScdef
  set U : ℕ → Ω → ℝ := fun n ω => Real.sqrt (K * n) *
    dml2Score ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (θh n ω) with hUdef
  set D : ℕ → Ω → ℝ := fun n ω => Real.sqrt (K * n) * (θh n ω - θ₀ n) with hDdef
  have ha0 : ∀ n : ℕ, 0 ≤ (Real.sqrt n)⁻¹ + r n := fun n =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hr0 n)
  have hs0 : ∀ n : ℕ, 0 ≤ (r' n + (Real.sqrt n)⁻¹) + b n := fun n =>
    add_nonneg (add_nonneg (hr'0 n) (inv_nonneg.2 (Real.sqrt_nonneg _))) (hb0 n)
  have hu0 : ∀ n : ℕ, 0 ≤ Real.sqrt (K * n) * ε n := fun n =>
    mul_nonneg (Real.sqrt_nonneg _) (hε0 n)
  have hJh0 : TendstoInMeasure μ (fun n ω => Jh n ω - J n) atTop 0 := by
    have h := tendstoInMeasure_zero_const_mul (c := fun _ => (K : ℝ)⁻¹) (C := |(K : ℝ)⁻¹|)
      (tendstoInMeasure_zero_sum Finset.univ fun k _ =>
        tendstoInMeasure_foldJacobian_sub hS hA hZT k) fun _ => le_rfl
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hJhdef, dmlJacobian]
    exact inv_mul_sum_sub_const hK0 _ _
  have hJhO : IsBigOInProbability μ (fun n ω => Jh n ω - J n)
      (fun n => (Real.sqrt n)⁻¹ + r n) := by
    have h := (IsBigOInProbability.sum Finset.univ (Eventually.of_forall ha0) fun k _ =>
      isBigOInProbability_foldJacobian_sub hS hA hZT hr0 hr k).const_mul
      (Eventually.of_forall ha0) (c := fun _ => (K : ℝ)⁻¹) (C := |(K : ℝ)⁻¹|) fun _ => le_rfl
    refine h.congr_left (Eventually.of_forall fun n ω => ?_)
    simp only [hJhdef, dmlJacobian]
    exact inv_mul_sum_sub_const hK0 _ _
  have hL : IsBoundedInProbability μ L :=
    (IsBoundedInProbability.sum Finset.univ fun k _ =>
      isBoundedInProbability_foldScore hS hA k).const_mul
      (c := fun _ => (Real.sqrt K)⁻¹) (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
  have hSL : IsBigOInProbability μ (fun n ω => Sc n ω - L n ω)
      (fun n => (r' n + (Real.sqrt n)⁻¹) + b n) := by
    have h := (IsBigOInProbability.sum Finset.univ (Eventually.of_forall hs0) fun k _ =>
      isBigOInProbability_foldScore_sub hS hA hZT hr'0 hb0 hr' hb k).const_mul
      (Eventually.of_forall hs0) (c := fun _ => (Real.sqrt K)⁻¹) (C := |(Real.sqrt K)⁻¹|)
      fun _ => le_rfl
    refine h.congr_left (Eventually.of_forall fun n ω => ?_)
    simp only [hScdef, hLdef, dml2Score]
    rw [sqrt_mul_mul_inv_mul hK, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
  have hU : IsBigOInProbability μ U (fun n => Real.sqrt (K * n) * ε n) := by
    refine IsBigOInProbability.of_abs_le_mul_on
      (A := fun n => {ω | |Jh n ω - J n| < c₀ / 2})
      (tendsto_measure_compl_abs_lt hJh0 (half_pos hA.c₀_pos)) (C := 1)
      (Eventually.of_forall fun n ω hω => ?_)
    have hω' : |Jh n ω - J n| < c₀ / 2 := hω
    have hJn := (hA.jacobian_bounds n).1
    have hJh0' : Jh n ω ≠ 0 := by
      intro h0
      rw [h0, zero_sub, abs_neg] at hω'
      change c₀ ≤ |J n| at hJn
      linarith [hA.c₀_pos]
    have hle := (hθ n ω).abs_dml2Score_le hJh0'
    simp only [hUdef]
    rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  have hD : ∀ᶠ n in atTop, ∀ ω, Jh n ω * D n ω = U n ω - Sc n ω :=
    Eventually.of_forall fun n ω => by
      simp only [hJhdef, hDdef, hUdef, hScdef]
      rw [← mul_sub, dml2Score_sub]
      ring
  have key := isBigOInProbability_add_inv_mul_of_mul_eq_sub hA.c₀_pos
    (fun n => (hA.jacobian_bounds n).1) hJh0 ha0 hu0 hs0 hJhO hD hU hSL hL
  have final := key.const_mul
    (Eventually.of_forall fun n => add_nonneg (add_nonneg (hu0 n) (hs0 n)) (ha0 n))
    (c := fun n => (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹) hA.abs_inv_dmlSigma_le
  have hfin : IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω))
      (fun n => Real.sqrt (K * n) * ε n + ((r' n + (Real.sqrt n)⁻¹) + b n) +
        ((Real.sqrt n)⁻¹ + r n)) := by
    refine final.congr_left (Eventually.of_forall fun n ω => ?_)
    have hLeq : L n ω = (Real.sqrt (K * n))⁻¹ *
        ∑ j, linearScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) :=
      sum_empProc_foldSample_eq (P n) (hA.integral_score n) (fun j => X n j ω)
    simp only [dmlInfluence, ← Finset.mul_sum]
    rw [hLeq]
    simp only [hDdef, trueJacobian]
    ring
  exact hfin.mono (Eventually.of_forall fun n =>
      add_nonneg (add_nonneg (hu0 n) (hs0 n)) (ha0 n))
    (C := 2 * Real.sqrt K + 1)
    (Eventually.of_forall fun n => rate_le_dmlRate hK hr0 hr'0 hb0 hε0 n)

/-- **Theorem 3.1, DML1 case, with the `O_P(ρ_N)` remainder** (p. C26, (3.10)–(3.11); proof
p. C57, (A.18)–(A.22)), scalar parameter, along an arbitrary sequence of laws: under the
hypotheses of `isBigOInProbability_sqrt_mul_dml2_sub`, for DML1 fold estimates `θ̌ₖ`
(Definition 3.1) and `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`,
`√N σ⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) = O_P(ρ_N)`. -/
theorem isBigOInProbability_sqrt_mul_dml1_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {r r' b : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr'0 : ∀ n, 0 ≤ r' n) (hb0 : ∀ n, 0 ≤ b n)
    (hr : ∀ n, ∀ z ∈ T n, |∫ w, ψa z w ∂(P n) - ∫ w, ψa (η₀ n) w ∂(P n)| ≤ r n)
    (hr' : ∀ n, ∀ z ∈ T n, ∫ w, (linearScore ψa ψb (θ₀ n) z w -
      linearScore ψa ψb (θ₀ n) (η₀ n) w) ^ 2 ∂(P n) ≤ r' n ^ 2)
    (hb : ∀ n, ∀ z ∈ T n, Real.sqrt n * |∫ w, linearScore ψa ψb (θ₀ n) z w ∂(P n)| ≤ b n)
    {θc : ℕ → Ω → Fin K → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n)
    (hθ : ∀ n ω, IsDML1Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω)) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * ((K : ℝ)⁻¹ * ∑ k, θc n ω k - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω))
      (dmlRate K r r' b ε) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have ha0 : ∀ n : ℕ, 0 ≤ (Real.sqrt n)⁻¹ + r n := fun n =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hr0 n)
  have hs0 : ∀ n : ℕ, 0 ≤ (r' n + (Real.sqrt n)⁻¹) + b n := fun n =>
    add_nonneg (add_nonneg (hr'0 n) (inv_nonneg.2 (Real.sqrt_nonneg _))) (hb0 n)
  have hu0 : ∀ n : ℕ, 0 ≤ Real.sqrt (K * n) * ε n := fun n =>
    mul_nonneg (Real.sqrt_nonneg _) (hε0 n)
  have hρ0 : ∀ n : ℕ, 0 ≤ Real.sqrt (K * n) * ε n + ((r' n + (Real.sqrt n)⁻¹) + b n) +
      ((Real.sqrt n)⁻¹ + r n) := fun n => add_nonneg (add_nonneg (hu0 n) (hs0 n)) (ha0 n)
  have hfold : ∀ k, IsBigOInProbability μ (fun (n : ℕ) ω => Real.sqrt n * (θc n ω k - θ₀ n) +
      (trueJacobian P ψa η₀ n)⁻¹ * empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n))
        (foldSample (fun j => X n j ω) k))
      (fun n => Real.sqrt (K * n) * ε n + ((r' n + (Real.sqrt n)⁻¹) + b n) +
        ((Real.sqrt n)⁻¹ + r n)) := by
    intro k
    have hJk := tendstoInMeasure_foldJacobian_sub hS hA hZT k
    have hU : IsBigOInProbability μ (fun (n : ℕ) ω => Real.sqrt n *
        foldMean (fun j => X n j ω) k (linearScore ψa ψb (θc n ω k) (Z n k ω)))
        (fun n => Real.sqrt (K * n) * ε n) := by
      refine IsBigOInProbability.of_abs_le_mul_on
        (A := fun n => {ω | |foldMean (fun j => X n j ω) k (ψa (Z n k ω)) -
          trueJacobian P ψa η₀ n| < c₀ / 2})
        (tendsto_measure_compl_abs_lt hJk (half_pos hA.c₀_pos)) (C := 1)
        (Eventually.of_forall fun n ω hω => ?_)
      have hω' : |foldMean (fun j => X n j ω) k (ψa (Z n k ω)) -
          trueJacobian P ψa η₀ n| < c₀ / 2 := hω
      have hJn := (hA.jacobian_bounds n).1
      have hJh0 : foldMean (fun j => X n j ω) k (ψa (Z n k ω)) ≠ 0 := by
        intro h0
        rw [h0, zero_sub, abs_neg] at hω'
        change c₀ ≤ |trueJacobian P ψa η₀ n| at hJn
        linarith [hA.c₀_pos]
      have hle := (hθ n ω).abs_foldMean_le k hJh0
      have hsq : Real.sqrt n ≤ Real.sqrt (K * n) := Real.sqrt_le_sqrt (by
        have : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hsq (hε0 n))
    exact isBigOInProbability_add_inv_mul_of_mul_eq_sub hA.c₀_pos
      (fun n => (hA.jacobian_bounds n).1) hJk ha0 hu0 hs0
      (isBigOInProbability_foldJacobian_sub hS hA hZT hr0 hr k)
      (Eventually.of_forall fun n ω => by rw [← mul_sub, foldMean_linearScore_sub]; ring) hU
      (isBigOInProbability_foldScore_sub hS hA hZT hr'0 hb0 hr' hb k)
      (isBoundedInProbability_foldScore hS hA k)
  have hsum := (IsBigOInProbability.sum Finset.univ (Eventually.of_forall hρ0) fun k _ =>
    hfold k).const_mul (Eventually.of_forall hρ0) (c := fun _ => (Real.sqrt K)⁻¹)
    (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
  have final := hsum.const_mul (Eventually.of_forall hρ0)
    (c := fun n => (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹) hA.abs_inv_dmlSigma_le
  have hfin : IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * ((K : ℝ)⁻¹ * ∑ k, θc n ω k - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω))
      (fun n => Real.sqrt (K * n) * ε n + ((r' n + (Real.sqrt n)⁻¹) + b n) +
        ((Real.sqrt n)⁻¹ + r n)) := by
    refine final.congr_left (Eventually.of_forall fun n ω => ?_)
    have e1 : Real.sqrt (K * n) * ((K : ℝ)⁻¹ * ∑ k, θc n ω k - θ₀ n) =
        (Real.sqrt K)⁻¹ * ∑ k, Real.sqrt n * (θc n ω k - θ₀ n) := by
      rw [← inv_mul_sum_sub_const hK0, sqrt_mul_mul_inv_mul hK, Finset.mul_sum]
    have e2 : (Real.sqrt K)⁻¹ * ∑ k, empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n))
        (foldSample (fun j => X n j ω) k) = (Real.sqrt (K * n))⁻¹ *
        ∑ j, linearScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) :=
      sum_empProc_foldSample_eq (P n) (hA.integral_score n) (fun j => X n j ω)
    have e3 : ∑ k, (Real.sqrt n * (θc n ω k - θ₀ n) + (trueJacobian P ψa η₀ n)⁻¹ *
        empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n)) (foldSample (fun j => X n j ω) k)) =
        ∑ k, Real.sqrt n * (θc n ω k - θ₀ n) + (trueJacobian P ψa η₀ n)⁻¹ *
        ∑ k, empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n))
          (foldSample (fun j => X n j ω) k) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have e4 : ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω) =
        -((dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (trueJacobian P ψa η₀ n)⁻¹) *
          ∑ j, linearScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) := by
      simp only [dmlInfluence]
      rw [Finset.mul_sum]
    show (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * ((Real.sqrt K)⁻¹ * ∑ k,
        (Real.sqrt n * (θc n ω k - θ₀ n) +
        (trueJacobian P ψa η₀ n)⁻¹ * empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n))
          (foldSample (fun j => X n j ω) k))) = _
    rw [e3, e4]
    linear_combination (-(dmlSigma P ψa ψb θ₀ η₀ n)⁻¹) * e1 +
      ((dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (trueJacobian P ψa η₀ n)⁻¹) * e2
  exact hfin.mono (Eventually.of_forall hρ0) (C := 2 * Real.sqrt K + 1)
    (Eventually.of_forall fun n => rate_le_dmlRate hK hr0 hr'0 hb0 hε0 n)

end Theorem31Rate

/-! ### Non-vacuity -/

section Example

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Non-vacuity of the rate form of Theorem 3.1**: for an i.i.d. array with the two-point law
`(δ₁ + δ₋₁)/2`, the score `w − θ` and the trivial nuisance, the hypotheses of
`isBigOInProbability_sqrt_mul_dml2_sub` hold with `r = r′ = b = ε = 0`, and the remainder of
the DML2 estimator (the sample mean) is `O_P(N^{-1/2})`. The example does not exercise the
estimation of a nuisance (the remainder is in fact zero). -/
theorem isBigOInProbability_sqrt_mul_dml2_sub_signLaw {Y : ℕ × ℕ × ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLaw)
    {K : ℕ} (hK : 0 < K) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma (fun _ => signLaw) (fun (_ : Unit) _ => -1)
        (fun _ w => w) (fun _ => 0) (fun _ => ()) n)⁻¹ *
        ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω - 0) -
      (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n, dmlInfluence (fun _ => signLaw)
        (fun (_ : Unit) _ => -1) (fun _ w => w) (fun _ => 0) (fun _ => ()) n
        (Y (n, j.1, j.2) ω))
      (fun n => (Real.sqrt (K * n))⁻¹) := by
  have h := isBigOInProbability_sqrt_mul_dml2_sub hK (crossFitSample_of_iid hY hind hlaw K)
    linearScoreAssumptions_signLaw (fun k => by simp) (r := fun _ => 0) (r' := fun _ => 0)
    (b := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun n z _ => by simp) (fun n z _ => by simp)
    (fun n z _ => by simp [linearScore, integral_signLaw]) (ε := fun _ => 0) (fun _ => le_rfl)
    (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω)
    (fun n ω => isDML2Estimate_signLaw_mean hK n ω)
  exact h.congr_rate (Eventually.of_forall fun n => by simp [dmlRate])

/-- **Non-vacuity of the rate form of Theorem 3.1 with an optimization error**: in the setting
of `isBigOInProbability_sqrt_mul_dml2_sub_signLaw`, the sample mean shifted by
`ε_N = N⁻¹` is an `ε_N`-approximate DML2 solution (`|Ĵ₀| ≤ 1`), the remainder is
`√N ε_N = N^{-1/2} ≠ 0`, and `isBigOInProbability_sqrt_mul_dml2_sub` (with `r = r′ = b = 0`)
bounds it by `O_P(ρ_N) = O_P(N^{-1/2})`, the term `√N ε_N` of `ρ_N` being used. -/
theorem isBigOInProbability_sqrt_mul_dml2_sub_signLaw_approx {Y : ℕ × ℕ × ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLaw)
    {K : ℕ} (hK : 0 < K) :
    IsBigOInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma (fun _ => signLaw) (fun (_ : Unit) _ => -1)
        (fun _ w => w) (fun _ => 0) (fun _ => ()) n)⁻¹ *
        ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω +
          ((K : ℝ) * n)⁻¹ - 0) -
      (Real.sqrt (K * n))⁻¹ * ∑ j : Fin K × Fin n, dmlInfluence (fun _ => signLaw)
        (fun (_ : Unit) _ => -1) (fun _ w => w) (fun _ => 0) (fun _ => ()) n
        (Y (n, j.1, j.2) ω))
      (fun n => (Real.sqrt (K * n))⁻¹) := by
  have hθ : ∀ (n : ℕ) ω, IsDML2Estimate (fun (_ : Unit) _ => (-1 : ℝ)) (fun _ w => w)
      (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) ((K : ℝ) * n)⁻¹
      ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω + ((K : ℝ) * n)⁻¹) := by
    intro n ω θ'
    set m := (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω
    set e := ((K : ℝ) * n)⁻¹
    have he : 0 ≤ e := by positivity
    have h0 := isDML2Estimate_signLaw_mean (Y := Y) hK n ω θ'
    have hs := dml2Score_sub (fun (_ : Unit) _ => (-1 : ℝ)) (fun _ w => w)
      (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) (m + e) m
    have hJ : |dmlJacobian (fun (_ : Unit) _ => (-1 : ℝ))
        (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ())| ≤ 1 := by
      have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
      simp only [dmlJacobian, foldMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
        rw [show (n : ℝ)⁻¹ * ((n : ℝ) * -1) = -1 by field_simp, mul_neg, mul_one]
        rw [mul_neg, inv_mul_cancel₀ hK'.ne']
        norm_num
    rw [add_sub_cancel_left] at hs
    calc |dml2Score (fun (_ : Unit) _ => (-1 : ℝ)) (fun _ w => w)
          (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) (m + e)|
        = |dml2Score (fun (_ : Unit) _ => (-1 : ℝ)) (fun _ w => w)
          (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) m +
          dmlJacobian (fun (_ : Unit) _ => (-1 : ℝ))
            (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) * e| := by
          rw [← hs]; ring_nf
      _ ≤ |dml2Score (fun (_ : Unit) _ => (-1 : ℝ)) (fun _ w => w)
          (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) m| + 1 * e := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_nonneg he]
          exact mul_le_mul_of_nonneg_right hJ he
      _ ≤ _ := by linarith [h0]
  have h := isBigOInProbability_sqrt_mul_dml2_sub hK (crossFitSample_of_iid hY hind hlaw K)
    linearScoreAssumptions_signLaw (fun k => by simp) (r := fun _ => 0) (r' := fun _ => 0)
    (b := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun n z _ => by simp) (fun n z _ => by simp)
    (fun n z _ => by simp [linearScore, integral_signLaw])
    (ε := fun n => ((K : ℝ) * n)⁻¹) (fun n => by positivity)
    (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω +
      ((K : ℝ) * n)⁻¹) hθ
  refine h.mono (Eventually.of_forall fun n => dmlRate_nonneg (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun n => by positivity) n) (C := 2)
    (Eventually.of_forall fun n => ?_)
  have hx : Real.sqrt (K * n) * ((K : ℝ) * n)⁻¹ = (Real.sqrt (K * n))⁻¹ := by
    rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ K * n) with h0 | hpos
    · rw [← h0]; simp
    · have hs := Real.mul_self_sqrt hpos.le
      have hs0 : Real.sqrt (K * n) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hinv : ((K : ℝ) * n)⁻¹ = (Real.sqrt (K * n))⁻¹ * (Real.sqrt (K * n))⁻¹ := by
        rw [← mul_inv, hs]
      rw [hinv, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  simp only [dmlRate, add_zero, hx]
  linarith

end Example

end EmpiricalProcess.DoubleML
