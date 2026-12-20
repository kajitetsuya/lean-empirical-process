/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleML
import EmpiricalProcess.Probability.LindebergFeller
import Mathlib.Probability.HasLawExists

/-!
# Double/debiased machine learning with linear scores

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

This file proves Theorem 3.1 (p. C26) for a scalar parameter: the DML2 estimator of
Definition 3.2 (p. C23) and the DML1 estimator of Definition 3.1 (p. C23), built from a linear
score `ψ(w; θ, η) = ψᵃ(w; η) θ + ψᵇ(w; η)` (display (3.6), p. C24) with cross-fitting, satisfy
`√N σ⁻¹(θ̃ − θ₀) = N^{-1/2} ∑ᵢ ψ̄(Wᵢ) + o_P(1) ⇝ N(0, 1)` along an arbitrary sequence of laws.

## Setting

The fold size is `n` and the number of folds `K` is fixed, so the sample size is `N = K n`
(the paper assumes `K ∣ N`, p. C23). For each `n` the sample is `(X n j)_{j ∈ [K] × [n]}`, the
observation `X n (k, i)` being the `i`-th observation of fold `k`; the observations are
independent with law `Pₙ` (the paper's `P_N ∈ 𝒫_N`, with `N = K n`). The nuisance estimate of
fold `k` is a random element `Z n k = η̂_{0,k}` of a measurable space `𝒵` (the paper's `T`),
assumed independent of the observations of fold `k`. In the paper `η̂_{0,k}` is a function of
the observations outside fold `k`, which gives this independence. The true values are `θ₀ n` and
`η₀ n`, the Jacobian is `J₀ = Pₙ ψᵃ(·; η₀)`, and `ψ₀ = ψ(·; θ₀, η₀)`.

The fold average is `E_{n,k} f = n⁻¹ ∑_{i} f(X n (k, i))` (`foldMean`). The DML2 estimator
`θ̃` is any approximate solution of `K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂_{0,k}) = 0` in the sense of (3.5):
`|K⁻¹ ∑ₖ E_{n,k} ψ(W; θ̃, η̂_{0,k})| ≤ |K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂_{0,k})| + εₙ` for every `θ`
(`IsDML2Estimate`); the DML1 estimator is the average of fold-wise approximate solutions of
(3.2) (`IsDML1Estimate`).

## Main statements

* `tendstoInMeasure_sqrt_mul_dml2_sub` and `tendstoInMeasure_sqrt_mul_dml1_sub`:
  **Theorem 3.1** (p. C26), display (3.10), the linear expansion
  `√N σ⁻¹(θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) → 0` in probability, with
  `ψ̄ = −σ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)` and `σ² = J₀⁻² Pₙ ψ(·; θ₀, η₀)²`, for DML2 and DML1.
* `tendstoInDistribution_dml2` and `tendstoInDistribution_dml1`: **Theorem 3.1**, asymptotic
  normality `√N σ⁻¹(θ̃ − θ₀) ⇝ N(0, 1)` (via the Lindeberg–Feller theorem, as in the paper).
* `tendstoInMeasure_foldMean_sub`, `tendstoInMeasure_sqrt_mul_foldMean_sub_empProc`,
  `isBoundedInProbability_empProc_fold`: the bounds (A.13), (A.15) and (A.7)/(A.20) of Steps 2–4 of
  the proof (pp. C55–C57), fold by fold, in `o_P(1)` / `O_P(1)` form.
* `tendstoInMeasure_empProc_crossFit_of_mem`: the cross-fitting bound with moments required
  only on the realization set `T_N`.
* `tendstoInMeasure_add_inv_mul_of_mul_eq_sub`: the inversion argument of Step 1
  (pp. C53–C54) in scalar form.
* `abs_sub_sub_deriv_le_of_hasDerivWithinAt`, `abs_integral_linearScore_le_of_gateaux`,
  `bias_le_of_gateaux`: the Taylor bound for `I_{4,k}` (p. C56), deriving the bias bound from
  Neyman near-orthogonality (Assumption 3.1(c)–(d)) and the bound on `λ′_N`.
* Non-vacuity: `linearScoreAssumptions_signLaw`, `crossFitSample_of_iid`,
  `exists_iid_signLaw` and `tendstoInDistribution_sqrt_mul_mean_signLaw` (score `w − θ`,
  trivial nuisance, two-point law: `√N` times the sample mean is asymptotically `N(0, 1)`).

## Hypotheses: relation to Assumptions 3.1 and 3.2

The theorems take the following hypotheses, for every `n`, with a sequence `δₙ → 0` and
constants `c₀ > 0`, `c₁`, `q > 2` (the fold-level lemmas take separate sequences
`rₙ, vₙ, bₙ → 0` and a constant `C`). They are what the proof uses from
Assumptions 3.1 and 3.2 (pp. C24–C25); `LinearScoreAssumptions` collects them.

* `∫ ψ₀ dPₙ = 0` (Assumption 3.1(a)); `c₀ ≤ |J₀| ≤ c₁` (Assumption 3.1(e)).
* `Pr(η̂_{0,k} ∉ T_N) → 0` and `η₀ ∈ T_N` (Assumption 3.2(a), with `Δ_N → 0`); `T_N` is
  measurable.
* For `η ∈ T_N`: `|Pₙ ψᵃ(·; η) − J₀| ≤ δₙ` (`r_N ≤ δ_N`, Assumption 3.2(c));
  `Pₙ (ψ(·; θ₀, η) − ψ₀)² ≤ δₙ²` (`r′_N ≤ δ_N`, Assumption 3.2(c)); and the bias bound
  `√n |Pₙ ψ(·; θ₀, η)| ≤ δₙ` (`n` the fold size). The bias bound is the conclusion of the
  Taylor argument for `I_{4,k}` on p. C56: the paper bounds `I_{4,k}` by `√n (λ_N + λ′_N)`
  (Assumption 3.1(c)–(d) and the definition of `λ′_N` in Assumption 3.2(c)). Since
  `λ_N, λ′_N ≤ δ_N N^{-1/2}`, this is `≤ 2 δ_N / √K ≤ 2 δ_N`, so the bias bound holds with
  `δₙ := 2 δ_{Kn}`, which keeps the other conditions true. `bias_le_of_gateaux` derives it
  from those conditions.
* `c₀ ≤ Pₙ ψ₀²` (Assumption 3.2(d)) and `Pₙ |ψ(·; θ₀, η)|^q ≤ c₁^q`, `Pₙ |ψᵃ(·; η)|^q ≤ c₁^q`
  on `T_N` (`m_N, m′_N ≤ c₁`); second moments are bounded by `1 + c₁^q`, and the `q`-th moment
  of `ψ₀` gives the Lindeberg condition.

## Deviations from the paper

* The parameter is scalar (`d_θ = 1`); the paper allows a vector `θ` and matrices `J₀`, `σ`.
  The vector case (expansion, central limit theorem with any square root `σ` of `σ²`, matrix
  variance estimator) is in the vector-parameter files.
* The remainder is `o_P(1)`, not `O_P(ρ_N)`: the theorem is stated along an arbitrary sequence
  `Pₙ` (the paper reduces its uniform statement to this, p. C53) with the sequences
  `δₙ, εₙ√N` tending to zero rather than with explicit rates. The `O_P(ρ_N)` form is in
  `EmpiricalProcess.Literature.DoubleMLRates`. The uniform-in-`P ∈ 𝒫_N` reading is the paper's
  own reduction and is not restated.
* The parameter space is `Θ = ℝ` in the definition of approximate solutions (the infimum in
  (3.2) and (3.5) is over all of `ℝ`); the paper's `ε_N = o(δ_N N^{-1/2})` is replaced by
  `√N εₙ → 0`, which it implies.
* Moments are assumed only on `T_N`, as in the paper; the cross-fitting bound is applied to
  the score truncated to `T_N` (`tendstoInMeasure_empProc_crossFit_of_mem`).
* Independence of `η̂_{0,k}` from fold `k` is assumed in `CrossFitSample` instead of being
  derived from the construction `η̂_{0,k} = η̂_0((Wᵢ)_{i ∈ I_k^c})` (Definition 3.1(b));
  `CrossFitSample.of_outOfFold` derives it for that construction.
* The paper's standing conditions `K ≥ 2`, `c₀ ≤ c₁`, `δ_N > 0` and `δ_N ≥ N^{-1/2}`
  (p. C24 and Theorem 3.1) are dropped: `K ≥ 1` suffices, and the other conditions are not
  used.

## Not formalized here

Theorem 3.2 (the variance estimator `σ̂²`) and Corollary 3.1 for the scalar case are in
`EmpiricalProcess.Literature.DoubleMLVariance`; the linear expansion of Theorem 3.1 for a vector
parameter (DML2) is in `EmpiricalProcess.Literature.DoubleMLVector`, the vector central limit
theorem and DML1 in `EmpiricalProcess.Literature.DoubleMLVectorCLT`. The `O_P(ρ_N)` rate (scalar
parameter) is in `EmpiricalProcess.Literature.DoubleMLRates`, the matrix-studentized form
`√N σ̂⁻¹ (θ̃ − θ₀) ⇝ N(0, I_d)` in `EmpiricalProcess.Literature.DoubleMLStudentized`.
The vector `O_P(ρ_N)` rates and the `O_P(ϱ_N)` rate of Theorem 3.2 are in
`EmpiricalProcess.Literature.DoubleMLVectorRates`, Corollary 3.2 in
`EmpiricalProcess.Literature.DoubleMLEfficiency`, and Lemma 6.3 (with the consequences of
Lemma 6.2 as hypotheses) in `EmpiricalProcess.Literature.DoubleMLNonlinear`. Lemma 6.2 and
Lemma 6.3 without those hypotheses are in `EmpiricalProcess.Literature.DoubleMLMaximal`, and
Theorem 3.3 for the DML1 estimator (`o_P(1)` remainder) in
`EmpiricalProcess.Literature.DoubleMLNonlinearCLT`. The uniform statements over `𝒫_N`, the
DML2 estimator and the `σ̂²` part of Theorem 3.3 are not formalized.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### Convergence in probability: elementary rules -/

section InProbability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Convergence in probability to `0` of real random variables, in absolute-value form. -/
theorem tendstoInMeasure_zero_iff_abs {X : ℕ → Ω → ℝ} :
    TendstoInMeasure μ X atTop 0 ↔
      ∀ ε, 0 < ε → Tendsto (fun n => μ {ω | ε ≤ |X n ω|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_norm]
  simp [Real.norm_eq_abs]

/-- A deterministic sequence tending to `0`, viewed as random variables, tends to `0` in
probability. -/
theorem tendstoInMeasure_const_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n (_ : Ω) => a n) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  have habs : Tendsto (fun n => |a n|) atTop (𝓝 0) := by simpa using ha.abs
  filter_upwards [habs.eventually (gt_mem_nhds hε)] with n hn
  have : {ω : Ω | ε ≤ |a n|} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω; linarith
  rw [this, measure_empty]

/-- Sums of random variables tending to `0` in probability tend to `0` in probability. -/
theorem tendstoInMeasure_zero_add {X Y : ℕ → Ω → ℝ} (hX : TendstoInMeasure μ X atTop 0)
    (hY : TendstoInMeasure μ Y atTop 0) :
    TendstoInMeasure μ (fun n ω => X n ω + Y n ω) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs] at *
  intro ε hε
  have h := (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun n => (measure_mono ?_).trans (measure_union_le _ _))
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  have := abs_add_le (X n ω) (Y n ω)
  linarith [hc.1, hc.2]

/-- If `|Xₙ| ≤ |Yₙ|` on events `Aₙ` with `Pr(Aₙᶜ) → 0` (for all large `n`) and `Yₙ → 0` in
probability, then `Xₙ → 0` in probability. -/
theorem tendstoInMeasure_zero_of_abs_le_on {X Y : ℕ → Ω → ℝ} {A : ℕ → Set Ω}
    (hA : Tendsto (fun n => μ (A n)ᶜ) atTop (𝓝 0)) (hY : TendstoInMeasure μ Y atTop 0)
    (hle : ∀ᶠ n in atTop, ∀ ω ∈ A n, |X n ω| ≤ |Y n ω|) :
    TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs] at *
  intro ε hε
  have h := hA.add (hY ε hε)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hle] with n hn
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hωA : ω ∈ A n
  · exact Or.inr (le_trans hω (hn ω hωA))
  · exact Or.inl hωA

/-- If `|Xₙ| ≤ aₙ` on events `Aₙ` with `Pr(Aₙᶜ) → 0` and the deterministic `aₙ → 0`, then
`Xₙ → 0` in probability. -/
theorem tendstoInMeasure_zero_of_abs_le_const_on {X : ℕ → Ω → ℝ} {A : ℕ → Set Ω}
    (hA : Tendsto (fun n => μ (A n)ᶜ) atTop (𝓝 0)) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, ∀ ω ∈ A n, |X n ω| ≤ a n) :
    TendstoInMeasure μ X atTop 0 :=
  tendstoInMeasure_zero_of_abs_le_on hA (tendstoInMeasure_const_zero ha)
    (hle.mono fun _ hn ω hω => (hn ω hω).trans (le_abs_self _))

/-- Multiplying by a bounded deterministic sequence preserves convergence to `0` in
probability. -/
theorem tendstoInMeasure_zero_const_mul {X : ℕ → Ω → ℝ} (hX : TendstoInMeasure μ X atTop 0)
    {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) :
    TendstoInMeasure μ (fun n ω => c n * X n ω) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs] at *
  intro ε hε
  have hC1 : 0 < |C| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (ε / (|C| + 1)) (div_pos hε hC1)) (fun _ => zero_le) (fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [div_le_iff₀ hC1]
  have hcn : |c n| ≤ |C| + 1 := (hc n).trans ((le_abs_self C).trans (by linarith))
  calc ε ≤ |c n * X n ω| := hω
    _ = |c n| * |X n ω| := abs_mul _ _
    _ ≤ (|C| + 1) * |X n ω| := mul_le_mul_of_nonneg_right hcn (abs_nonneg _)
    _ = |X n ω| * (|C| + 1) := mul_comm _ _

/-- Finite sums of random variables tending to `0` in probability tend to `0` in
probability. -/
theorem tendstoInMeasure_zero_sum {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ}
    (hX : ∀ i ∈ s, TendstoInMeasure μ (X i) atTop 0) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ s, X i n ω) atTop 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using tendstoInMeasure_const_zero (μ := μ) (a := fun _ => 0) tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tendstoInMeasure_zero_add (hX a (Finset.mem_insert_self a s))
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

/-- **Boundedness in probability** (`Xₙ = O_P(1)`): for every `δ > 0` there is `M` with
`Pr(|Xₙ| ≥ M) ≤ δ` for all large `n`. For real random variables this is asymptotic tightness
in the library's sense (`isBoundedInProbability_iff_asymptoticallyTight`). -/
def IsBoundedInProbability (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop, μ {ω | M ≤ |X n ω|} ≤ δ

/-- Boundedness in probability is asymptotic tightness (`AsymptoticallyTight`, the book's
§1.3 definition with compact sets) for the constant family of laws `μ`. -/
theorem isBoundedInProbability_iff_asymptoticallyTight {X : ℕ → Ω → ℝ} :
    IsBoundedInProbability μ X ↔ AsymptoticallyTight (fun _ : ℕ => μ) X atTop := by
  constructor
  · intro hX ε hε
    obtain ⟨M, hM⟩ := hX (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    refine ⟨Set.Icc (-|M|) |M|, isCompact_Icc, fun δ hδ => ?_⟩
    refine limsup_le_of_le (by isBoundedDefault) (hM.mono fun n hn => le_trans ?_ hn)
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hK : X n ω ∉ Set.Icc (-|M|) |M| := fun h => hω (Metric.self_subset_thickening hδ _ h)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hK
    rcases hK with h | h
    · have : |M| < |X n ω| := by
        rw [abs_of_neg (a := X n ω) (by linarith [abs_nonneg M])]; linarith
      exact (le_abs_self M).trans this.le
    · exact (le_abs_self M).trans (h.le.trans (le_abs_self _))
  · intro hX δ hδ
    by_cases htop : δ = ⊤
    · exact ⟨0, Eventually.of_forall fun n => htop ▸ le_top⟩
    have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
    obtain ⟨K, hK, hKb⟩ := hX (δ.toReal / 2) (half_pos hδr)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hlt : ENNReal.ofReal (δ.toReal / 2) < δ := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (half_pos hδr).le htop]
      exact half_lt_self hδr
    have hev := eventually_lt_of_limsup_lt ((hKb 1 one_pos).trans_lt hlt)
    refine ⟨R + 1, hev.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn.le⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hth
    obtain ⟨y, hy, hdy⟩ := Metric.mem_thickening_iff.1 hth
    have hyR : |y| ≤ R := by simpa [Real.dist_eq] using hR hy
    have : |X n ω| < R + 1 := by
      have := abs_sub_abs_le_abs_sub (X n ω) y
      rw [Real.dist_eq] at hdy
      linarith
    linarith

/-- `O_P(1) · o_P(1) = o_P(1)`. -/
theorem tendstoInMeasure_zero_mul_of_isBoundedInProbability {L R : ℕ → Ω → ℝ}
    (hL : IsBoundedInProbability μ L) (hR : TendstoInMeasure μ R atTop 0) :
    TendstoInMeasure μ (fun n ω => L n ω * R n ω) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs] at *
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨M, hM⟩ := hL (δ / 2) (ENNReal.half_pos hδ.ne')
  set M' := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRn := (ENNReal.tendsto_nhds_zero.1 (hR (ε / M') (div_pos hε hM'0))) (δ / 2)
    (ENNReal.half_pos hδ.ne')
  filter_upwards [hM, hRn] with n hn1 hn2
  calc μ {ω | ε ≤ |L n ω * R n ω|}
      ≤ μ ({ω | M ≤ |L n ω|} ∪ {ω | ε / M' ≤ |R n ω|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        have h1 : |L n ω| < M' := lt_of_lt_of_le hc.1 (le_max_left _ _)
        have h2 : |R n ω| * M' < ε := (lt_div_iff₀ hM'0).1 hc.2
        rw [abs_mul] at hω
        have : |L n ω| * |R n ω| ≤ M' * |R n ω| :=
          mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
        linarith
    _ ≤ μ {ω | M ≤ |L n ω|} + μ {ω | ε / M' ≤ |R n ω|} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn1 hn2
    _ = δ := ENNReal.add_halves δ

/-- Random variables tending to `0` in probability are bounded in probability. -/
theorem IsBoundedInProbability.of_tendstoInMeasure {X : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop 0) : IsBoundedInProbability μ X := by
  intro δ hδ
  rw [tendstoInMeasure_zero_iff_abs] at hX
  exact ⟨1, (ENNReal.tendsto_nhds_zero.1 (hX 1 one_pos)) δ hδ⟩

/-- Sums of variables bounded in probability are bounded in probability. -/
theorem IsBoundedInProbability.add {X Y : ℕ → Ω → ℝ} (hX : IsBoundedInProbability μ X)
    (hY : IsBoundedInProbability μ Y) :
    IsBoundedInProbability μ (fun n ω => X n ω + Y n ω) := by
  intro δ hδ
  obtain ⟨M₁, h₁⟩ := hX (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨M₂, h₂⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn1 hn2
  calc μ {ω | M₁ + M₂ ≤ |X n ω + Y n ω|}
      ≤ μ ({ω | M₁ ≤ |X n ω|} ∪ {ω | M₂ ≤ |Y n ω|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        have := abs_add_le (X n ω) (Y n ω)
        linarith [hc.1, hc.2]
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn1 hn2
    _ = δ := ENNReal.add_halves δ

/-- Multiplying by a bounded deterministic sequence preserves boundedness in probability. -/
theorem IsBoundedInProbability.const_mul {X : ℕ → Ω → ℝ} (hX : IsBoundedInProbability μ X)
    {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) :
    IsBoundedInProbability μ (fun n ω => c n * X n ω) := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hX δ hδ
  refine ⟨(|C| + 1) * |M|, ?_⟩
  filter_upwards [hM] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hcn : |c n| ≤ |C| + 1 := (hc n).trans ((le_abs_self C).trans (by linarith))
  by_contra hc'
  push Not at hc'
  have h1 : |c n| * |X n ω| ≤ (|C| + 1) * |X n ω| :=
    mul_le_mul_of_nonneg_right hcn (abs_nonneg _)
  have h2 : (|C| + 1) * |X n ω| < (|C| + 1) * |M| := by
    refine mul_lt_mul_of_pos_left (lt_of_lt_of_le hc' (le_abs_self M)) (by positivity)
  rw [abs_mul] at hω
  linarith

/-- Finite sums of variables bounded in probability are bounded in probability. -/
theorem IsBoundedInProbability.sum {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ}
    (hX : ∀ i ∈ s, IsBoundedInProbability μ (X i)) :
    IsBoundedInProbability μ (fun n ω => ∑ i ∈ s, X i n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using IsBoundedInProbability.of_tendstoInMeasure (μ := μ)
      (tendstoInMeasure_const_zero (a := fun _ => (0 : ℝ)) tendsto_const_nhds)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

/-- Absolute values of random variables tending to `0` in probability tend to `0` in
probability. -/
theorem tendstoInMeasure_zero_abs {X : ℕ → Ω → ℝ} (hX : TendstoInMeasure μ X atTop 0) :
    TendstoInMeasure μ (fun n ω => |X n ω|) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_abs] at *
  simpa only [abs_abs] using hX

/-- **The inversion step** (Step 1 of the proof of Theorem 3.1, DML2 case, pp. C53–C54, in
scalar form). Let `Ĵₙ − Jₙ → 0` in probability with `|Jₙ| ≥ c > 0`, and let
`Ĵₙ Dₙ = Uₙ − Sₙ` for all large `n`, where `Uₙ → 0` and `Sₙ − Lₙ → 0` in probability and
`Lₙ = O_P(1)`. Then `Dₙ + Jₙ⁻¹ Lₙ → 0` in probability.

In the application `Dₙ = √N(θ̃ − θ₀)`, `Ĵₙ = Ĵ₀`, `Uₙ = √N K⁻¹ ∑ₖ E_{n,k} ψ(W; θ̃, η̂_{0,k})`,
`Sₙ = √N K⁻¹ ∑ₖ E_{n,k} ψ(W; θ₀, η̂_{0,k})` and `Lₙ = N^{-1/2} ∑ᵢ ψ(Wᵢ; θ₀, η₀)`; the paper's
`(J₀ + R_{N,1})⁻¹ − J₀⁻¹ = O_P(N^{-1/2} + r_N)` is replaced by the `o_P(1)` bound. -/
theorem tendstoInMeasure_add_inv_mul_of_mul_eq_sub {Jh U S L D : ℕ → Ω → ℝ} {J : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hJ : ∀ n, c ≤ |J n|) (hJh : TendstoInMeasure μ (fun n ω => Jh n ω - J n) atTop 0)
    (hD : ∀ᶠ n in atTop, ∀ ω, Jh n ω * D n ω = U n ω - S n ω)
    (hU : TendstoInMeasure μ U atTop 0)
    (hSL : TendstoInMeasure μ (fun n ω => S n ω - L n ω) atTop 0)
    (hL : IsBoundedInProbability μ L) :
    TendstoInMeasure μ (fun n ω => D n ω + (J n)⁻¹ * L n ω) atTop 0 := by
  set A : ℕ → Set Ω := fun n => {ω | |Jh n ω - J n| < c / 2} with hAdef
  have hA : Tendsto (fun n => μ (A n)ᶜ) atTop (𝓝 0) := by
    have h := (tendstoInMeasure_zero_iff_abs.1 hJh) (c / 2) (half_pos hc)
    refine h.congr fun n => ?_
    congr 1
    ext ω
    simp [hAdef]
  have hY : TendstoInMeasure μ (fun n ω => (2 / c) * |U n ω| + ((2 / c) * |S n ω - L n ω| +
      (2 / c ^ 2) * |L n ω * (Jh n ω - J n)|)) atTop 0 := by
    refine tendstoInMeasure_zero_add ?_ (tendstoInMeasure_zero_add ?_ ?_)
    · exact tendstoInMeasure_zero_const_mul (c := fun _ => 2 / c) (C := |2 / c|)
        (tendstoInMeasure_zero_abs hU) fun _ => le_rfl
    · exact tendstoInMeasure_zero_const_mul (c := fun _ => 2 / c) (C := |2 / c|)
        (tendstoInMeasure_zero_abs hSL) fun _ => le_rfl
    · exact tendstoInMeasure_zero_const_mul (c := fun _ => 2 / c ^ 2) (C := |2 / c ^ 2|)
        (tendstoInMeasure_zero_abs
          (tendstoInMeasure_zero_mul_of_isBoundedInProbability hL hJh)) fun _ => le_rfl
  refine tendstoInMeasure_zero_of_abs_le_on hA hY ?_
  filter_upwards [hD] with n hn ω hω
  simp only [hAdef, Set.mem_ofPred_eq] at hω
  refine le_trans ?_ (le_abs_self _)
  have hJn := hJ n
  have hJ0 : J n ≠ 0 := fun h => by rw [h, abs_zero] at hJn; linarith
  have hJh : c / 2 ≤ |Jh n ω| := by
    have := abs_sub_abs_le_abs_sub (J n) (Jh n ω)
    rw [abs_sub_comm (J n)] at this
    linarith
  have hJh0 : Jh n ω ≠ 0 := fun h => by rw [h, abs_zero] at hJh; linarith
  have hDeq : D n ω = (U n ω - S n ω) / Jh n ω := by
    rw [eq_div_iff hJh0, mul_comm]; exact hn ω
  have hkey : D n ω + (J n)⁻¹ * L n ω = (U n ω - (S n ω - L n ω)) * (Jh n ω)⁻¹ +
      L n ω * (Jh n ω - J n) * ((Jh n ω)⁻¹ * (J n)⁻¹) := by
    rw [hDeq]; field_simp; ring
  have hinv1 : |(Jh n ω)⁻¹| ≤ 2 / c := by
    rw [abs_inv]
    calc |Jh n ω|⁻¹ ≤ (c / 2)⁻¹ := inv_anti₀ (half_pos hc) hJh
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
    _ = (2 / c) * |U n ω| + ((2 / c) * |S n ω - L n ω| +
        (2 / c ^ 2) * |L n ω * (Jh n ω - J n)|) := by rw [abs_mul (L n ω)]; ring

end InProbability

/-! ### Folds and the cross-fitting bounds -/

section Folds

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω}

/-- The observations of fold `k` of a sample `y` indexed by `[K] × [n]`. -/
def foldSample {K n : ℕ} (y : Fin K × Fin n → 𝒲) (k : Fin K) : Fin n → 𝒲 :=
  fun i => y (k, i)

/-- The empirical expectation over fold `k`, `E_{n,k} f = n⁻¹ ∑_{i ∈ I_k} f(Wᵢ)`
(Definition 3.1(c), p. C23). -/
noncomputable def foldMean {K n : ℕ} (y : Fin K × Fin n → 𝒲) (k : Fin K) (f : 𝒲 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f (y (k, i))

/-- `E_{n,k} f − P f = n^{-1/2} 𝔾_{n,k} f` for `n ≥ 1`. -/
theorem foldMean_sub_integral_eq {K n : ℕ} (hn : n ≠ 0) (P : Measure 𝒲)
    (y : Fin K × Fin n → 𝒲) (k : Fin K) (f : 𝒲 → ℝ) :
    foldMean y k f - ∫ w, f w ∂P = (Real.sqrt n)⁻¹ * empProc P f (foldSample y k) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  unfold foldMean empProc foldSample
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ← mul_inv, hs, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hn'.ne', one_mul]

/-- The observations of each fold of an i.i.d. sample indexed by `[K] × [n]` have the product
law `Pⁿ`. -/
theorem map_foldSample_eq_pi [IsProbabilityMeasure μ] {P : Measure 𝒲} {K n : ℕ}
    {X : Fin K × Fin n → Ω → 𝒲} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = P) (k : Fin K) :
    μ.map (fun ω => foldSample (fun j => X j ω) k) = Measure.pi fun _ : Fin n => P := by
  have h := hind.precomp (g := fun i : Fin n => (k, i)) (Prod.mk_right_injective k)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n => (hX (k, i)).aemeasurable] at h
  change μ.map (fun ω (i : Fin n) => X (k, i) ω) = _
  simpa only [hlaw] using h

theorem measurable_foldSample {K n : ℕ} {X : Fin K × Fin n → Ω → 𝒲}
    (hX : ∀ j, Measurable (X j)) (k : Fin K) :
    Measurable fun ω => foldSample (fun j => X j ω) k :=
  measurable_pi_iff.2 fun i => hX (k, i)

/-- **Cross-fitting with moments on the realization set** (Steps 2–3 of the proof of
Theorem 3.1, p. C56, in the form used there): as `tendstoInMeasure_empProc_crossFit_of_law`,
but with square-integrability and the bound `Pₙ hₙ(z, ·)² ≤ vₙ → 0` required only for `z` in
measurable sets `Tₙ` (the paper's `T_N`) with `Pr(η̂ₙ ∉ Tₙ) → 0`. The proof applies the
cross-fitting bound to `hₙ` truncated to `Tₙ`. -/
theorem tendstoInMeasure_empProc_crossFit_of_mem [IsProbabilityMeasure μ]
    {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒲}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ)
    {T : ℕ → Set 𝒵} (hT : ∀ n, MeasurableSet (T n))
    (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {h : ℕ → 𝒵 → 𝒲 → ℝ} (hh : ∀ n, Measurable (Function.uncurry (h n)))
    (hL2 : ∀ n, ∀ z ∈ T n, MemLp (h n z) 2 (P n)) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hV : ∀ n, ∀ z ∈ T n, ∫ w, h n z w ^ 2 ∂(P n) ≤ v n) :
    TendstoInMeasure μ (fun n ω => empProc (P n) (h n (Z n ω)) (S n ω)) atTop 0 := by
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
  have hV' : TendstoInMeasure μ (fun n ω => ∫ w, h' n (Z n ω) w ^ 2 ∂(P n)) atTop 0 := by
    refine tendstoInMeasure_zero_of_abs_le_const_on (A := fun _ => Set.univ)
      (a := fun n => |v n|) (by simp) (by simpa using hv.abs)
      (Eventually.of_forall fun n ω _ => ?_)
    rw [abs_of_nonneg (integral_nonneg fun w => sq_nonneg _)]
    by_cases hz : Z n ω ∈ T n
    · simpa [hh', hz] using (hV n _ hz).trans (le_abs_self _)
    · simp [hh', hz]
  have hconv := tendstoInMeasure_empProc_crossFit_of_law P hS hlaw hZ hind hh'm hL2' hV'
  refine tendstoInMeasure_zero_of_abs_le_on (A := fun n => {ω | Z n ω ∈ T n})
    (by simpa [Set.compl_ofPred] using hZT) hconv (Eventually.of_forall fun n ω hω => ?_)
  have : h' n (Z n ω) = h n (Z n ω) := by
    funext w; simp [hh', show Z n ω ∈ T n from hω]
  rw [this]

end Folds

section FoldBounds

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)]

/-- **The bound (A.13)** (Step 2 of the proof of Theorem 3.1, DML2 case, p. C55), in `o_P(1)`
form, for one fold `k`: `E_{n,k} gₙ(η̂ₙ, ·) − Jₙ → 0` in probability, where `η̂ₙ = Zₙ` is
independent of fold `k`, `Pr(η̂ₙ ∉ Tₙ) → 0`, and for `z ∈ Tₙ`: `Pₙ gₙ(z, ·)² ≤ C` and
`|Pₙ gₙ(z, ·) − Jₙ| ≤ rₙ → 0`. In the paper `gₙ = ψᵃ` and `Jₙ = J₀`; the two terms are
`I_{1,k} = n^{-1/2} 𝔾_{n,k} ψᵃ(·; η̂_{0,k})` (cross-fitting) and `I_{2,k} ≤ r_N`. -/
theorem tendstoInMeasure_foldMean_sub (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (X n) μ) (hlaw : ∀ n j, μ.map (X n j) = P n) (k : Fin K)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n))
    (hZind : ∀ n, IndepFun (Z n) (fun ω => foldSample (fun j => X n j ω) k) μ)
    {T : ℕ → Set 𝒵} (hT : ∀ n, MeasurableSet (T n))
    (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {g : ℕ → 𝒵 → 𝒲 → ℝ} (hg : ∀ n, Measurable (Function.uncurry (g n)))
    (hL2 : ∀ n, ∀ z ∈ T n, MemLp (g n z) 2 (P n)) {C : ℝ}
    (hmom : ∀ n, ∀ z ∈ T n, ∫ w, g n z w ^ 2 ∂(P n) ≤ C)
    {J r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hrate : ∀ n, ∀ z ∈ T n, |∫ w, g n z w ∂(P n) - J n| ≤ r n) :
    TendstoInMeasure μ (fun n ω => foldMean (fun j => X n j ω) k (g n (Z n ω)) - J n)
      atTop 0 := by
  set E : ℕ → Ω → ℝ := fun n ω => empProc (P n) (fun w => (Real.sqrt n)⁻¹ * g n (Z n ω) w)
      (foldSample (fun j => X n j ω) k) with hE
  have hEconv : TendstoInMeasure μ E atTop 0 := by
    refine tendstoInMeasure_empProc_crossFit_of_mem
      (S := fun n ω => foldSample (fun j => X n j ω) k)
      (fun n => measurable_foldSample (hX n) k)
      (fun n => map_foldSample_eq_pi (hX n) (hind n) (hlaw n) k)
      hZ hZind hT hZT (h := fun n z w => (Real.sqrt n)⁻¹ * g n z w)
      (fun n => measurable_const.mul (hg n)) (fun n z hz => (hL2 n z hz).const_mul _)
      (v := fun n => C * (n : ℝ)⁻¹) ?_ ?_
    · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    · intro n z hz
      simp_rw [mul_pow]
      rw [integral_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hmom n z hz) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hY : TendstoInMeasure μ (fun n ω => |E n ω| + |r n|) atTop 0 :=
    tendstoInMeasure_zero_add (tendstoInMeasure_zero_abs hEconv)
      (tendstoInMeasure_const_zero (by simpa using hr.abs))
  refine tendstoInMeasure_zero_of_abs_le_on (A := fun n => {ω | Z n ω ∈ T n})
    (by simpa [Set.compl_ofPred] using hZT) hY ?_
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
    _ ≤ |E n ω| + |r n| := add_le_add le_rfl ((hrate n _ hω').trans (le_abs_self _))
    _ ≤ _ := le_abs_self _

/-- **The bound (A.15)** (Step 3 of the proof of Theorem 3.1, DML2 case, pp. C55–C56), in
`o_P(1)` form, for one fold `k`, scaled by `√n`:
`√n E_{n,k} gₙ(η̂ₙ, ·) − 𝔾_{n,k} gₙ(z₀ₙ, ·) → 0` in probability. Here `gₙ(z, ·)` is the score
`ψ(·; θ₀, z)`, `z₀ₙ = η₀ ∈ Tₙ` with `Pₙ gₙ(z₀ₙ, ·) = 0`, and for `z ∈ Tₙ`:
`Pₙ (gₙ(z, ·) − gₙ(z₀ₙ, ·))² ≤ vₙ → 0` (the rate `(r′_N)²`) and the bias bound
`√n |Pₙ gₙ(z, ·)| ≤ bₙ → 0`. The two terms are `I_{3,k}` (cross-fitting) and `I_{4,k}` (the
bias, bounded through Neyman orthogonality on p. C56). -/
theorem tendstoInMeasure_sqrt_mul_foldMean_sub_empProc (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (X n) μ) (hlaw : ∀ n j, μ.map (X n j) = P n) (k : Fin K)
    {Z : ℕ → Ω → 𝒵} (hZ : ∀ n, Measurable (Z n))
    (hZind : ∀ n, IndepFun (Z n) (fun ω => foldSample (fun j => X n j ω) k) μ)
    {T : ℕ → Set 𝒵} (hT : ∀ n, MeasurableSet (T n))
    (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {g : ℕ → 𝒵 → 𝒲 → ℝ} (hg : ∀ n, Measurable (Function.uncurry (g n)))
    {z₀ : ℕ → 𝒵} (hz₀ : ∀ n, z₀ n ∈ T n) (hL2 : ∀ n, ∀ z ∈ T n, MemLp (g n z) 2 (P n))
    (hmean : ∀ n, ∫ w, g n (z₀ n) w ∂(P n) = 0) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hV : ∀ n, ∀ z ∈ T n, ∫ w, (g n z w - g n (z₀ n) w) ^ 2 ∂(P n) ≤ v n)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hbias : ∀ n, ∀ z ∈ T n, Real.sqrt n * |∫ w, g n z w ∂(P n)| ≤ b n) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n * foldMean (fun j => X n j ω) k (g n (Z n ω)) -
      empProc (P n) (g n (z₀ n)) (foldSample (fun j => X n j ω) k)) atTop 0 := by
  set E : ℕ → Ω → ℝ := fun n ω => empProc (P n) (fun w => g n (Z n ω) w - g n (z₀ n) w)
      (foldSample (fun j => X n j ω) k) with hE
  have hEconv : TendstoInMeasure μ E atTop 0 :=
    tendstoInMeasure_empProc_crossFit_of_mem
      (S := fun n ω => foldSample (fun j => X n j ω) k)
      (fun n => measurable_foldSample (hX n) k)
      (fun n => map_foldSample_eq_pi (hX n) (hind n) (hlaw n) k)
      hZ hZind hT hZT (h := fun n z w => g n z w - g n (z₀ n) w)
      (fun n => (hg n).sub ((hg n).comp (measurable_const.prodMk measurable_snd)))
      (fun n z hz => (hL2 n z hz).sub (hL2 n _ (hz₀ n))) hv hV
  have hY : TendstoInMeasure μ (fun n ω => |E n ω| + |b n|) atTop 0 :=
    tendstoInMeasure_zero_add (tendstoInMeasure_zero_abs hEconv)
      (tendstoInMeasure_const_zero (by simpa using hb.abs))
  refine tendstoInMeasure_zero_of_abs_le_on (A := fun n => {ω | Z n ω ∈ T n})
    (by simpa [Set.compl_ofPred] using hZT) hY ?_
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
    _ ≤ |E n ω| + |b n| := by
        refine add_le_add le_rfl ?_
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (hbias n _ hω').trans (le_abs_self _)
    _ ≤ _ := le_abs_self _

/-- **The bound (A.7)/(A.20)** (Step 4 of the proof of Theorem 3.1, p. C56, by Chebyshev's
inequality), for one fold `k`: if `fₙ ∈ L²(Pₙ)` with `Pₙ fₙ² ≤ C`, then
`𝔾_{n,k} fₙ = O_P(1)`. -/
theorem isBoundedInProbability_empProc_fold (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (X n) μ) (hlaw : ∀ n j, μ.map (X n j) = P n) (k : Fin K)
    {f : ℕ → 𝒲 → ℝ} (hf : ∀ n, MemLp (f n) 2 (P n)) {C : ℝ}
    (hC : ∀ n, ∫ w, f n w ^ 2 ∂(P n) ≤ C) :
    IsBoundedInProbability μ
      (fun n ω => empProc (P n) (f n) (foldSample (fun j => X n j ω) k)) := by
  intro δ hδ
  have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal (|C| / M ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun M : ℝ => |C| / M ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨M, hM, hMpos⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 hlim δ hδ).and (eventually_gt_atTop 0)).exists
  refine ⟨M, Eventually.of_forall fun n => ?_⟩
  calc μ {ω | M ≤ |empProc (P n) (f n) (foldSample (fun j => X n j ω) k)|}
      ≤ (μ.map fun ω => foldSample (fun j => X n j ω) k) {y | M ≤ |empProc (P n) (f n) y|} :=
        Measure.le_map_apply (μ := μ) (measurable_foldSample (hX n) k).aemeasurable
          {y | M ≤ |empProc (P n) (f n) y|}
    _ = (Measure.pi fun _ : Fin n => P n) {y | M ≤ |empProc (P n) (f n) y|} := by
        rw [map_foldSample_eq_pi (hX n) (hind n) (hlaw n) k]
    _ ≤ ENNReal.ofReal ((∫ w, f n w ^ 2 ∂(P n)) / M ^ 2) :=
        measure_abs_empProc_ge_le (P n) (hf n) hMpos n
    _ ≤ ENNReal.ofReal (|C| / M ^ 2) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ((hC n).trans (le_abs_self _))
          (by positivity))
    _ ≤ δ := hM

end FoldBounds

/-! ### Moments -/

section Moments

variable {𝒲 : Type*} [MeasurableSpace 𝒲]

/-- `x² ≤ 1 + |x|^q` for `q ≥ 2`. -/
theorem sq_le_one_add_abs_rpow {q : ℝ} (hq : 2 ≤ q) (x : ℝ) : x ^ 2 ≤ 1 + |x| ^ q := by
  rcases le_or_gt |x| 1 with h | h
  · have : x ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith [Real.rpow_nonneg (abs_nonneg x) q]
  · have h2 : |x| ^ (2 : ℝ) ≤ |x| ^ q := Real.rpow_le_rpow_of_exponent_le h.le hq
    rw [Real.rpow_two, sq_abs] at h2
    linarith

/-- A function with `P |f|^q < ∞` for some `q ≥ 2` is in `L²(P)` (`P` finite). -/
theorem memLp_two_of_integrable_abs_rpow {P : Measure 𝒲} [IsFiniteMeasure P] {f : 𝒲 → ℝ}
    (hf : AEStronglyMeasurable f P) {q : ℝ} (hq : 2 ≤ q)
    (hi : Integrable (fun w => |f w| ^ q) P) : MemLp f 2 P := by
  rw [memLp_two_iff_integrable_sq hf]
  refine Integrable.mono' ((integrable_const 1).add hi) (hf.pow 2)
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_one_add_abs_rpow hq (f w)

/-- `P f² ≤ 1 + P |f|^q` for `q ≥ 2` (`P` a probability measure). -/
theorem integral_sq_le_one_add_integral_abs_rpow {P : Measure 𝒲} [IsProbabilityMeasure P]
    {f : 𝒲 → ℝ} (hf : AEStronglyMeasurable f P) {q : ℝ} (hq : 2 ≤ q)
    (hi : Integrable (fun w => |f w| ^ q) P) :
    ∫ w, f w ^ 2 ∂P ≤ 1 + ∫ w, |f w| ^ q ∂P := by
  have h := integral_mono (memLp_two_of_integrable_abs_rpow hf hq hi).integrable_sq
    ((integrable_const 1).add hi) fun w => sq_le_one_add_abs_rpow hq (f w)
  simpa [integral_add (integrable_const _) hi] using h

/-- `|x|^q = x² |x|^{q−2}`. -/
theorem abs_rpow_eq_sq_mul {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |x| ^ q = x ^ 2 * |x| ^ (q - 2) := by
  have h : (2 : ℝ) + (q - 2) ≠ 0 := by linarith
  rw [← sq_abs x, ← Real.rpow_two, ← Real.rpow_add' (abs_nonneg x) h]
  congr 1; ring

/-- The Lyapunov bound on the Lindeberg integrand: `y² 1{|y| > ε} ≤ |y|^q / ε^{q−2}` for
`q ≥ 2`. -/
theorem indicator_sq_le_abs_rpow_div {ε q : ℝ} (hε : 0 < ε) (hq : 2 ≤ q) (y : ℝ) :
    {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) y ≤ |y| ^ q / ε ^ (q - 2) := by
  have hεq : 0 < ε ^ (q - 2) := Real.rpow_pos_of_pos hε _
  by_cases hy : ε < |y|
  · rw [Set.indicator_of_mem (by exact hy), le_div_iff₀ hεq,
      abs_rpow_eq_sq_mul (by linarith) y]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hy.le (by linarith))
      (sq_nonneg _)
  · rw [Set.indicator_of_notMem (by exact hy)]
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hεq.le

end Moments

/-! ### The linear score and the DML estimators -/

section Estimators

variable {𝒲 𝒵 : Type*}

/-- The linear score `ψ(w; θ, η) = ψᵃ(w; η) θ + ψᵇ(w; η)` of display (3.6), p. C24. -/
def linearScore (ψa ψb : 𝒵 → 𝒲 → ℝ) (θ : ℝ) (z : 𝒵) (w : 𝒲) : ℝ :=
  ψa z w * θ + ψb z w

theorem measurable_linearScore [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] {ψa ψb : 𝒵 → 𝒲 → ℝ}
    (ha : Measurable (Function.uncurry ψa))
    (hb : Measurable (Function.uncurry ψb)) (θ : ℝ) :
    Measurable (Function.uncurry (linearScore ψa ψb θ)) :=
  (ha.mul_const θ).add hb

theorem foldMean_linearScore {K n : ℕ} (ψa ψb : 𝒵 → 𝒲 → ℝ) (θ : ℝ)
    (y : Fin K × Fin n → 𝒲) (k : Fin K) (z : 𝒵) :
    foldMean y k (linearScore ψa ψb θ z) = foldMean y k (ψa z) * θ + foldMean y k (ψb z) := by
  unfold foldMean linearScore
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- The pooled Jacobian `Ĵ₀ = K⁻¹ ∑ₖ E_{n,k} ψᵃ(W; η̂_{0,k})` (Step 1, p. C53). -/
noncomputable def dmlJacobian {K n : ℕ} (ψa : 𝒵 → 𝒲 → ℝ) (y : Fin K × Fin n → 𝒲)
    (z : Fin K → 𝒵) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k, foldMean y k (ψa (z k))

/-- The pooled DML2 estimating function `θ ↦ K⁻¹ ∑ₖ E_{n,k} ψ(W; θ, η̂_{0,k})` of (3.4),
p. C23. -/
noncomputable def dml2Score {K n : ℕ} (ψa ψb : 𝒵 → 𝒲 → ℝ) (y : Fin K × Fin n → 𝒲)
    (z : Fin K → 𝒵) (θ : ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k, foldMean y k (linearScore ψa ψb θ (z k))

theorem dml2Score_sub {K n : ℕ} (ψa ψb : 𝒵 → 𝒲 → ℝ) (y : Fin K × Fin n → 𝒲)
    (z : Fin K → 𝒵) (θ θ' : ℝ) :
    dml2Score ψa ψb y z θ - dml2Score ψa ψb y z θ' = dmlJacobian ψa y z * (θ - θ') := by
  simp only [dml2Score, dmlJacobian, foldMean_linearScore, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

/-- **The DML2 estimator** (Definition 3.2, p. C23): `θ̃` is an approximate `ε`-solution of
(3.4) in the sense of (3.5), the infimum being over `Θ = ℝ`. -/
def IsDML2Estimate {K n : ℕ} (ψa ψb : 𝒵 → 𝒲 → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵)
    (ε θ : ℝ) : Prop :=
  ∀ θ', |dml2Score ψa ψb y z θ| ≤ |dml2Score ψa ψb y z θ'| + ε

/-- If the pooled Jacobian is invertible, a DML2 estimate solves (3.4) up to `ε`. -/
theorem IsDML2Estimate.abs_dml2Score_le {K n : ℕ} {ψa ψb : 𝒵 → 𝒲 → ℝ}
    {y : Fin K × Fin n → 𝒲} {z : Fin K → 𝒵} {ε θ : ℝ} (h : IsDML2Estimate ψa ψb y z ε θ)
    (hJ : dmlJacobian ψa y z ≠ 0) : |dml2Score ψa ψb y z θ| ≤ ε := by
  set θ' := θ - dml2Score ψa ψb y z θ / dmlJacobian ψa y z
  have h0 : dml2Score ψa ψb y z θ' = 0 := by
    have := dml2Score_sub ψa ψb y z θ θ'
    have h' : dmlJacobian ψa y z * (θ - θ') = dml2Score ψa ψb y z θ := by
      simp only [θ']; field_simp; ring
    linarith
  simpa [h0] using h θ'

/-- An exact solution of (3.4) exists when the pooled Jacobian is invertible; it is a DML2
estimate with `ε = 0`. -/
theorem isDML2Estimate_of_dml2Score_eq_zero {K n : ℕ} {ψa ψb : 𝒵 → 𝒲 → ℝ}
    {y : Fin K × Fin n → 𝒲} {z : Fin K → 𝒵} {θ : ℝ} (h : dml2Score ψa ψb y z θ = 0) :
    IsDML2Estimate ψa ψb y z 0 θ := fun θ' => by
  rw [h, abs_zero, add_zero]; exact abs_nonneg _

theorem foldMean_linearScore_sub {K n : ℕ} (ψa ψb : 𝒵 → 𝒲 → ℝ) (y : Fin K × Fin n → 𝒲)
    (k : Fin K) (z : 𝒵) (θ θ' : ℝ) :
    foldMean y k (linearScore ψa ψb θ z) - foldMean y k (linearScore ψa ψb θ' z) =
      foldMean y k (ψa z) * (θ - θ') := by
  rw [foldMean_linearScore, foldMean_linearScore]; ring

/-- **The DML1 fold estimates** (Definition 3.1(c), p. C23): for every fold `k`, `θ̌ₖ` is an
approximate `ε`-solution of (3.1) in the sense of (3.2), over `Θ = ℝ`. The DML1 estimator is
`θ̃ = K⁻¹ ∑ₖ θ̌ₖ` (3.3). -/
def IsDML1Estimate {K n : ℕ} (ψa ψb : 𝒵 → 𝒲 → ℝ) (y : Fin K × Fin n → 𝒲) (z : Fin K → 𝒵)
    (ε : ℝ) (θ : Fin K → ℝ) : Prop :=
  ∀ k θ', |foldMean y k (linearScore ψa ψb (θ k) (z k))| ≤
    |foldMean y k (linearScore ψa ψb θ' (z k))| + ε

/-- If the fold Jacobian is invertible, a DML1 fold estimate solves (3.1) up to `ε`. -/
theorem IsDML1Estimate.abs_foldMean_le {K n : ℕ} {ψa ψb : 𝒵 → 𝒲 → ℝ}
    {y : Fin K × Fin n → 𝒲} {z : Fin K → 𝒵} {ε : ℝ} {θ : Fin K → ℝ}
    (h : IsDML1Estimate ψa ψb y z ε θ) (k : Fin K) (hJ : foldMean y k (ψa (z k)) ≠ 0) :
    |foldMean y k (linearScore ψa ψb (θ k) (z k))| ≤ ε := by
  set θ' := θ k - foldMean y k (linearScore ψa ψb (θ k) (z k)) / foldMean y k (ψa (z k))
  have h0 : foldMean y k (linearScore ψa ψb θ' (z k)) = 0 := by
    have := foldMean_linearScore_sub ψa ψb y k (z k) (θ k) θ'
    have h' : foldMean y k (ψa (z k)) * (θ k - θ') =
        foldMean y k (linearScore ψa ψb (θ k) (z k)) := by
      simp only [θ']; field_simp; ring
    linarith
  simpa [h0] using h k θ'

end Estimators

/-! ### Assumptions 3.1 and 3.2 -/

section Assumptions

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]

/-- **The cross-fitting sampling scheme** (Definitions 3.1–3.2(a)–(b), p. C23) along a sequence
of laws `Pₙ`: for each fold size `n` the observations `X n j`, `j ∈ [K] × [n]`, are independent
with law `Pₙ`, and the nuisance estimate `Z n k = η̂_{0,k}` of fold `k` is independent of the
observations of fold `k`. This independence is assumed here, not derived from the paper's
construction `η̂_{0,k} = η̂_0((Wᵢ)_{i ∈ I_k^c})`; `CrossFitSample.of_outOfFold` derives it when
`Z n k` is a measurable function of the observations outside fold `k`. -/
structure CrossFitSample (μ : Measure Ω) (K : ℕ) (X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲)
    (P : ℕ → Measure 𝒲) (Z : ℕ → Fin K → Ω → 𝒵) : Prop where
  measurable_sample : ∀ n j, Measurable (X n j)
  iIndepFun_sample : ∀ n, iIndepFun (X n) μ
  map_sample : ∀ n j, μ.map (X n j) = P n
  measurable_nuisance : ∀ n k, Measurable (Z n k)
  indepFun_nuisance : ∀ n k, IndepFun (Z n k) (fun ω => foldSample (fun j => X n j ω) k) μ

/-- **Cross-fitting with out-of-fold nuisance estimates** (Definitions 3.1–3.2(b), p. C23):
if the observations are independent with law `Pₙ` and `η̂_{0,k} = gₙₖ((Wⱼ)_{j ∉ I_k})` is a
measurable function of the observations outside fold `k`, then `CrossFitSample` holds; the
independence of `η̂_{0,k}` from fold `k` follows from independence on disjoint index sets. -/
theorem CrossFitSample.of_outOfFold {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲} {P : ℕ → Measure 𝒲}
    (hX : ∀ n j, Measurable (X n j)) (hind : ∀ n, iIndepFun (X n) μ)
    (hlaw : ∀ n j, μ.map (X n j) = P n)
    {g : (n : ℕ) → (k : Fin K) → ({j : Fin K × Fin n // j.1 ≠ k} → 𝒲) → 𝒵}
    (hg : ∀ n k, Measurable (g n k)) :
    CrossFitSample μ K X P (fun n k ω => g n k (fun j => X n j.1 ω)) where
  measurable_sample := hX
  iIndepFun_sample := hind
  map_sample := hlaw
  measurable_nuisance n k :=
    (hg n k).comp (measurable_pi_iff.2 fun j => hX n j.1)
  indepFun_nuisance n k := by
    classical
    set S : Finset (Fin K × Fin n) := Finset.univ.filter fun j => j.1 ≠ k
    set T : Finset (Fin K × Fin n) := Finset.univ.filter fun j => j.1 = k
    have hST : Disjoint S T := Finset.disjoint_filter.2 fun j _ h1 h2 => h1 h2
    have h := (hind n).indepFun_finset S T hST (hX n)
    have hφ : Measurable fun y : S → 𝒲 =>
        g n k (fun j => y ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩⟩) :=
      (hg n k).comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
    have hψ : Measurable fun (y : T → 𝒲) (i : Fin n) =>
        y ⟨(k, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩ :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    exact h.comp hφ hψ

/-- **Assumptions 3.1 and 3.2(b)–(d)** (pp. C24–C25) for a linear score along a sequence of
laws `Pₙ` (the paper's `P_N ∈ 𝒫_N`, `N = K n`), with constants `c₀ > 0`, `c₁`, `q > 2` and a
sequence `δₙ → 0`; the realization sets `Tₙ` contain `η₀ₙ`. The part of Assumption 3.2(a)
about the estimator, `Pr(η̂_{0,k} ∉ T_N) ≤ Δ_N → 0`, is a separate hypothesis of the theorems.

* `integral_score`: Assumption 3.1(a), `Pₙ ψ(·; θ₀, η₀) = 0`.
* `jacobian_bounds`: Assumption 3.1(e) in the scalar case, `c₀ ≤ |J₀| ≤ c₁`.
* `bias`: `√n |Pₙ ψ(·; θ₀, η)| ≤ δₙ` for `η ∈ Tₙ`. This replaces Assumption 3.1(c)–(d)
  (Neyman `λ_N` near-orthogonality) and the bound on `λ′_N` in Assumption 3.2(c). The paper
  (p. C56) bounds `I_{4,k}` by `√n (λ_N + λ′_N)`; since `λ_N, λ′_N ≤ δ_N N^{-1/2}`, this is
  `≤ 2 δ_N / √K ≤ 2 δ_N`, so the field holds with `δₙ := 2 δ_{Kn}`, which keeps the other
  fields true. `bias_le_of_gateaux` derives it from those conditions.
* `moment_score`, `moment_ψa`: Assumption 3.2(b), `m_N ≤ c₁` and `m′_N ≤ c₁`, as
  `Pₙ |·|^q ≤ c₁^q` with integrability.
* `rate_jacobian`, `rate_score`: Assumption 3.2(c), `r_N ≤ δ_N` and `r′_N ≤ δ_N`.
* `variance_lower`: Assumption 3.2(d), `Pₙ ψ(·; θ₀, η₀)² ≥ c₀`.

Measurability of the score components and of `Tₙ` is assumed; the paper leaves it implicit. -/
structure LinearScoreAssumptions (P : ℕ → Measure 𝒲) (ψa ψb : 𝒵 → 𝒲 → ℝ) (θ₀ : ℕ → ℝ)
    (η₀ : ℕ → 𝒵) (T : ℕ → Set 𝒵) (c₀ c₁ q : ℝ) (δ : ℕ → ℝ) : Prop where
  c₀_pos : 0 < c₀
  two_lt_q : 2 < q
  tendsto_δ : Tendsto δ atTop (𝓝 0)
  measurable_ψa : Measurable (Function.uncurry ψa)
  measurable_ψb : Measurable (Function.uncurry ψb)
  integral_score : ∀ n, ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ∂(P n) = 0
  jacobian_bounds : ∀ n, c₀ ≤ |∫ w, ψa (η₀ n) w ∂(P n)| ∧ |∫ w, ψa (η₀ n) w ∂(P n)| ≤ c₁
  bias : ∀ n, ∀ z ∈ T n, Real.sqrt n * |∫ w, linearScore ψa ψb (θ₀ n) z w ∂(P n)| ≤ δ n
  measurableSet_T : ∀ n, MeasurableSet (T n)
  mem_T : ∀ n, η₀ n ∈ T n
  integrable_score : ∀ n, ∀ z ∈ T n,
    Integrable (fun w => |linearScore ψa ψb (θ₀ n) z w| ^ q) (P n)
  moment_score : ∀ n, ∀ z ∈ T n, ∫ w, |linearScore ψa ψb (θ₀ n) z w| ^ q ∂(P n) ≤ c₁ ^ q
  integrable_ψa : ∀ n, ∀ z ∈ T n, Integrable (fun w => |ψa z w| ^ q) (P n)
  moment_ψa : ∀ n, ∀ z ∈ T n, ∫ w, |ψa z w| ^ q ∂(P n) ≤ c₁ ^ q
  rate_jacobian : ∀ n, ∀ z ∈ T n,
    |∫ w, ψa z w ∂(P n) - ∫ w, ψa (η₀ n) w ∂(P n)| ≤ δ n
  rate_score : ∀ n, ∀ z ∈ T n, ∫ w, (linearScore ψa ψb (θ₀ n) z w -
    linearScore ψa ψb (θ₀ n) (η₀ n) w) ^ 2 ∂(P n) ≤ δ n ^ 2
  variance_lower : ∀ n, c₀ ≤ ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)

/-- The Jacobian `J₀ = Pₙ ψᵃ(·; η₀)` (Assumption 3.1(e)). -/
noncomputable def trueJacobian (P : ℕ → Measure 𝒲) (ψa : 𝒵 → 𝒲 → ℝ) (η₀ : ℕ → 𝒵) (n : ℕ) :
    ℝ :=
  ∫ w, ψa (η₀ n) w ∂(P n)

/-- The asymptotic standard deviation `σ = |J₀|⁻¹ (Pₙ ψ(·; θ₀, η₀)²)^{1/2}`, the nonnegative
square root of `σ² = J₀⁻¹ Pₙ[ψ ψ′] (J₀⁻¹)′` of Theorem 3.1 in the scalar case. -/
noncomputable def dmlSigma (P : ℕ → Measure 𝒲) (ψa ψb : 𝒵 → 𝒲 → ℝ) (θ₀ : ℕ → ℝ)
    (η₀ : ℕ → 𝒵) (n : ℕ) : ℝ :=
  |trueJacobian P ψa η₀ n|⁻¹ *
    Real.sqrt (∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n))

/-- The influence function `ψ̄ = −σ⁻¹ J₀⁻¹ ψ(·; θ₀, η₀)` of Theorem 3.1. -/
noncomputable def dmlInfluence (P : ℕ → Measure 𝒲) (ψa ψb : 𝒵 → 𝒲 → ℝ) (θ₀ : ℕ → ℝ)
    (η₀ : ℕ → 𝒵) (n : ℕ) (w : 𝒲) : ℝ :=
  -((dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (trueJacobian P ψa η₀ n)⁻¹) *
    linearScore ψa ψb (θ₀ n) (η₀ n) w

variable {P : ℕ → Measure 𝒲} {ψa ψb : 𝒵 → 𝒲 → ℝ} {θ₀ : ℕ → ℝ} {η₀ : ℕ → 𝒵}
  {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ} {δ : ℕ → ℝ}

namespace LinearScoreAssumptions

variable [∀ n, IsProbabilityMeasure (P n)]
  (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
include hA

theorem memLp_ψa (n : ℕ) (z : 𝒵) (hz : z ∈ T n) : MemLp (ψa z) 2 (P n) :=
  memLp_two_of_integrable_abs_rpow
    (hA.measurable_ψa.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    hA.two_lt_q.le (hA.integrable_ψa n z hz)

theorem integral_ψa_sq_le (n : ℕ) (z : 𝒵) (hz : z ∈ T n) :
    ∫ w, ψa z w ^ 2 ∂(P n) ≤ 1 + c₁ ^ q := by
  have hm : Measurable (ψa z) := hA.measurable_ψa.comp (measurable_const.prodMk measurable_id)
  exact (integral_sq_le_one_add_integral_abs_rpow (f := ψa z) hm.aestronglyMeasurable
    hA.two_lt_q.le (hA.integrable_ψa n z hz)).trans (by linarith [hA.moment_ψa n z hz])

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem measurable_score (n : ℕ) (z : 𝒵) : Measurable (linearScore ψa ψb (θ₀ n) z) :=
  (measurable_linearScore hA.measurable_ψa hA.measurable_ψb (θ₀ n)).comp
    (measurable_const.prodMk measurable_id)

theorem memLp_score (n : ℕ) (z : 𝒵) (hz : z ∈ T n) :
    MemLp (linearScore ψa ψb (θ₀ n) z) 2 (P n) :=
  memLp_two_of_integrable_abs_rpow (hA.measurable_score n z).aestronglyMeasurable
    hA.two_lt_q.le (hA.integrable_score n z hz)

theorem integral_score_sq_le (n : ℕ) :
    ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n) ≤ 1 + c₁ ^ q :=
  (integral_sq_le_one_add_integral_abs_rpow (hA.measurable_score n _).aestronglyMeasurable
    hA.two_lt_q.le (hA.integrable_score n _ (hA.mem_T n))).trans
    (by linarith [hA.moment_score n _ (hA.mem_T n)])

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem trueJacobian_ne_zero (n : ℕ) : trueJacobian P ψa η₀ n ≠ 0 := fun h => by
  have := (hA.jacobian_bounds n).1
  rw [← trueJacobian, h, abs_zero] at this
  linarith [hA.c₀_pos]

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem sqrt_variance_pos (n : ℕ) :
    0 < Real.sqrt (∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)) :=
  Real.sqrt_pos.2 (lt_of_lt_of_le hA.c₀_pos (hA.variance_lower n))

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- `σ |J₀| = (P ψ₀²)^{1/2}`. -/
theorem dmlSigma_mul_abs (n : ℕ) :
    dmlSigma P ψa ψb θ₀ η₀ n * |trueJacobian P ψa η₀ n| =
      Real.sqrt (∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)) := by
  have h := abs_pos.2 (hA.trueJacobian_ne_zero n)
  unfold dmlSigma
  field_simp

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem dmlSigma_pos (n : ℕ) : 0 < dmlSigma P ψa ψb θ₀ η₀ n :=
  mul_pos (inv_pos.2 (abs_pos.2 (hA.trueJacobian_ne_zero n))) (hA.sqrt_variance_pos n)

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- `σ⁻¹ ≤ c₁ / √c₀` (Step 5 of the proof of Theorem 3.1, p. C56, scalar case). -/
theorem abs_inv_dmlSigma_le (n : ℕ) :
    |(dmlSigma P ψa ψb θ₀ η₀ n)⁻¹| ≤ c₁ / Real.sqrt c₀ := by
  have hs := hA.dmlSigma_pos n
  have hv := hA.sqrt_variance_pos n
  have hc0 : 0 < Real.sqrt c₀ := Real.sqrt_pos.2 hA.c₀_pos
  have hsv : Real.sqrt c₀ ≤ Real.sqrt (∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)) :=
    Real.sqrt_le_sqrt (hA.variance_lower n)
  rw [abs_of_pos (inv_pos.2 hs)]
  have heq : (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ = |trueJacobian P ψa η₀ n| /
      Real.sqrt (∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)) := by
    have hJ := abs_pos.2 (hA.trueJacobian_ne_zero n)
    rw [← hA.dmlSigma_mul_abs n]
    field_simp
  rw [heq]
  calc |trueJacobian P ψa η₀ n| /
        Real.sqrt (∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n))
      ≤ c₁ / Real.sqrt (∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ^ 2 ∂(P n)) :=
        div_le_div_of_nonneg_right (hA.jacobian_bounds n).2 hv.le
    _ ≤ c₁ / Real.sqrt c₀ := by
        have hc1 : 0 ≤ c₁ := le_trans (abs_nonneg _) (hA.jacobian_bounds n).2
        exact div_le_div_of_nonneg_left hc1 hc0 hsv

end LinearScoreAssumptions

end Assumptions

/-! ### Theorem 3.1 -/

section Theorem31

theorem inv_mul_sum_sub_const {K : ℕ} (hK : (K : ℝ) ≠ 0) (a : Fin K → ℝ) (c : ℝ) :
    (K : ℝ)⁻¹ * ∑ k, (a k - c) = (K : ℝ)⁻¹ * ∑ k, a k - c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem sqrt_mul_mul_inv_mul {K : ℕ} (hK : 0 < K) (n : ℕ) (x : ℝ) :
    Real.sqrt (K * n) * ((K : ℝ)⁻¹ * x) = (Real.sqrt K)⁻¹ * (Real.sqrt n * x) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hs : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK'.le
  have hs0 : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK').ne'
  rw [Real.sqrt_mul hK'.le]
  generalize Real.sqrt K = s at hs hs0 ⊢
  rw [← hs]
  field_simp

/-- `K^{-1/2} ∑ₖ 𝔾_{n,k} f = N^{-1/2} ∑ᵢ f(Wᵢ)` when `P f = 0`. -/
theorem sum_empProc_foldSample_eq {𝒲 : Type*} [MeasurableSpace 𝒲] {K n : ℕ}
    (P : Measure 𝒲) {f : 𝒲 → ℝ} (hf : ∫ w, f w ∂P = 0) (y : Fin K × Fin n → 𝒲) :
    (Real.sqrt K)⁻¹ * ∑ k, empProc P f (foldSample y k) =
      (Real.sqrt (K * n))⁻¹ * ∑ j, f (y j) := by
  simp only [empProc, foldSample, hf, sub_zero]
  rw [Fintype.sum_prod_type, Real.sqrt_mul (Nat.cast_nonneg K), mul_inv, ← Finset.mul_sum]
  ring

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa ψb : 𝒵 → 𝒲 → ℝ} {θ₀ : ℕ → ℝ} {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ}
  {δ : ℕ → ℝ}

omit [IsProbabilityMeasure μ] in
theorem tendsto_measure_compl_abs_lt {Y : ℕ → Ω → ℝ} (hY : TendstoInMeasure μ Y atTop 0)
    {c : ℝ} (hc : 0 < c) : Tendsto (fun n => μ {ω | |Y n ω| < c}ᶜ) atTop (𝓝 0) := by
  refine ((tendstoInMeasure_zero_iff_abs.1 hY) c hc).congr fun n => ?_
  congr 1
  ext ω
  simp

omit [IsProbabilityMeasure μ] in
theorem integral_comp_of_map_eq {Y : Ω → 𝒲} (hY : Measurable Y) {Q : Measure 𝒲}
    (hlaw : μ.map Y = Q) {f : 𝒲 → ℝ} (hf : Measurable f) :
    ∫ ω, f (Y ω) ∂μ = ∫ w, f w ∂Q := by
  rw [← hlaw, integral_map hY.aemeasurable hf.aestronglyMeasurable]

/-- Step 2 (A.13) for fold `k` under `CrossFitSample` and `LinearScoreAssumptions`. -/
theorem tendstoInMeasure_foldJacobian_sub (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) (k : Fin K) :
    TendstoInMeasure μ (fun n ω => foldMean (fun j => X n j ω) k (ψa (Z n k ω)) -
      trueJacobian P ψa η₀ n) atTop 0 :=
  tendstoInMeasure_foldMean_sub (g := fun _ => ψa) hS.measurable_sample hS.iIndepFun_sample
    hS.map_sample k (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k)
    hA.measurableSet_T (hZT k) (fun _ => hA.measurable_ψa) hA.memLp_ψa hA.integral_ψa_sq_le
    hA.tendsto_δ hA.rate_jacobian

/-- Step 3 (A.15) for fold `k` under `CrossFitSample` and `LinearScoreAssumptions`. -/
theorem tendstoInMeasure_foldScore_sub (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0)) (k : Fin K) :
    TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n *
      foldMean (fun j => X n j ω) k (linearScore ψa ψb (θ₀ n) (Z n k ω)) -
      empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n)) (foldSample (fun j => X n j ω) k))
      atTop 0 :=
  tendstoInMeasure_sqrt_mul_foldMean_sub_empProc (g := fun n => linearScore ψa ψb (θ₀ n))
    hS.measurable_sample hS.iIndepFun_sample hS.map_sample k
    (fun n => hS.measurable_nuisance n k) (fun n => hS.indepFun_nuisance n k)
    hA.measurableSet_T (hZT k)
    (fun n => measurable_linearScore hA.measurable_ψa hA.measurable_ψb (θ₀ n)) hA.mem_T
    hA.memLp_score hA.integral_score (v := fun n => δ n ^ 2)
    (by simpa using hA.tendsto_δ.pow 2) hA.rate_score hA.tendsto_δ hA.bias

/-- Step 4 (A.20) for fold `k` under `CrossFitSample` and `LinearScoreAssumptions`. -/
theorem isBoundedInProbability_foldScore (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) (k : Fin K) :
    IsBoundedInProbability μ (fun n ω =>
      empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n)) (foldSample (fun j => X n j ω) k)) :=
  isBoundedInProbability_empProc_fold hS.measurable_sample hS.iIndepFun_sample hS.map_sample k
    (fun n => hA.memLp_score n _ (hA.mem_T n)) hA.integral_score_sq_le

/-- **Theorem 3.1, DML2 case** (p. C26, display (3.10), with an `o_P(1)` remainder; proof
pp. C53–C56), scalar parameter, along an arbitrary sequence of laws: under the cross-fitting
scheme, Assumptions 3.1–3.2 (`LinearScoreAssumptions`), `Pr(η̂_{0,k} ∉ T_N) → 0` for every
fold, and `√N εₙ → 0`, every DML2 estimate `θ̃` (Definition 3.2) satisfies
`√N σ⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) → 0` in probability, where `N = K n`. -/
theorem tendstoInMeasure_sqrt_mul_dml2_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω)) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0 := by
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
  have hJh : TendstoInMeasure μ (fun n ω => Jh n ω - J n) atTop 0 := by
    have h := tendstoInMeasure_zero_const_mul (c := fun _ => (K : ℝ)⁻¹) (C := |(K : ℝ)⁻¹|)
      (tendstoInMeasure_zero_sum Finset.univ fun k _ =>
        tendstoInMeasure_foldJacobian_sub hS hA hZT k) fun _ => le_rfl
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hJhdef, dmlJacobian]
    exact inv_mul_sum_sub_const hK0 _ _
  have hL : IsBoundedInProbability μ L :=
    (IsBoundedInProbability.sum Finset.univ fun k _ =>
      isBoundedInProbability_foldScore hS hA k).const_mul
      (c := fun _ => (Real.sqrt K)⁻¹) (C := |(Real.sqrt K)⁻¹|) fun _ => le_rfl
  have hSL : TendstoInMeasure μ (fun n ω => Sc n ω - L n ω) atTop 0 := by
    have h := tendstoInMeasure_zero_const_mul (c := fun _ => (Real.sqrt K)⁻¹)
      (C := |(Real.sqrt K)⁻¹|) (tendstoInMeasure_zero_sum Finset.univ fun k _ =>
        tendstoInMeasure_foldScore_sub hS hA hZT k) fun _ => le_rfl
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only [hScdef, hLdef, dml2Score]
    rw [sqrt_mul_mul_inv_mul hK, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
  have hU : TendstoInMeasure μ U atTop 0 := by
    refine tendstoInMeasure_zero_of_abs_le_const_on
      (A := fun n => {ω | |Jh n ω - J n| < c₀ / 2})
      (tendsto_measure_compl_abs_lt hJh (half_pos hA.c₀_pos))
      (a := fun n => |Real.sqrt (K * n) * ε n|) (by simpa using hε.abs)
      (Eventually.of_forall fun n ω hω => ?_)
    have hω' : |Jh n ω - J n| < c₀ / 2 := hω
    have hJn := (hA.jacobian_bounds n).1
    have hJh0 : Jh n ω ≠ 0 := by
      intro h0
      rw [h0, zero_sub, abs_neg] at hω'
      change c₀ ≤ |J n| at hJn
      linarith [hA.c₀_pos]
    have hle := (hθ n ω).abs_dml2Score_le hJh0
    simp only [hUdef]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hle.trans (le_abs_self _)) (Real.sqrt_nonneg _)
  have hD : ∀ᶠ n in atTop, ∀ ω, Jh n ω * D n ω = U n ω - Sc n ω :=
    Eventually.of_forall fun n ω => by
      simp only [hJhdef, hDdef, hUdef, hScdef]
      rw [← mul_sub, dml2Score_sub]
      ring
  have key := tendstoInMeasure_add_inv_mul_of_mul_eq_sub hA.c₀_pos
    (fun n => (hA.jacobian_bounds n).1) hJh hD
    hU hSL hL
  have final := tendstoInMeasure_zero_const_mul (c := fun n => (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹)
    key hA.abs_inv_dmlSigma_le
  refine final.congr_left fun n => Eventually.of_forall fun ω => ?_
  have hLeq : L n ω = (Real.sqrt (K * n))⁻¹ *
      ∑ j, linearScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) :=
    sum_empProc_foldSample_eq (P n) (hA.integral_score n) (fun j => X n j ω)
  simp only [dmlInfluence, ← Finset.mul_sum]
  rw [hLeq]
  simp only [hDdef, trueJacobian]
  ring

/-- **The central limit theorem for the influence term** (Theorem 3.1, p. C26, via the
Lindeberg–Feller theorem as on p. C55): `N^{-1/2} ∑ᵢ ψ̄(Wᵢ) ⇝ N(0, 1)` along the sequence `Pₙ`.
The Lindeberg condition follows from the bound `Pₙ |ψ₀|^q ≤ c₁^q` with `q > 2`
(Assumption 3.2(b)) and `Pₙ ψ₀² ≥ c₀` (Assumption 3.2(d)). -/
theorem tendstoInDistribution_sum_dmlInfluence (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  set ψ₀ : ℕ → 𝒲 → ℝ := fun n => linearScore ψa ψb (θ₀ n) (η₀ n) with hψ₀
  set V : ℕ → ℝ := fun n => ∫ w, ψ₀ n w ^ 2 ∂(P n) with hVdef
  set s : ℕ → ℝ := fun n => (Real.sqrt (K * n))⁻¹ *
    ((dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (trueJacobian P ψa η₀ n)⁻¹) with hsdef
  have hV0 : ∀ n, 0 < V n := fun n => lt_of_lt_of_le hA.c₀_pos (hA.variance_lower n)
  have hq2 : 2 < q := hA.two_lt_q
  have hc₁ : 0 ≤ c₁ := le_trans (abs_nonneg _) (hA.jacobian_bounds 0).2
  -- `(σ J)² = V`
  have hσJ : ∀ n, ((dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (trueJacobian P ψa η₀ n)⁻¹) ^ 2 =
      (V n)⁻¹ := fun n => by
    rw [mul_pow, inv_pow, inv_pow, ← sq_abs (trueJacobian P ψa η₀ n), ← mul_inv, ← mul_pow,
      hA.dmlSigma_mul_abs n, Real.sq_sqrt (hV0 n).le]
  have hs2 : ∀ n : ℕ, n ≠ 0 → ((K : ℝ) * n) * s n ^ 2 = (V n)⁻¹ := fun n hn => by
    have hKn : (0 : ℝ) < K * n := by
      have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have : (0 : ℝ) < K := Nat.cast_pos.2 hK
      positivity
    rw [hsdef, mul_pow, hσJ, inv_pow, Real.sq_sqrt hKn.le]
    field_simp
  have hmeas : ∀ n, Measurable (ψ₀ n) := fun n => hA.measurable_score n _
  have hmp : ∀ n j, MeasurePreserving (X n j) μ (P n) := fun n j =>
    ⟨hS.measurable_sample n j, hS.map_sample n j⟩
  have hfun : (fun (n : ℕ) ω =>
      (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) =
      fun n ω => ∑ j, -s n * ψ₀ n (X n j ω) := by
    funext n ω
    simp only [dmlInfluence, Finset.mul_sum, hsdef, hψ₀]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun]
  have key := tendstoInDistribution_sum_gaussianReal_of_lindeberg (Ω := fun _ => Ω)
    (P := fun _ => μ) (κ := fun n => Fin K × Fin n)
    (Y := fun n j ω => -s n * ψ₀ n (X n j ω)) (v := 1)
    (fun n => (hS.iIndepFun_sample n).comp (fun _ w => -s n * ψ₀ n w)
      fun _ => measurable_const.mul (hmeas n))
    (fun n j => ((hA.memLp_score n _ (hA.mem_T n)).const_mul (-s n)).comp_measurePreserving
      (hmp n j))
    (fun n j => by
      show ∫ ω, -s n * ψ₀ n (X n j ω) ∂μ = 0
      rw [integral_const_mul, integral_comp_of_map_eq (hS.measurable_sample n j)
        (hS.map_sample n j) (hmeas n), hA.integral_score n, mul_zero])
    ?_ ?_
  · simpa using key
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hterm : ∀ j, ∫ ω, (-s n * ψ₀ n (X n j ω)) ^ 2 ∂μ = s n ^ 2 * V n := fun j => by
      simp_rw [mul_pow, neg_sq]
      rw [integral_const_mul, integral_comp_of_map_eq (f := fun w => ψ₀ n w ^ 2)
        (hS.measurable_sample n j) (hS.map_sample n j) ((hmeas n).pow_const 2)]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      ← mul_assoc, hs2 n hn, inv_mul_cancel₀ (hV0 n).ne']
  · intro ε hε
    have hεq : 0 < ε ^ (q - 2) := Real.rpow_pos_of_pos hε _
    -- `|s n| → 0`
    have hsabs : Tendsto (fun n => |s n|) atTop (𝓝 0) := by
      have hbound : ∀ n, |s n| ≤ (Real.sqrt (K * n))⁻¹ * (Real.sqrt c₀)⁻¹ := fun n => by
        have h1 : |(dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (trueJacobian P ψa η₀ n)⁻¹| =
            (Real.sqrt (V n))⁻¹ := by
          rw [← Real.sqrt_inv, ← hσJ n, Real.sqrt_sq_eq_abs]
        rw [hsdef, abs_mul, h1, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (Real.sqrt_pos.2 hA.c₀_pos) (Real.sqrt_le_sqrt (hA.variance_lower n)))
          (inv_nonneg.2 (Real.sqrt_nonneg _))
      have hlim : Tendsto (fun n : ℕ => (Real.sqrt (K * n))⁻¹ * (Real.sqrt c₀)⁻¹) atTop
          (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (K : ℝ) * n) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop (Nat.cast_pos.2 hK)
        have h2 := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)
        simpa using h2.mul_const (Real.sqrt c₀)⁻¹
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n => abs_nonneg _) hbound
    have hpow : Tendsto (fun n => |s n| ^ (q - 2)) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (q - 2) (Or.inr (by linarith))).tendsto.comp
        hsabs
      simpa [Function.comp_def, Real.zero_rpow (show q - 2 ≠ 0 by linarith)] using this
    have hB : Tendsto (fun n => c₀⁻¹ * |s n| ^ (q - 2) * c₁ ^ q / ε ^ (q - 2)) atTop
        (𝓝 0) := by
      simpa using ((hpow.const_mul c₀⁻¹).mul_const (c₁ ^ q)).div_const (ε ^ (q - 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun n => Finset.sum_nonneg fun j _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun y _ => sq_nonneg y) _) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hterm : ∀ j, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
        (-s n * ψ₀ n (X n j ω)) ∂μ ≤ |s n| ^ q / ε ^ (q - 2) * c₁ ^ q := fun j => by
      have hint : Integrable (fun ω => |s n| ^ q / ε ^ (q - 2) * |ψ₀ n (X n j ω)| ^ q) μ :=
        ((hmp n j).integrable_comp_of_integrable
          (hA.integrable_score n _ (hA.mem_T n))).const_mul _
      calc ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (-s n * ψ₀ n (X n j ω)) ∂μ
          ≤ ∫ ω, |s n| ^ q / ε ^ (q - 2) * |ψ₀ n (X n j ω)| ^ q ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun ω =>
              Set.indicator_nonneg (fun y _ => sq_nonneg y) _) hint
              (Eventually.of_forall fun ω => ?_)
            refine (indicator_sq_le_abs_rpow_div hε hq2.le _).trans (le_of_eq ?_)
            rw [abs_mul, abs_neg, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
            ring
        _ = |s n| ^ q / ε ^ (q - 2) * ∫ w, |ψ₀ n w| ^ q ∂(P n) := by
            rw [integral_const_mul, integral_comp_of_map_eq (f := fun w => |ψ₀ n w| ^ q)
              (hS.measurable_sample n j) (hS.map_sample n j)
              ((continuous_abs.measurable.comp (hmeas n)).pow_const q)]
        _ ≤ |s n| ^ q / ε ^ (q - 2) * c₁ ^ q :=
            mul_le_mul_of_nonneg_left (hA.moment_score n _ (hA.mem_T n))
              (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hεq.le)
    calc ∑ j, ∫ ω, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) (-s n * ψ₀ n (X n j ω)) ∂μ
        ≤ ∑ _j : Fin K × Fin n, |s n| ^ q / ε ^ (q - 2) * c₁ ^ q :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ((K * n : ℝ) * s n ^ 2) * |s n| ^ (q - 2) * c₁ ^ q / ε ^ (q - 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
            abs_rpow_eq_sq_mul (by linarith) (s n)]
          ring
      _ = (V n)⁻¹ * |s n| ^ (q - 2) * c₁ ^ q / ε ^ (q - 2) := by rw [hs2 n hn]
      _ ≤ c₀⁻¹ * |s n| ^ (q - 2) * c₁ ^ q / ε ^ (q - 2) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (inv_anti₀ hA.c₀_pos (hA.variance_lower n))
              (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg hc₁ _)) hεq.le

/-- **Theorem 3.1, DML2 case** (p. C26): asymptotic normality
`√N σ⁻¹ (θ̃ − θ₀) ⇝ N(0, 1)` along an arbitrary sequence of laws `Pₙ`, under the hypotheses of
`tendstoInMeasure_sqrt_mul_dml2_sub` and measurability of the estimator. -/
theorem tendstoInDistribution_dml2 (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θh : ℕ → Ω → ℝ} (hθm : ∀ n, Measurable (θh n)) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML2Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θh n ω)) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (θh n ω - θ₀ n))
      atTop id (fun _ => μ) (gaussianReal 0 1) :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ id
    (tendstoInDistribution_sum_dmlInfluence hK hS hA)
    (tendstoInMeasure_sqrt_mul_dml2_sub hK hS hA hZT hε hθ)
    fun n => (measurable_const.mul ((hθm n).sub measurable_const)).aemeasurable

end Theorem31

section Theorem31DML1

variable {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {X : (n : ℕ) → Fin K × Fin n → Ω → 𝒲}
  {P : ℕ → Measure 𝒲} [∀ n, IsProbabilityMeasure (P n)] {Z : ℕ → Fin K → Ω → 𝒵}
  {ψa ψb : 𝒵 → 𝒲 → ℝ} {θ₀ : ℕ → ℝ} {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵} {c₀ c₁ q : ℝ}
  {δ : ℕ → ℝ}

/-- **Theorem 3.1, DML1 case** (p. C26, display (3.10), with an `o_P(1)` remainder; proof
p. C57), scalar parameter, along an arbitrary sequence of laws: if `θ̌ₖ` are DML1 fold estimates
(Definition 3.1) and `θ̃ = K⁻¹ ∑ₖ θ̌ₖ`, then `√N σ⁻¹ (θ̃ − θ₀) − N^{-1/2} ∑ᵢ ψ̄(Wᵢ) → 0` in
probability. The proof applies the inversion step fold by fold, (A.18)–(A.22). -/
theorem tendstoInMeasure_sqrt_mul_dml1_sub (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω)) :
    TendstoInMeasure μ (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * ((K : ℝ)⁻¹ * ∑ k, θc n ω k - θ₀ n) -
        (Real.sqrt (K * n))⁻¹ * ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω)) atTop 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hfold : ∀ k, TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n * (θc n ω k - θ₀ n) +
      (trueJacobian P ψa η₀ n)⁻¹ * empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n))
        (foldSample (fun j => X n j ω) k)) atTop 0 := by
    intro k
    have hJk := tendstoInMeasure_foldJacobian_sub hS hA hZT k
    have hU : TendstoInMeasure μ (fun (n : ℕ) ω => Real.sqrt n *
        foldMean (fun j => X n j ω) k (linearScore ψa ψb (θc n ω k) (Z n k ω))) atTop 0 := by
      refine tendstoInMeasure_zero_of_abs_le_const_on
        (A := fun n => {ω | |foldMean (fun j => X n j ω) k (ψa (Z n k ω)) -
          trueJacobian P ψa η₀ n| < c₀ / 2})
        (tendsto_measure_compl_abs_lt hJk (half_pos hA.c₀_pos))
        (a := fun n => |Real.sqrt (K * n) * ε n|) (by simpa using hε.abs)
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
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hle.trans (le_abs_self _)) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hsq (abs_nonneg _))
    refine tendstoInMeasure_add_inv_mul_of_mul_eq_sub hA.c₀_pos
      (fun n => (hA.jacobian_bounds n).1) hJk
      (Eventually.of_forall fun n ω => ?_) hU (tendstoInMeasure_foldScore_sub hS hA hZT k)
      (isBoundedInProbability_foldScore hS hA k)
    rw [← mul_sub, foldMean_linearScore_sub]
    ring
  have hsum := tendstoInMeasure_zero_const_mul (c := fun _ => (Real.sqrt K)⁻¹)
    (C := |(Real.sqrt K)⁻¹|) (tendstoInMeasure_zero_sum Finset.univ fun k _ => hfold k)
    fun _ => le_rfl
  have final := tendstoInMeasure_zero_const_mul (c := fun n => (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹)
    hsum hA.abs_inv_dmlSigma_le
  refine final.congr_left fun n => Eventually.of_forall fun ω => ?_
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
      ∑ k, empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n)) (foldSample (fun j => X n j ω) k) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have e4 : ∑ j, dmlInfluence P ψa ψb θ₀ η₀ n (X n j ω) =
      -((dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (trueJacobian P ψa η₀ n)⁻¹) *
        ∑ j, linearScore ψa ψb (θ₀ n) (η₀ n) (X n j ω) := by
    simp only [dmlInfluence]
    rw [Finset.mul_sum]
  show (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * ((Real.sqrt K)⁻¹ * ∑ k, (Real.sqrt n * (θc n ω k - θ₀ n) +
      (trueJacobian P ψa η₀ n)⁻¹ * empProc (P n) (linearScore ψa ψb (θ₀ n) (η₀ n))
        (foldSample (fun j => X n j ω) k))) = _
  beta_reduce
  rw [e3, e4]
  linear_combination (-(dmlSigma P ψa ψb θ₀ η₀ n)⁻¹) * e1 +
    ((dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * (trueJacobian P ψa η₀ n)⁻¹) * e2

/-- **Theorem 3.1, DML1 case** (p. C26): asymptotic normality
`√N σ⁻¹ (θ̃ − θ₀) ⇝ N(0, 1)` along an arbitrary sequence of laws `Pₙ`, for
`θ̃ = K⁻¹ ∑ₖ θ̌ₖ`, under the hypotheses of `tendstoInMeasure_sqrt_mul_dml1_sub` and
measurability of the fold estimates. -/
theorem tendstoInDistribution_dml1 (hK : 0 < K) (hS : CrossFitSample μ K X P Z)
    (hA : LinearScoreAssumptions P ψa ψb θ₀ η₀ T c₀ c₁ q δ)
    (hZT : ∀ k, Tendsto (fun n => μ {ω | Z n k ω ∉ T n}) atTop (𝓝 0))
    {θc : ℕ → Ω → Fin K → ℝ} (hθm : ∀ n k, Measurable fun ω => θc n ω k) {ε : ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ => Real.sqrt (K * n) * ε n) atTop (𝓝 0))
    (hθ : ∀ n ω, IsDML1Estimate ψa ψb (fun j => X n j ω) (fun k => Z n k ω) (ε n) (θc n ω)) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      Real.sqrt (K * n) * (dmlSigma P ψa ψb θ₀ η₀ n)⁻¹ * ((K : ℝ)⁻¹ * ∑ k, θc n ω k - θ₀ n))
      atTop id (fun _ => μ) (gaussianReal 0 1) :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ id
    (tendstoInDistribution_sum_dmlInfluence hK hS hA)
    (tendstoInMeasure_sqrt_mul_dml1_sub hK hS hA hZT hε hθ)
    fun n => (measurable_const.mul ((measurable_const.mul
      (Finset.measurable_sum _ fun k _ => hθm n k)).sub measurable_const)).aemeasurable

end Theorem31DML1

/-! ### Neyman orthogonality and the bias term -/

section Orthogonality

/-- **The Taylor step for `I_{4,k}`** (Step 3 of the proof of Theorem 3.1, p. C56): if `f` and
`f′` are continuous on `[0, 1]`, `f′` is the derivative of `f` and `f″` that of `f′` on `[0, 1)`
(within `[0, 1]`, so one-sided at `0`), and `|f″| ≤ L` on `(0, 1)`, then
`|f(1) − f(0) − f′(0)| ≤ L`. The paper writes `f(1) = f(0) + f′(0) + f″(r̃)/2`, which gives
`L/2`; the constant `L` (from two mean-value steps) suffices for the theorem. -/
theorem abs_sub_sub_deriv_le_of_hasDerivWithinAt {f f' f'' : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) (hcont' : ContinuousOn f' (Set.Icc 0 1))
    (hf : ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f (f' r) (Set.Icc 0 1) r)
    (hf' : ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f' (f'' r) (Set.Icc 0 1) r)
    (hL : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |f'' r| ≤ L) :
    |f 1 - f 0 - f' 0| ≤ L := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hint : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Set.Icc (0 : ℝ) 1 ∈ 𝓝 x :=
    fun x hx => Icc_mem_nhds hx.1 hx.2
  have hstep : ∀ r ∈ Set.Icc (0 : ℝ) 1, |f' r - f' 0| ≤ L := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h0 | hpos
    · rw [← h0, sub_self, abs_zero]; exact hL0
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f' f'' hpos
        (hcont'.mono (Set.Icc_subset_Icc le_rfl hr.2))
        (fun x hx => (hf' x ⟨hx.1.le, hx.2.trans_le hr.2⟩).hasDerivAt
          (hint x ⟨hx.1, hx.2.trans_le hr.2⟩))
      rw [sub_zero] at hcd
      have heq : f' r - f' 0 = f'' c * r := by rw [hcd]; field_simp
      rw [heq, abs_mul, abs_of_pos hpos]
      calc |f'' c| * r ≤ L * 1 :=
            mul_le_mul (hL c ⟨hc.1, hc.2.trans_le hr.2⟩) hr.2 hpos.le hL0
        _ = L := mul_one L
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun r => f r - r * f' 0)
    (fun r => f' r - f' 0) zero_lt_one (hcont.sub (continuousOn_id.mul continuousOn_const))
    (fun x hx => ((hf x ⟨hx.1.le, hx.2⟩).hasDerivAt (hint x hx)).sub
      (hasDerivAt_mul_const (f' 0)))
  have heq : f 1 - f 0 - f' 0 = f' c - f' 0 := by rw [hcd]; ring
  rw [heq]
  exact hstep c ⟨hc.1.le, hc.2.le⟩

variable {𝒲 𝒵 : Type*} [MeasurableSpace 𝒲] [AddCommGroup 𝒵] [Module ℝ 𝒵]

/-- **Neyman near-orthogonality bounds the bias** (Step 3 of the proof of Theorem 3.1, p. C56,
the bound on `I_{4,k}`). Let `f(r) = P ψ(·; θ₀, η₀ + r(η − η₀))` and `d₁` be continuous on
`[0, 1]`, with derivatives `d₁`, `d₂` on `[0, 1)` (Assumption 3.1(c)), `P ψ(·; θ₀, η₀) = 0`
(Assumption 3.1(a)), `|d₁(0)| = |∂_η P ψ(·; θ₀, η₀)[η − η₀]| ≤ λ` (the Neyman
`λ`-near-orthogonality of Assumption 3.1(d)) and `|d₂(r)| ≤ λ′` on `(0, 1)` (the definition of
`λ′_N` in Assumption 3.2(c)). Then `|P ψ(·; θ₀, η)| ≤ λ + λ′`. -/
theorem abs_integral_linearScore_le_of_gateaux {P : Measure 𝒲} {ψa ψb : 𝒵 → 𝒲 → ℝ}
    {θ₀ : ℝ} {η₀ η : 𝒵} (h0 : ∫ w, linearScore ψa ψb θ₀ η₀ w ∂P = 0) {d₁ d₂ : ℝ → ℝ}
    (hc : ContinuousOn (fun r : ℝ => ∫ w, linearScore ψa ψb θ₀ (η₀ + r • (η - η₀)) w ∂P)
      (Set.Icc 0 1))
    (hc₁ : ContinuousOn d₁ (Set.Icc 0 1))
    (hd₁ : ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt
      (fun r => ∫ w, linearScore ψa ψb θ₀ (η₀ + r • (η - η₀)) w ∂P) (d₁ r) (Set.Icc 0 1) r)
    (hd₂ : ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt d₁ (d₂ r) (Set.Icc 0 1) r)
    {lam lam' : ℝ} (hlam : |d₁ 0| ≤ lam) (hlam' : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |d₂ r| ≤ lam') :
    |∫ w, linearScore ψa ψb θ₀ η w ∂P| ≤ lam + lam' := by
  have h := abs_sub_sub_deriv_le_of_hasDerivWithinAt hc hc₁ hd₁ hd₂ hlam'
  have e1 : η₀ + (1 : ℝ) • (η - η₀) = η := by rw [one_smul, add_sub_cancel]
  have e0 : η₀ + (0 : ℝ) • (η - η₀) = η₀ := by rw [zero_smul, add_zero]
  beta_reduce at h
  rw [e1, e0, h0, sub_zero] at h
  calc |∫ w, linearScore ψa ψb θ₀ η w ∂P|
      = |(∫ w, linearScore ψa ψb θ₀ η w ∂P - d₁ 0) + d₁ 0| := by ring_nf
    _ ≤ |∫ w, linearScore ψa ψb θ₀ η w ∂P - d₁ 0| + |d₁ 0| := abs_add_le _ _
    _ ≤ lam' + lam := add_le_add h hlam
    _ = lam + lam' := add_comm _ _

/-- **The bias field of `LinearScoreAssumptions` from Assumptions 3.1(c)–(d) and 3.2(c)**
(p. C56): if along the sequence `Pₙ` the paths `r ↦ Pₙ ψ(·; θ₀, η₀ + r(η − η₀))` (`η ∈ Tₙ`)
and their derivatives are continuous on `[0, 1]` and differentiable on `[0, 1)`, with
`|∂_η Pₙ ψ(·; θ₀, η₀)[η − η₀]| ≤ λₙ` and second
derivatives bounded by `λ′ₙ`, and `√n (λₙ + λ′ₙ) ≤ δₙ`, then
`√n |Pₙ ψ(·; θ₀, η)| ≤ δₙ` for `η ∈ Tₙ`. The paper (p. C56) bounds `I_{4,k}` by
`√n (λ_N + λ′_N)`; since `λ_N, λ′_N ≤ δ_N N^{-1/2}` with `N = K n`, this is
`≤ 2 δ_N / √K ≤ 2 δ_N`, so the hypothesis `hδ` and the `bias` field of
`LinearScoreAssumptions` hold with `δₙ := 2 δ_{Kn}`, which keeps the other fields true. -/
theorem bias_le_of_gateaux {P : ℕ → Measure 𝒲} {ψa ψb : 𝒵 → 𝒲 → ℝ} {θ₀ : ℕ → ℝ}
    {η₀ : ℕ → 𝒵} {T : ℕ → Set 𝒵}
    (h0 : ∀ n, ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n) w ∂(P n) = 0) {d₁ d₂ : ℕ → 𝒵 → ℝ → ℝ}
    (hc : ∀ n, ∀ z ∈ T n, ContinuousOn
      (fun r : ℝ => ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n + r • (z - η₀ n)) w ∂(P n))
      (Set.Icc 0 1))
    (hc₁ : ∀ n, ∀ z ∈ T n, ContinuousOn (d₁ n z) (Set.Icc 0 1))
    (hd₁ : ∀ n, ∀ z ∈ T n, ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt
      (fun r => ∫ w, linearScore ψa ψb (θ₀ n) (η₀ n + r • (z - η₀ n)) w ∂(P n))
      (d₁ n z r) (Set.Icc 0 1) r)
    (hd₂ : ∀ n, ∀ z ∈ T n, ∀ r ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (d₁ n z) (d₂ n z r) (Set.Icc 0 1) r)
    {lam lam' δ : ℕ → ℝ} (hlam : ∀ n, ∀ z ∈ T n, |d₁ n z 0| ≤ lam n)
    (hlam' : ∀ n, ∀ z ∈ T n, ∀ r ∈ Set.Ioo (0 : ℝ) 1, |d₂ n z r| ≤ lam' n)
    (hδ : ∀ n : ℕ, Real.sqrt n * (lam n + lam' n) ≤ δ n) :
    ∀ n, ∀ z ∈ T n, Real.sqrt n * |∫ w, linearScore ψa ψb (θ₀ n) z w ∂(P n)| ≤ δ n :=
  fun n z hz => (mul_le_mul_of_nonneg_left
    (abs_integral_linearScore_le_of_gateaux (h0 n) (hc n z hz) (hc₁ n z hz) (hd₁ n z hz)
      (hd₂ n z hz) (hlam n z hz) (hlam' n z hz)) (Real.sqrt_nonneg _)).trans (hδ n)

end Orthogonality

/-! ### Non-vacuity: a known (trivial) nuisance -/

section Example

/-- The symmetric two-point law `(δ₁ + δ₋₁)/2` on `ℝ`. -/
noncomputable def signLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

instance : IsProbabilityMeasure signLaw :=
  ⟨by
    simp only [signLaw, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem integrable_signLaw (f : ℝ → ℝ) : Integrable f signLaw :=
  ((integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top)).smul_measure
    (by simp)

theorem integral_signLaw (f : ℝ → ℝ) : ∫ x, f x ∂signLaw = (f 1 + f (-1)) / 2 := by
  rw [signLaw, integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
    (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
  simp
  ring

/-- **Non-vacuity of Assumptions 3.1–3.2**: the mean of the two-point law, with the score
`ψ(w; θ) = w − θ` (`ψᵃ = −1`, `ψᵇ(w) = w`), satisfies `LinearScoreAssumptions` with
`c₀ = c₁ = 1`, `q = 3`. The example is degenerate in the nuisance: the nuisance is trivial
(`𝒵 = Unit`), `T = univ` and `δ = 0`, so the cross-fitting, rate and orthogonality conditions
hold trivially. -/
theorem linearScoreAssumptions_signLaw :
    LinearScoreAssumptions (fun _ => signLaw) (fun (_ : Unit) _ => -1) (fun _ w => w)
      (fun _ => 0) (fun _ => ()) (fun _ => Set.univ) 1 1 3 (fun _ => 0) where
  c₀_pos := one_pos
  two_lt_q := by norm_num
  tendsto_δ := tendsto_const_nhds
  measurable_ψa := measurable_const
  measurable_ψb := measurable_snd
  integral_score n := by simp [linearScore, integral_signLaw]
  jacobian_bounds n := by simp
  bias n z _ := by simp [linearScore, integral_signLaw]
  measurableSet_T n := MeasurableSet.univ
  mem_T n := Set.mem_univ _
  integrable_score n z _ := integrable_signLaw _
  moment_score n z _ := by simp [linearScore, integral_signLaw]
  integrable_ψa n z _ := integrable_signLaw _
  moment_ψa n z _ := by simp
  rate_jacobian n z _ := by simp
  rate_score n z _ := by simp
  variance_lower n := by simp [linearScore, integral_signLaw]

/-- I.i.d. arrays with the two-point law exist (`exists_iid`). -/
theorem exists_iid_signLaw :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Y : ℕ × ℕ × ℕ → Ω → ℝ),
      (∀ i, Measurable (Y i)) ∧ (∀ i, HasLaw (Y i) signLaw μ) ∧ iIndepFun Y μ ∧
        IsProbabilityMeasure μ :=
  exists_iid _ signLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The cross-fitting sampling scheme built from an i.i.d. array `Y`, with the trivial
nuisance estimate. -/
theorem crossFitSample_of_iid {𝒲 : Type*} [MeasurableSpace 𝒲] {Q : Measure 𝒲}
    {Y : ℕ × ℕ × ℕ → Ω → 𝒲} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hlaw : ∀ i, μ.map (Y i) = Q) (K : ℕ) :
    CrossFitSample μ K (fun n (j : Fin K × Fin n) => Y (n, j.1, j.2)) (fun _ => Q)
      (fun _ _ _ => ()) where
  measurable_sample n j := hY _
  iIndepFun_sample n := hind.precomp (g := fun j : Fin K × Fin n => (n, (j.1 : ℕ), (j.2 : ℕ)))
    fun a b hab => by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Fin.ext hab.2.1) (Fin.ext hab.2.2)
  map_sample n j := hlaw _
  measurable_nuisance n k := measurable_const
  indepFun_nuisance n k := indepFun_const_left () _

/-- **Non-vacuity of Theorem 3.1**: for an i.i.d. array with the two-point law, the DML2
estimator with the score `w − θ` is the sample mean `θ̃ = N⁻¹ ∑ᵢ Wᵢ`, and Theorem 3.1
(`tendstoInDistribution_dml2`) gives `√N θ̃ ⇝ N(0, 1)`. The example has a trivial nuisance
(`𝒵 = Unit`), `T = univ` and `δ = 0`; it does not exercise the estimation of a nuisance. -/
theorem tendstoInDistribution_sqrt_mul_mean_signLaw {Y : ℕ × ℕ × ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hlaw : ∀ i, μ.map (Y i) = signLaw)
    {K : ℕ} (hK : 0 < K) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (K * n) *
      ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  have hA := linearScoreAssumptions_signLaw
  have hS := crossFitSample_of_iid hY hind hlaw K
  have hθ : ∀ (n : ℕ) ω, IsDML2Estimate (fun (_ : Unit) _ => -1) (fun _ w => w)
      (fun (j : Fin K × Fin n) => Y (n, j.1, j.2) ω) (fun _ => ()) 0
      ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω) := by
    intro n ω
    refine isDML2Estimate_of_dml2Score_eq_zero ?_
    have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
    set θ := (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω with hθdef
    show (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, (-1 * θ + Y (n, k, i) ω) = 0
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have hk : ∀ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, (-1 * θ + Y (n, k, i) ω) =
          -θ + (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω := fun k => by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add]
        field_simp
      rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, ← hθdef]
      field_simp
      ring
  have hσ : ∀ n, dmlSigma (fun _ => signLaw) (fun (_ : Unit) _ => -1) (fun _ w => w)
      (fun _ => 0) (fun _ => ()) n = 1 := fun n => by
    simp [dmlSigma, trueJacobian, linearScore, integral_signLaw]
  have h := tendstoInDistribution_dml2 hK hS hA
    (fun k => by simp) (θh := fun n ω => (K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ *
      ∑ i : Fin n, Y (n, k, i) ω)
    (fun n => measurable_const.mul (Finset.measurable_sum Finset.univ fun k : Fin K => fun _ =>
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i : Fin n => fun _ => hY (n, k, i))))
    (ε := fun _ => 0) (by simp) hθ
  have hfun : (fun (n : ℕ) ω => Real.sqrt (K * n) * (dmlSigma (fun _ => signLaw)
      (fun (_ : Unit) _ => -1) (fun _ w => w) (fun _ => 0) (fun _ => ()) n)⁻¹ *
      ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω - 0)) =
      fun (n : ℕ) ω => Real.sqrt (K * n) *
        ((K : ℝ)⁻¹ * ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i : Fin n, Y (n, k, i) ω) := by
    funext n ω
    rw [hσ, inv_one, mul_one, sub_zero]
  rw [hfun] at h
  exact h

end Example

end EmpiricalProcess.DoubleML

