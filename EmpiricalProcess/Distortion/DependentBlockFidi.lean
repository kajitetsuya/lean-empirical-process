/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Distortion.DependentBlock
import EmpiricalProcess.Statistics.Permutation

/-!
# Conditional finite-dimensional CLT for the circular block bootstrap of `m`-dependent data

The data are the coordinates `X₀, X₁, …` of `ℝ^ℕ` under the law `μ` of a strictly stationary
`m`-dependent sequence (`IsStationarySeq`, `IsMDependentSeq`). The circular block bootstrap of
E. Beutner and H. Zähle, *Functional delta-method for the bootstrap of quasi-Hadamard
differentiable functionals*, Electron. J. Stat. 10 (2016), 1181–1222 (BZ16), Section 5.2, p. 1197,
draws `kₙ = ⌊n/ℓₙ⌋` start points uniformly from `{0, …, n−1}` (indices from `0`; BZ16 use
`{1, …, n}`) and concatenates the blocks of length `ℓₙ` of the circularly extended sample.
This file proves, without any cited result, the finite-dimensional part of the bootstrap
consistency used in the proof of BZ16, Theorem 5.4
(p. 1198): for bounded measurable `f_1, …, f_d` and block lengths with `ℓₙ → ∞`, `ℓₙ²/n → 0`,
the bootstrap law of the centered block-sum vector converges, in `μ`-probability and in the
bounded Lipschitz distance, to `N(0, Σ)` with `Σ` the long-run covariance matrix.

## Main results

* `mDepLongRunCov`: `σ(g, h) = c₀(g, h) + Σ_{s=1}^{m} (c_s(g, h) + c_s(h, g))`, with
  `c_s(g, h) = Cov(g(X₀), h(X_s))`; `tendsto_mDepBlockCov_div`: `ℓ⁻¹ Cov(S_ℓ g, S_ℓ h) → σ(g, h)`
  for bounded measurable `g, h`, `S_ℓ g = Σ_{r<ℓ} g(X_r)`.
* `posSemidef_mDepLongRunCovMatrix`: the matrix `(σ(f_a, f_b))_{ab}` is positive semidefinite.
* `exists_dBL_resampleMeanLaw_le`: a uniform form of the Lindeberg CLT for the centered mean of
  `k` draws with replacement from `N` points of `ℝ^d`, with explicit tolerances on the empirical
  mean, the empirical second moments and the largest point.
* `tendsto_measure_dBL_resampleMeanLaw_circBlockVec`: **the conditional finite-dimensional
  CLT** for the scaled circular block sums `√(kₙ/n) Σ_{r<ℓₙ} f_a(X_{(s+r) mod n})`, `s < n`.
* `tendsto_measure_dBL_circBlockBootProcFun_fidi` and `tendsto_measure_dBL_circBlockBootProc_fidi`:
  the same for the marginals `(V*ₙ(t_a))_a` of the class-indexed circular block bootstrap process
  `V*ₙ(t) = √n (n⁻¹ Σ_{q<kₙℓₙ} f_t(X*_q) − n⁻¹ Σ_{i<n} f_t(X_i))`, `f_t = weightedIndicator φ t`,
  for an arbitrary weight `φ` (each `f_t` is bounded by `|φ(t)|`).

## Method

The bootstrap mean of `kₙ` drawn blocks is a resampled mean of the `n` circular block sums. Its
conditional law is controlled by three empirical quantities of the block sums: their mean, their
empirical second moments `(kₙ/n) n⁻¹ Σ_s T_s(f_a) T_s(f_b)` (`T_s` the centered block sums), and
their maximum. The maximum is deterministic, `‖·‖² ≤ d (2Bℓₙ)² kₙ/n`. The mean is
`ℓₙ √(kₙ/n) n⁻¹ Σ_{i<n} (f(X_i) − E f(X₀))`, of second moment `O(ℓₙ/n)` by `m`-dependence. The
second moments split into the `n − ℓₙ + 1` non-wrapping blocks and at most `ℓₙ − 1` wrapping
blocks; the latter contribute `O(ℓₙ²/n)`, and the former have expectation
`(n − ℓₙ + 1) Cov(S_ℓ f_a, S_ℓ f_b)` by stationarity and variance `O(n ℓₙ⁴)` because products of
blocks more than `ℓₙ + m` apart are uncorrelated, so Chebyshev's inequality gives an error of
order `ℓₙ²/n`. The Lindeberg CLT for resampled means (`tendsto_charFun_resampleMeanLaw`) is made
uniform in the data by contradiction along a sequence.

## Relation to BZ16, Theorem 5.4

The hypotheses here are implied by those of the statement `MDependentCircBlockBootstrap`
(`ℓₙ = O(n^γ)` with `γ < (p − 2)/(2(p − 1)) < 1/2` gives `ℓₙ²/n → 0`); monotonicity of `ℓₙ` is not
needed. The unconditional finite-dimensional CLT for `m`-dependent sequences and the
identification of the finite-dimensional marginals of the weak limit `L` of the weighted
empirical process with `N(0, Σ)` are proved in `Distortion/DependentCLT.lean`. The
remaining ingredients are proved elsewhere: (i) the unconditional weighted FCLT, i.e. existence
and tightness of `L` (`mDependentWeightedFCLT` in `Distortion/DependentFCLT.lean`);
(ii) conditional asymptotic equicontinuity of `V*ₙ` over the weighted class for unbounded `φ`
(`mDependentCircBlockBootOsc` in `Distortion/DependentBlockOsc.lean`, where the statement
`MDependentCircBlockBootstrap` itself is proved as `mDependentCircBlockBootstrap`, from
`∫ φ² dP < ∞` and `ℓₙ²/n → 0` only).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

section MDepMoments

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ}

private theorem measurable_shiftBy (i : ℕ) :
    Measurable fun ω : ℕ → ℝ => fun j => ω (j + i) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply (j + i)

omit [IsProbabilityMeasure μ] in
private theorem map_shiftBy (hs : IsStationarySeq μ) (i : ℕ) :
    μ.map (fun ω : ℕ → ℝ => fun j => ω (j + i)) = μ := by
  induction i with
  | zero => exact Measure.map_id
  | succ i ih =>
    have hc : (fun ω : ℕ → ℝ => fun j => ω (j + (i + 1))) =
        (fun ω : ℕ → ℝ => fun j => ω (j + i)) ∘ fun ω : ℕ → ℝ => fun j => ω (j + 1) := by
      funext ω j
      simp only [Function.comp_apply]
      rfl
    rw [hc, ← Measure.map_map (measurable_shiftBy i) (measurable_shiftBy 1)]
    rw [show μ.map (fun ω : ℕ → ℝ => fun j => ω (j + 1)) = μ from hs, ih]

omit [IsProbabilityMeasure μ] in
private theorem integral_comp_shiftBy (hs : IsStationarySeq μ) (i : ℕ) {F : (ℕ → ℝ) → ℝ}
    (hF : Measurable F) :
    ∫ ω, F (fun j => ω (j + i)) ∂μ = ∫ ω, F ω ∂μ := by
  have h := integral_map (μ := μ) (measurable_shiftBy i).aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [map_shiftBy hs i] at h
  exact h.symm

private theorem comap_window_le {i a : ℕ} {s : Set ℕ} (hs : ∀ j < a, j + i ∈ s) :
    MeasurableSpace.comap (fun ω : ℕ → ℝ => fun j : Fin a => ω (j + i)) inferInstance ≤
      ⨆ k ∈ s, MeasurableSpace.comap (fun ω : ℕ → ℝ => ω k) inferInstance := by
  have e : (inferInstance : MeasurableSpace (Fin a → ℝ)) =
      ⨆ j : Fin a, MeasurableSpace.comap (fun b : Fin a → ℝ => b j) inferInstance := rfl
  rw [e, MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup₂ (f := fun k (_ : k ∈ s) =>
    MeasurableSpace.comap (fun ω : ℕ → ℝ => ω k) inferInstance) ((j : ℕ) + i) (hs j j.2)

omit [IsProbabilityMeasure μ] in
/-- Windows of `m`-dependent coordinates separated by more than `m` are independent. -/
private theorem indepFun_window (hm : IsMDependentSeq μ m) {N i a i' b : ℕ}
    (h1 : i + a ≤ N + 1) (h2 : N + m + 1 ≤ i') :
    IndepFun (fun ω : ℕ → ℝ => fun j : Fin a => ω (j + i))
      (fun ω : ℕ → ℝ => fun j : Fin b => ω (j + i')) μ := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (hm N) ?_) ?_
  · exact comap_window_le fun j hj => mem_Iic.2 (by omega)
  · exact comap_window_le fun j hj => mem_Ici.2 (by omega)

omit [IsProbabilityMeasure μ] in
private theorem integral_mul_window (hm : IsMDependentSeq μ m) {N i a i' b : ℕ}
    (h1 : i + a ≤ N + 1) (h2 : N + m + 1 ≤ i') {Φ : (Fin a → ℝ) → ℝ} {Ψ : (Fin b → ℝ) → ℝ}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) :
    ∫ ω, Φ (fun j => ω (j + i)) * Ψ (fun j => ω (j + i')) ∂μ =
      (∫ ω, Φ (fun j => ω (j + i)) ∂μ) * ∫ ω, Ψ (fun j => ω (j + i')) ∂μ := by
  have hw1 : Measurable fun ω : ℕ → ℝ => fun j : Fin a => ω (j + i) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hw2 : Measurable fun ω : ℕ → ℝ => fun j : Fin b => ω (j + i') :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have h := ((indepFun_window hm h1 h2).comp hΦ hΨ).integral_mul_eq_mul_integral
    (hΦ.comp hw1).aestronglyMeasurable (hΨ.comp hw2).aestronglyMeasurable
  simpa [Function.comp_def] using h

private theorem integrable_of_abs_le_aux {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ ω, |F ω| ≤ C) : Integrable F μ :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

/-- The centered coordinate `g(ωᵢ) − E g(ω₀)`. -/
noncomputable def mDepCentered (μ : Measure (ℕ → ℝ)) (g : ℝ → ℝ) (ω : ℕ → ℝ) (i : ℕ) : ℝ :=
  g (ω i) - ∫ ω', g (ω' 0) ∂μ

/-- The lag-`s` cross-covariance `E[(g(ω₀) − E g(ω₀)) (h(ωₛ) − E h(ω₀))]`. -/
noncomputable def mDepLagCov (μ : Measure (ℕ → ℝ)) (g h : ℝ → ℝ) (s : ℕ) : ℝ :=
  ∫ ω, mDepCentered μ g ω 0 * mDepCentered μ h ω s ∂μ

/-- **The long-run covariance** of `g(X)` and `h(X)` for a stationary `m`-dependent sequence:
`Σ_{|s| ≤ m} Cov(g(X₀), h(X_s))`, written as
`Cov(g(X₀), h(X₀)) + Σ_{s=1}^{m} (Cov(g(X₀), h(X_s)) + Cov(h(X₀), g(X_s)))`. -/
noncomputable def mDepLongRunCov (μ : Measure (ℕ → ℝ)) (m : ℕ) (g h : ℝ → ℝ) : ℝ :=
  mDepLagCov μ g h 0 + ∑ s ∈ Finset.range m, (mDepLagCov μ g h (s + 1) + mDepLagCov μ h g (s + 1))

/-- The covariance of the block sums of length `ℓ`. -/
noncomputable def mDepBlockCov (μ : Measure (ℕ → ℝ)) (g h : ℝ → ℝ) (ℓ : ℕ) : ℝ :=
  ∫ ω, (∑ r ∈ Finset.range ℓ, mDepCentered μ g ω r) *
    (∑ r ∈ Finset.range ℓ, mDepCentered μ h ω r) ∂μ

variable {g h : ℝ → ℝ} {B : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem measurable_mDepCentered (hg : Measurable g) (i : ℕ) :
    Measurable fun ω : ℕ → ℝ => mDepCentered μ g ω i :=
  (hg.comp (measurable_pi_apply i)).sub_const _

private theorem abs_integral_eval_le_aux (hB : ∀ x, |g x| ≤ B) :
    |∫ ω', g (ω' 0) ∂μ| ≤ B := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω', |g (ω' 0)| ∂μ ≤ ∫ _ω', B ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const B) (Eventually.of_forall fun ω' => hB _)
    _ = B := by simp

private theorem abs_mDepCentered_le (hB : ∀ x, |g x| ≤ B) (ω : ℕ → ℝ) (i : ℕ) :
    |mDepCentered μ g ω i| ≤ 2 * B := by
  unfold mDepCentered
  have := abs_integral_eval_le_aux (μ := μ) hB
  have h1 := hB (ω i)
  calc |g (ω i) - ∫ ω', g (ω' 0) ∂μ| ≤ |g (ω i)| + |∫ ω', g (ω' 0) ∂μ| := abs_sub _ _
    _ ≤ 2 * B := by linarith

omit [IsProbabilityMeasure μ] in
private theorem integral_eval_of_stationary (hs : IsStationarySeq μ) (hg : Measurable g) (i : ℕ) :
    ∫ ω, g (ω i) ∂μ = ∫ ω, g (ω 0) ∂μ := by
  have := integral_comp_shiftBy hs i (F := fun ω => g (ω 0)) (hg.comp (measurable_pi_apply 0))
  simpa using this

private theorem integral_mDepCentered (hs : IsStationarySeq μ) (hg : Measurable g)
    (hB : ∀ x, |g x| ≤ B) (i : ℕ) : ∫ ω, mDepCentered μ g ω i ∂μ = 0 := by
  unfold mDepCentered
  have hi : Integrable (fun ω : ℕ → ℝ => g (ω i)) μ :=
    integrable_of_abs_le_aux (hg.comp (measurable_pi_apply i)) fun ω => hB _
  rw [integral_sub hi (integrable_const _), integral_const, integral_eval_of_stationary hs hg i]
  simp

omit [IsProbabilityMeasure μ] in
private theorem integral_mDepCentered_mul_shift (hs : IsStationarySeq μ) (hg : Measurable g)
    (hh : Measurable h) {r s : ℕ} (hrs : r ≤ s) :
    ∫ ω, mDepCentered μ g ω r * mDepCentered μ h ω s ∂μ = mDepLagCov μ g h (s - r) := by
  have := integral_comp_shiftBy hs r
    (F := fun ω => mDepCentered μ g ω 0 * mDepCentered μ h ω (s - r))
    ((measurable_mDepCentered hg 0).mul (measurable_mDepCentered hh _))
  simp only [mDepCentered, zero_add, Nat.sub_add_cancel hrs] at this
  simpa only [mDepLagCov, mDepCentered] using this

private theorem integral_mDepCentered_mul_eq_zero (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B)
    {r s : ℕ} (hrs : r + m < s) :
    ∫ ω, mDepCentered μ g ω r * mDepCentered μ h ω s ∂μ = 0 := by
  have := integral_mul_window hm (N := r) (i := r) (a := 1) (i' := s) (b := 1) (by omega)
    (by omega) (Φ := fun v => g (v 0) - ∫ ω', g (ω' 0) ∂μ)
    (Ψ := fun v => h (v 0) - ∫ ω', h (ω' 0) ∂μ)
    ((hg.comp (measurable_pi_apply 0)).sub_const _) ((hh.comp (measurable_pi_apply 0)).sub_const _)
  have e0 := integral_mDepCentered (μ := μ) hs hg hBg r
  simp only [mDepCentered] at e0 ⊢
  simp only [Fin.val_zero, zero_add] at this
  rw [this, e0, zero_mul]

private theorem nonneg_of_abs_le (hB : ∀ x, |g x| ≤ B) : 0 ≤ B := (abs_nonneg _).trans (hB 0)

private theorem integrable_mDepCentered_mul (hg : Measurable g) (hh : Measurable h)
    (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B) (r s : ℕ) :
    Integrable (fun ω => mDepCentered μ g ω r * mDepCentered μ h ω s) μ :=
  integrable_of_abs_le_aux ((measurable_mDepCentered hg r).mul (measurable_mDepCentered hh s))
    (C := 2 * B * (2 * B)) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (abs_mDepCentered_le hBg ω r) (abs_mDepCentered_le hBh ω s) (abs_nonneg _)
        (by linarith [nonneg_of_abs_le hBg])

private theorem abs_integral_mDepCentered_mul_le
    (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B) (r s : ℕ) :
    |∫ ω, mDepCentered μ g ω r * mDepCentered μ h ω s ∂μ| ≤ 2 * B * (2 * B) := by
  have hB := nonneg_of_abs_le hBg
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |mDepCentered μ g ω r * mDepCentered μ h ω s| ∂μ ≤ ∫ _ω, 2 * B * (2 * B) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Eventually.of_forall fun ω => by
            dsimp only
            rw [abs_mul]
            exact mul_le_mul (abs_mDepCentered_le hBg ω r) (abs_mDepCentered_le hBh ω s)
              (abs_nonneg _) (by linarith))
    _ = 2 * B * (2 * B) := by simp

/-- A doubly indexed sum supported on the band `|i − j| ≤ M` with entries bounded by `C` is at
most `n (2M + 1) C`. -/
private theorem sum_range_sum_range_le_band {n M : ℕ} {C : ℝ} {c : ℕ → ℕ → ℝ}
    (hC : ∀ i j, |c i j| ≤ C) (h0 : ∀ i j, i + M < j → c i j = 0)
    (h0' : ∀ i j, j + M < i → c i j = 0) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i j ≤ n * (2 * M + 1) * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hrow : ∀ i, ∑ j ∈ Finset.range n, c i j ≤ (2 * M + 1) * C := by
    intro i
    rw [← Finset.sum_filter_of_ne (p := fun j => j ≤ i + M ∧ i ≤ j + M) fun j _ hj => by
      by_contra hc
      rcases not_and_or.1 hc with h | h
      · exact hj (h0 i j (by omega))
      · exact hj (h0' i j (by omega))]
    calc ∑ j ∈ Finset.range n with j ≤ i + M ∧ i ≤ j + M, c i j
        ≤ ∑ j ∈ Finset.range n with j ≤ i + M ∧ i ≤ j + M, C :=
          Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hC i j)
      _ = ((Finset.range n).filter fun j => j ≤ i + M ∧ i ≤ j + M).card * C := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * M + 1) * C := by
          refine mul_le_mul_of_nonneg_right ?_ hC0
          have hsub : ((Finset.range n).filter fun j => j ≤ i + M ∧ i ≤ j + M) ⊆
              Finset.Icc (i - M) (i + M) := fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            simp only [Finset.mem_Icc]
            omega
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hc
          have : ((Finset.range n).filter fun j => j ≤ i + M ∧ i ≤ j + M).card ≤ 2 * M + 1 := by
            omega
          exact_mod_cast this
  calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i j
      ≤ ∑ _i ∈ Finset.range n, (2 * M + 1) * C := Finset.sum_le_sum fun i _ => hrow i
    _ = n * (2 * M + 1) * C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private theorem sum_range_sub_eq (F : ℕ → ℝ) (ℓ : ℕ) :
    ∑ r ∈ Finset.range ℓ, F (ℓ - r) = ∑ s ∈ Finset.range ℓ, F (s + 1) := by
  rw [← Finset.sum_range_reflect (fun s => F (s + 1)) ℓ]
  refine Finset.sum_congr rfl fun r hr => ?_
  have := Finset.mem_range.1 hr
  congr 1
  omega

private theorem sum_range_succ_eq_of_le (F : ℕ → ℝ) (hF : ∀ s, m < s → F s = 0) {ℓ : ℕ}
    (hℓ : m ≤ ℓ) : ∑ s ∈ Finset.range ℓ, F (s + 1) = ∑ s ∈ Finset.range m, F (s + 1) := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hℓ) fun s _ hs => ?_).symm
  exact hF _ (by simp only [Finset.mem_range, not_lt] at hs; omega)

private theorem mDepLagCov_eq_zero (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B) {s : ℕ} (hms : m < s) :
    mDepLagCov μ g h s = 0 :=
  integral_mDepCentered_mul_eq_zero hs hm hg hh hBg (r := 0) (by omega)

/-- **The block covariance grows by the long-run covariance**: for `ℓ ≥ m`,
`E[S_{ℓ+1}(g) S_{ℓ+1}(h)] = E[S_ℓ(g) S_ℓ(h)] + σ(g, h)`. -/
private theorem mDepBlockCov_succ (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B)
    {ℓ : ℕ} (hℓ : m ≤ ℓ) :
    mDepBlockCov μ g h (ℓ + 1) = mDepBlockCov μ g h ℓ + mDepLongRunCov μ m g h := by
  have hI := integrable_mDepCentered_mul (μ := μ) hg hh hBg hBh
  have hI' := integrable_mDepCentered_mul (μ := μ) hh hg hBh hBg
  have hS : ∀ (F : ℕ → (ℕ → ℝ) → ℝ), (∀ r, Integrable (F r) μ) →
      Integrable (fun ω => ∑ r ∈ Finset.range ℓ, F r ω) μ := fun F hF =>
    integrable_finsetSum _ fun r _ => hF r
  have hexp : ∀ ω, (∑ r ∈ Finset.range (ℓ + 1), mDepCentered μ g ω r) *
      (∑ r ∈ Finset.range (ℓ + 1), mDepCentered μ h ω r) =
      ((∑ r ∈ Finset.range ℓ, mDepCentered μ g ω r) *
        (∑ r ∈ Finset.range ℓ, mDepCentered μ h ω r) +
      ∑ r ∈ Finset.range ℓ, mDepCentered μ g ω r * mDepCentered μ h ω ℓ) +
      (∑ r ∈ Finset.range ℓ, mDepCentered μ h ω r * mDepCentered μ g ω ℓ) +
      mDepCentered μ g ω ℓ * mDepCentered μ h ω ℓ := fun ω => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hAB : Integrable (fun ω => (∑ r ∈ Finset.range ℓ, mDepCentered μ g ω r) *
      (∑ r ∈ Finset.range ℓ, mDepCentered μ h ω r)) μ := by
    simp_rw [Finset.sum_mul_sum]
    exact hS _ fun r => integrable_finsetSum _ fun s _ => hI r s
  have i1 : Integrable (fun ω => (∑ r ∈ Finset.range ℓ, mDepCentered μ g ω r) *
      (∑ r ∈ Finset.range ℓ, mDepCentered μ h ω r) +
      ∑ r ∈ Finset.range ℓ, mDepCentered μ g ω r * mDepCentered μ h ω ℓ) μ :=
    hAB.add (hS _ fun r => hI r ℓ)
  have i2 : Integrable (fun ω => (∑ r ∈ Finset.range ℓ, mDepCentered μ g ω r) *
      (∑ r ∈ Finset.range ℓ, mDepCentered μ h ω r) +
      ∑ r ∈ Finset.range ℓ, mDepCentered μ g ω r * mDepCentered μ h ω ℓ +
      ∑ r ∈ Finset.range ℓ, mDepCentered μ h ω r * mDepCentered μ g ω ℓ) μ :=
    i1.add (hS _ fun r => hI' r ℓ)
  unfold mDepBlockCov
  simp_rw [hexp]
  rw [integral_add i2 (hI ℓ ℓ), integral_add i1 (hS _ fun r => hI' r ℓ),
    integral_add hAB (hS _ fun r => hI r ℓ), integral_finsetSum _ fun r _ => hI r ℓ,
    integral_finsetSum _ fun r _ => hI' r ℓ]
  have e1 : ∀ r ∈ Finset.range ℓ, ∫ ω, mDepCentered μ g ω r * mDepCentered μ h ω ℓ ∂μ =
      mDepLagCov μ g h (ℓ - r) := fun r hr =>
    integral_mDepCentered_mul_shift hs hg hh (Finset.mem_range.1 hr).le
  have e2 : ∀ r ∈ Finset.range ℓ, ∫ ω, mDepCentered μ h ω r * mDepCentered μ g ω ℓ ∂μ =
      mDepLagCov μ h g (ℓ - r) := fun r hr =>
    integral_mDepCentered_mul_shift hs hh hg (Finset.mem_range.1 hr).le
  have e3 : ∫ ω, mDepCentered μ g ω ℓ * mDepCentered μ h ω ℓ ∂μ = mDepLagCov μ g h 0 := by
    rw [integral_mDepCentered_mul_shift hs hg hh le_rfl, Nat.sub_self]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, e3,
    sum_range_sub_eq (mDepLagCov μ g h), sum_range_sub_eq (mDepLagCov μ h g),
    sum_range_succ_eq_of_le _ (fun s hs' => mDepLagCov_eq_zero hs hm hg hh hBg hs') hℓ,
    sum_range_succ_eq_of_le _ (fun s hs' => mDepLagCov_eq_zero hs hm hh hg hBh hs') hℓ]
  unfold mDepLongRunCov
  rw [Finset.sum_add_distrib]
  ring

private theorem mDepBlockCov_add (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B)
    (j : ℕ) :
    mDepBlockCov μ g h (m + j) = mDepBlockCov μ g h m + j * mDepLongRunCov μ m g h := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, mDepBlockCov_succ hs hm hg hh hBg hBh (by omega), ih]
    push_cast
    ring

/-- **The normalized block covariance converges to the long-run covariance**:
`E[S_ℓ(g) S_ℓ(h)]/ℓ → σ(g, h)`. -/
theorem tendsto_mDepBlockCov_div (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B) :
    Tendsto (fun ℓ : ℕ => mDepBlockCov μ g h ℓ / ℓ) atTop (𝓝 (mDepLongRunCov μ m g h)) := by
  set σ := mDepLongRunCov μ m g h
  set c := mDepBlockCov μ g h m - m * σ
  have hlim : Tendsto (fun ℓ : ℕ => σ + c * (ℓ : ℝ)⁻¹) atTop (𝓝 σ) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
    simpa using this.const_add σ
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with ℓ hℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = m + j := ⟨ℓ - m, by omega⟩
  rw [mDepBlockCov_add hs hm hg hh hBg hBh j]
  simp only [c]
  push_cast at hℓ0 ⊢
  field_simp
  ring

/-- The variance of a sum of `n` centered `m`-dependent coordinates is at most `n (2m+1)(2B)²`. -/
private theorem mDepBlockCov_self_le (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hBg : ∀ x, |g x| ≤ B) (n : ℕ) :
    mDepBlockCov μ g g n ≤ n * (2 * m + 1) * (2 * B * (2 * B)) := by
  have hI := integrable_mDepCentered_mul (μ := μ) hg hg hBg hBg
  unfold mDepBlockCov
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hI r s]
  simp_rw [integral_finsetSum _ fun s _ => hI _ s]
  exact sum_range_sum_range_le_band (abs_integral_mDepCentered_mul_le hBg hBg)
    (fun i j hij => integral_mDepCentered_mul_eq_zero hs hm hg hg hBg hij)
    (fun i j hij => by
      rw [show (fun ω => mDepCentered μ g ω i * mDepCentered μ g ω j) =
        fun ω => mDepCentered μ g ω j * mDepCentered μ g ω i from funext fun ω => mul_comm _ _]
      exact integral_mDepCentered_mul_eq_zero hs hm hg hg hBg hij)

end MDepMoments

section UniformResampleCLT

open Complex
open scoped RealInnerProductSpace Matrix

variable {d : ℕ}

/-- Shifting all points by a constant does not change the centered resampled mean. -/
theorem resampleMean_add_const {N : ℕ} (y : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) (hN : 0 < N) (k : ℕ) :
    resampleMean (fun j => y j + c) k = resampleMean y k := by
  funext J
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : (N : ℝ)⁻¹ • ∑ _j : Fin N, c = c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hN', one_smul]
  simp only [resampleMean, Finset.sum_add_distrib, smul_add, hc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  abel

/-- **A uniform form of the conditional Lindeberg CLT for resampled means.** For a positive
semidefinite `M` and `ε > 0` there are `δ > 0` and `K` such that for every `N > 0`, every
`k ≥ K` and every `y : Fin N → ℝ^d` with mean of norm at most `δ`, second moments
`N⁻¹ Σ_j y_{ja} y_{jb}` within `δ` of `M_{ab}` and `max_j ‖y_j‖² ≤ δ k`, the law of the centered
resampled mean of `k` draws is within `ε` of `N(0, M)` in the bounded Lipschitz distance. -/
theorem exists_dBL_resampleMeanLaw_le {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ K : ℕ, ∀ (N k : ℕ) (y : Fin N → EuclideanSpace ℝ (Fin d)), 0 < N → K ≤ k →
      ‖(N : ℝ)⁻¹ • ∑ j, y j‖ ≤ δ →
      (∀ a b, |(N : ℝ)⁻¹ * ∑ j, y j a * y j b - M a b| ≤ δ) →
      (∀ j, ‖y j‖ ^ 2 ≤ δ * k) →
      dBL (resampleMeanLaw y k) (multivariateGaussian 0 M) ≤ ε := by
  by_contra hcon
  push Not at hcon
  choose N k y hN hk h1 h2 h3 hd using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity) j
  have hδ : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have h1' : Tendsto (fun j => (N j : ℝ)⁻¹ • ∑ i, y j i) atTop (𝓝 0) :=
    squeeze_zero_norm h1 hδ
  have h2' : ∀ a b, Tendsto (fun j => (N j : ℝ)⁻¹ * ∑ i, y j i a * y j i b) atTop
      (𝓝 (M a b)) := fun a b => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero_norm (fun j => by simp only [Real.norm_eq_abs, abs_abs]; exact h2 j a b)
      hδ
  have hmax : ∀ η > 0, ∀ᶠ j in atTop, ∀ i, ‖y j i‖ ^ 2 ≤ η * k j := fun η hη => by
    filter_upwards [hδ.eventually (ge_mem_nhds hη)] with j hj i
    exact (h3 j i).trans (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _))
  have hlim : Tendsto (fun j => dBL (resampleMeanLaw (y j) (k j)) (multivariateGaussian 0 M))
      atTop (𝓝 0) := by
    refine tendsto_dBL_of_tendsto_charFun (Eventually.of_forall fun j => ?_) fun t => ?_
    · have : Nonempty (Fin (k j) → Fin (N j)) := ⟨fun _ => ⟨0, hN j⟩⟩
      exact isProbabilityMeasure_unifLaw _
    · have hq : t ⬝ᵥ M *ᵥ t = ∑ a, ∑ b, t a * t b * M a b := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [charFun_multivariateGaussian hM, inner_zero_right, hq]
      convert tendsto_charFun_resampleMeanLaw hkt (Eventually.of_forall hN) h1' h2' hmax t
        using 2
      simp only [inner_zero_left, ofReal_zero, zero_mul, zero_sub, neg_div]
      norm_num
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact absurd (hd j) (not_lt.2 hj.le)

end UniformResampleCLT

section BlockLLN

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m : ℕ} {g h : ℝ → ℝ} {B : ℝ}

/-- The circular block sum `Σ_{r<ℓ} g(ω_{(s+r) mod n})` of the block of length `ℓ` starting at
`s` in the circularly extended sample `ω₀, …, ω_{n−1}, ω₀, …`. -/
noncomputable def circBlockSum (n ℓ : ℕ) (g : ℝ → ℝ) (ω : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ r ∈ Finset.range ℓ, g (ω ((s + r) % n))

private theorem sum_range_comp_add_mod (n : ℕ) (F : ℕ → ℝ) (r : ℕ) :
    ∑ s ∈ Finset.range n, F ((s + r) % n) = ∑ s ∈ Finset.range n, F s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  rw [Finset.sum_range (fun s => F ((s + r) % n)), Finset.sum_range F]
  rw [← Equiv.sum_comp (Equiv.addRight (Fin.ofNat n r)) (fun a : Fin n => F a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Fin.val_add, Nat.add_mod_mod]

/-- Every observation lies in exactly `ℓ` of the `n` circular blocks. -/
theorem sum_circBlockSum (n ℓ : ℕ) (g : ℝ → ℝ) (ω : ℕ → ℝ) :
    ∑ s ∈ Finset.range n, circBlockSum n ℓ g ω s = ℓ * ∑ i ∈ Finset.range n, g (ω i) := by
  unfold circBlockSum
  rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ =>
    sum_range_comp_add_mod n (fun i => g (ω i)) r, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

/-- The centered circular block sum. -/
private noncomputable def cBlock (μ : Measure (ℕ → ℝ)) (n ℓ : ℕ) (g : ℝ → ℝ) (ω : ℕ → ℝ)
    (s : ℕ) : ℝ :=
  ∑ r ∈ Finset.range ℓ, mDepCentered μ g ω ((s + r) % n)

omit [IsProbabilityMeasure μ] in
private theorem circBlockSum_sub_eq (n ℓ : ℕ) (g : ℝ → ℝ) (ω : ℕ → ℝ) (s : ℕ) :
    circBlockSum n ℓ g ω s - ℓ * ∫ ω', g (ω' 0) ∂μ = cBlock μ n ℓ g ω s := by
  simp only [circBlockSum, cBlock, mDepCentered, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

private theorem abs_sum_mDepCentered_le (hB : ∀ x, |g x| ≤ B) (ω : ℕ → ℝ) (ℓ : ℕ)
    (idx : ℕ → ℕ) :
    |∑ r ∈ Finset.range ℓ, mDepCentered μ g ω (idx r)| ≤ ℓ * (2 * B) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r ∈ Finset.range ℓ, |mDepCentered μ g ω (idx r)| ≤ ∑ _r ∈ Finset.range ℓ, 2 * B :=
        Finset.sum_le_sum fun r _ => abs_mDepCentered_le hB ω _
    _ = ℓ * (2 * B) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The non-wrapping block product `W_s = S_ℓ(g ∘ θ_s) S_ℓ(h ∘ θ_s)` (centered). -/
private noncomputable def blockProd (μ : Measure (ℕ → ℝ)) (ℓ : ℕ) (g h : ℝ → ℝ) (ω : ℕ → ℝ)
    (s : ℕ) : ℝ :=
  (∑ r ∈ Finset.range ℓ, mDepCentered μ g ω (r + s)) *
    (∑ r ∈ Finset.range ℓ, mDepCentered μ h ω (r + s))

omit [IsProbabilityMeasure μ] in
private theorem cBlock_mul_eq_blockProd {n ℓ s : ℕ} (hs : s + ℓ ≤ n) (ω : ℕ → ℝ) :
    cBlock μ n ℓ g ω s * cBlock μ n ℓ h ω s = blockProd μ ℓ g h ω s := by
  have e : ∀ (q : ℝ → ℝ), cBlock μ n ℓ q ω s =
      ∑ r ∈ Finset.range ℓ, mDepCentered μ q ω (r + s) := fun q =>
    Finset.sum_congr rfl fun r hr => by
      rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.1 hr; omega), Nat.add_comm]
  rw [e, e, blockProd]

/-- The block product as a function of the window `(ω_s, …, ω_{s+ℓ−1})`. -/
private noncomputable def blockProdFn (μ : Measure (ℕ → ℝ)) (ℓ : ℕ) (g h : ℝ → ℝ)
    (v : Fin ℓ → ℝ) : ℝ :=
  (∑ r : Fin ℓ, (g (v r) - ∫ ω', g (ω' 0) ∂μ)) * ∑ r : Fin ℓ, (h (v r) - ∫ ω', h (ω' 0) ∂μ)

omit [IsProbabilityMeasure μ] in
private theorem blockProd_eq_fn (ℓ : ℕ) (ω : ℕ → ℝ) (s : ℕ) :
    blockProd μ ℓ g h ω s = blockProdFn μ ℓ g h (fun j : Fin ℓ => ω (j + s)) := by
  simp only [blockProd, blockProdFn, mDepCentered, Finset.sum_range]

omit [IsProbabilityMeasure μ] in
private theorem measurable_blockProdFn (hg : Measurable g) (hh : Measurable h) (ℓ : ℕ) :
    Measurable (blockProdFn μ ℓ g h) := by
  unfold blockProdFn
  refine (Finset.measurable_sum Finset.univ
    (f := fun r (v : Fin ℓ → ℝ) => g (v r) - ∫ ω', g (ω' 0) ∂μ) fun r _ => ?_).mul
      (Finset.measurable_sum Finset.univ
        (f := fun r (v : Fin ℓ → ℝ) => h (v r) - ∫ ω', h (ω' 0) ∂μ) fun r _ => ?_)
  · exact (hg.comp (measurable_pi_apply r)).sub_const _
  · exact (hh.comp (measurable_pi_apply r)).sub_const _

omit [IsProbabilityMeasure μ] in
private theorem measurable_blockProd (hg : Measurable g) (hh : Measurable h) (ℓ s : ℕ) :
    Measurable fun ω => blockProd μ ℓ g h ω s := by
  simp_rw [blockProd_eq_fn]
  exact (measurable_blockProdFn hg hh ℓ).comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)

private theorem abs_blockProd_le (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B) (ℓ : ℕ)
    (ω : ℕ → ℝ) (s : ℕ) : |blockProd μ ℓ g h ω s| ≤ ℓ * (2 * B) * (ℓ * (2 * B)) := by
  have hB := nonneg_of_abs_le hBg
  rw [blockProd, abs_mul]
  exact mul_le_mul (abs_sum_mDepCentered_le hBg ω ℓ _) (abs_sum_mDepCentered_le hBh ω ℓ _)
    (abs_nonneg _) (by positivity)

omit [IsProbabilityMeasure μ] in
private theorem integral_blockProd (hs : IsStationarySeq μ) (hg : Measurable g)
    (hh : Measurable h) (ℓ s : ℕ) :
    ∫ ω, blockProd μ ℓ g h ω s ∂μ = mDepBlockCov μ g h ℓ := by
  have := integral_comp_shiftBy hs s
    (F := fun ω => (∑ r ∈ Finset.range ℓ, mDepCentered μ g ω r) *
      (∑ r ∈ Finset.range ℓ, mDepCentered μ h ω r))
    ((Finset.measurable_sum _ fun r _ => measurable_mDepCentered hg r).mul
      (Finset.measurable_sum _ fun r _ => measurable_mDepCentered hh r))
  simp only [mDepCentered] at this
  simpa only [blockProd, mDepBlockCov, mDepCentered] using this

private theorem integrable_blockProd (hg : Measurable g) (hh : Measurable h)
    (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B) (ℓ s : ℕ) :
    Integrable (fun ω => blockProd μ ℓ g h ω s) μ :=
  integrable_of_abs_le_aux (measurable_blockProd hg hh ℓ s)
    fun ω => abs_blockProd_le hBg hBh ℓ ω s

/-- Block products of blocks separated by more than `m` are uncorrelated. -/
private theorem integral_blockProd_sub_mul (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B)
    {ℓ s t : ℕ} (hst : s + (ℓ + m) < t) :
    ∫ ω, (blockProd μ ℓ g h ω s - mDepBlockCov μ g h ℓ) *
      (blockProd μ ℓ g h ω t - mDepBlockCov μ g h ℓ) ∂μ = 0 := by
  have hΦ := (measurable_blockProdFn (μ := μ) hg hh ℓ).sub_const (mDepBlockCov μ g h ℓ)
  have := integral_mul_window hm (N := s + ℓ) (i := s) (a := ℓ) (i' := t) (b := ℓ)
    (by omega) (by omega) hΦ hΦ
  simp only [← blockProd_eq_fn] at this
  rw [this]
  have h0 : ∫ ω, (blockProd μ ℓ g h ω s - mDepBlockCov μ g h ℓ) ∂μ = 0 := by
    rw [integral_sub (integrable_blockProd hg hh hBg hBh ℓ s) (integrable_const _),
      integral_blockProd hs hg hh, integral_const]
    simp
  rw [h0, zero_mul]

private theorem integral_abs_blockProd_le (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B)
    (ℓ s : ℕ) :
    ∫ ω, |blockProd μ ℓ g h ω s| ∂μ ≤ ℓ * (2 * m + 1) * (2 * B * (2 * B)) := by
  have hpt : ∀ ω, |blockProd μ ℓ g h ω s| ≤
      (blockProd μ ℓ g g ω s + blockProd μ ℓ h h ω s) / 2 := fun ω => by
    simp only [blockProd]
    rw [abs_mul]
    nlinarith [sq_nonneg (|∑ r ∈ Finset.range ℓ, mDepCentered μ g ω (r + s)| -
      |∑ r ∈ Finset.range ℓ, mDepCentered μ h ω (r + s)|), sq_abs
      (∑ r ∈ Finset.range ℓ, mDepCentered μ g ω (r + s)), sq_abs
      (∑ r ∈ Finset.range ℓ, mDepCentered μ h ω (r + s))]
  have hgg := integrable_blockProd (μ := μ) hg hg hBg hBg ℓ s
  have hhh := integrable_blockProd (μ := μ) hh hh hBh hBh ℓ s
  calc ∫ ω, |blockProd μ ℓ g h ω s| ∂μ
      ≤ ∫ ω, (blockProd μ ℓ g g ω s + blockProd μ ℓ h h ω s) / 2 ∂μ :=
        integral_mono (integrable_blockProd hg hh hBg hBh ℓ s).abs
          ((hgg.add hhh).div_const 2) hpt
    _ = (mDepBlockCov μ g g ℓ + mDepBlockCov μ h h ℓ) / 2 := by
        rw [integral_div, integral_add hgg hhh, integral_blockProd hs hg hg,
          integral_blockProd hs hh hh]
    _ ≤ ℓ * (2 * m + 1) * (2 * B * (2 * B)) := by
        have := mDepBlockCov_self_le hs hm hg hBg ℓ
        have := mDepBlockCov_self_le hs hm hh hBh ℓ
        linarith

private theorem abs_mDepBlockCov_le (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B)
    (ℓ : ℕ) : |mDepBlockCov μ g h ℓ| ≤ ℓ * (2 * m + 1) * (2 * B * (2 * B)) := by
  rw [← integral_blockProd hs hg hh ℓ 0]
  exact abs_integral_le_integral_abs.trans (integral_abs_blockProd_le hs hm hg hh hBg hBh ℓ 0)

/-- **Second moment of the centered sum of non-wrapping block products.** With
`K = (2Bℓ)²` and `V = ℓ (2m+1) (2B)²`,
`E(Σ_{s<N} (W_s − E W_s))² ≤ N (2(ℓ+m)+1) · 2V (K + V)`. -/
private theorem integral_sum_blockProd_sub_sq_le (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B)
    (hBh : ∀ x, |h x| ≤ B) (ℓ N : ℕ) :
    ∫ ω, (∑ s ∈ Finset.range N, (blockProd μ ℓ g h ω s - mDepBlockCov μ g h ℓ)) ^ 2 ∂μ ≤
      N * (2 * (ℓ + m) + 1) * (2 * (ℓ * (2 * m + 1) * (2 * B * (2 * B))) *
        (ℓ * (2 * B) * (ℓ * (2 * B)) + ℓ * (2 * m + 1) * (2 * B * (2 * B)))) := by
  set e := mDepBlockCov μ g h ℓ
  set V := (ℓ : ℝ) * (2 * m + 1) * (2 * B * (2 * B))
  set K := (ℓ : ℝ) * (2 * B) * (ℓ * (2 * B))
  have hB := nonneg_of_abs_le hBg
  have hV : 0 ≤ V := by positivity
  have he : |e| ≤ V := abs_mDepBlockCov_le hs hm hg hh hBg hBh ℓ
  have hW : ∀ s, Integrable (fun ω => blockProd μ ℓ g h ω s - e) μ := fun s =>
    (integrable_blockProd hg hh hBg hBh ℓ s).sub (integrable_const _)
  have hWW : ∀ s t, Integrable (fun ω => (blockProd μ ℓ g h ω s - e) *
      (blockProd μ ℓ g h ω t - e)) μ := fun s t =>
    integrable_of_abs_le_aux (((measurable_blockProd hg hh ℓ s).sub_const _).mul
      ((measurable_blockProd hg hh ℓ t).sub_const _)) (C := (K + V) * (K + V)) fun ω => by
      rw [abs_mul]
      have h1 := abs_blockProd_le (μ := μ) hBg hBh ℓ ω s
      have h2 := abs_blockProd_le (μ := μ) hBg hBh ℓ ω t
      have a1 : |blockProd μ ℓ g h ω s - e| ≤ K + V := (abs_sub _ _).trans (add_le_add h1 he)
      have a2 : |blockProd μ ℓ g h ω t - e| ≤ K + V := (abs_sub _ _).trans (add_le_add h2 he)
      exact mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
  have hsq : ∀ ω, (∑ s ∈ Finset.range N, (blockProd μ ℓ g h ω s - e)) ^ 2 =
      ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range N,
        (blockProd μ ℓ g h ω s - e) * (blockProd μ ℓ g h ω t - e) := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => hWW s t]
  simp_rw [integral_finsetSum _ fun t _ => hWW _ t]
  have hentry : ∀ s t, |∫ ω, (blockProd μ ℓ g h ω s - e) * (blockProd μ ℓ g h ω t - e) ∂μ| ≤
      2 * V * (K + V) := by
    intro s t
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∀ ω, |(blockProd μ ℓ g h ω s - e) * (blockProd μ ℓ g h ω t - e)| ≤
        (K + V) * (|blockProd μ ℓ g h ω t| + V) := fun ω => by
      rw [abs_mul]
      have h1 := abs_blockProd_le (μ := μ) hBg hBh ℓ ω s
      have a1 : |blockProd μ ℓ g h ω s - e| ≤ K + V := (abs_sub _ _).trans (add_le_add h1 he)
      have a2 : |blockProd μ ℓ g h ω t - e| ≤ |blockProd μ ℓ g h ω t| + V :=
        (abs_sub _ _).trans (add_le_add le_rfl he)
      exact mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
    have hint : Integrable (fun ω => (K + V) * (|blockProd μ ℓ g h ω t| + V)) μ :=
      (((integrable_blockProd hg hh hBg hBh ℓ t).abs).add (integrable_const V)).const_mul _
    calc ∫ ω, |(blockProd μ ℓ g h ω s - e) * (blockProd μ ℓ g h ω t - e)| ∂μ
        ≤ ∫ ω, (K + V) * (|blockProd μ ℓ g h ω t| + V) ∂μ :=
          integral_mono (hWW s t).abs hint hpt
      _ = (K + V) * (∫ ω, |blockProd μ ℓ g h ω t| ∂μ + V) := by
          rw [integral_const_mul, integral_add (integrable_blockProd hg hh hBg hBh ℓ t).abs
            (integrable_const V), integral_const]
          simp
      _ ≤ (K + V) * (V + V) := by
          gcongr
          exact integral_abs_blockProd_le hs hm hg hh hBg hBh ℓ t
      _ = 2 * V * (K + V) := by ring
  have hb := sum_range_sum_range_le_band (n := N) (M := ℓ + m) hentry
    (fun s t hst => integral_blockProd_sub_mul hs hm hg hh hBg hBh hst)
    (fun s t hst => by
      rw [show (fun ω => (blockProd μ ℓ g h ω s - e) * (blockProd μ ℓ g h ω t - e)) =
        fun ω => (blockProd μ ℓ g h ω t - e) * (blockProd μ ℓ g h ω s - e) from
          funext fun ω => mul_comm _ _]
      exact integral_blockProd_sub_mul hs hm hg hh hBg hBh hst)
  push_cast at hb
  exact hb

/-- Chebyshev's inequality in the form used below. -/
private theorem measure_le_integral_sq_div {X : (ℕ → ℝ) → ℝ}
    (hXi : Integrable (fun ω => X ω ^ 2) μ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | δ ≤ |X ω|} ≤ ENNReal.ofReal ((∫ ω, X ω ^ 2 ∂μ) / δ ^ 2) := by
  have hsub : {ω | δ ≤ |X ω|} ⊆ {ω | δ ^ 2 ≤ X ω ^ 2} := fun ω hω => by
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (X ω)]
    exact pow_le_pow_left₀ hδ.le hω 2
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (X ω))
    hXi (δ ^ 2)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hM

omit [IsProbabilityMeasure μ] in
private theorem sum_cBlock (n ℓ : ℕ) (g : ℝ → ℝ) (ω : ℕ → ℝ) :
    ∑ s ∈ Finset.range n, cBlock μ n ℓ g ω s =
      ℓ * ∑ i ∈ Finset.range n, mDepCentered μ g ω i := by
  simp only [← circBlockSum_sub_eq (μ := μ), Finset.sum_sub_distrib, sum_circBlockSum,
    mDepCentered, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ### Asymptotics of the block length -/

variable {ℓ : ℕ → ℕ}

private theorem tendsto_div_natCast_of_sq (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (ℓ n : ℝ) / n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hℓ2
  filter_upwards [hℓ.eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ ℓ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)

private theorem tendsto_blocks_mul_div (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((n / ℓ n : ℕ) : ℝ) * ℓ n / n) atTop (𝓝 1) := by
  have h1 := tendsto_div_natCast_of_sq hℓ hℓ2
  have hlow : Tendsto (fun n : ℕ => 1 - (ℓ n : ℝ) / n) atTop (𝓝 1) := by
    simpa using h1.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hℓ.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hℓ1 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hdm := Nat.div_add_mod n (ℓ n)
    have hmod := Nat.mod_lt n (show 0 < ℓ n by omega)
    have e : ((n / ℓ n : ℕ) : ℝ) * ℓ n + ((n % ℓ n : ℕ) : ℝ) = n := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact hdm)
    have : ((n % ℓ n : ℕ) : ℝ) ≤ ℓ n := by exact_mod_cast hmod.le
    rw [one_sub_div hn'.ne']
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    exact_mod_cast Nat.div_mul_le_self n (ℓ n)

private theorem blocks_mul_div_le (n ℓ : ℕ) : ((n / ℓ : ℕ) : ℝ) * ℓ / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_one hn']
  exact_mod_cast Nat.div_mul_le_self n ℓ

private theorem tendsto_nonwrap_div (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((n + 1 - ℓ n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h1 := tendsto_div_natCast_of_sq hℓ hℓ2
  have hlow : Tendsto (fun n : ℕ => 1 - (ℓ n : ℝ) / n) atTop (𝓝 1) := by
    simpa using h1.const_sub 1
  have hle : ∀ᶠ n in atTop, ℓ n ≤ n := by
    filter_upwards [h1.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_one hn'] at hn
    exact_mod_cast hn.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hle, eventually_gt_atTop 0] with n hln hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [one_sub_div hn'.ne']
    refine div_le_div_of_nonneg_right ?_ hn'.le
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  · filter_upwards [hℓ.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hℓ1 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    exact_mod_cast (show n + 1 - ℓ n ≤ n by omega)

/-! ### The empirical moments of the centered block sums -/

/-- **The empirical second moments of the circular block sums converge in probability to the
long-run covariance**: with `kₙ = ⌊n/ℓₙ⌋`, `ℓₙ → ∞` and `ℓₙ²/n → 0`,
`(kₙ/n) n⁻¹ Σ_{s<n} T_s(g) T_s(h) → σ(g, h)` in `μ`-probability, `T_s` the centered circular
block sums. -/
private theorem tendsto_measure_cBlock_mul (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hh : Measurable h) (hBg : ∀ x, |g x| ≤ B) (hBh : ∀ x, |h x| ≤ B)
    (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => μ {ω | δ ≤ |((n / ℓ n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ *
      ∑ s ∈ Finset.range n, cBlock μ n (ℓ n) g ω s * cBlock μ n (ℓ n) h ω s) -
        mDepLongRunCov μ m g h|}) atTop (𝓝 0) := by
  have hB := nonneg_of_abs_le hBg
  set σ := mDepLongRunCov μ m g h
  set k : ℕ → ℕ := fun n => n / ℓ n
  set N' : ℕ → ℕ := fun n => n + 1 - ℓ n
  set e : ℕ → ℝ := fun n => mDepBlockCov μ g h (ℓ n)
  set X : ℕ → (ℕ → ℝ) → ℝ := fun n ω => ((ℓ n : ℝ))⁻¹ * (n : ℝ)⁻¹ *
    ∑ s ∈ Finset.range (N' n), (blockProd μ (ℓ n) g h ω s - e n)
  set Bnd : ℕ → ℝ := fun n => 32 * B ^ 4 * (2 * m + 1) *
    ((2 * ((ℓ n : ℝ) + m) + 1) * ((ℓ n : ℝ) + 2 * m + 1)) / n
  have hℓn := tendsto_div_natCast_of_sq hℓ hℓ2
  have hkl := tendsto_blocks_mul_div hℓ hℓ2
  have hN' := tendsto_nonwrap_div hℓ hℓ2
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  -- the variance bound
  have hBnd : Tendsto Bnd atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 32 * B ^ 4 * (2 * m + 1) *
        (2 * ((ℓ n : ℝ) ^ 2 / n) + (4 * (m : ℝ) + 2 * m + 3) * ((ℓ n : ℝ) / n) +
          (2 * (m : ℝ) + 1) * (2 * m + 1) * (n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have := ((hℓ2.const_mul 2).add (hℓn.const_mul (4 * (m : ℝ) + 2 * m + 3))).add
        (hinv.const_mul ((2 * (m : ℝ) + 1) * (2 * m + 1)))
      simpa using this.const_mul (32 * B ^ 4 * (2 * m + 1))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Bnd]
    field_simp
    ring
  have hXbound : ∀ n, 0 < n → 0 < ℓ n → ∫ ω, X n ω ^ 2 ∂μ ≤ Bnd n := by
    intro n hn hℓ0
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hℓ' : (ℓ n : ℝ) ≠ 0 := by exact_mod_cast hℓ0.ne'
    have hsq : ∀ ω, X n ω ^ 2 = (((ℓ n : ℝ))⁻¹ * (n : ℝ)⁻¹) ^ 2 *
        (∑ s ∈ Finset.range (N' n), (blockProd μ (ℓ n) g h ω s - e n)) ^ 2 := fun ω => by
      simp only [X]
      ring
    simp_rw [hsq]
    rw [integral_const_mul]
    have hv := integral_sum_blockProd_sub_sq_le hs hm hg hh hBg hBh (ℓ n) (N' n)
    have hN'n : ((N' n : ℕ) : ℝ) ≤ n := by exact_mod_cast (show N' n ≤ n by simp only [N']; omega)
    calc (((ℓ n : ℝ))⁻¹ * (n : ℝ)⁻¹) ^ 2 *
          ∫ ω, (∑ s ∈ Finset.range (N' n), (blockProd μ (ℓ n) g h ω s - e n)) ^ 2 ∂μ
        ≤ (((ℓ n : ℝ))⁻¹ * (n : ℝ)⁻¹) ^ 2 * (n * (2 * (ℓ n + m) + 1) *
          (2 * (ℓ n * (2 * m + 1) * (2 * B * (2 * B))) *
            (ℓ n * (2 * B) * (ℓ n * (2 * B)) + ℓ n * (2 * m + 1) * (2 * B * (2 * B))))) := by
          refine mul_le_mul_of_nonneg_left (hv.trans ?_) (sq_nonneg _)
          gcongr
      _ = Bnd n := by
          simp only [Bnd]
          field_simp
          ring
  -- the deterministic parts
  have hD : Tendsto (fun n : ℕ => ((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ * (N' n * e n)) - σ) atTop
      (𝓝 0) := by
    have he := (tendsto_mDepBlockCov_div hs hm hg hh hBg hBh).comp hℓ
    have := ((hkl.mul hN').mul he).sub_const σ
    rw [one_mul, one_mul, sub_self] at this
    refine this.congr' ?_
    filter_upwards [hℓ.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hℓ1 hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hℓ' : (ℓ n : ℝ) ≠ 0 := by exact_mod_cast (show ℓ n ≠ 0 by omega)
    simp only [Function.comp_apply, e, k, N']
    field_simp
  have hR : Tendsto (fun n : ℕ => ((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ *
      (ℓ n * (ℓ n * (2 * B) * (ℓ n * (2 * B)))))) atTop (𝓝 0) := by
    have := (hkl.mul (hℓ2.const_mul (4 * B ^ 2)))
    rw [mul_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [k]
    field_simp
    ring
  have hδ3 : 0 < δ / 3 := by positivity
  have hupper : Tendsto (fun n => ENNReal.ofReal (Bnd n / (δ / 3) ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using hBnd.div_const ((δ / 3) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => bot_le) ?_
  have hle : ∀ᶠ n in atTop, ℓ n ≤ n := by
    filter_upwards [hℓn.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n h hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_one hn'] at h
    exact_mod_cast h.le
  filter_upwards [hℓ.eventually_ge_atTop 1, eventually_gt_atTop 0, hle,
    (hD.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < δ / 3 by simpa using hδ3))),
    (hR.eventually (gt_mem_nhds hδ3))] with n hℓ1 hn hln hDn hRn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hℓ' : (ℓ n : ℝ) ≠ 0 := by exact_mod_cast (show ℓ n ≠ 0 by omega)
  have hXi : Integrable (fun ω => X n ω ^ 2) μ := by
    refine integrable_of_abs_le_aux (((measurable_const.mul (Finset.measurable_sum _
      fun s _ => (measurable_blockProd hg hh _ s).sub_const _))).pow_const 2)
      (C := (((ℓ n : ℝ))⁻¹ * (n : ℝ)⁻¹ * (N' n * (ℓ n * (2 * B) * (ℓ n * (2 * B)) +
        ℓ n * (2 * m + 1) * (2 * B * (2 * B))))) ^ 2) fun ω => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    simp only [X]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((ℓ n : ℝ))⁻¹ * (n : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    calc ∑ s ∈ Finset.range (N' n), |blockProd μ (ℓ n) g h ω s - e n|
        ≤ ∑ _s ∈ Finset.range (N' n), (ℓ n * (2 * B) * (ℓ n * (2 * B)) +
          ℓ n * (2 * m + 1) * (2 * B * (2 * B))) :=
          Finset.sum_le_sum fun s _ => (abs_sub _ _).trans (add_le_add
            (abs_blockProd_le hBg hBh _ ω s) (abs_mDepBlockCov_le hs hm hg hh hBg hBh _))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (measure_mono fun ω hω => ?_).trans ((measure_le_integral_sq_div hXi hδ3).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hXbound n hn (by omega))
      (by positivity))))
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  -- decomposition of the empirical second moment
  have hsplit : ∑ s ∈ Finset.range n, cBlock μ n (ℓ n) g ω s * cBlock μ n (ℓ n) h ω s =
      (∑ s ∈ Finset.range (N' n), (blockProd μ (ℓ n) g h ω s - e n) + N' n * e n) +
      ∑ s ∈ Finset.Ico (N' n) n, cBlock μ n (ℓ n) g ω s * cBlock μ n (ℓ n) h ω s := by
    rw [← Finset.sum_range_add_sum_Ico _ (show N' n ≤ n by simp only [N']; omega)]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_add_cancel]
    refine Finset.sum_congr rfl fun s hs => cBlock_mul_eq_blockProd ?_ ω
    have := Finset.mem_range.1 hs
    simp only [N'] at this
    omega
  have hRb : |∑ s ∈ Finset.Ico (N' n) n, cBlock μ n (ℓ n) g ω s * cBlock μ n (ℓ n) h ω s| ≤
      ℓ n * (ℓ n * (2 * B) * (ℓ n * (2 * B))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ Finset.Ico (N' n) n, |cBlock μ n (ℓ n) g ω s * cBlock μ n (ℓ n) h ω s|
        ≤ ∑ _s ∈ Finset.Ico (N' n) n, ℓ n * (2 * B) * (ℓ n * (2 * B)) :=
          Finset.sum_le_sum fun s _ => by
            rw [abs_mul]
            exact mul_le_mul (abs_sum_mDepCentered_le hBg ω _ _)
              (abs_sum_mDepCentered_le hBh ω _ _) (abs_nonneg _) (by positivity)
      _ ≤ ℓ n * (ℓ n * (2 * B) * (ℓ n * (2 * B))) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (show n - N' n ≤ ℓ n by simp only [N']; omega)
  have hkl1 := blocks_mul_div_le n (ℓ n)
  have hkl0 : 0 ≤ ((n / ℓ n : ℕ) : ℝ) * ℓ n / n := by positivity
  have hXeq : ((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ *
      ∑ s ∈ Finset.range (N' n), (blockProd μ (ℓ n) g h ω s - e n)) =
      ((n / ℓ n : ℕ) : ℝ) * ℓ n / n * X n ω := by
    simp only [X, k]
    field_simp
  have hdec : ((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ *
      ∑ s ∈ Finset.range n, cBlock μ n (ℓ n) g ω s * cBlock μ n (ℓ n) h ω s) - σ =
      ((n / ℓ n : ℕ) : ℝ) * ℓ n / n * X n ω +
      (((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ * (N' n * e n)) - σ) +
      ((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ *
        ∑ s ∈ Finset.Ico (N' n) n, cBlock μ n (ℓ n) g ω s * cBlock μ n (ℓ n) h ω s) := by
    rw [hsplit, ← hXeq]
    ring
  have hR' : |((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ *
      ∑ s ∈ Finset.Ico (N' n) n, cBlock μ n (ℓ n) g ω s * cBlock μ n (ℓ n) h ω s)| ≤
      ((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ * (ℓ n * (ℓ n * (2 * B) * (ℓ n * (2 * B))))) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k n : ℕ) : ℝ) / n),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRb (by positivity))
      (by positivity)
  have hX' : |((n / ℓ n : ℕ) : ℝ) * ℓ n / n * X n ω| ≤ |X n ω| := by
    rw [abs_mul, abs_of_nonneg hkl0]
    exact mul_le_of_le_one_left (abs_nonneg _) hkl1
  have := abs_add_three (((n / ℓ n : ℕ) : ℝ) * ℓ n / n * X n ω)
    (((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ * (N' n * e n)) - σ)
    (((k n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ *
        ∑ s ∈ Finset.Ico (N' n) n, cBlock μ n (ℓ n) g ω s * cBlock μ n (ℓ n) h ω s))
  rw [← hdec] at this
  simp only [k] at hω this hDn hRn hR'
  linarith

/-- **The empirical means of the centered circular block sums vanish in probability**:
`(kₙ/n)^{1/2} n⁻¹ Σ_{s<n} T_s(g) → 0` in `μ`-probability. -/
private theorem tendsto_measure_cBlock_mean (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hg : Measurable g) (hBg : ∀ x, |g x| ≤ B) (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => μ {ω | δ ≤ |Real.sqrt (((n / ℓ n : ℕ) : ℝ) / n) * ((n : ℝ)⁻¹ *
      ∑ s ∈ Finset.range n, cBlock μ n (ℓ n) g ω s)|}) atTop (𝓝 0) := by
  have hB := nonneg_of_abs_le hBg
  have hℓn := tendsto_div_natCast_of_sq hℓ hℓ2
  set C := (2 * (m : ℝ) + 1) * (2 * B * (2 * B))
  have hupper : Tendsto (fun n : ℕ => ENNReal.ofReal (C * ((ℓ n : ℝ) / n) / δ ^ 2)) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (hℓn.const_mul C).div_const (δ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set c := Real.sqrt (((n / ℓ n : ℕ) : ℝ) / n) * ((n : ℝ)⁻¹ * ℓ n)
  have hval : ∀ ω, Real.sqrt (((n / ℓ n : ℕ) : ℝ) / n) * ((n : ℝ)⁻¹ *
      ∑ s ∈ Finset.range n, cBlock μ n (ℓ n) g ω s) =
      c * ∑ i ∈ Finset.range n, mDepCentered μ g ω i := fun ω => by
    rw [sum_cBlock]
    simp only [c]
    ring
  simp_rw [hval]
  have hI := integrable_mDepCentered_mul (μ := μ) hg hg hBg hBg
  have hXi : Integrable (fun ω => (c * ∑ i ∈ Finset.range n, mDepCentered μ g ω i) ^ 2) μ := by
    have : (fun ω => (c * ∑ i ∈ Finset.range n, mDepCentered μ g ω i) ^ 2) =
        fun ω => c ^ 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          mDepCentered μ g ω i * mDepCentered μ g ω j := funext fun ω => by
      rw [mul_pow, sq (∑ i ∈ Finset.range n, _), Finset.sum_mul_sum]
    rw [this]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j).const_mul _
  refine (measure_le_integral_sq_div hXi hδ).trans (ENNReal.ofReal_le_ofReal ?_)
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hsq : ∀ ω, (c * ∑ i ∈ Finset.range n, mDepCentered μ g ω i) ^ 2 =
      c ^ 2 * ((∑ i ∈ Finset.range n, mDepCentered μ g ω i) *
        (∑ i ∈ Finset.range n, mDepCentered μ g ω i)) := fun ω => by ring
  simp_rw [hsq]
  rw [integral_const_mul]
  have hv := mDepBlockCov_self_le hs hm hg hBg n
  unfold mDepBlockCov at hv
  have hc2 : c ^ 2 = ((n / ℓ n : ℕ) : ℝ) / n * ((n : ℝ)⁻¹ * ℓ n) ^ 2 := by
    simp only [c]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hkl := blocks_mul_div_le n (ℓ n)
  calc c ^ 2 * ∫ ω, (∑ i ∈ Finset.range n, mDepCentered μ g ω i) *
        (∑ i ∈ Finset.range n, mDepCentered μ g ω i) ∂μ
      ≤ c ^ 2 * (n * (2 * m + 1) * (2 * B * (2 * B))) :=
        mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = ((n / ℓ n : ℕ) : ℝ) * ℓ n / n * (C * ((ℓ n : ℝ) / n)) := by
        rw [hc2]
        simp only [C]
        field_simp
    _ ≤ 1 * (C * ((ℓ n : ℝ) / n)) :=
        mul_le_mul_of_nonneg_right hkl (by positivity)
    _ = C * ((ℓ n : ℝ) / n) := one_mul _

end BlockLLN

section BlockFidi

open scoped Matrix

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m d : ℕ} {B : ℝ}
  {f : Fin d → ℝ → ℝ} {ℓ : ℕ → ℕ}

omit [IsProbabilityMeasure μ] in
/-- The long-run covariance is symmetric. -/
theorem mDepLongRunCov_comm (g h : ℝ → ℝ) :
    mDepLongRunCov μ m g h = mDepLongRunCov μ m h g := by
  unfold mDepLongRunCov
  congr 1
  · unfold mDepLagCov
    congr 1
    funext ω
    ring
  · exact Finset.sum_congr rfl fun s _ => add_comm _ _

/-- The long-run covariance matrix `Σ_{ab} = σ(f_a, f_b)` of a finite family of functions. -/
noncomputable def mDepLongRunCovMatrix (μ : Measure (ℕ → ℝ)) (m : ℕ) (f : Fin d → ℝ → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => mDepLongRunCov μ m (f a) (f b)

/-- The long-run covariance matrix of a stationary `m`-dependent sequence is positive
semidefinite. -/
theorem posSemidef_mDepLongRunCovMatrix (hs : IsStationarySeq μ) (hm : IsMDependentSeq μ m)
    (hf : ∀ a, Measurable (f a)) (hB : ∀ a x, |f a x| ≤ B) :
    (mDepLongRunCovMatrix μ m f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun a b => ?_) fun x => ?_
  · simp only [mDepLongRunCovMatrix, Matrix.of_apply, star_trivial]
    exact mDepLongRunCov_comm _ _
  have hq : star x ⬝ᵥ (mDepLongRunCovMatrix μ m f *ᵥ x) =
      ∑ a, ∑ b, x a * x b * mDepLongRunCov μ m (f a) (f b) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, mDepLongRunCovMatrix, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hq]
  have hlim : Tendsto (fun ℓ : ℕ => ∑ a, ∑ b, x a * x b * (mDepBlockCov μ (f a) (f b) ℓ / ℓ))
      atTop (𝓝 (∑ a, ∑ b, x a * x b * mDepLongRunCov μ m (f a) (f b))) :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      (tendsto_mDepBlockCov_div hs hm (hf a) (hf b) (hB a) (hB b)).const_mul _
  refine ge_of_tendsto' hlim fun ℓ => ?_
  have hint : ∀ a b, Integrable (fun ω => blockProd μ ℓ (f a) (f b) ω 0) μ := fun a b =>
    integrable_blockProd (hf a) (hf b) (hB a) (hB b) ℓ 0
  have he : ∑ a, ∑ b, x a * x b * mDepBlockCov μ (f a) (f b) ℓ =
      ∫ ω, ∑ a, ∑ b, x a * x b * blockProd μ ℓ (f a) (f b) ω 0 ∂μ := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hint a b).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hint a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, integral_blockProd hs (hf a) (hf b)]
  have hsq : ∀ ω, ∑ a, ∑ b, x a * x b * blockProd μ ℓ (f a) (f b) ω 0 =
      (∑ a, x a * ∑ r ∈ Finset.range ℓ, mDepCentered μ (f a) ω (r + 0)) ^ 2 := fun ω => by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [blockProd]
    ring
  have hdiv : ∑ a, ∑ b, x a * x b * (mDepBlockCov μ (f a) (f b) ℓ / ℓ) =
      (∑ a, ∑ b, x a * x b * mDepBlockCov μ (f a) (f b) ℓ) / ℓ := by
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hdiv, he]
  exact div_nonneg (integral_nonneg fun ω => by rw [hsq ω]; positivity) (Nat.cast_nonneg _)

/-- The scaled circular block sums `√(k/n) Σ_{r<ℓ} f_a(ω_{(s+r) mod n})`, `k = ⌊n/ℓ⌋`, as points
of `ℝ^d` indexed by the block start `s < n`. -/
noncomputable def circBlockVec (n ℓ : ℕ) (f : Fin d → ℝ → ℝ) (ω : ℕ → ℝ) (s : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a => Real.sqrt (((n / ℓ : ℕ) : ℝ) / n) * circBlockSum n ℓ (f a) ω s

private theorem eventually_le_blocks (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) (K : ℕ) :
    ∀ᶠ n in atTop, K ≤ n / ℓ n := by
  have hℓn := tendsto_div_natCast_of_sq hℓ hℓ2
  filter_upwards [hℓn.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / ((K : ℝ) + 1) by positivity)),
    eventually_gt_atTop 0, hℓ.eventually_ge_atTop 1] with n h hn hℓ1
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hn' (by positivity), one_mul] at h
  have h0 : (0 : ℝ) ≤ ℓ n := Nat.cast_nonneg _
  have : (K : ℝ) * ℓ n ≤ n := by nlinarith
  exact_mod_cast this

/-- **Conditional finite-dimensional CLT for the circular block bootstrap of a stationary
`m`-dependent sequence.** Let `μ` be the law of a stationary `m`-dependent real sequence, let
`f_1, …, f_d` be bounded measurable, and let the block lengths satisfy `ℓₙ → ∞` and `ℓₙ²/n → 0`.
With `kₙ = ⌊n/ℓₙ⌋`, the law of the centered resampled mean of `kₙ` blocks drawn uniformly from the
`n` circular blocks, `kₙ^{-1/2} Σ_{j<kₙ} (Y_{J_j} − Ȳ)`, `Y_s = circBlockVec n ℓₙ f ω s`, converges
to `N(0, Σ)` in `μ`-probability in the bounded Lipschitz distance, where `Σ` is the long-run
covariance matrix of `(f_a(ω_0))_a`. -/
theorem tendsto_measure_dBL_resampleMeanLaw_circBlockVec (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (hf : ∀ a, Measurable (f a)) (hB : ∀ a x, |f a x| ≤ B)
    (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε < dBL (resampleMeanLaw (circBlockVec n (ℓ n) f ω)
      (n / ℓ n)) (multivariateGaussian 0 (mDepLongRunCovMatrix μ m f))}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, K, hK⟩ :=
    exists_dBL_resampleMeanLaw_le (posSemidef_mDepLongRunCovMatrix hs hm hf hB) hε
  set η := δ / ((d : ℝ) + 1)
  have hη : 0 < η := by positivity
  set r : ℕ → ℝ := fun n => Real.sqrt (((n / ℓ n : ℕ) : ℝ) / n)
  set Em : ℕ → Fin d → Set (ℕ → ℝ) := fun n a => {ω | η ≤ |r n * ((n : ℝ)⁻¹ *
    ∑ s ∈ Finset.range n, cBlock μ n (ℓ n) (f a) ω s)|}
  set Ec : ℕ → Fin d × Fin d → Set (ℕ → ℝ) := fun n p => {ω | δ ≤ |((n / ℓ n : ℕ) : ℝ) / n *
    ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, cBlock μ n (ℓ n) (f p.1) ω s *
      cBlock μ n (ℓ n) (f p.2) ω s) - mDepLongRunCov μ m (f p.1) (f p.2)|}
  have hlim : Tendsto (fun n => ∑ a, μ (Em n a) + ∑ p, μ (Ec n p)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ a, μ (Em n a)) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun a _ =>
        tendsto_measure_cBlock_mean hs hm (hf a) (hB a) hℓ hℓ2 hη
      rw [Finset.sum_const_zero] at h
      exact h
    have h2 : Tendsto (fun n => ∑ p, μ (Ec n p)) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin d × Fin d)) fun p _ =>
        tendsto_measure_cBlock_mul hs hm (hf p.1) (hf p.2) (hB p.1) (hB p.2) hℓ hℓ2 hδ
      rw [Finset.sum_const_zero] at h
      exact h
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  have hmax : ∀ᶠ n in atTop, (d : ℝ) * (ℓ n * (2 * B)) ^ 2 / n ≤ δ := by
    have : Tendsto (fun n : ℕ => (d : ℝ) * (2 * B) ^ 2 * ((ℓ n : ℝ) ^ 2 / n)) atTop (𝓝 0) := by
      simpa using hℓ2.const_mul ((d : ℝ) * (2 * B) ^ 2)
    filter_upwards [this.eventually (ge_mem_nhds hδ)] with n hn
    calc (d : ℝ) * (ℓ n * (2 * B)) ^ 2 / n = (d : ℝ) * (2 * B) ^ 2 * ((ℓ n : ℝ) ^ 2 / n) := by
          ring
      _ ≤ δ := hn
  filter_upwards [eventually_le_blocks hℓ hℓ2 K, hmax, eventually_gt_atTop 0] with n hkn hmaxn hn
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)))
  intro ω hω
  simp only [mem_ofPred_eq] at hω
  by_contra hcon
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine absurd ?_ (not_le.2 hω)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set c : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun a => r n * (ℓ n * ∫ ω', f a (ω' 0) ∂μ)
  set y : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun s => WithLp.toLp 2 fun a => r n * cBlock μ n (ℓ n) (f a) ω s
  have hyc : circBlockVec n (ℓ n) f ω = fun s => y s + c := by
    funext s
    ext a
    simp only [circBlockVec, y, c, PiLp.add_apply, PiLp.toLp_apply, ← mul_add,
      ← circBlockSum_sub_eq (μ := μ), sub_add_cancel, r]
  have hlaw : resampleMeanLaw (circBlockVec n (ℓ n) f ω) (n / ℓ n) =
      resampleMeanLaw y (n / ℓ n) := by
    simp only [resampleMeanLaw, hyc, resampleMean_add_const y c hn]
  rw [hlaw]
  have hr2 : r n * r n = ((n / ℓ n : ℕ) : ℝ) / n := Real.mul_self_sqrt (by positivity)
  refine hK n (n / ℓ n) y hn hkn ?_ ?_ ?_
  · -- the mean
    have hcoord : ∀ a, ((n : ℝ)⁻¹ • ∑ j, y j) a = r n * ((n : ℝ)⁻¹ *
        ∑ s ∈ Finset.range n, cBlock μ n (ℓ n) (f a) ω s) := fun a => by
      simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, y, smul_eq_mul]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun s => cBlock μ n (ℓ n) (f a) ω s) n]
      ring
    have hsq : ‖(n : ℝ)⁻¹ • ∑ j, y j‖ ^ 2 ≤ δ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ a, (((n : ℝ)⁻¹ • ∑ j, y j) a) ^ 2 ≤ ∑ _a : Fin d, η ^ 2 :=
            Finset.sum_le_sum fun a _ => by
              rw [hcoord, ← sq_abs]
              have := h1 a
              simp only [Em, mem_ofPred_eq, not_le] at this
              exact pow_le_pow_left₀ (abs_nonneg _) this.le 2
        _ = (d : ℝ) * η ^ 2 := by simp
        _ ≤ δ ^ 2 := by
            simp only [η]
            rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
            have hd : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg δ)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero).1 hsq
  · -- the second moments
    intro a b
    have := h2 (a, b)
    simp only [Ec, mem_ofPred_eq, not_le] at this
    refine le_of_eq_of_le ?_ this.le
    congr 1
    simp only [y, mDepLongRunCovMatrix, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun s => r n * cBlock μ n (ℓ n) (f a) ω s *
      (r n * cBlock μ n (ℓ n) (f b) ω s)) n, ← hr2, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  · -- the maximal block
    intro j
    rw [EuclideanSpace.real_norm_sq_eq]
    have hk0 : (0 : ℝ) ≤ ((n / ℓ n : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ∑ a, (y j a) ^ 2 ≤ ∑ _a : Fin d, ((n / ℓ n : ℕ) : ℝ) / n * (ℓ n * (2 * B)) ^ 2 :=
          Finset.sum_le_sum fun a _ => by
            simp only [y]
            rw [mul_pow, ← sq_abs (cBlock μ n (ℓ n) (f a) ω j), sq (r n), hr2]
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
              (by positivity)
            exact abs_sum_mDepCentered_le (hB a) ω (ℓ n) (fun q => (j + q) % n)
      _ = ((n / ℓ n : ℕ) : ℝ) * ((d : ℝ) * (ℓ n * (2 * B)) ^ 2 / n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ((n / ℓ n : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_left hmaxn hk0
      _ = δ * ((n / ℓ n : ℕ) : ℝ) := mul_comm _ _

end BlockFidi

section BlockBootFidi

variable {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] {m d : ℕ} {ℓ : ℕ → ℕ}

/-- The resampled values of the circular block bootstrap, summed, are the sums of the drawn
blocks. -/
private theorem sum_circBlockSample_eq (n ℓ k : ℕ) (g : ℝ → ℝ) (ω : ℕ → ℝ)
    (I : Fin k → Fin n) :
    ∑ q : Fin (k * ℓ), g (circBlockSample n ℓ k ω I q) =
      ∑ j : Fin k, circBlockSum n ℓ g ω (I j) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [circBlockSum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [circBlockSum, Finset.sum_range (fun r => g (ω (((I j : ℕ) + r) % n)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hlt : ((finProdFinEquiv (j, r) : Fin (k * ℓ)) : ℕ) < k * ℓ := (finProdFinEquiv (j, r)).2
  have hv : ((finProdFinEquiv (j, r) : Fin (k * ℓ)) : ℕ) = r + ℓ * j :=
    finProdFinEquiv_apply_val _
  have h1 : ((r : ℕ) + ℓ * j) / ℓ = j := by
    rw [Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt r.2, zero_add]
  have h2 : ((r : ℕ) + ℓ * j) % ℓ = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  have key : ∀ (q : ℕ) (hq' : q / ℓ < k), q = r + ℓ * j →
      ω (((I ⟨q / ℓ, hq'⟩ : ℕ) + q % ℓ) % n) = ω (((I j : ℕ) + r) % n) := by
    rintro q hq' rfl
    have : I ⟨((r : ℕ) + ℓ * j) / ℓ, hq'⟩ = I j := congrArg I (Fin.ext h1)
    rw [this, h2]
  simp only [circBlockSample, hlt, ↓reduceDIte]
  exact congrArg g (key _ _ hv)

private theorem abs_weightedIndicator_le_abs (φ : ℝ → ℝ) (t x : ℝ) :
    |weightedIndicator φ t x| ≤ |φ t| := by
  rw [weightedIndicator, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  simp only [Set.indicator_apply]
  split_ifs <;> norm_num

/-- **Conditional finite-dimensional CLT for the circular block bootstrap process.** Let `μ` be
the law of a stationary `m`-dependent real sequence, `φ : ℝ → ℝ` any weight, `t_1, …, t_d ∈ ℝ`,
and let the block lengths satisfy `ℓₙ → ∞` and `ℓₙ²/n → 0`, `kₙ = ⌊n/ℓₙ⌋`. Then the bootstrap
law of `(V*ₙ(t_a))_a`, `V*ₙ(t) = √n (n⁻¹ Σ_{q<kₙℓₙ} f_t(Y*_q) − n⁻¹ Σ_{i<n} f_t(ω_i))`,
`f_t = weightedIndicator φ t`, converges to `N(0, Σ)` in `μ`-probability in the bounded Lipschitz
distance, `Σ_{ab}` the long-run covariance of `f_{t_a}(ω_0)` and `f_{t_b}(ω_0)`. -/
theorem tendsto_measure_dBL_circBlockBootProcFun_fidi (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) (φ : ℝ → ℝ) (t : Fin d → ℝ) (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε < dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n =>
      (WithLp.toLp 2 fun a => circBlockBootProcFun φ n (ℓ n) (n / ℓ n) ω I (t a) :
        EuclideanSpace ℝ (Fin d)))
      (multivariateGaussian 0 (mDepLongRunCovMatrix μ m fun a => weightedIndicator φ (t a)))})
      atTop (𝓝 0) := by
  set f : Fin d → ℝ → ℝ := fun a => weightedIndicator φ (t a)
  set Bφ : ℝ := ∑ a, |φ (t a)|
  have hBφ : 0 ≤ Bφ := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hfB : ∀ a x, |f a x| ≤ Bφ := fun a x =>
    (abs_weightedIndicator_le_abs φ (t a) x).trans
      (Finset.single_le_sum (f := fun a => |φ (t a)|) (fun a _ => abs_nonneg _)
        (Finset.mem_univ a))
  have hfm : ∀ a, Measurable (f a) := fun a => measurable_weightedIndicator φ (t a)
  have hmain := tendsto_measure_dBL_resampleMeanLaw_circBlockVec hs hm hfm hfB hℓ hℓ2
    (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain
    (Eventually.of_forall fun _ => bot_le) ?_
  have hρ : ∀ᶠ n in atTop, (d : ℝ) * (ℓ n * Bφ) ^ 2 / n ≤ (ε / 2) ^ 2 := by
    have : Tendsto (fun n : ℕ => (d : ℝ) * Bφ ^ 2 * ((ℓ n : ℝ) ^ 2 / n)) atTop (𝓝 0) := by
      simpa using hℓ2.const_mul ((d : ℝ) * Bφ ^ 2)
    filter_upwards [this.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) ^ 2))]
      with n hn
    calc (d : ℝ) * (ℓ n * Bφ) ^ 2 / n = (d : ℝ) * Bφ ^ 2 * ((ℓ n : ℝ) ^ 2 / n) := by ring
      _ ≤ _ := hn
  filter_upwards [hρ, eventually_le_blocks hℓ hℓ2 1, eventually_gt_atTop 0,
    hℓ.eventually_ge_atTop 1] with n hρn hk1 hn hℓ1
  refine measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  set k := n / ℓ n with hk
  set V : (Fin k → Fin n) → EuclideanSpace ℝ (Fin d) := fun I =>
    WithLp.toLp 2 fun a => circBlockBootProcFun φ n (ℓ n) k ω I (t a)
  set R := resampleMean (circBlockVec n (ℓ n) f ω) k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  have hsk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk'.le
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk'
  have hkl : ((k * ℓ n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (ℓ n)
  have hkl' : (n : ℝ) - ℓ n ≤ ((k * ℓ n : ℕ) : ℝ) := by
    have := Nat.div_add_mod n (ℓ n)
    have hmod := Nat.mod_lt n (show 0 < ℓ n by omega)
    have e : ((k * ℓ n : ℕ) : ℝ) + ((n % ℓ n : ℕ) : ℝ) = n := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact this)
    have : ((n % ℓ n : ℕ) : ℝ) ≤ ℓ n := by exact_mod_cast hmod.le
    linarith
  -- the coordinatewise difference
  have hcoord : ∀ I a, V I a - R I a =
      (Real.sqrt n)⁻¹ * (((k * ℓ n : ℕ) : ℝ) / n - 1) * ∑ i : Fin n, f a (ω i) := by
    intro I a
    have hS : ∑ i : Fin n, circBlockSum n (ℓ n) (f a) ω i = ℓ n * ∑ i : Fin n, f a (ω i) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => circBlockSum n (ℓ n) (f a) ω i) n,
        sum_circBlockSum, ← Fin.sum_univ_eq_sum_range (fun i => f a (ω i)) n]
    have hV : V I a = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ j : Fin k, circBlockSum n (ℓ n) (f a) ω (I j) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, f a (ω i)) := by
      simp only [V, circBlockBootProcFun, f]
      rw [sum_circBlockSample_eq]
    have hR : R I a = (Real.sqrt k)⁻¹ * ∑ j : Fin k, (Real.sqrt (k / n) *
        circBlockSum n (ℓ n) (f a) ω (I j) - (n : ℝ)⁻¹ * ∑ i : Fin n,
          Real.sqrt (k / n) * circBlockSum n (ℓ n) (f a) ω i) := by
      simp [R, resampleMean, circBlockVec, Finset.mul_sum, ← hk]
    rw [hV, hR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hS,
      Real.sqrt_div' _ hn'.le]
    push_cast
    generalize Real.sqrt (n : ℝ) = sn at hsn hsn0 ⊢
    generalize Real.sqrt (k : ℝ) = sk at hsk hsk0 ⊢
    rw [← hsn, ← hsk]
    field_simp
    ring
  have hclose : ∀ I, dist (V I) (R I) ≤ ε / 2 := by
    intro I
    rw [dist_eq_norm]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a, ((V I - R I) a) ^ 2 ≤ ∑ _a : Fin d, (ℓ n * Bφ) ^ 2 / n :=
          Finset.sum_le_sum fun a _ => by
            rw [PiLp.sub_apply, hcoord, ← sq_abs]
            have hsum : |∑ i : Fin n, f a (ω i)| ≤ n * Bφ := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ i : Fin n, |f a (ω i)| ≤ ∑ _i : Fin n, Bφ :=
                    Finset.sum_le_sum fun i _ => hfB a _
                _ = n * Bφ := by simp
            have hfac : |(Real.sqrt n)⁻¹ * (((k * ℓ n : ℕ) : ℝ) / n - 1)| ≤
                (Real.sqrt n)⁻¹ * (ℓ n / n) := by
              rw [abs_mul, abs_of_pos (inv_pos.2 hsn0)]
              refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hsn0).le
              rw [abs_le]
              constructor
              · rw [neg_le, neg_sub, ← div_self hn'.ne', div_sub_div_same]
                exact div_le_div_of_nonneg_right (by linarith) hn'.le
              · have : ((k * ℓ n : ℕ) : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact hkl
                have : (0 : ℝ) ≤ (ℓ n : ℝ) / n := by positivity
                linarith
            calc |(Real.sqrt n)⁻¹ * (((k * ℓ n : ℕ) : ℝ) / n - 1) *
                  ∑ i : Fin n, f a (ω i)| ^ 2
                ≤ ((Real.sqrt n)⁻¹ * (ℓ n / n) * (n * Bφ)) ^ 2 := by
                  rw [abs_mul]
                  exact pow_le_pow_left₀ (by positivity)
                    (mul_le_mul hfac hsum (abs_nonneg _) (by positivity)) 2
              _ = (ℓ n * Bφ) ^ 2 / n := by
                  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn'.le]
                  field_simp
      _ = (d : ℝ) * (ℓ n * Bφ) ^ 2 / n := by simp [mul_div_assoc]
      _ ≤ (ε / 2) ^ 2 := hρn
  have : Nonempty (Fin k → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  have := isProbabilityMeasure_unifLaw V
  have := isProbabilityMeasure_unifLaw R
  have hd1 : dBL (unifLaw V) (unifLaw R) ≤ ε / 2 := by
    refine (dBL_unifLaw_le V R).trans ?_
    have hc : (0 : ℝ) < Fintype.card (Fin k → Fin n) := by exact_mod_cast Fintype.card_pos
    calc (Fintype.card (Fin k → Fin n) : ℝ)⁻¹ * ∑ I, dist (V I) (R I)
        ≤ (Fintype.card (Fin k → Fin n) : ℝ)⁻¹ * ∑ _I : Fin k → Fin n, ε / 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => hclose I) (by positivity)
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  have htri := dBL_triangle (unifLaw V) (unifLaw R)
    (multivariateGaussian 0 (mDepLongRunCovMatrix μ m f))
  change ε / 2 < dBL (unifLaw R) (multivariateGaussian 0 (mDepLongRunCovMatrix μ m f))
  linarith

/-- The finite-dimensional statement of `tendsto_measure_dBL_circBlockBootProcFun_fidi` for the
marginals of the `B_m(ℝ)`-valued process `circBlockBootProc`, for measurable `φ` with an envelope
`G` of the weighted class. -/
theorem tendsto_measure_dBL_circBlockBootProc_fidi (hs : IsStationarySeq μ)
    (hm : IsMDependentSeq μ m) {φ G : ℝ → ℝ} (hφ : Measurable φ)
    (hG : ∀ t x, |weightedIndicator φ t x| ≤ G x) (t : Fin d → ℝ)
    (hℓ : Tendsto ℓ atTop atTop)
    (hℓ2 : Tendsto (fun n : ℕ => (ℓ n : ℝ) ^ 2 / n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε < dBL (unifLaw fun I : Fin (n / ℓ n) → Fin n =>
      (WithLp.toLp 2 fun a =>
        boundedMeasurableEval ℝ (circBlockBootProc φ n (ℓ n) (n / ℓ n) ω I) (t a) :
          EuclideanSpace ℝ (Fin d)))
      (multivariateGaussian 0 (mDepLongRunCovMatrix μ m fun a => weightedIndicator φ (t a)))})
      atTop (𝓝 0) := by
  simpa only [boundedMeasurableEval_circBlockBootProc hφ hG] using
    tendsto_measure_dBL_circBlockBootProcFun_fidi hs hm φ t hℓ hℓ2 hε

end BlockBootFidi


section NonVacuity

private theorem tendsto_eighthRootBlockLength_sq_div :
    Tendsto (fun n : ℕ => (eighthRootBlockLength n : ℝ) ^ 2 / n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (eighthRootBlockLength n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    Nat.floor_le (by positivity)
  have h2 : (eighthRootBlockLength n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc (eighthRootBlockLength n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
          norm_num
  calc (eighthRootBlockLength n : ℝ) ^ 2 / n ≤ (n : ℝ) ^ (1 / 4 : ℝ) / n :=
        div_le_div_of_nonneg_right h2 hn'.le
    _ = (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [div_eq_iff hn'.ne', ← Real.rpow_add_one hn'.ne']
        norm_num

/-- Non-vacuity: the moving maxima `max(ξᵢ, ξᵢ₊₁)` of i.i.d. uniform `ξᵢ` (stationary and
`1`-dependent) with block lengths `ℓₙ = ⌊n^{1/8}⌋` satisfy every hypothesis of
`tendsto_measure_dBL_circBlockBootProcFun_fidi`, for any weight `φ` and points `t`. -/
example (φ : ℝ → ℝ) (t : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => maxPairLaw unitUniform {ω | ε < dBL
      (unifLaw fun I : Fin (n / eighthRootBlockLength n) → Fin n =>
        (WithLp.toLp 2 fun a => circBlockBootProcFun φ n (eighthRootBlockLength n)
          (n / eighthRootBlockLength n) ω I (t a) : EuclideanSpace ℝ (Fin 2)))
      (multivariateGaussian 0 (mDepLongRunCovMatrix (maxPairLaw unitUniform) 1
        fun a => weightedIndicator φ (t a)))}) atTop (𝓝 0) :=
  tendsto_measure_dBL_circBlockBootProcFun_fidi (isStationarySeq_maxPairLaw _)
    (isMDependentSeq_maxPairLaw _) φ t eighthRootBlockLength_props.2.1
    tendsto_eighthRootBlockLength_sq_div hε

/-- Non-vacuity of `tendsto_measure_dBL_circBlockBootProc_fidi`: the weight `φ(t) = (1 + |t|)²`
with envelope `G = φ`, the moving maxima of i.i.d. uniform variables and `ℓₙ = ⌊n^{1/8}⌋`. -/
example (t : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => maxPairLaw unitUniform {ω | ε < dBL
      (unifLaw fun I : Fin (n / eighthRootBlockLength n) → Fin n =>
        (WithLp.toLp 2 fun a => boundedMeasurableEval ℝ
          (circBlockBootProc (fun x => (1 + |x|) ^ 2) n (eighthRootBlockLength n)
            (n / eighthRootBlockLength n) ω I) (t a) : EuclideanSpace ℝ (Fin 2)))
      (multivariateGaussian 0 (mDepLongRunCovMatrix (maxPairLaw unitUniform) 1
        fun a => weightedIndicator (fun x => (1 + |x|) ^ 2) (t a)))}) atTop (𝓝 0) := by
  obtain ⟨hφc, hpos, hanti, hmono, -⟩ := polySqWeight_props
  exact tendsto_measure_dBL_circBlockBootProc_fidi (isStationarySeq_maxPairLaw _)
    (isMDependentSeq_maxPairLaw _) hφc.measurable
    (abs_weightedIndicator_le (fun s => (hpos s).le) hanti hmono) t
    eighthRootBlockLength_props.2.1 tendsto_eighthRootBlockLength_sq_div hε

end NonVacuity

end EmpiricalProcess
