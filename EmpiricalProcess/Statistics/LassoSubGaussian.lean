/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RateApplications
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Lasso event for sub-Gaussian and Gaussian errors

van der Vaart and Wellner (2023), §3.4.10 "Lasso" (pp. 454–457). The rate theorem
`RateApplications.lasso_rate` takes as its only probabilistic hypothesis that the event
`Ωₙ = {‖ℙₙ(ex)‖_∞ ≤ d̃λₙ²}` has probability tending to one (`hE`). The book obtains this
(p. 456) for i.i.d. `N(0, σ²)` errors from the Gaussian maximal bound of Lemma 2.2.2 and a tail
bound, when `λₙ²` is a large multiple of `√(log p) ‖Xₙ‖/n`, with `‖Xₙ‖²` the largest diagonal
element of `XₙᵗXₙ`: the probability of the complement "is of the order `p^{−D}`". This file
proves that step.

## Main results

* `measure_lt_abs_lassoCorr_le`: for independent errors with sub-Gaussian moment generating
  functions of variance proxy `v` (`HasSubgaussianMGF`), each coordinate
  `Zⱼ = n⁻¹ ∑ᵢ eᵢ xᵢⱼ` of `ℙₙ(ex)` satisfies `P(|Zⱼ| > t) ≤ 2 exp(−(nt)²/(2vV))` whenever
  `∑ᵢ xᵢⱼ² ≤ V`.
* `measure_lassoEvent_compl_le`: the union bound
  `P(Ωₙᶜ) ≤ 2p exp(−(n d̃ λ²)²/(2vV))` with `p = |I|`, for every `n`.
* `tendsto_measure_lassoEvent_compl`: `P(Ωₙᶜ) → 0` as soon as
  `(n d̃ λₙ²)² ≥ 2vVₙ (log(2pₙ) + rₙ)` for some `rₙ → ∞` (fixed or growing `p`).
* `tendsto_measure_lassoEvent_compl_of_sqrt_log`: **the book's choice** (p. 456):
  `nλₙ² ≥ A √(log pₙ) √Vₙ` with `(d̃A)² > 2v` and `pₙ → ∞`; then `P(Ωₙᶜ) → 0` (the
  finite-sample bound `measure_lassoEvent_compl_le` gives `P(Ωₙᶜ) ≤ 2 pₙ^{1 − (d̃A)²/(2v)}`; this
  inequality is not stated as a separate theorem).
* `lasso_rate_of_hasSubgaussianMGF`, `lasso_rate_gaussian`: `RateApplications.lasso_rate`
  with `hE` discharged, for sub-Gaussian errors and for i.i.d. `N(0, v)` errors (the book's
  setting, with the book's smoothing parameter).
* Non-vacuity: `lasso_rate_gaussian_nonvacuous` (a diagonal design with `p = n` coordinates,
  i.i.d. standard normal errors and the hard-thresholding estimator, all hypotheses discharged).

## Generality relative to the book

* The errors need only be independent with `HasSubgaussianMGF` of a common variance proxy `v`
  (for example bounded, centered errors by Hoeffding's lemma); they need not be identically
  distributed. Normal errors with variance `v` are the special case
  `hasSubgaussianMGF_of_map_eq_gaussianReal`.
* `Vₙ` is any upper bound for the column sums `∑ᵢ xᵢⱼ²`, `j ∈ Iₙ` (the book: `‖Xₙ‖²`, the
  maximum). The bounds are non-asymptotic; the book's `E Zₙ ≲ √(log p) ‖Xₙ‖/n` (Lemma 2.2.2) is
  not needed, only the tail bound and the union bound.
-/

namespace EmpiricalProcess.LassoSubGaussian

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)
open RateApplications

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

/-! ### Sub-Gaussian tools -/

/-- A variance proxy may be enlarged. -/
theorem hasSubgaussianMGF_of_le {X : Ω → ℝ} {c c' : ℝ≥0} (h : HasSubgaussianMGF X c μ)
    (hc : c ≤ c') : HasSubgaussianMGF X c' μ := by
  have hc' : (c : ℝ) ≤ c' := hc
  exact ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2 (by gcongr))⟩

/-- A real random variable with law `N(0, v)` is sub-Gaussian with variance proxy `v`. -/
theorem hasSubgaussianMGF_of_map_eq_gaussianReal {X : Ω → ℝ} (hX : Measurable X) {v : ℝ≥0}
    (hlaw : μ.map X = gaussianReal 0 v) : HasSubgaussianMGF X v μ := by
  rw [← HasSubgaussianMGF.id_map_iff hX.aemeasurable, hlaw]
  exact ⟨fun t => by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
    fun t => by rw [mgf_id_gaussianReal]; simp⟩

/-- `Zⱼ = n⁻¹ ∑ᵢ eᵢ xᵢⱼ` is sub-Gaussian with variance proxy `v n⁻² ∑ᵢ xᵢⱼ²`. -/
theorem hasSubgaussianMGF_lassoCorr {e : Ω → Fin n → ℝ}
    (hind : iIndepFun (fun i ω => e ω i) μ) {v : ℝ≥0}
    (hsub : ∀ i, HasSubgaussianMGF (fun ω => e ω i) v μ) (x : Fin n → ι → ℝ) (j : ι) :
    HasSubgaussianMGF (fun ω => lassoCorr x (e ω) j)
      (∑ i, ⟨((n : ℝ)⁻¹ * x i j) ^ 2, sq_nonneg _⟩ * v) μ := by
  have hind' : iIndepFun (fun i ω => ((n : ℝ)⁻¹ * x i j) * e ω i) μ :=
    hind.comp (fun i y => ((n : ℝ)⁻¹ * x i j) * y) fun i => measurable_const_mul _
  have h := HasSubgaussianMGF.sum_of_iIndepFun hind' (s := Finset.univ)
    fun i _ => (hsub i).const_mul ((n : ℝ)⁻¹ * x i j)
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [lassoCorr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The tail bound and the union bound (p. 456) -/

/-- **Tail bound for one coordinate of `ℙₙ(ex)`**: for independent errors with variance proxy
`v` and `∑ᵢ xᵢⱼ² ≤ V`, `P(|n⁻¹ ∑ᵢ eᵢ xᵢⱼ| > t) ≤ 2 exp(−(nt)²/(2vV))` for `t ≥ 0`. -/
theorem measure_lt_abs_lassoCorr_le [IsProbabilityMeasure μ] {e : Ω → Fin n → ℝ}
    (hind : iIndepFun (fun i ω => e ω i) μ) {v : ℝ≥0}
    (hsub : ∀ i, HasSubgaussianMGF (fun ω => e ω i) v μ) (x : Fin n → ι → ℝ) (j : ι)
    {V t : ℝ} (hV : ∑ i, x i j ^ 2 ≤ V) (ht : 0 ≤ t) :
    μ {ω | t < |lassoCorr x (e ω) j|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n * t) ^ 2 / (2 * v * V))) := by
  set c : ℝ≥0 := ∑ i, ⟨((n : ℝ)⁻¹ * x i j) ^ 2, sq_nonneg _⟩ * v with hc
  have hcr : (c : ℝ) = v * ((n : ℝ)⁻¹ ^ 2 * ∑ i, x i j ^ 2) := by
    rw [hc, NNReal.coe_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((n : ℝ)⁻¹ * x i j) ^ 2) * (v : ℝ) = _
    ring
  have hcle : (c : ℝ) ≤ v * V / n ^ 2 := by
    rw [hcr, div_eq_mul_inv, ← inv_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ v.2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hV (by positivity)
  have hc0 : 0 ≤ v * V / n ^ 2 := c.2.trans hcle
  set c' : ℝ≥0 := (v * V / n ^ 2).toNNReal with hc'
  have hcc' : c ≤ c' := (Real.le_toNNReal_iff_coe_le hc0).2 hcle
  have hZ := hasSubgaussianMGF_of_le (hasSubgaussianMGF_lassoCorr hind hsub x j) hcc'
  have hexp : -t ^ 2 / (2 * (c' : ℝ)) = -(n * t) ^ 2 / (2 * v * V) := by
    rw [hc', Real.coe_toNNReal _ hc0, mul_div_assoc', div_div_eq_mul_div]
    ring
  have h1 := hZ.measure_ge_le ht
  have h2 := hZ.neg.measure_ge_le ht
  rw [hexp] at h1 h2
  have hsub' : {ω | t < |lassoCorr x (e ω) j|} ⊆
      {ω | t ≤ lassoCorr x (e ω) j} ∪ {ω | t ≤ (-fun ω => lassoCorr x (e ω) j) ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, Pi.neg_apply, mem_union] at hω ⊢
    rcases le_or_gt 0 (lassoCorr x (e ω) j) with h | h
    · left; rw [abs_of_nonneg h] at hω; exact hω.le
    · right; rw [abs_of_neg h] at hω; exact hω.le
  calc μ {ω | t < |lassoCorr x (e ω) j|}
      ≤ μ {ω | t ≤ lassoCorr x (e ω) j} + μ {ω | t ≤ (-fun ω => lassoCorr x (e ω) j) ω} :=
        (measure_mono hsub').trans (measure_union_le _ _)
    _ = ENNReal.ofReal (μ.real {ω | t ≤ lassoCorr x (e ω) j}) +
        ENNReal.ofReal (μ.real {ω | t ≤ (-fun ω => lassoCorr x (e ω) j) ω}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(n * t) ^ 2 / (2 * v * V))) +
        ENNReal.ofReal (Real.exp (-(n * t) ^ 2 / (2 * v * V))) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-(n * t) ^ 2 / (2 * v * V))) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
        ring_nf

omit [MeasurableSpace Ω] in
/-- The complement of the Lasso event is the union over `j ∈ I` of `{|Zⱼ| > d̃λ²}`. -/
theorem lassoEvent_compl (I : Finset ι) (x : Fin n → ι → ℝ) (e : Ω → Fin n → ℝ) (dd lam : ℝ) :
    (lassoEvent I x e dd lam)ᶜ = ⋃ j ∈ I, {ω | dd * lam ^ 2 < |lassoCorr x (e ω) j|} := by
  ext ω
  simp [lassoEvent]

/-- **The Lasso event, finite-sample bound** (p. 456): for independent errors with variance
proxy `v` and column sums `∑ᵢ xᵢⱼ² ≤ V` (`j ∈ I`),
`P(‖ℙₙ(ex)‖_∞ > d̃λ²) ≤ 2|I| exp(−(n d̃ λ²)²/(2vV))`. -/
theorem measure_lassoEvent_compl_le [IsProbabilityMeasure μ] (I : Finset ι)
    (x : Fin n → ι → ℝ) {e : Ω → Fin n → ℝ} (hind : iIndepFun (fun i ω => e ω i) μ)
    {v : ℝ≥0} (hsub : ∀ i, HasSubgaussianMGF (fun ω => e ω i) v μ) {V dd lam : ℝ}
    (hV : ∀ j ∈ I, ∑ i, x i j ^ 2 ≤ V) (ht : 0 ≤ dd * lam ^ 2) :
    μ (lassoEvent I x e dd lam)ᶜ ≤
      ENNReal.ofReal (2 * I.card * Real.exp (-(n * (dd * lam ^ 2)) ^ 2 / (2 * v * V))) := by
  rw [lassoEvent_compl]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ j ∈ I, μ {ω | dd * lam ^ 2 < |lassoCorr x (e ω) j|}
      ≤ ∑ _j ∈ I, ENNReal.ofReal (2 * Real.exp (-(n * (dd * lam ^ 2)) ^ 2 / (2 * v * V))) :=
        Finset.sum_le_sum fun j hj => measure_lt_abs_lassoCorr_le hind hsub x j (hV j hj) ht
    _ = ENNReal.ofReal (2 * I.card * Real.exp (-(n * (dd * lam ^ 2)) ^ 2 / (2 * v * V))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        ring_nf

/-- **The Lasso event has probability tending to one** (p. 456), general form: for each `n`
independent errors with variance proxy `v`, column sums `∑ᵢ xₙ,ᵢⱼ² ≤ Vₙ` (`j ∈ Iₙ`),
`vVₙ > 0`, and `(n d̃ λₙ²)² ≥ 2vVₙ(log(2|Iₙ|) + rₙ)` for some `rₙ → ∞`. Then
`P(Ωₙᶜ) ≤ exp(−rₙ) → 0`: the hypothesis `hE` of `RateApplications.lasso_rate`. The number of
coordinates may be fixed or grow. -/
theorem tendsto_measure_lassoEvent_compl {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (I : ℕ → Finset ι)
    (x : ∀ n, Fin n → ι → ℝ) (e : ∀ n, Ω n → Fin n → ℝ)
    (hind : ∀ n, iIndepFun (fun i ω => e n ω i) (μ n)) {v : ℝ≥0}
    (hsub : ∀ n i, HasSubgaussianMGF (fun ω => e n ω i) v (μ n)) (V : ℕ → ℝ)
    (hV : ∀ n, ∀ j ∈ I n, ∑ i, x n i j ^ 2 ≤ V n) {dd : ℝ} (hdd : 0 ≤ dd) (lam r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (hvV : ∀ᶠ n in atTop, 0 < v * V n)
    (hlam : ∀ᶠ n in atTop,
      2 * v * V n * (Real.log (2 * (I n).card) + r n) ≤ (n * (dd * lam n ^ 2)) ^ 2) :
    Tendsto (fun n => μ n (lassoEvent (I n) (x n) (e n) dd (lam n))ᶜ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-r n))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp hr)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hvV, hlam] with n hvn hln
  refine (measure_lassoEvent_compl_le (I n) (x n) (hind n) (hsub n) (hV n)
    (mul_nonneg hdd (sq_nonneg _))).trans (ENNReal.ofReal_le_ofReal ?_)
  rcases Nat.eq_zero_or_pos (I n).card with h0 | hp
  · rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_mul]; exact (Real.exp_pos _).le
  have hp2 : (0 : ℝ) < 2 * (I n).card := by positivity
  have h2v : 0 < 2 * (v : ℝ) * V n := by rw [mul_assoc]; positivity
  have hle : Real.log (2 * (I n).card) + r n ≤ (n * (dd * lam n ^ 2)) ^ 2 / (2 * v * V n) := by
    rw [le_div_iff₀ h2v]; linarith
  calc 2 * (I n).card * Real.exp (-(n * (dd * lam n ^ 2)) ^ 2 / (2 * v * V n))
      ≤ 2 * (I n).card * Real.exp (-(Real.log (2 * (I n).card) + r n)) := by
        gcongr
        rw [neg_div]
        exact neg_le_neg hle
    _ = Real.exp (-r n) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hp2, ← mul_assoc,
          mul_inv_cancel₀ hp2.ne', one_mul]

/-- **The book's smoothing parameter** (p. 456): if `nλₙ² ≥ A √(log pₙ) √Vₙ` with `pₙ = |Iₙ|`,
`(d̃A)² > 2v` and `pₙ → ∞`, then `P(Ωₙᶜ) → 0`. (The finite-sample bound
`measure_lassoEvent_compl_le` gives `P(Ωₙᶜ) ≤ 2pₙ^{1 − (d̃A)²/(2v)}`, the book's "order `p^{−D}`";
that inequality is not stated as a separate theorem.) For `N(0, σ²)` errors `v = σ²` and
`√Vₙ = ‖Xₙ‖`, so this is the book's
"`λₙ²` a big multiple of `√(log p) ‖Xₙ‖/n`". -/
theorem tendsto_measure_lassoEvent_compl_of_sqrt_log {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (I : ℕ → Finset ι) (x : ∀ n, Fin n → ι → ℝ) (e : ∀ n, Ω n → Fin n → ℝ)
    (hind : ∀ n, iIndepFun (fun i ω => e n ω i) (μ n)) {v : ℝ≥0}
    (hsub : ∀ n i, HasSubgaussianMGF (fun ω => e n ω i) v (μ n)) (V : ℕ → ℝ)
    (hV : ∀ n, ∀ j ∈ I n, ∑ i, x n i j ^ 2 ≤ V n) {dd A : ℝ} (hdd : 0 ≤ dd) (hA : 0 ≤ A)
    (hγ : 2 * v < (dd * A) ^ 2) (hp : Tendsto (fun n => ((I n).card : ℝ)) atTop atTop)
    (lam : ℕ → ℝ) (hvV : ∀ᶠ n in atTop, 0 < v * V n)
    (hlam : ∀ᶠ n in atTop,
      A * Real.sqrt (Real.log (I n).card) * Real.sqrt (V n) ≤ n * lam n ^ 2) :
    Tendsto (fun n => μ n (lassoEvent (I n) (x n) (e n) dd (lam n))ᶜ) atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀⟩ := hvV.exists
  have hv : 0 < (v : ℝ) := by
    by_contra h
    have : (v : ℝ) = 0 := le_antisymm (not_lt.1 h) v.2
    rw [this, zero_mul] at hn₀
    exact lt_irrefl _ hn₀
  set γ : ℝ := (dd * A) ^ 2 / (2 * v) with hγdef
  have hγ1 : 0 < γ - 1 := by
    rw [hγdef, sub_pos, one_lt_div (by positivity)]; exact hγ
  have hlog : Tendsto (fun n => Real.log (I n).card) atTop atTop :=
    Real.tendsto_log_atTop.comp hp
  refine tendsto_measure_lassoEvent_compl μ I x e hind hsub V hV hdd lam
    (fun n => (γ - 1) * Real.log (I n).card - Real.log 2)
    (tendsto_atTop_add_const_right _ _ (hlog.const_mul_atTop hγ1)) hvV ?_
  filter_upwards [hvV, hlam, hp.eventually_ge_atTop 1] with n hvn hln hpn
  have hV0 : 0 ≤ V n := by
    by_contra h
    exact absurd hvn (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos v.2 (not_le.1 h).le))
  have hlog0 : 0 ≤ Real.log (I n).card := Real.log_nonneg hpn
  have hpos : (0 : ℝ) < (I n).card := by linarith
  have hsplit : Real.log (2 * (I n).card) = Real.log 2 + Real.log (I n).card :=
    Real.log_mul two_ne_zero hpos.ne'
  have hlhs : 2 * v * V n * (Real.log (2 * (I n).card) +
      ((γ - 1) * Real.log (I n).card - Real.log 2)) =
        (dd * A) ^ 2 * Real.log (I n).card * V n := by
    rw [hsplit, hγdef]
    field_simp
    ring
  rw [hlhs]
  have hsq : (A * Real.sqrt (Real.log (I n).card) * Real.sqrt (V n)) ^ 2 =
      A ^ 2 * Real.log (I n).card * V n := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog0, Real.sq_sqrt hV0]
  have h0 : 0 ≤ A * Real.sqrt (Real.log (I n).card) * Real.sqrt (V n) := by positivity
  have hb := pow_le_pow_left₀ h0 hln 2
  rw [hsq] at hb
  calc (dd * A) ^ 2 * Real.log (I n).card * V n = dd ^ 2 * (A ^ 2 * Real.log (I n).card * V n) :=
        by ring
    _ ≤ dd ^ 2 * (n * lam n ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (n * (dd * lam n ^ 2)) ^ 2 := by ring

/-! ### The Lasso rate with the event hypothesis discharged -/

variable [DecidableEq ι]

/-- **Lasso for sub-Gaussian errors** (§3.4.10, pp. 454–457): `RateApplications.lasso_rate` with
its event hypothesis `hE` replaced by independence of the errors, a common variance proxy `v`,
column sums `∑ᵢ xₙ,ᵢⱼ² ≤ Vₙ`, and `(n d̃ λₙ²)² ≥ 2vVₙ(log(2|Iₙ|) + rₙ)` for some `rₙ → ∞`
(`tendsto_measure_lassoEvent_compl`). The conclusions are those of `lasso_rate`: the prediction
rate `‖Xₙ(θ̂ₙ − θₙ,₀)‖₂/√n = O*_P(δₙ)` and the `ℓ₁` rate `O*_P(κₙδₙ + δₙ²/λₙ²)`.
Non-vacuity: `lasso_rate_gaussian_nonvacuous` (Gaussian errors; there the event hypothesis is
verified through `tendsto_measure_lassoEvent_compl` with `rₙ = ((d̃A)²/(2v) − 1) log pₙ − log 2`).
-/
theorem lasso_rate_of_hasSubgaussianMGF {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (I T : ℕ → Finset ι)
    (hTI : ∀ n, T n ⊆ I n) (x : ∀ n, Fin n → ι → ℝ) (e : ∀ n, Ω n → Fin n → ℝ)
    (θ0 : ℕ → ι → ℝ) (hθ0 : ∀ n, ∀ j ∈ I n \ T n, θ0 n j = 0) (θh : ∀ n, Ω n → ι → ℝ)
    (lam κ δ : ℕ → ℝ) {L c dd : ℝ} (hL : 0 < L) (hdd : 0 ≤ dd)
    (hc : (2 * dd + 1) / L + 2 * dd ≤ c) (hc1 : c < 1) (hlam0 : ∀ n, 0 ≤ lam n)
    (hlampos : ∀ᶠ n in atTop, 0 < lam n) (hκ : ∀ᶠ n in atTop, 0 ≤ κ n)
    (hcomp : ∀ᶠ n in atTop, ∀ v : ι → ℝ, lassoL1 (I n \ T n) v ≤ L * lassoL1 (T n) v →
      lassoL1 (T n) v ≤ κ n * Real.sqrt (lassoPredSq (I n) (x n) v))
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδκ : ∀ᶠ n in atTop, lam n ^ 2 * κ n ≤ δ n)
    (hind : ∀ n, iIndepFun (fun i ω => e n ω i) (μ n)) {v : ℝ≥0}
    (hsub : ∀ n i, HasSubgaussianMGF (fun ω => e n ω i) v (μ n)) (V r : ℕ → ℝ)
    (hV : ∀ n, ∀ j ∈ I n, ∑ i, x n i j ^ 2 ≤ V n) (hr : Tendsto r atTop atTop)
    (hvV : ∀ᶠ n in atTop, 0 < v * V n)
    (hlam : ∀ᶠ n in atTop,
      2 * v * V n * (Real.log (2 * (I n).card) + r n) ≤ (n * (dd * lam n ^ 2)) ^ 2)
    (hmin : BoundedOuterProb μ fun n ω => max 0
      ((lassoCrit (I n) (x n) (fun i => lassoLin (I n) (θ0 n) (x n i) + e n ω i) (lam n)
          (θh n ω) -
        lassoCrit (I n) (x n) (fun i => lassoLin (I n) (θ0 n) (x n i) + e n ω i) (lam n)
          (θ0 n)) / δ n ^ 2)) :
    BoundedOuterProb μ (fun n ω => Real.sqrt (lassoPredSq (I n) (x n) (θh n ω - θ0 n)) / δ n) ∧
      BoundedOuterProb μ (fun n ω => lassoL1 (I n) (θh n ω - θ0 n) /
        (κ n * δ n + δ n ^ 2 / lam n ^ 2)) :=
  lasso_rate μ I T hTI x e θ0 hθ0 θh lam κ δ hL hdd hc hc1 hlam0 hlampos hκ hcomp hδ hδκ
    (tendsto_measure_lassoEvent_compl μ I x e hind hsub V hV hdd lam r hr hvV hlam) hmin

/-- **Lasso for Gaussian errors, the book's form** (§3.4.10, pp. 454–457): i.i.d. (in each row)
errors with law `N(0, v)`, `pₙ = |Iₙ| → ∞`, column sums `∑ᵢ xₙ,ᵢⱼ² ≤ Vₙ` with `vVₙ > 0`
(`√Vₙ` is the book's `‖Xₙ‖`), and the smoothing parameter `nλₙ² ≥ A √(log pₙ) √Vₙ` with
`(d̃A)² > 2v` (the book: `λₙ²` a big multiple of `√(log p) ‖Xₙ‖/n`). Then the conclusions of
`RateApplications.lasso_rate` hold. With the book's compatibility number
(`κₙ = √(n|S₀|)/(‖Xₙ‖ψ(S₀))`), taking `nλₙ² = A √(log pₙ) √Vₙ` and `δₙ = λₙ²κₙ`, this is the
book's `‖Xₙ(θ̂ₙ − θ₀)‖₂ = O_P(√(log p) √|S₀|/ψ(S₀))` and the corresponding `ℓ₁` bound. The
errors may be independent with laws `N(0, v)` without being identically distributed across
rows; only
independence within each `n` is used. -/
theorem lasso_rate_gaussian {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (I T : ℕ → Finset ι)
    (hTI : ∀ n, T n ⊆ I n) (x : ∀ n, Fin n → ι → ℝ) (e : ∀ n, Ω n → Fin n → ℝ)
    (θ0 : ℕ → ι → ℝ) (hθ0 : ∀ n, ∀ j ∈ I n \ T n, θ0 n j = 0) (θh : ∀ n, Ω n → ι → ℝ)
    (lam κ δ : ℕ → ℝ) {L c dd A : ℝ} (hL : 0 < L) (hdd : 0 ≤ dd) (hA : 0 ≤ A)
    (hc : (2 * dd + 1) / L + 2 * dd ≤ c) (hc1 : c < 1) (hlam0 : ∀ n, 0 ≤ lam n)
    (hlampos : ∀ᶠ n in atTop, 0 < lam n) (hκ : ∀ᶠ n in atTop, 0 ≤ κ n)
    (hcomp : ∀ᶠ n in atTop, ∀ v : ι → ℝ, lassoL1 (I n \ T n) v ≤ L * lassoL1 (T n) v →
      lassoL1 (T n) v ≤ κ n * Real.sqrt (lassoPredSq (I n) (x n) v))
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδκ : ∀ᶠ n in atTop, lam n ^ 2 * κ n ≤ δ n)
    (hm : ∀ n i, Measurable fun ω => e n ω i) (hind : ∀ n, iIndepFun (fun i ω => e n ω i) (μ n))
    {v : ℝ≥0} (hlaw : ∀ n i, (μ n).map (fun ω => e n ω i) = gaussianReal 0 v) (V : ℕ → ℝ)
    (hV : ∀ n, ∀ j ∈ I n, ∑ i, x n i j ^ 2 ≤ V n) (hγ : 2 * v < (dd * A) ^ 2)
    (hp : Tendsto (fun n => ((I n).card : ℝ)) atTop atTop) (hvV : ∀ᶠ n in atTop, 0 < v * V n)
    (hlam : ∀ᶠ n in atTop,
      A * Real.sqrt (Real.log (I n).card) * Real.sqrt (V n) ≤ n * lam n ^ 2)
    (hmin : BoundedOuterProb μ fun n ω => max 0
      ((lassoCrit (I n) (x n) (fun i => lassoLin (I n) (θ0 n) (x n i) + e n ω i) (lam n)
          (θh n ω) -
        lassoCrit (I n) (x n) (fun i => lassoLin (I n) (θ0 n) (x n i) + e n ω i) (lam n)
          (θ0 n)) / δ n ^ 2)) :
    BoundedOuterProb μ (fun n ω => Real.sqrt (lassoPredSq (I n) (x n) (θh n ω - θ0 n)) / δ n) ∧
      BoundedOuterProb μ (fun n ω => lassoL1 (I n) (θh n ω - θ0 n) /
        (κ n * δ n + δ n ^ 2 / lam n ^ 2)) :=
  lasso_rate μ I T hTI x e θ0 hθ0 θh lam κ δ hL hdd hc hc1 hlam0 hlampos hκ hcomp hδ hδκ
    (tendsto_measure_lassoEvent_compl_of_sqrt_log μ I x e hind
      (fun n i => hasSubgaussianMGF_of_map_eq_gaussianReal (hm n i) (hlaw n i)) V hV hdd hA hγ
      hp lam hvV hlam) hmin

/-! ### Non-vacuity -/

section NonVacuity

/-- The diagonal design `xᵢⱼ = √n 1{i = j}` with coordinates indexed by `ℕ`; on `Iₙ = {0, …, n−1}`
it has `p = n` coordinates and column sums `∑ᵢ xᵢⱼ² = n`. -/
noncomputable def diagDesign (n : ℕ) : Fin n → ℕ → ℝ := fun i j =>
  if (i : ℕ) = j then Real.sqrt n else 0

theorem lassoLin_diagDesign (θ : ℕ → ℝ) (i : Fin n) :
    lassoLin (Finset.range n) θ (diagDesign n i) = θ i * Real.sqrt n := by
  simp [lassoLin, diagDesign, mul_ite, Finset.sum_ite_eq, i.isLt]

theorem sum_diagDesign_sq {j : ℕ} (hj : j < n) : ∑ i : Fin n, diagDesign n i j ^ 2 = n := by
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp [diagDesign, Real.sq_sqrt (Nat.cast_nonneg n)]
  · intro b _ hb
    have : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
    simp [diagDesign, this]
  · simp

/-- The hard-thresholding estimator `θ̂ⱼ = 1{|eⱼ| ≥ τ} eⱼ/√n` (`j < n`) for the diagonal design. -/
noncomputable def hardThreshold (n : ℕ) (τ : ℝ) (ω : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then (if τ ≤ |ω ⟨j, h⟩| then ω ⟨j, h⟩ / Real.sqrt n else 0) else 0

/-- For the diagonal design, hard thresholding at `τ = √n λ²` does not increase the Lasso
criterion relative to `θ = 0`. -/
theorem lassoCrit_hardThreshold_le (lam : ℝ) (ω : Fin n → ℝ) :
    lassoCrit (Finset.range n) (diagDesign n)
        (fun i => lassoLin (Finset.range n) 0 (diagDesign n i) + ω i) lam
        (hardThreshold n (Real.sqrt n * lam ^ 2) ω) ≤
      lassoCrit (Finset.range n) (diagDesign n)
        (fun i => lassoLin (Finset.range n) 0 (diagDesign n i) + ω i) lam 0 := by
  simp only [lassoCrit, lassoLin_zero, zero_add, lassoLin_diagDesign, lassoL1]
  rw [Finset.sum_range (fun j => |hardThreshold n (Real.sqrt n * lam ^ 2) ω j|)]
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, add_zero, sub_zero]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hθ : hardThreshold n (Real.sqrt n * lam ^ 2) ω i =
      if Real.sqrt n * lam ^ 2 ≤ |ω i| then ω i / Real.sqrt n else 0 := by
    simp [hardThreshold, i.isLt]
  rw [hθ]
  split_ifs with hτ
  · rw [div_mul_cancel₀ _ hs.ne', sub_self, abs_div, abs_of_pos hs]
    have h1 : Real.sqrt n * lam ^ 2 * |ω i| ≤ ω i ^ 2 :=
      (mul_le_mul_of_nonneg_right hτ (abs_nonneg _)).trans_eq (by rw [abs_mul_abs_self, sq])
    calc (n : ℝ)⁻¹ * 0 ^ 2 + lam ^ 2 * (|ω i| / Real.sqrt n)
        = (Real.sqrt n * lam ^ 2 * |ω i|) * (Real.sqrt n * Real.sqrt n)⁻¹ := by
          field_simp
          ring
      _ ≤ ω i ^ 2 * (Real.sqrt n * Real.sqrt n)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n : ℝ)⁻¹ * ω i ^ 2 := by rw [hss, mul_comm]
  · simp

/-- The smoothing parameter of the example: `λₙ² = 16 √(log n) √n / n`. -/
noncomputable def exampleLam (n : ℕ) : ℝ :=
  Real.sqrt (16 * Real.sqrt (Real.log n) * Real.sqrt n / n)

theorem exampleLam_sq (n : ℕ) :
    exampleLam n ^ 2 = 16 * Real.sqrt (Real.log n) * Real.sqrt n / n :=
  Real.sq_sqrt (by positivity)

theorem exampleLam_pos {n : ℕ} (hn : 2 ≤ n) : 0 < exampleLam n := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos hn'
  exact Real.sqrt_pos.2 (by positivity)

/-- **Non-vacuity of `lasso_rate_gaussian`** (and of
`tendsto_measure_lassoEvent_compl_of_sqrt_log`, used in its proof): the diagonal design
`xₙ,ᵢⱼ = √n 1{i = j}` with `pₙ = n` coordinates `Iₙ = {0, …, n−1}`, the true parameter `θ₀ = 0`
(empty support, `T = ∅`), i.i.d. standard normal errors (the coordinates of `N(0, 1)^{⊗n}`),
`λₙ² = 16 √(log n) √n/n`, `d̃ = 1/8`, `A = 16`, `L = 4`, `c = 3/5`, `κₙ = 1`, `δₙ = λₙ²`, and the
hard-thresholding estimator at `τ = √n λₙ²` (which does not increase the Lasso criterion).
Every hypothesis is discharged; the conclusion is the prediction rate
`‖Xₙθ̂ₙ‖₂/√n = O*_P(λₙ²)` and the `ℓ₁` rate `‖θ̂ₙ‖₁ = O*_P(λₙ²)` for this random estimator. -/
theorem lasso_rate_gaussian_nonvacuous :
    BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (fun n ω => Real.sqrt (lassoPredSq (Finset.range n) (diagDesign n)
          (hardThreshold n (Real.sqrt n * exampleLam n ^ 2) ω - 0)) / exampleLam n ^ 2) ∧
      BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (fun n ω => lassoL1 (Finset.range n)
          (hardThreshold n (Real.sqrt n * exampleLam n ^ 2) ω - 0) /
          (1 * exampleLam n ^ 2 + (exampleLam n ^ 2) ^ 2 / exampleLam n ^ 2)) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < exampleLam n :=
    (eventually_ge_atTop 2).mono fun n hn => exampleLam_pos hn
  refine lasso_rate_gaussian (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (fun n => Finset.range n) (fun _ => ∅) (fun _ => Finset.empty_subset _) diagDesign
    (fun _ ω => ω) (fun _ => 0) (fun _ _ _ => rfl)
    (fun n ω => hardThreshold n (Real.sqrt n * exampleLam n ^ 2) ω) exampleLam (fun _ => 1)
    (fun n => exampleLam n ^ 2) (L := 4) (c := 3 / 5) (dd := 1 / 8) (A := 16) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => Real.sqrt_nonneg _)
    hpos (Eventually.of_forall fun _ => zero_le_one) ?_ ?_
    (Eventually.of_forall fun _ => by rw [mul_one]) (fun _ i => measurable_pi_apply i) ?_
    (v := 1) ?_ (fun n => (n : ℝ)) ?_ (by norm_num) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n v _ => ?_
    simp only [lassoL1, Finset.sum_empty]
    exact mul_nonneg zero_le_one (Real.sqrt_nonneg _)
  · exact hpos.mono fun n h => by positivity
  · intro n
    exact iIndepFun_pi (X := fun _ (y : ℝ) => y) fun _ => aemeasurable_id
  · intro n i
    exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
  · intro n j hj
    exact (sum_diagDesign_sq (Finset.mem_range.1 hj)).le
  · simp only [Finset.card_range]
    exact tendsto_natCast_atTop_atTop
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simpa using this
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Finset.card_range, exampleLam_sq, mul_div_cancel₀ _ hn'.ne']
  · refine SievedMEstimators.boundedOuterProb_of_abs_le 0 fun n ω => ?_
    have h := lassoCrit_hardThreshold_le (exampleLam n) ω
    have hle : (lassoCrit (Finset.range n) (diagDesign n)
        (fun i => lassoLin (Finset.range n) 0 (diagDesign n i) + ω i) (exampleLam n)
        (hardThreshold n (Real.sqrt n * exampleLam n ^ 2) ω) -
      lassoCrit (Finset.range n) (diagDesign n)
        (fun i => lassoLin (Finset.range n) 0 (diagDesign n i) + ω i) (exampleLam n) 0) /
          (exampleLam n ^ 2) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [max_eq_left hle, abs_zero]

end NonVacuity

end EmpiricalProcess.LassoSubGaussian
