/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.MartingaleCLT
import EmpiricalProcess.Weak.SkorokhodMartingaleGaussian

/-!
# The martingale central limit theorem for step martingales

van der Vaart and Wellner (2023), §1.14.2.4, p. 104: the second assertion of **Example 1.14.28**
(a Gaussian limit for martingales) rests on the martingale central limit theorem, for which the
book refers to Jacod and Shiryaev (1987), Section VIII.3b. In
`EmpiricalProcess.Weak.SkorokhodMartingaleGaussian` the corrected assertion is proved for step
martingales `Xₙ(t) = Mₙ(Nₙ(t))` given the finite-dimensional central limit theorem as the explicit
hypothesis `StepMartingaleFidiCLT`. This file proves that hypothesis and states the corrected
assertion without it.

## Main results

* `predictableQuadVar_ae_eq_condVarSum`: `⟨M⟩_K = ∑_{j < K} E[(M_{j+1} − M_j)² | ℱ_j]` almost
  surely for a square-integrable martingale.
* `tendsto_charFun_stepMartingale_of_condLindeberg`: the characteristic functions of the
  marginals `(Mₙ(Nₙ(t₁)), …, Mₙ(Nₙ(t_k)))` at `u` converge to `exp(−q(u)/2)`,
  `q(u) = ∑_{i,j} uᵢ uⱼ C(tᵢ ∧ tⱼ) ≥ 0` (the Cramér–Wold device: `∑ⱼ uⱼ Mₙ(Nₙ(tⱼ))` is a sum of
  martingale differences with deterministic coefficients, to which
  `tendsto_integral_cexp_sum_of_condLindeberg` applies).
* `weakConv_stepMartingale_of_condLindeberg`: **the finite-dimensional martingale central limit
  theorem for step martingales**, `(Mₙ(Nₙ(t₁)), …, Mₙ(Nₙ(t_k))) ⇝ N(0, (C(tᵢ ∧ tⱼ))ᵢⱼ)` under
  convergence of `⟨Mₙ⟩ ∘ Nₙ` to `C` in probability and the conditional Lindeberg condition.
* `stepMartingaleFidiCLT`: the hypothesis `StepMartingaleFidiCLT` holds.
* `exists_weakConv_gaussian_of_condLindeberg`: **Example 1.14.28, second assertion**, corrected,
  for step martingales, with the martingale central limit theorem proved rather than assumed
  (the deviations from the book are recorded in
  `exists_weakConv_gaussian_of_tendsto_predictableQuadVar`).
* Two `example`s with the scaled simple random walk: `(n + 1)^{-1/2} ∑_{j ≤ n} ξ_{j+1} ⇝ N(0, 1)`
  from `tendstoInDistribution_sum_of_condLindeberg`, and convergence of
  `t ↦ (n + 1)^{-1/2} ∑_{j < ⌊(n + 1) t⌋} ξ_{j+1}` in `D[0, ∞)` to a law with continuous paths and
  the finite-dimensional laws of Brownian motion.

## Conventions and deviations

* `weakConv_stepMartingale_of_condLindeberg` does not assume that `C` is continuous or
  nondecreasing; the positive semidefiniteness of `(C(tᵢ ∧ tⱼ))ᵢⱼ` is derived from the
  convergence of the conditional variances. Continuity of `C` is used only for tightness in
  `D[0, ∞)`.
* The conditional Lindeberg condition is required only at the largest time `max tⱼ`, since its
  sums are nondecreasing in `t`; the hypothesis is stated for all `t`, as in
  `StepMartingaleFidiCLT`.
* The deviations of the corrected Example 1.14.28 from the book are recorded in
  `exists_weakConv_gaussian_of_tendsto_predictableQuadVar`.
-/

namespace EmpiricalProcess

open Filter Topology Set Function MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Convergence in probability of finite linear combinations -/

section InProbability

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)}

/-- Convergence in probability is preserved by multiplication by a constant. -/
theorem tendsto_measure_abs_const_mul_sub_lt {X : ∀ n, Ω n → ℝ} {x : ℝ}
    (hX : ∀ ε > 0, Tendsto (fun n => μ n {ω | ε < |X n ω - x|}) l (𝓝 0)) (c : ℝ) :
    ∀ ε > 0, Tendsto (fun n => μ n {ω | ε < |c * X n ω - c * x|}) l (𝓝 0) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (ε / (|c| + 1)) (div_pos hε hc)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  rw [← mul_sub, abs_mul] at hω
  by_contra h
  push Not at h
  have : |c| * |X n ω - x| ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left h (abs_nonneg c)
  have h2 : |c| * (ε / (|c| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hc]
    nlinarith
  linarith

/-- Convergence in probability is preserved by finite sums. -/
theorem tendsto_measure_abs_finsetSum_sub_lt {κ : Type*} (s : Finset κ) {X : κ → ∀ n, Ω n → ℝ}
    {x : κ → ℝ} (hX : ∀ i ∈ s, ∀ ε > 0, Tendsto (fun n => μ n {ω | ε < |X i n ω - x i|}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ n {ω | ε < |∑ i ∈ s, X i n ω - ∑ i ∈ s, x i|}) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    simp only [Finset.sum_empty, sub_self, abs_zero]
    simp [not_lt.2 hε.le]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    intro ε hε
    have h1 := hX a (Finset.mem_insert_self a s) (ε / 2) (half_pos hε)
    have h2 := ih (fun i hi => hX i (Finset.mem_insert_of_mem hi)) (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ => zero_le) fun n =>
        (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    simp only [mem_ofPred_eq, mem_union, Finset.sum_insert ha] at hω ⊢
    by_contra h
    push Not at h
    have : |X a n ω + ∑ i ∈ s, X i n ω - (x a + ∑ i ∈ s, x i)| ≤
        |X a n ω - x a| + |∑ i ∈ s, X i n ω - ∑ i ∈ s, x i| := by
      rw [show X a n ω + ∑ i ∈ s, X i n ω - (x a + ∑ i ∈ s, x i) =
        (X a n ω - x a) + (∑ i ∈ s, X i n ω - ∑ i ∈ s, x i) by ring]
      exact abs_add_le _ _
    linarith [h.1, h.2]

end InProbability

/-! ### The predictable quadratic variation as a sum of conditional variances -/

section QuadVar

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {M : ℕ → Ω → ℝ}

/-- `⟨M⟩_K = ∑_{j < K} E[(M_{j+1} − M_j)² | ℱ_j]` almost surely for a square-integrable
martingale. -/
theorem predictableQuadVar_ae_eq_condVarSum (hM : Martingale M ℱ μ)
    (hM2 : ∀ k, MemLp (M k) 2 μ) (K : ℕ) :
    predictableQuadVar M ℱ μ K =ᵐ[μ] condVarSum (fun j ω => M (j + 1) ω - M j ω) ℱ μ K := by
  filter_upwards [ae_all_iff.2 fun j => condExp_sq_sub_ae_eq_of_martingale hM hM2 j] with ω hω
  simp only [predictableQuadVar, predictablePart, condVarSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (hω j).symm

end QuadVar

/-- `∑_{i < K} 1{i < m} f(i) = ∑_{i < m} f(i)` for `m ≤ K`. -/
theorem sum_range_indicator_lt_mul_eq_sum_range {m K : ℕ} (hmK : m ≤ K) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range K, (if i < m then (1 : ℝ) else 0) * f i = ∑ i ∈ Finset.range m, f i := by
  rw [← Finset.sum_range_add_sum_Ico _ hmK]
  have h1 : ∑ i ∈ Finset.range m, (if i < m then (1 : ℝ) else 0) * f i =
      ∑ i ∈ Finset.range m, f i :=
    Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]
  have h2 : ∑ i ∈ Finset.Ico m K, (if i < m then (1 : ℝ) else 0) * f i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have : ¬ i < m := by simp only [Finset.mem_Ico] at hi; omega
      simp [this]
  rw [h1, h2, add_zero]

/-! ### The finite-dimensional martingale central limit theorem for step martingales -/

section StepMartingale

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
  {N : ℕ → ℝ≥0 → ℕ} {C : ℝ≥0 → ℝ}

/-- **Projections of the marginals of step martingales**: under the hypotheses of
`weakConv_stepMartingale_of_condLindeberg`, for every `u ∈ ℝᵏ` the characteristic function of
`(Mₙ(Nₙ(t₁)), …, Mₙ(Nₙ(t_k)))` at `u` tends to `exp(−q(u)/2)` with
`q(u) = ∑_{i,j} uᵢ uⱼ C(tᵢ ∧ tⱼ) ≥ 0`. The linear combination `∑ⱼ uⱼ Mₙ(Nₙ(tⱼ))` is the sum of the
martingale differences `aₙ,ᵢ (Mₙ(i+1) − Mₙ(i))`, `i < Nₙ(max tⱼ)`, with deterministic
coefficients `aₙ,ᵢ = ∑_{j : i < Nₙ(tⱼ)} uⱼ`, to which the martingale central limit theorem
applies (the Cramér–Wold device). -/
theorem tendsto_charFun_stepMartingale_of_condLindeberg
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (hM2 : ∀ n k, MemLp (M n k) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, M n 0 ω = 0) (hN : ∀ n, Monotone (N n))
    (hconv : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n =>
      μ n {ω | ε < |predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω - C t|}) atTop (𝓝 0))
    (hLind : ∀ (t : ℝ≥0) (ε η : ℝ), 0 < ε → 0 < η → Tendsto (fun n => μ n {ω | η <
      ∑ j ∈ Finset.range (N n t), (μ n)[fun ω' => if ε < |M n (j + 1) ω' - M n j ω'| then
        (M n (j + 1) ω' - M n j ω') ^ 2 else 0 | ℱ n j] ω}) atTop (𝓝 0))
    {k : ℕ} (t : Fin k → ℝ≥0) (u : EuclideanSpace ℝ (Fin k)) :
    0 ≤ ∑ i, ∑ j, u i * u j * C (min (t i) (t j)) ∧
      Tendsto (fun n => charFun ((μ n).map fun ω => WithLp.toLp 2 fun j => M n (N n (t j)) ω) u)
        atTop (𝓝 (cexp (-(((∑ i, ∑ j, u i * u j * C (min (t i) (t j))) / 2 : ℝ) : ℂ)))) := by
  set q := ∑ i, ∑ j, u i * u j * C (min (t i) (t j)) with hq
  set T : ℝ≥0 := Finset.univ.sup t with hTdef
  have hT : ∀ j, t j ≤ T := fun j => Finset.le_sup (Finset.mem_univ j)
  set Δ : ∀ n, ℕ → Ω n → ℝ := fun n j ω => M n (j + 1) ω - M n j ω with hΔdef
  have hΔ : ∀ n, IsSqIntegrableMartingaleDiff (Δ n) (ℱ n) (μ n) := fun n =>
    IsSqIntegrableMartingaleDiff.of_martingale (hM n) (hM2 n)
  set a : ℕ → ℕ → ℝ := fun n i => ∑ j, u j * (if i < N n (t j) then (1 : ℝ) else 0) with hadef
  set A : ℝ := ∑ j, |u j| + 1 with hAdef
  have hA : 0 < A := by positivity
  have ha : ∀ n i, |a n i| ≤ A := by
    intro n i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ j, |u j * (if i < N n (t j) then (1 : ℝ) else 0)| ≤ ∑ j, |u j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      split_ifs <;> simp
    linarith
  set D : ∀ n, ℕ → Ω n → ℝ := fun n i ω => a n i * Δ n i ω with hDdef
  have hD : ∀ n, IsSqIntegrableMartingaleDiff (D n) (ℱ n) (μ n) := fun n =>
    (hΔ n).const_mul (a n)
  -- the projection is a sum of martingale differences
  have hinner : ∀ n, ∀ᵐ ω ∂μ n, (⟪WithLp.toLp 2 (fun j => M n (N n (t j)) ω), u⟫ : ℝ) =
      1 * ∑ i ∈ Finset.range (N n T), D n i ω := by
    intro n
    filter_upwards [hM0 n] with ω h0
    rw [one_mul, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, hDdef, hadef, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ i ∈ Finset.range (N n T), u j * (if i < N n (t j) then (1 : ℝ) else 0) * Δ n i ω =
        u j * ∑ i ∈ Finset.range (N n T), (if i < N n (t j) then (1 : ℝ) else 0) * Δ n i ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, sum_range_indicator_lt_mul_eq_sum_range (hN n (hT j)), hΔdef]
    simp only
    rw [Finset.sum_range_sub (fun i => M n i ω), h0, sub_zero, mul_comm]
  -- the conditional variances
  have hVD : ∀ ε > 0, Tendsto (fun n =>
      μ n {ω | ε < |condVarSum (D n) (ℱ n) (μ n) (N n T) ω - q|}) atTop (𝓝 0) := by
    have hW := tendsto_measure_abs_finsetSum_sub_lt (μ := μ) (l := atTop) Finset.univ
      (X := fun i n ω => ∑ j, u i * u j *
        predictableQuadVar (M n) (ℱ n) (μ n) (N n (min (t i) (t j))) ω)
      (x := fun i => ∑ j, u i * u j * C (min (t i) (t j))) fun i _ =>
        tendsto_measure_abs_finsetSum_sub_lt Finset.univ fun j _ =>
          tendsto_measure_abs_const_mul_sub_lt (hconv (min (t i) (t j))) (u i * u j)
    intro ε hε
    refine (hW ε hε).congr' (Eventually.of_forall fun n => measure_congr ?_)
    have hpq : ∀ s : ℝ≥0, predictableQuadVar (M n) (ℱ n) (μ n) (N n s) =ᵐ[μ n]
        condVarSum (Δ n) (ℱ n) (μ n) (N n s) := fun s =>
      predictableQuadVar_ae_eq_condVarSum (hM n) (hM2 n) _
    filter_upwards [condVarSum_const_mul_ae_eq (μ := μ n) (ℱ := ℱ n) (d := Δ n) (a n) (N n T),
      ae_all_iff.2 fun p : Fin k × Fin k => hpq (min (t p.1) (t p.2))] with ω h1 h2
    have key : condVarSum (D n) (ℱ n) (μ n) (N n T) ω = ∑ i, ∑ j, u i * u j *
        predictableQuadVar (M n) (ℱ n) (μ n) (N n (min (t i) (t j))) ω := by
      rw [show condVarSum (D n) (ℱ n) (μ n) (N n T) ω =
        condVarSum (fun j ω => a n j * Δ n j ω) (ℱ n) (μ n) (N n T) ω from rfl, h1]
      have hsq : ∀ i', a n i' ^ 2 = ∑ i, ∑ j, u i * u j *
          (if i' < N n (min (t i) (t j)) then (1 : ℝ) else 0) := by
        intro i'
        rw [hadef, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [(hN n).map_min]
        by_cases h1 : i' < N n (t i) <;> by_cases h2 : i' < N n (t j) <;>
          simp [h1, h2, lt_min_iff]
      simp_rw [hsq, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle : N n (min (t i) (t j)) ≤ N n T := hN n ((min_le_left _ _).trans (hT i))
      rw [h2 (i, j)]
      simp only [condVarSum]
      rw [← sum_range_indicator_lt_mul_eq_sum_range hle, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ => by ring
    show (ε < |∑ i, ∑ j, u i * u j * predictableQuadVar (M n) (ℱ n) (μ n)
        (N n (min (t i) (t j))) ω - ∑ i, ∑ j, u i * u j * C (min (t i) (t j))|) ↔
      (ε < |condVarSum (D n) (ℱ n) (μ n) (N n T) ω - q|)
    rw [key]
  -- the conditional Lindeberg condition
  have hLD : ∀ δ > 0, ∀ η > 0, Tendsto (fun n =>
      μ n {ω | η < condLindebergSum (D n) (ℱ n) (μ n) δ (N n T) ω}) atTop (𝓝 0) := by
    intro δ hδ η hη
    have hif : ∀ n j, (fun ω' => {y : ℝ | δ / A < |y|}.indicator (fun y => y ^ 2) (Δ n j ω')) =
        fun ω' => if δ / A < |M n (j + 1) ω' - M n j ω'| then
          (M n (j + 1) ω' - M n j ω') ^ 2 else 0 := by
      intro n j
      funext ω'
      by_cases h : δ / A < |M n (j + 1) ω' - M n j ω'|
      · rw [indicator_of_mem (by exact h)]; simp [h, hΔdef]
      · rw [indicator_of_notMem (by exact h)]; simp [h]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hLind T (δ / A) (η / A ^ 2) (div_pos hδ hA) (by positivity)) (fun _ => zero_le)
      fun n => measure_mono_ae ?_
    filter_upwards [condLindebergSum_const_mul_le (hΔ n) hA (ha n) δ (N n T)] with ω h hω
    have h' : condLindebergSum (fun j ω => a n j * Δ n j ω) (ℱ n) (μ n) δ (N n T) ω ≤
        A ^ 2 * condLindebergSum (Δ n) (ℱ n) (μ n) (δ / A) (N n T) ω := h
    have hA2 : 0 < A ^ 2 := by positivity
    have : η / A ^ 2 < condLindebergSum (Δ n) (ℱ n) (μ n) (δ / A) (N n T) ω := by
      rw [div_lt_iff₀ hA2]
      have : condLindebergSum (D n) (ℱ n) (μ n) δ (N n T) ω =
          condLindebergSum (fun j ω => a n j * Δ n j ω) (ℱ n) (μ n) δ (N n T) ω := rfl
      linarith
    unfold condLindebergSum at this
    simp_rw [hif] at this
    exact this
  have hq0 : 0 ≤ q := nonneg_of_tendsto_measure_abs_sub_lt
    (fun n => (condVarSum_nonneg (μ := μ n) (ℱ := ℱ n) (d := D n)).mono fun ω h => h (N n T)) hVD
  refine ⟨hq0, ?_⟩
  have h := tendsto_integral_cexp_sum_of_condLindeberg hD (fun n => N n T) hVD hLD 1
  have hYm : ∀ n, Measurable fun ω => WithLp.toLp 2 fun j => M n (N n (t j)) ω := fun n =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      ((hM n).stronglyAdapted _).measurable.mono ((ℱ n).le _) le_rfl)
  have heq : ∀ n, charFun ((μ n).map fun ω => WithLp.toLp 2 fun j => M n (N n (t j)) ω) u =
      ∫ ω, cexp (((1 * ∑ i ∈ Finset.range (N n T), D n i ω : ℝ) : ℂ) * I) ∂μ n := by
    intro n
    rw [charFun_apply, integral_map (hYm n).aemeasurable (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [hinner n] with ω hω
    rw [hω]
  simp_rw [heq]
  convert h using 3
  push_cast
  ring

/-- **The finite-dimensional martingale central limit theorem for step martingales**: let `Mₙ`
be square-integrable martingales for discrete filtrations `ℱₙ` with `Mₙ(0) = 0`, and
`Nₙ : [0, ∞) → ℕ` nondecreasing clocks. If `⟨Mₙ⟩(Nₙ(t)) → C(t)` in probability for every
`t ≥ 0` and the conditional Lindeberg condition
`∑_{j < Nₙ(t)} E[(ΔMₙ(j+1))² 1{|ΔMₙ(j+1)| > ε} | ℱₙ,ⱼ] → 0` holds in probability for every `t`
and `ε > 0`, then `(Mₙ(Nₙ(t₁)), …, Mₙ(Nₙ(t_k))) ⇝ N(0, (C(tᵢ ∧ tⱼ))ᵢⱼ)` for all times
`t₁, …, t_k`.

This is the statement `StepMartingaleFidiCLT` without its continuity hypothesis on `C`, which is
not needed for the marginals. It is the multivariate form, by the Cramér–Wold device, of the
central limit theorem for martingale difference arrays
(`tendsto_integral_cexp_sum_of_condLindeberg`; Hall and Heyde (1980), Corollary 3.1 with a
constant limit of the conditional variances). The matrix `(C(tᵢ ∧ tⱼ))ᵢⱼ` is shown to be
positive semidefinite, as a limit of conditional variances, so no monotonicity of `C` is
assumed. -/
theorem weakConv_stepMartingale_of_condLindeberg
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (hM2 : ∀ n k, MemLp (M n k) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, M n 0 ω = 0) (hN : ∀ n, Monotone (N n))
    (hconv : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n =>
      μ n {ω | ε < |predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω - C t|}) atTop (𝓝 0))
    (hLind : ∀ (t : ℝ≥0) (ε η : ℝ), 0 < ε → 0 < η → Tendsto (fun n => μ n {ω | η <
      ∑ j ∈ Finset.range (N n t), (μ n)[fun ω' => if ε < |M n (j + 1) ω' - M n j ω'| then
        (M n (j + 1) ω' - M n j ω') ^ 2 else 0 | ℱ n j] ω}) atTop (𝓝 0))
    (k : ℕ) (t : Fin k → ℝ≥0) :
    WeakConv μ (fun n ω j => M n (N n (t j)) ω) atTop (gaussianFidi C t) := by
  set S : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => C (min (t i) (t j)) with hS
  have hquad : ∀ u : EuclideanSpace ℝ (Fin k),
      u ⬝ᵥ S *ᵥ u = ∑ i, ∑ j, u i * u j * C (min (t i) (t j)) := by
    intro u
    simp only [hS, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hproj := tendsto_charFun_stepMartingale_of_condLindeberg hM hM2 hM0 hN hconv hLind t
  have hPSD : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hS, Matrix.of_apply, min_comm]
    · simp only [star_trivial]
      have := (hproj (WithLp.toLp 2 x)).1
      rw [← hquad] at this
      exact this
  have hYm : ∀ n, Measurable fun ω => WithLp.toLp 2 fun j => M n (N n (t j)) ω := fun n =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
      ((hM n).stronglyAdapted _).measurable.mono ((ℱ n).le _) le_rfl)
  have hlim : TendstoInDistribution (fun n ω => WithLp.toLp 2 fun j => M n (N n (t j)) ω)
      atTop id μ (multivariateGaussian 0 S) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun n => (hYm n).aemeasurable)
      aemeasurable_id fun u => ?_
    rw [Measure.map_id, charFun_multivariateGaussian hPSD, hquad]
    convert (hproj u).2 using 2
    simp
  have hw := (weakConv_iff_tendstoInDistribution hYm measurable_id).2 hlim
  rw [Measure.map_id] at hw
  have hw' := hw.map (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ))
  have hfun : (fun n ω => WithLp.ofLp (WithLp.toLp 2 fun j => M n (N n (t j)) ω)) =
      fun n ω j => M n (N n (t j)) ω := rfl
  rw [hfun] at hw'
  exact hw'

end StepMartingale

/-- **The martingale central limit theorem hypothesis `StepMartingaleFidiCLT` holds.** -/
theorem stepMartingaleFidiCLT.{u} : StepMartingaleFidiCLT.{u} := by
  intro Ω m μ hμ ℱ M N C hM hM2 hM0 hN _ hconv hLind k t
  exact weakConv_stepMartingale_of_condLindeberg hM hM2 hM0 hN hconv hLind k t

/-! ### Example 1.14.28, second assertion, without the hypothesis -/

section Gaussian

universe u

variable [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)]

/-- **Example 1.14.28** (p. 104), second assertion, corrected, for step martingales, with the
martingale central limit theorem proved: under the hypotheses of
`exists_weakConv_gaussian_of_tendsto_predictableQuadVar` (square-integrable martingales `Mₙ` with
`Mₙ(0) = 0`, `Xₙ(t) = Mₙ(Nₙ(t))` for nondecreasing clocks `Nₙ`, `⟨Mₙ⟩(Nₙ(t)) → C(t)` in
probability for every `t ≥ 0` with `C` continuous, the conditional Lindeberg condition, and
jumps of `Xₙ` on compacta tending to zero in probability), `Xₙ` converges weakly in `D[0, ∞)` to
a law concentrated on continuous paths whose finite-dimensional laws are `gaussianFidi C t`,
those of a continuous Gaussian martingale with independent increments and `var X(t) = C(t)`.

The deviations from the book are those of `exists_weakConv_gaussian_of_tendsto_predictableQuadVar`
(the conditional Lindeberg condition is added, without which the assertion is false;
convergence of `⟨Xₙ⟩(t)` at every `t ≥ 0`; step martingales); the martingale central limit
theorem is not a hypothesis; it is proved as `stepMartingaleFidiCLT`. -/
theorem exists_weakConv_gaussian_of_condLindeberg
    {Ω : ℕ → Type u} [m : ∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [hμ : ∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)}
    {M : ∀ n, ℕ → Ω n → ℝ} {N : ℕ → ℝ≥0 → ℕ} {X : ∀ n, Ω n → SkorokhodHalfLine ℝ}
    (hM : ∀ n, Martingale (M n) (ℱ n) (μ n)) (hM2 : ∀ n k, MemLp (M n k) 2 (μ n))
    (hM0 : ∀ n, ∀ᵐ ω ∂μ n, M n 0 ω = 0) (hN : ∀ n, Monotone (N n))
    (hXM : ∀ n ω t, X n ω t = M n (N n t) ω) {C : ℝ≥0 → ℝ} (hC : Continuous C)
    (hconv : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n =>
      μ n {ω | ε < |predictableQuadVar (M n) (ℱ n) (μ n) (N n t) ω - C t|}) atTop (𝓝 0))
    (hLind : ∀ (t : ℝ≥0) (ε η : ℝ), 0 < ε → 0 < η → Tendsto (fun n => μ n {ω | η <
      ∑ j ∈ Finset.range (N n t), (μ n)[fun ω' => if ε < |M n (j + 1) ω' - M n j ω'| then
        (M n (j + 1) ω' - M n j ω') ^ 2 else 0 | ℱ n j] ω}) atTop (𝓝 0))
    (hjump : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n => μ n {ω | ∃ s ≤ T,
      ε < dist (X n ω s) (leftLim (X n ω : ℝ≥0 → ℝ) s)}) atTop (𝓝 0)) :
    ∃ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L ∧ WeakConv μ X atTop L ∧
      (∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ≥0), L.map (fun z j => z (t j)) = gaussianFidi C t :=
  exists_weakConv_gaussian_of_tendsto_predictableQuadVar stepMartingaleFidiCLT hM hM2 hM0 hN hXM
    hC hconv hLind hjump

end Gaussian

/-! ### Non-vacuity: the scaled simple random walk -/

section RandomWalk

/-- The fair coin on `Bool`. -/
private noncomputable def coinW : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coinW :=
  ⟨by simp [coinW, ENNReal.inv_two_add_inv_two]⟩

/-- The fair sign `±1`. -/
private def signW (b : Bool) : ℝ := if b then 1 else -1

private theorem integral_signW : ∫ b, signW b ∂coinW = 0 := by
  rw [coinW, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  simp [signW]

private theorem sq_signW (b : Bool) : signW b ^ 2 = 1 := by cases b <;> norm_num [signW]

private theorem abs_signW (b : Bool) : |signW b| = 1 := by cases b <;> norm_num [signW]

/-- The product of fair coins. -/
private noncomputable def coinsW : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coinW

private instance : IsProbabilityMeasure coinsW := by unfold coinsW; infer_instance

/-- The signs `ξⱼ(ω) = ±1`. -/
private def stepW (j : ℕ) (ω : ℕ → Bool) : ℝ := signW (ω j)

private theorem measurable_stepW (j : ℕ) : Measurable (stepW j) :=
  (measurable_of_countable signW).comp (measurable_pi_apply j)

private theorem iIndepFun_stepW : iIndepFun stepW coinsW :=
  iIndepFun_infinitePi (X := fun _ => signW) fun _ => measurable_of_countable _

private theorem integral_stepW (j : ℕ) : ∫ ω, stepW j ω ∂coinsW = 0 := by
  have h := Measure.infinitePi_map_eval (μ := fun _ : ℕ => coinW) j
  show ∫ ω, signW (ω j) ∂coinsW = 0
  rw [← integral_signW, ← h, integral_map (measurable_pi_apply j).aemeasurable
    (measurable_of_countable signW).aestronglyMeasurable]
  rfl

/-- The natural filtration of the signs. -/
private noncomputable def filtrationW : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  Filtration.natural stepW fun j => (measurable_stepW j).stronglyMeasurable

/-- The scale `aₙ = (n + 1)^{-1/2}`. -/
private noncomputable def scaleW (n : ℕ) : ℝ := 1 / Real.sqrt ((n : ℝ) + 1)

private theorem scaleW_pos (n : ℕ) : 0 < scaleW n := by unfold scaleW; positivity

private theorem scaleW_sq (n : ℕ) : scaleW n ^ 2 = 1 / ((n : ℝ) + 1) := by
  unfold scaleW
  rw [div_pow, Real.sq_sqrt (by positivity), one_pow]

/-- The scaled random walk `Mₙ(k) = aₙ ∑_{j < k} ξ_{j+1}`. -/
private noncomputable def walkW (n k : ℕ) (ω : ℕ → Bool) : ℝ :=
  scaleW n * ∑ j ∈ Finset.range k, stepW (j + 1) ω

private theorem walkW_succ_sub (n k : ℕ) (ω : ℕ → Bool) :
    walkW n (k + 1) ω - walkW n k ω = scaleW n * stepW (k + 1) ω := by
  simp only [walkW, Finset.sum_range_succ]; ring

private theorem abs_walkW_le (n k : ℕ) (ω : ℕ → Bool) : |walkW n k ω| ≤ scaleW n * k := by
  unfold walkW
  rw [abs_mul, abs_of_pos (scaleW_pos n)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (scaleW_pos n).le
  simp [stepW, abs_signW]

private theorem measurable_walkW (n k : ℕ) : Measurable (walkW n k) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range k) fun j _ => measurable_stepW (j + 1))

private theorem martingale_walkW (n : ℕ) : Martingale (walkW n) filtrationW coinsW := by
  have hadp : StronglyAdapted filtrationW (walkW n) := fun k => by
    refine (stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum
      (Finset.range k) (f := fun j => stepW (j + 1)) fun j hj => ?_))
    exact (Filtration.stronglyAdapted_natural (u := stepW)
      (fun j => (measurable_stepW j).stronglyMeasurable) (j + 1)).mono
      (filtrationW.mono (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))
  refine martingale_of_condExp_sub_eq_zero_nat hadp (fun k => ?_) fun k => ?_
  · exact (MemLp.of_bound (C := scaleW n * k) (measurable_walkW n k).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_walkW_le n k ω)).integrable le_rfl
  · have heq : walkW n (k + 1) - walkW n k = scaleW n • stepW (k + 1) := by
      funext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, walkW_succ_sub]
    rw [heq]
    change coinsW[scaleW n • stepW (k + 1) | Filtration.natural stepW
      (fun j => (measurable_stepW j).stronglyMeasurable) k] =ᵐ[coinsW] 0
    filter_upwards [condExp_smul (μ := coinsW) (scaleW n) (stepW (k + 1))
      (Filtration.natural stepW (fun j => (measurable_stepW j).stronglyMeasurable) k),
      iIndepFun_stepW.condExp_natural_ae_eq_of_lt
        (fun j => (measurable_stepW j).stronglyMeasurable) (Nat.lt_succ_self k)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, integral_stepW, smul_zero]
    rfl

private theorem memLp_walkW (n k : ℕ) : MemLp (walkW n k) 2 coinsW :=
  MemLp.of_bound (C := scaleW n * k) (measurable_walkW n k).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_walkW_le n k ω)

private theorem predictableQuadVar_walkW (n k : ℕ) :
    predictableQuadVar (walkW n) filtrationW coinsW k =ᵐ[coinsW]
      fun _ => (k : ℝ) * scaleW n ^ 2 := by
  induction k with
  | zero => exact Eventually.of_forall fun ω => by simp
  | succ k ih =>
    have hstep := predictableQuadVar_add_one_sub (f := walkW n) (ℱ := filtrationW)
      (μ := coinsW) k
    have hsq : (walkW n (k + 1) - walkW n k) ^ 2 = fun _ => scaleW n ^ 2 := by
      funext ω
      rw [Pi.pow_apply, Pi.sub_apply, walkW_succ_sub, mul_pow, stepW, sq_signW, mul_one]
    have hc := condExp_sq_sub_ae_eq_of_martingale (martingale_walkW n) (memLp_walkW n) k
    rw [hsq, condExp_const (filtrationW.le k)] at hc
    filter_upwards [ih, hc] with ω h1 h2
    have := congrFun hstep ω
    simp only [Pi.sub_apply] at this
    rw [← h2] at this
    push_cast
    linarith

/-- The clocks `Nₙ(t) = ⌊(n + 1) t⌋`. -/
private noncomputable def clockW (n : ℕ) (t : ℝ≥0) : ℕ := ⌊((n : ℝ≥0) + 1) * t⌋₊

private theorem monotone_clockW (n : ℕ) : Monotone (clockW n) := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left h zero_le)

/-- The scaled random walk `t ↦ Mₙ(⌊(n + 1) t⌋)` in `D[0, ∞)`. -/
private noncomputable def walkPathW (n : ℕ) (ω : ℕ → Bool) : SkorokhodHalfLine ℝ :=
  SkorokhodHalfLine.mk (fun t => walkW n (clockW n t) ω)
    (isCadlag_comp_natFloor (fun k => walkW n k ω) (by positivity))

private theorem abs_clockW_div_sub_le (n : ℕ) (t : ℝ≥0) :
    |(clockW n t : ℝ) * (1 / ((n : ℝ) + 1)) - t| ≤ 1 / ((n : ℝ) + 1) := by
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (clockW n t : ℝ) ≤ ((n : ℝ) + 1) * t := by
    unfold clockW
    exact_mod_cast Nat.floor_le (a := ((n : ℝ≥0) + 1) * t) zero_le
  have h2 : ((n : ℝ) + 1) * t < (clockW n t : ℝ) + 1 := by
    unfold clockW
    exact_mod_cast Nat.lt_floor_add_one (((n : ℝ≥0) + 1) * t)
  have key : (clockW n t : ℝ) * (1 / ((n : ℝ) + 1)) - t =
      ((clockW n t : ℝ) - ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) := by
    field_simp
  rw [key, abs_div, abs_of_pos hd]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [abs_le]
  constructor <;> linarith

private theorem tendsto_scaleW : Tendsto scaleW atTop (𝓝 0) := by
  have : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine this.inv_tendsto_atTop.congr fun n => ?_
  simp [scaleW]

/-- **Non-vacuity of `tendstoInDistribution_sum_of_condLindeberg`**: the rows
`d_{n,j} = (n + 1)^{-1/2} ξ_{j+1}`, `j ≤ n`, of increments of the scaled simple random walk, with
the natural filtration of the signs `ξⱼ = ±1`, have conditional variances summing to `1` and
satisfy the conditional Lindeberg condition, so `(n + 1)^{-1/2} ∑_{j ≤ n} ξ_{j+1} ⇝ N(0, 1)`. -/
example : TendstoInDistribution
    (fun n ω => ∑ j ∈ Finset.range (n + 1), (walkW n (j + 1) ω - walkW n j ω)) atTop id
    (fun _ : ℕ => coinsW) (gaussianReal 0 1) := by
  have h := tendstoInDistribution_sum_of_condLindeberg (μ := fun _ : ℕ => coinsW)
    (ℱ := fun _ => filtrationW) (d := fun n j ω => walkW n (j + 1) ω - walkW n j ω)
    (fun n => IsSqIntegrableMartingaleDiff.of_martingale (martingale_walkW n) (memLp_walkW n))
    (fun n => n + 1) (σ2 := 1) (fun ε hε => ?_) (fun δ hδ η hη => ?_)
  · simpa using h
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    refine (measure_mono_null_ae ?_ measure_empty).symm
    filter_upwards [predictableQuadVar_ae_eq_condVarSum (martingale_walkW n) (memLp_walkW n)
      (n + 1), predictableQuadVar_walkW n (n + 1)] with ω h1 h2 hmem
    have hmem' : ε < |condVarSum (fun j ω => walkW n (j + 1) ω - walkW n j ω) filtrationW coinsW
        (n + 1) ω - 1| := hmem
    rw [← h1, h2, scaleW_sq] at hmem'
    have : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by push_cast; field_simp
    rw [this, sub_self, abs_zero] at hmem'
    exact absurd hmem' (not_lt.2 hε.le)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_scaleW.eventually (ge_mem_nhds hδ)] with n hn
    refine (measure_mono_null_ae ?_ measure_empty).symm
    have hzero : ∀ j, (fun ω' => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2)
        (walkW n (j + 1) ω' - walkW n j ω')) = fun _ => (0 : ℝ) := fun j => by
      funext ω'
      rw [walkW_succ_sub]
      refine indicator_of_notMem ?_ _
      show ¬ δ < |scaleW n * stepW (j + 1) ω'|
      rw [abs_mul, abs_of_pos (scaleW_pos n), stepW, abs_signW, mul_one, not_lt]
      exact hn
    have hae : ∀ᵐ ω ∂coinsW, ∀ j, coinsW[fun ω' => {y : ℝ | δ < |y|}.indicator (fun y => y ^ 2)
        (walkW n (j + 1) ω' - walkW n j ω') | filtrationW j] ω = 0 := by
      refine ae_all_iff.2 fun j => ?_
      rw [hzero j]
      exact Eventually.of_forall fun ω => by simp
    filter_upwards [hae] with ω hω hmem
    have hmem' : η < condLindebergSum (fun j ω => walkW n (j + 1) ω - walkW n j ω) filtrationW
        coinsW δ (n + 1) ω := hmem
    simp only [condLindebergSum, hω, Finset.sum_const_zero] at hmem'
    exact absurd hmem' (not_lt.2 hη.le)

/-- **Non-vacuity of `exists_weakConv_gaussian_of_condLindeberg`**: the scaled simple random walk
`Xₙ(t) = (n + 1)^{-1/2} ∑_{j < ⌊(n + 1) t⌋} ξ_{j+1}` satisfies all its hypotheses with
`C(t) = t`, so it converges in `D[0, ∞)` to a law concentrated on continuous paths with the
finite-dimensional distributions of Brownian motion (Donsker's invariance principle for the
simple random walk). -/
example [MeasurableSpace (SkorokhodHalfLine ℝ)] [BorelSpace (SkorokhodHalfLine ℝ)] :
    ∃ L : Measure (SkorokhodHalfLine ℝ), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => coinsW) walkPathW atTop L ∧
      (∀ᵐ (z : SkorokhodHalfLine ℝ) ∂L, Continuous (⇑z)) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ≥0),
        L.map (fun z j => z (t j)) = gaussianFidi (fun s : ℝ≥0 => (s : ℝ)) t := by
  have hscale : Tendsto scaleW atTop (𝓝 0) := tendsto_scaleW
  refine exists_weakConv_gaussian_of_condLindeberg (ℱ := fun _ => filtrationW)
    (M := walkW) (N := clockW) martingale_walkW (fun n k => memLp_walkW n k)
    (fun n => Eventually.of_forall fun ω => by simp [walkW]) monotone_clockW
    (fun n ω t => rfl) NNReal.continuous_coe (fun t ε hε => ?_) (fun t ε η hε hη => ?_)
    fun T ε hε => ?_
  · -- `⟨Xₙ⟩(t) = ⌊(n + 1) t⌋ / (n + 1) → t`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with n hn
    refine (measure_mono_null_ae ?_ measure_empty).symm
    filter_upwards [predictableQuadVar_walkW n (clockW n t)] with ω hω hmem
    simp only [hω, scaleW_sq] at hmem
    exact absurd ((abs_clockW_div_sub_le n t).trans_lt hn) (not_lt.2 hmem.le)
  · -- the conditional Lindeberg condition: the summands vanish once `aₙ ≤ ε`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale.eventually (ge_mem_nhds hε)] with n hn
    refine (measure_mono_null_ae ?_ measure_empty).symm
    have hzero : ∀ j, (fun ω' => if ε < |walkW n (j + 1) ω' - walkW n j ω'| then
        (walkW n (j + 1) ω' - walkW n j ω') ^ 2 else 0) = fun _ => (0 : ℝ) := fun j => by
      funext ω'
      rw [walkW_succ_sub, abs_mul, abs_of_pos (scaleW_pos n), stepW, abs_signW, mul_one,
        ite_eq_right (not_lt.2 hn)]
    have hae : ∀ᵐ ω ∂coinsW, ∀ j, coinsW[fun ω' => if ε < |walkW n (j + 1) ω' - walkW n j ω'|
        then (walkW n (j + 1) ω' - walkW n j ω') ^ 2 else 0 | filtrationW j] ω = 0 := by
      refine ae_all_iff.2 fun j => ?_
      rw [hzero j]
      exact Eventually.of_forall fun ω => by simp
    filter_upwards [hae] with ω hω hmem
    simp only [hω, Finset.sum_const_zero] at hmem
    exact absurd hmem (not_lt.2 hη.le)
  · -- the jumps are `aₙ → 0`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale.eventually (gt_mem_nhds hε)] with n hn
    refine (measure_mono_null (fun ω hω => ?_) measure_empty).symm
    obtain ⟨s, -, hs⟩ := hω
    have := dist_leftLim_comp_natFloor_le (fun k => walkW n k ω) (c := (n : ℝ≥0) + 1)
      (by positivity) (b := scaleW n) (fun k => by
        rw [Real.dist_eq, walkW_succ_sub, abs_mul, abs_of_pos (scaleW_pos n), stepW, abs_signW,
          mul_one]) (scaleW_pos n).le s
    exact absurd hn (not_lt.2 (hs.trans_le this).le)

end RandomWalk

end EmpiricalProcess
