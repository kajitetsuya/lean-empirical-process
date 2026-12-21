/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubes

/-!
# del Barrio and Loubes (2019): the variance limit in the one-sample CLT

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 4.1 (p. 944) has two assertions for the one-sample cost: the variance limit
`n Var W₂²(Pₙ, Q) → σ²(P, Q)` and the CLT `√n(W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`, with
`σ²(P, Q) = ∫ (‖x‖² − 2φ₀)² dP − (∫ (‖x‖² − 2φ₀) dP)²`. The CLT is
`tendstoInDistribution_sqrt_mul_sub` (in `EmpiricalProcess.Literature.DelBarrioLoubes`), for an
abstract dual-representation functional `T` (the interface `IsDualRep`, which for the transport
cost is the Kantorovich duality with attained optimal potentials). This file adds the variance
limit in the same abstract form, and a non-vacuity example.

## Main declarations

* `tendsto_integral_sq_add` — an `L²` perturbation lemma: if `E Sₖ² → v` and `E Dₖ² → 0`, then
  `E(Sₖ + Dₖ)² → v` (library's own).
* `integral_sq_inv_sqrt_mul_sum_sub` — for i.i.d. square-integrable `ξᵢ` and `n ≥ 1`,
  `E[(n^{-1/2} (∑_{i<n} ξᵢ − n E ξ₀))²] = Var ξ₀`.
* `tendsto_mul_variance` — **Theorem 4.1** (p. 944), first display, in abstract form:
  `n Var Tₙ → Var a₀(X₀)`, under the hypotheses of `tendstoInDistribution_sqrt_mul_sub`. In the
  paper `a₀(x) = ‖x‖² − 2φ₀(x)` and the limit is `σ²(P, Q)`. The proof is the paper's: the
  linearization `√n(Tₙ − E Tₙ) = n^{-1/2} ∑ (a₀(Xᵢ) − E a₀(X₀)) + √n(Rₙ − E Rₙ)` with
  `n Var Rₙ → 0` (Theorem 3.2, `tendsto_mul_variance_remainder`).
* `isDualRep_empiricalMean`, `tendsto_mul_variance_empiricalMean`,
  `tendstoInDistribution_empiricalMean` — non-vacuity: the empirical mean
  `Tₙ = n⁻¹ ∑_{j<n} a₀(xⱼ)` of a bounded measurable `a₀` is a dual-representation functional over
  the one-point index set, with every hypothesis of the two theorems verified. For it the
  remainder vanishes, so the example shows that the hypotheses can hold together, with a limit
  variance `Var a₀(X₀)` that is positive whenever `a₀(X₀)` is not almost surely constant; it is
  not an example of a nonlinear transport cost.

## Deviations

The hypotheses are those of `tendstoInDistribution_sqrt_mul_sub`, with the deviations from the
paper recorded there: bounded `T` and `a₀` instead of the paper's moments of order `4 + δ`, and
the stability hypothesis `hstab`, which for symmetric `T` (as `W₂²(Pₙ, Q)` is) implies the
paper's (10) (p. 940), i.e. is a sufficient condition for it, and is not proved in the paper.
The paper's uniqueness results (Lemma 2.1, Corollary 2.2) are in
`EmpiricalProcess.Literature.DelBarrioLoubesConvexPotential` and
`EmpiricalProcess.Literature.DelBarrioLoubesPotential`; its stability results are in
`EmpiricalProcess.Literature.DelBarrioLoubesGraphical` (Proposition 2.4, Theorem 2.5, first
assertion of Theorem 2.6), `EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential` (second
and third assertions of Theorem 2.6),
`EmpiricalProcess.Literature.DelBarrioLoubesPotentialStability` (Proposition 2.7, Theorem 2.8),
`EmpiricalProcess.Literature.DelBarrioLoubesGradientStability` (Remark 2.9) and
`EmpiricalProcess.Literature.DelBarrioLoubesL2Stability` (Theorem 2.10, abstract form).
`hstab` is discharged in `EmpiricalProcess.Literature.DelBarrioLoubesStability` (compact route)
and `EmpiricalProcess.Literature.DelBarrioLoubesStabilityCLT` (through Theorem 2.8).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

/-! ### An `L²` perturbation lemma -/

section L2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem two_mul_abs_mul_le_add {η : ℝ} (hη : 0 < η) (s d : ℝ) :
    2 * |s * d| ≤ η * s ^ 2 + d ^ 2 / η := by
  rw [abs_mul, ← sq_abs s, ← sq_abs d]
  have hq : |d| ^ 2 / η * η = |d| ^ 2 := div_mul_cancel₀ _ hη.ne'
  nlinarith [sq_nonneg (η * |s| - |d|), abs_nonneg s, abs_nonneg d]

/-- If `E Sₖ² → v` and `E Dₖ² → 0`, then `E(Sₖ + Dₖ)² → v` (library's own). -/
theorem tendsto_integral_sq_add {S D : ℕ → Ω → ℝ} {v : ℝ}
    (hS : ∀ k, Integrable (fun ω => S k ω ^ 2) μ) (hD : ∀ k, Integrable (fun ω => D k ω ^ 2) μ)
    (hSD : ∀ k, Integrable (fun ω => (S k ω + D k ω) ^ 2) μ)
    (hSv : Tendsto (fun k => ∫ ω, S k ω ^ 2 ∂μ) atTop (𝓝 v))
    (hD0 : Tendsto (fun k => ∫ ω, D k ω ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, (S k ω + D k ω) ^ 2 ∂μ) atTop (𝓝 v) := by
  have hP : ∀ k, Integrable (fun ω => S k ω * D k ω) μ := fun k => by
    refine ((((hSD k).sub (hS k)).sub (hD k)).div_const 2).congr
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hsplit : ∀ k, ∫ ω, (S k ω + D k ω) ^ 2 ∂μ =
      ∫ ω, S k ω ^ 2 ∂μ + 2 * ∫ ω, S k ω * D k ω ∂μ + ∫ ω, D k ω ^ 2 ∂μ := fun k => by
    have he : (fun ω => (S k ω + D k ω) ^ 2) =
        fun ω => (S k ω ^ 2 + 2 * (S k ω * D k ω)) + D k ω ^ 2 := by
      funext ω
      ring
    rw [he, integral_add (f := fun ω => S k ω ^ 2 + 2 * (S k ω * D k ω))
        (g := fun ω => D k ω ^ 2) ((hS k).add ((hP k).const_mul 2)) (hD k),
      integral_add (hS k) ((hP k).const_mul 2), integral_const_mul]
  have hA0 : ∀ k, 0 ≤ ∫ ω, S k ω ^ 2 ∂μ := fun k => integral_nonneg fun ω => sq_nonneg _
  have hB0 : ∀ k, 0 ≤ ∫ ω, D k ω ^ 2 ∂μ := fun k => integral_nonneg fun ω => sq_nonneg _
  let η : ℕ → ℝ := fun k => Real.sqrt (∫ ω, D k ω ^ 2 ∂μ + 1 / ((k : ℝ) + 1))
  have hηsq : ∀ k, η k * η k = ∫ ω, D k ω ^ 2 ∂μ + 1 / ((k : ℝ) + 1) := fun k =>
    Real.mul_self_sqrt (add_nonneg (hB0 k) (by positivity))
  have hηpos : ∀ k, 0 < η k := fun k =>
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hB0 k) (by positivity))
  have hη : Tendsto η atTop (𝓝 0) := by
    have h := hD0.add tendsto_one_div_add_atTop_nhds_zero_nat
    have := (Real.continuous_sqrt.tendsto _).comp h
    simp only [add_zero, Real.sqrt_zero] at this
    exact this
  have hbound : ∀ k, ‖2 * ∫ ω, S k ω * D k ω ∂μ‖ ≤ η k * (∫ ω, S k ω ^ 2 ∂μ + 1) := by
    intro k
    rw [Real.norm_eq_abs]
    calc |2 * ∫ ω, S k ω * D k ω ∂μ| = 2 * |∫ ω, S k ω * D k ω ∂μ| := by
          rw [abs_mul, abs_two]
      _ ≤ 2 * ∫ ω, |S k ω * D k ω| ∂μ := by
          gcongr
          exact abs_integral_le_integral_abs
      _ = ∫ ω, 2 * |S k ω * D k ω| ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, (η k * S k ω ^ 2 + D k ω ^ 2 / η k) ∂μ :=
          integral_mono ((hP k).abs.const_mul 2) (((hS k).const_mul _).add ((hD k).div_const _))
            fun ω => two_mul_abs_mul_le_add (hηpos k) _ _
      _ = η k * ∫ ω, S k ω ^ 2 ∂μ + (∫ ω, D k ω ^ 2 ∂μ) / η k := by
          rw [integral_add ((hS k).const_mul _) ((hD k).div_const _), integral_const_mul,
            integral_div]
      _ ≤ η k * (∫ ω, S k ω ^ 2 ∂μ + 1) := by
          have hdiv : (∫ ω, D k ω ^ 2 ∂μ) / η k ≤ η k := by
            rw [div_le_iff₀ (hηpos k), hηsq k]
            have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
            linarith
          nlinarith
  have hP0 : Tendsto (fun k => 2 * ∫ ω, S k ω * D k ω ∂μ) atTop (𝓝 0) := by
    have hu : Tendsto (fun k => η k * (∫ ω, S k ω ^ 2 ∂μ + 1)) atTop (𝓝 0) := by
      simpa using hη.mul (hSv.add_const 1)
    exact squeeze_zero_norm hbound hu
  simp_rw [hsplit]
  simpa using (hSv.add hP0).add hD0

end L2

/-! ### The variance of a normalized sum -/

section Sum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For i.i.d. square-integrable `ξᵢ` and `n ≥ 1`,
`E[(n^{-1/2} (∑_{i<n} ξᵢ − n E ξ₀))²] = Var ξ₀`. -/
theorem integral_sq_inv_sqrt_mul_sum_sub {ξ : ℕ → Ω → ℝ} (h2 : MemLp (ξ 0) 2 μ)
    (hind : iIndepFun ξ μ) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ((Real.sqrt n)⁻¹ * (∑ i ∈ range n, ξ i ω - n * ∫ ω', ξ 0 ω' ∂μ)) ^ 2 ∂μ =
      Var[ξ 0; μ] := by
  have hmem : ∀ i, MemLp (ξ i) 2 μ := fun i => (hid i).symm.memLp_snd h2
  have hvar : Var[∑ i ∈ range n, ξ i; μ] = ∑ i ∈ range n, Var[ξ i; μ] :=
    IndepFun.variance_sum (fun i _ => hmem i) fun i _ j _ hij => hind.indepFun hij
  have hsum : (∑ i ∈ range n, ξ i) = fun ω => ∑ i ∈ range n, ξ i ω := by
    funext ω
    simp [Finset.sum_apply]
  have hE : ∫ ω, ∑ i ∈ range n, ξ i ω ∂μ = n * ∫ ω, ξ 0 ω ∂μ := by
    rw [integral_finsetSum _ fun i _ => (hmem i).integrable one_le_two]
    simp [(hid _).integral_eq]
  have hV : Var[∑ i ∈ range n, ξ i; μ] =
      ∫ ω, (∑ i ∈ range n, ξ i ω - n * ∫ ω', ξ 0 ω' ∂μ) ^ 2 ∂μ := by
    rw [variance_eq_integral
      ((memLp_finsetSum' _ fun i _ => hmem i).aestronglyMeasurable.aemeasurable), hsum, hE]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc ∫ ω, ((Real.sqrt n)⁻¹ * (∑ i ∈ range n, ξ i ω - n * ∫ ω', ξ 0 ω' ∂μ)) ^ 2 ∂μ
      = (n : ℝ)⁻¹ * ∫ ω, (∑ i ∈ range n, ξ i ω - n * ∫ ω', ξ 0 ω' ∂μ) ^ 2 ∂μ := by
        simp_rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [integral_const_mul]
    _ = Var[ξ 0; μ] := by
        rw [← hV, hvar]
        simp only [(hid _).variance_eq, sum_const, card_range, nsmul_eq_mul]
        field_simp

end Sum

/-! ### The variance limit -/

section Probability

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
  {T : ℕ → (ℕ → 𝒳) → ℝ} {a : Θ → 𝒳 → ℝ} {b : Θ → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ}
  {a₀ : 𝒳 → ℝ}

theorem memLp_comp_sample (hXm : ∀ i, Measurable (X i)) {Φ : (ℕ → 𝒳) → ℝ}
    (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ x, |Φ x| ≤ C) :
    MemLp (fun ω => Φ fun j => X j ω) 2 μ :=
  MemLp.of_bound (hΦ.comp (measurable_pi_iff.2 hXm)).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC _)

/-- **Theorem 4.1** (p. 944), first display, abstract form: for i.i.d. `X₀, X₁, …`, under the
hypotheses of `tendstoInDistribution_sqrt_mul_sub` (including `hint`, which implicitly requires
measurability of `ω ↦ θhat n (X ω)`, and `hstab`, a sufficient condition for the paper's (10)
for symmetric `T`),
`n Var Tₙ → Var a₀(X₀)`. In the paper `Tₙ = W₂²(Pₙ, Q)`, `a₀ = ‖·‖² − 2φ₀` and the limit is
`σ²(P, Q) = ∫ a₀² dP − (∫ a₀ dP)²`; the paper assumes moments of order `4 + δ` where this
statement assumes `T` and `a₀` bounded. -/
theorem tendsto_mul_variance (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hrep : IsDualRep T a b θhat) {C K : ℝ} (hTm : ∀ n, Measurable (T n))
    (hTC : ∀ n x, |T n x| ≤ C) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (ha₀m : Measurable a₀) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (hint : ∀ n, ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ)
    (hstab : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => T n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => a₀ (X 0 ω); μ])) := by
  let ξ : ℕ → Ω → ℝ := fun i ω => a₀ (X i ω)
  have hξm : ∀ i, Measurable (ξ i) := fun i => ha₀m.comp (hXm i)
  have hξ2 : ∀ i, MemLp (ξ i) 2 μ := fun i =>
    MemLp.of_bound (hξm i).aestronglyMeasurable K
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using ha₀K (X i ω))
  have hξind : iIndepFun ξ μ := iIndepFun.comp hX (fun _ => a₀) fun _ => ha₀m
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ := fun i => IdentDistrib.comp (hident i) ha₀m
  have hEi : ∀ i, ∫ ω', a₀ (X i ω') ∂μ = ∫ ω', ξ 0 ω' ∂μ := fun i => (hξid i).integral_eq
  let U : ℕ → Ω → ℝ := fun n ω =>
    (Real.sqrt n)⁻¹ * (∑ i ∈ range n, ξ i ω - n * ∫ ω', ξ 0 ω' ∂μ)
  let W : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt n * (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ)
  have hTL : ∀ n, MemLp (fun ω => T n (fun j => X j ω)) 2 μ := fun n =>
    memLp_comp_sample hXm (hTm n) (hTC n)
  have hWL : ∀ n, MemLp (W n) 2 μ := fun n => ((hTL n).sub (memLp_const _)).const_mul _
  have hUL : ∀ n, MemLp (U n) 2 μ := fun n =>
    ((memLp_finsetSum _ fun i _ => hξ2 i).sub (memLp_const _)).const_mul _
  have hDL : ∀ n, MemLp (fun ω => W n ω - U n ω) 2 μ := fun n => (hWL n).sub (hUL n)
  have hDlin : ∀ n ω, W n ω - U n ω = linErr μ X T a₀ n ω := by
    intro n ω
    simp only [W, U, linErr, sum_sub_distrib, hEi, sum_const, card_range, nsmul_eq_mul, ξ]
  have hvar : ∀ n : ℕ, (n : ℝ) * Var[fun ω => T n (fun j => X j ω); μ] =
      ∫ ω, (U n ω + (W n ω - U n ω)) ^ 2 ∂μ := by
    intro n
    rw [variance_eq_integral (hTL n).aestronglyMeasurable.aemeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [W, add_sub_cancel]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hvar]
  refine tendsto_integral_sq_add (fun n => (hUL n).integrable_sq) (fun n => (hDL n).integrable_sq)
    (fun n => ((hUL n).add (hDL n)).integrable_sq) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (integral_sq_inv_sqrt_mul_sum_sub (hξ2 0) hξind hξid hn).symm
  · simp_rw [hDlin]
    exact tendsto_integral_sq_linearization hXm hX hrep hTm hTC hTd ha₀m ha₀K hint hstab

/-! ### Non-vacuity: the empirical mean -/

/-- The empirical mean `n⁻¹ ∑_{j<n} a₀(xⱼ)` (`0` for `n = 0`). -/
noncomputable def empiricalMean (a₀ : 𝒳 → ℝ) (n : ℕ) (x : ℕ → 𝒳) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ range n, a₀ (x j)

omit [MeasurableSpace 𝒳] in
/-- The empirical mean is a dual-representation functional over the one-point index set, with
`a () = a₀` and `b () = 0`. -/
theorem isDualRep_empiricalMean (a₀ : 𝒳 → ℝ) :
    IsDualRep (empiricalMean a₀) (fun (_ : Unit) => a₀) (fun _ => 0) (fun _ _ => ()) where
  le n _ θ x := by simp [dualObj, empiricalMean]
  eq n _ x := by simp [dualObj, empiricalMean]

omit [MeasurableSpace 𝒳] in
theorem incr_empiricalMean (a₀ : 𝒳 → ℝ) (n i : ℕ) (x : ℕ → 𝒳) (z : 𝒳) :
    incr (fun (_ : Unit) => a₀) a₀ (fun _ _ => ()) n i x z = 0 := by
  simp [incr, pdiff]

omit [IsProbabilityMeasure μ] in
theorem empiricalMean_hyps (ha₀m : Measurable a₀) {K : ℝ}
    (ha₀K : ∀ y, |a₀ y| ≤ K) :
    (∀ n, Measurable (empiricalMean a₀ n)) ∧ (∀ n x, |empiricalMean a₀ n x| ≤ K) ∧
      (∀ n, DependsOn (empiricalMean a₀ n) (range n : Set ℕ)) ∧
      (∀ n, ∀ i < n, Integrable (fun ω => incr (fun (_ : Unit) => a₀) a₀ (fun _ _ => ()) n i
        (fun j => X j ω) (X (n + i) ω)) μ) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, incr (fun (_ : Unit) => a₀) a₀
        (fun _ _ => ()) n i (fun j => X j ω) (X (n + i) ω) ∂μ) atTop (𝓝 0) := by
  refine ⟨fun n => ?_, fun n x => abs_inv_mul_sum_le ha₀K n x, fun n x y hxy => ?_,
    fun n i _ => ?_, ?_⟩
  · exact measurable_const.mul
      (Finset.measurable_sum (range n) fun j _ => ha₀m.comp (measurable_pi_apply j))
  · simp only [empiricalMean]
    rw [sum_congr rfl fun j hj => by rw [hxy j (by simpa using hj)]]
  · simp only [incr_empiricalMean]
    exact integrable_zero _ _ _
  · simp [incr_empiricalMean]

/-- **Non-vacuity of `tendsto_mul_variance`**: for i.i.d. `X₀, X₁, …` and a bounded measurable
`a₀`, the empirical mean satisfies every hypothesis, and `n Var Tₙ → Var a₀(X₀)`. -/
theorem tendsto_mul_variance_empiricalMean (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (ha₀m : Measurable a₀)
    {K : ℝ} (ha₀K : ∀ y, |a₀ y| ≤ K) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => empiricalMean a₀ n (fun j => X j ω); μ])
      atTop (𝓝 (Var[fun ω => a₀ (X 0 ω); μ])) := by
  obtain ⟨hTm, hTC, hTd, hint, hstab⟩ := empiricalMean_hyps (μ := μ) (X := X) ha₀m ha₀K
  exact tendsto_mul_variance hXm hX hident (isDualRep_empiricalMean a₀) hTm hTC hTd ha₀m ha₀K
    hint hstab

/-- **Non-vacuity of `tendstoInDistribution_sqrt_mul_sub`** (Theorem 4.1, p. 944, abstract
form): for i.i.d. `X₀, X₁, …` and a bounded measurable `a₀`, the empirical mean satisfies every
hypothesis, and `√n(Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))`. -/
theorem tendstoInDistribution_empiricalMean (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (ha₀m : Measurable a₀)
    {K : ℝ} (ha₀K : ∀ y, |a₀ y| ≤ K)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => a₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (empiricalMean a₀ n (fun j => X j ω) - ∫ ω', empiricalMean a₀ n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  obtain ⟨hTm, hTC, hTd, hint, hstab⟩ := empiricalMean_hyps (μ := μ) (X := X) ha₀m ha₀K
  exact tendstoInDistribution_sqrt_mul_sub hXm hX hident (isDualRep_empiricalMean a₀) hTm hTC
    hTd ha₀m ha₀K hint hstab hY

end Probability

end EmpiricalProcess.DelBarrioLoubes
