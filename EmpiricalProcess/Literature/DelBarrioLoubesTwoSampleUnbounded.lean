/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleMoment
import EmpiricalProcess.Literature.DelBarrioLoubesTwoSamplePrimal
import EmpiricalProcess.Literature.DelBarrioLoubesBorelPotential
import EmpiricalProcess.Literature.DelBarrioLoubesQuadStrongLaw

/-!
# del Barrio and Loubes (2019): Theorems 3.3 and 4.1 for `W₂²(Pₙ, Qₘ)` with unbounded supports

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Let `X₀, X₁, …` be i.i.d. with law `P` and `Y₀, Y₁, …` i.i.d. with law `Q`, the two sequences
independent, in a finite-dimensional real inner product space. Theorem 3.3 (p. 942), second
claim, states that if `P` and `Q` satisfy (3) and have finite moments of order `4 + δ`, then
`nm/(n+m) Var Rₙ,ₘ → 0` for
`Rₙ,ₘ = W₂²(Pₙ, Qₘ) − ∫ (‖x‖² − 2φ₀) dPₙ − ∫ (‖y‖² − 2ψ₀) dQₘ`; Theorem 4.1 (p. 944), second
part, deduces `nm/(n+m) Var W₂²(Pₙ, Qₘ) → (1 − λ)σ²(P, Q) + λσ²(Q, P)` and the CLT, as
`n, m → ∞` with `n/(n+m) → λ ∈ (0, 1)`. The proof (pp. 942–944) runs the one-sample argument of
Theorem 3.2 on the first sample and obtains the second by symmetry.

This file proves these statements, with `W₂²(Pₙ, Qₘ)` the infimum `discreteTransportCost` of the
costs of coupling matrices, by instantiating the abstract framework of
`EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleMoment`. For `n, m ≥ 1` this infimum is
literally `W₂²(Pₙ, Qₘ)`: `discreteTransportCost_eq_quadTransportCost` identifies it with the
measure-theoretic `quadTransportCost` of the two empirical measures.

## Main declarations

* `discreteTransportCost_eq_empiricalTransportCost` — for `n, m ≥ 1`, the coupling-matrix cost
  `W₂²(Pₙ, Qₘ)` equals the plan-based cost `empiricalTransportCost Qₘ n x` of the
  one-sample theory with target `Qₘ`. A transport plan for `Qₘ` is converted into a coupling
  matrix by splitting the mass of repeated atoms `yⱼ` equally among their copies.
* `discreteTransportCost_eq_quadTransportCost` — for `n, m ≥ 1`,
  `discreteTransportCost n m x y = (quadTransportCost Pₙ Qₘ).toReal`.
* `discreteTransportCost_moment_hyps` — the moment input for the first sample: from the
  primal bound of the one-sample theory with target `Qₘ`, averaged `p`-th moments of
  `n (W₂²(Pₙ', Qₘ) − W₂²(Pₙ, Qₘ))₊` are bounded by moments of order `2p` of `P` and `Q`.
* `exists_forall_isCompact_eventually_abs_cTransformOn_sub_le_of_tendsto` — the stability (9)
  along one sample path, uniformly on compact sets, with a target `Qₖ` that varies along the
  sequence (here `Qₖ = Q_{m_k}` with `W₂(Q_{m_k}, Q) → 0`); this is Theorem 2.8 applied with
  both marginals converging.
* `tendsto_avg_measureReal_remainderIncrX₂_discreteTransportCost` — convergence in probability,
  on average, of the scaled remainder increments of the first sample.
* `tendsto_mul_variance_remainder₂_discreteTransportCost_of_brenier` — **Theorem 3.3**, second
  claim: `nm/(n+m) Var Rₙ,ₘ → 0`.
* `tendsto_mul_variance_discreteTransportCost_of_brenier`,
  `tendstoInDistribution_discreteTransportCost_of_brenier` — **Theorem 4.1**, second part:
  `nm/(n+m) Var W₂²(Pₙ, Qₘ) → (1 − ρ)σ²(P, Q) + ρσ²(Q, P)` and
  `√(nm/(n+m)) (W₂²(Pₙ, Qₘ) − E W₂²(Pₙ, Qₘ)) ⇝ N(0, (1 − ρ)σ²(P, Q) + ρσ²(Q, P))`.
* `tendstoInDistribution_discreteTransportCost_shift_gaussian` — non-vacuity: `P = N(1, 1)`,
  `Q` its translate by `v`, any sizes `n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`; the limit is
  `N(0, 4v²)`.

## Deviations

* **Brenier's theorem in both directions.** The potentials are hypotheses: `φ₀` convex on the
  interior of `S_P` with `(Id, ∇φ₀)_# P` the unique optimal plan from `P` to `Q`, and `ψ₀` convex on
  the interior of `S_Q` with `(Id, ∇ψ₀)_# Q` the unique optimal plan from `Q` to `P`. The paper
  takes `ψ₀` to be the convex conjugate of `φ₀`; any potential with these properties differs from it
  by a constant on the interior of `S_Q`, which does not affect the conclusions. No measurability of
  `φ₀` or `ψ₀` is assumed. Brenier's theorem under (3) is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesBrenier`, and the theorems are restated with both
  potentials constructed in `EmpiricalProcess.Literature.DelBarrioLoubesBrenierCLT`.
* **Moments.** `P` and `Q` have moments of order `2p` for some `p > 2` (the paper's `4 + δ`).
* **Sizes.** `n_k, m_k → ∞` along an arbitrary sequence; for the variance limit and the CLT,
  `n_k/(n_k + m_k) → ρ ∈ [0, 1]` (the paper's `λ ∈ (0, 1)`). The remainder statement needs no
  ratio condition.
* **The statistic.** `W₂²(Pₙ, Qₘ)` is `discreteTransportCost n m x y`, the finite linear program
  `inf ∑_{i<n} ∑_{j<m} M i j ‖xᵢ − yⱼ‖²` over coupling matrices `M` (nonnegative, row sums
  `1/n`, column sums `1/m`). By `discreteTransportCost_eq_quadTransportCost` it equals
  `quadTransportCost Pₙ Qₘ` for `n, m ≥ 1`.
* **Redundant hypothesis.** The uniqueness `huniq'` of the optimal plan from `Q` to `P` follows
  from the uniqueness `huniq` from `P` to `Q` by transposing plans; it is kept as a hypothesis
  for convenience.
* **Stability.** The paper's proof invokes Theorem 2.8 (p. 935) for the potentials from `Pₙ`
  to `Qₘ`; here it is applied along each sample path, with the strong laws for both samples
  giving `W₂(Pₙ, P) → 0` and `W₂(Qₘ, Q) → 0` almost surely.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal RealInnerProductSpace

/-! ### Coupling matrices and transport plans for an empirical target -/

section Bridge

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

open scoped Classical in
/-- The number of indices `l < m` with `y l = v`. -/
private noncomputable def sampleMult (m : ℕ) (y : ℕ → E) (v : E) : ℕ :=
  ((range m).filter fun l => y l = v).card

open scoped Classical in
/-- The weight with which the mass at `v` of a plan is assigned to the index `k`: the mass at
`y k` is split equally among the indices `l < m` with `y l = y k`. -/
private noncomputable def atomWeight (m : ℕ) (y : ℕ → E) (k : ℕ) (v : E) : ℝ :=
  if v = y k then ((sampleMult m y (y k) : ℕ) : ℝ)⁻¹ else 0

omit [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem atomWeight_nonneg (m : ℕ) (y : ℕ → E) (k : ℕ) (v : E) :
    0 ≤ atomWeight m y k v := by
  unfold atomWeight
  split_ifs <;> positivity

omit [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem atomWeight_le_one (m : ℕ) (y : ℕ → E) (k : ℕ) (v : E) :
    atomWeight m y k v ≤ 1 := by
  unfold atomWeight
  split_ifs
  · exact Nat.cast_inv_le_one _
  · exact zero_le_one

private theorem measurable_atomWeight (m : ℕ) (y : ℕ → E) (k : ℕ) :
    Measurable (atomWeight m y k) := by
  classical
  unfold atomWeight
  exact Measurable.ite (measurableSet_singleton (y k)) measurable_const measurable_const

omit [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem atomWeight_mul_eq (m : ℕ) (y : ℕ → E) (k : ℕ) (v : E) (f : E → ℝ) :
    atomWeight m y k v * f (y k) = atomWeight m y k v * f v := by
  unfold atomWeight
  split_ifs with h
  · rw [h]
  · simp

omit [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem sum_atomWeight {m : ℕ} (y : ℕ → E) {l : ℕ} (hl : l < m) :
    ∑ k ∈ range m, atomWeight m y k (y l) = 1 := by
  classical
  have hc : sampleMult m y (y l) ≠ 0 := by
    unfold sampleMult
    exact Nat.pos_iff_ne_zero.1 (card_pos.2 ⟨l, mem_filter.2 ⟨mem_range.2 hl, rfl⟩⟩)
  have e : ∀ k ∈ range m, atomWeight m y k (y l) =
      if y k = y l then ((sampleMult m y (y l) : ℕ) : ℝ)⁻¹ else 0 := by
    intro k _
    unfold atomWeight
    by_cases h : y l = y k
    · rw [h]
    · simp [h, Ne.symm h]
  rw [sum_congr rfl e, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold sampleMult at hc ⊢
  exact mul_inv_cancel₀ (by exact_mod_cast hc)

omit [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem sum_atomWeight_sample {m : ℕ} (y : ℕ → E) {k : ℕ} (hk : k < m) :
    ∑ j ∈ range m, atomWeight m y k (y j) = 1 := by
  classical
  have hc : sampleMult m y (y k) ≠ 0 := by
    unfold sampleMult
    exact Nat.pos_iff_ne_zero.1 (card_pos.2 ⟨k, mem_filter.2 ⟨mem_range.2 hk, rfl⟩⟩)
  unfold atomWeight
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  unfold sampleMult at hc ⊢
  exact mul_inv_cancel₀ (by exact_mod_cast hc)

private theorem ae_exists_eq (m : ℕ) (y : ℕ → E) :
    ∀ᵐ v ∂(empiricalMeasure (fun j : Fin m => y j)), ∃ l < m, y l = v := by
  have hy : ∀ j : Fin m, ∃ l < m, y l = y j := fun j => ⟨j, j.2, rfl⟩
  rw [ae_iff]
  simp [empiricalMeasure, Measure.dirac_apply, hy]

/-- **A transport plan for an empirical target defines a coupling matrix of the same cost**:
for any transport plan `π` of size `n` for `Qₘ = m⁻¹ ∑_{j<m} δ_{yⱼ}`,
`W₂²(Pₙ, Qₘ) ≤ ∑_{i<n} ∫ d(xᵢ, y)² dπᵢ(y)`. -/
theorem discreteTransportCost_le_planCost {n m : ℕ} (hm : 0 < m) {y : ℕ → E}
    {π : ℕ → Measure E} (hπ : IsTransportPlan (empiricalMeasure (fun j : Fin m => y j)) n π)
    (x : ℕ → E) : discreteTransportCost n m x y ≤ planCost π n x := by
  set Q := empiricalMeasure (fun j : Fin m => y j) with hQ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_empiricalMeasure _ hm
  have hfin : ∀ i < n, IsFiniteMeasure (π i) := fun i hi => isFiniteMeasure_of_le Q (hπ.le hi)
  have hae : ∀ i < n, ∀ᵐ v ∂(π i), ∃ l < m, y l = v := fun i hi =>
    ae_mono (hπ.le hi) (ae_exists_eq m y)
  have hwi : ∀ i < n, ∀ k, Integrable (atomWeight m y k) (π i) := fun i hi k => by
    have := hfin i hi
    refine (integrable_const (1 : ℝ)).mono' (measurable_atomWeight m y k).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (atomWeight_nonneg m y k v)]
    exact atomWeight_le_one m y k v
  set M : ℕ → ℕ → ℝ := fun i k => ∫ v, atomWeight m y k v ∂(π i) with hMdef
  have hM : IsCouplingMatrix n m M := by
    refine ⟨fun i k => integral_nonneg fun v => atomWeight_nonneg m y k v, fun i hi => ?_,
      fun k hk => ?_⟩
    · have := hfin i hi
      rw [hMdef, ← integral_finsetSum _ fun k _ => hwi i hi k]
      have h1 : (fun v => ∑ k ∈ range m, atomWeight m y k v) =ᵐ[π i] fun _ => (1 : ℝ) := by
        filter_upwards [hae i hi] with v ⟨l, hl, hlv⟩
        rw [← hlv]
        exact sum_atomWeight y hl
      rw [integral_congr_ae h1, integral_const, smul_eq_mul, mul_one, measureReal_def,
        hπ.mass i hi, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · rw [hMdef, ← integral_finsetSum_measure fun i hi => hwi i (mem_range.1 hi) k, hπ.sum,
        hQ, integral_empiricalMeasure _ (measurable_atomWeight m y k),
        Fin.sum_univ_eq_sum_range (fun j => atomWeight m y k (y j)) m,
        sum_atomWeight_sample y hk, mul_one]
  refine (discreteTransportCost_le_matrixCost hM x y).trans_eq ?_
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have := hfin i hi'
  have hd : Integrable (fun v => dist (x i) v ^ 2) (π i) :=
    (integrable_empiricalMeasure _ ((continuous_const.dist continuous_id).measurable.pow_const
      2)).mono_measure (hπ.le hi')
  have hint : ∀ k, Integrable (fun v => atomWeight m y k v * dist (x i) (y k) ^ 2) (π i) :=
    fun k => (hwi i hi' k).mul_const _
  calc ∑ k ∈ range m, M i k * dist (x i) (y k) ^ 2
      = ∑ k ∈ range m, ∫ v, atomWeight m y k v * dist (x i) (y k) ^ 2 ∂(π i) :=
        sum_congr rfl fun k _ => (integral_mul_const _ _).symm
    _ = ∫ v, ∑ k ∈ range m, atomWeight m y k v * dist (x i) (y k) ^ 2 ∂(π i) :=
        (integral_finsetSum _ fun k _ => hint k).symm
    _ = ∫ v, dist (x i) v ^ 2 ∂(π i) := by
        refine integral_congr_ae ?_
        filter_upwards [hae i hi'] with v ⟨l, hl, hlv⟩
        rw [sum_congr rfl fun k _ => atomWeight_mul_eq m y k v (fun u => dist (x i) u ^ 2),
          ← sum_mul, ← hlv, sum_atomWeight y hl, one_mul]

omit [MetricSpace E] [OpensMeasurableSpace E] in
/-- The two forms of the empirical measure of `y₀, …, y_{m-1}` agree. -/
theorem seqEmpiricalMeasure_eq_empiricalMeasure (m : ℕ) (y : ℕ → E) :
    seqEmpiricalMeasure m y = empiricalMeasure (fun j : Fin m => y j) := by
  rw [seqEmpiricalMeasure, empiricalMeasure, Finset.smul_sum]
  exact (Fin.sum_univ_eq_sum_range (fun j => (m : ℝ≥0∞)⁻¹ • Measure.dirac (y j)) m).symm

/-- **The coupling-matrix cost is the plan-based cost for the empirical target**: for
`n, m ≥ 1`, `W₂²(Pₙ, Qₘ) = empiricalTransportCost Qₘ n x`, with
`Qₘ = m⁻¹ ∑_{j<m} δ_{yⱼ}`. -/
theorem discreteTransportCost_eq_empiricalTransportCost {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x y : ℕ → E) :
    discreteTransportCost n m x y =
      empiricalTransportCost (empiricalMeasure (fun j : Fin m => y j)) n x := by
  have := isProbabilityMeasure_empiricalMeasure (fun j : Fin m => y j) hm
  have := nonempty_transportPlan (empiricalMeasure (fun j : Fin m => y j)) hn
  have : Nonempty {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M} :=
    ⟨⟨_, isCouplingMatrix_const hn hm⟩⟩
  refine le_antisymm (le_ciInf fun π => discreteTransportCost_le_planCost hm π.2 x)
    (le_ciInf fun M => ?_)
  have h := isTransportPlan_matrixPlan M.2 hn y
  rw [seqEmpiricalMeasure_eq_empiricalMeasure] at h
  exact (empiricalTransportCost_le_planCost h x).trans_eq (planCost_matrixPlan M.2 x y)

omit [OpensMeasurableSpace E] [MeasurableSpace E] in
/-- With no observations in one of the samples, the coupling-matrix cost is `0`. -/
theorem discreteTransportCost_of_eq_zero {n m : ℕ} (h : n = 0 ∨ m = 0) (x y : ℕ → E) :
    discreteTransportCost n m x y = 0 := by
  refine le_antisymm ?_ (discreteTransportCost_nonneg n m x y)
  rcases isEmpty_or_nonempty {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M} with hE | hE
  · simp [discreteTransportCost]
  · obtain ⟨⟨M, hM⟩⟩ := hE
    refine (discreteTransportCost_le_matrixCost hM x y).trans_eq ?_
    rcases h with rfl | rfl <;> simp [matrixCost]

end Bridge

/-! ### The moment and integrability inputs -/

section Moment

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → E}

omit [SecondCountableTopology E] [OpensMeasurableSpace E] [MeasurableSpace E]
  [IsProbabilityMeasure μ] in
private theorem discreteTransportCost_congr_dependsOn :
    ∀ n m (x x' y y' : ℕ → E), (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      discreteTransportCost n m x y = discreteTransportCost n m x' y' :=
  fun _ _ _ _ _ _ hx hy => discreteTransportCost_congr hx hy

omit [IsProbabilityMeasure μ] [SecondCountableTopology E] in
private theorem integrable_dist_rpow_comp (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {o : E}
    {q : ℝ} (hPq : Integrable (fun ω => dist (X 0 ω) o ^ q) μ) (k : ℕ) :
    Integrable (fun ω => dist (X k ω) o ^ q) μ ∧
      ∫ ω, dist (X k ω) o ^ q ∂μ = ∫ ω, dist (X 0 ω) o ^ q ∂μ := by
  have hm : Measurable fun y : E => dist y o ^ q :=
    (continuous_id.dist continuous_const).measurable.pow_const q
  exact ⟨((hXid k).comp hm).integrable_iff.2 hPq, ((hXid k).comp hm).integral_eq⟩

/-- **The moment input for the first sample** (proof of Theorem 3.3, pp. 942–943, with the
primal bound of Theorem 3.2, pp. 941–942): for `n, m ≥ 1` and moments of order `2p` (`p ≥ 1`)
of `P` and `Q`, each `n (W₂²(Pₙ', Qₘ) − W₂²(Pₙ, Qₘ))₊^p` is integrable and their average over
`i < n` has expectation at most `3^p (2^p 3^{2p} · 2 E d(X₀, o)^{2p} + E d(Y₀, o)^{2p} + 1)`,
where `Pₙ'` replaces `Xᵢ` by `X_{n+i}`. -/
theorem discreteTransportCost_moment_hyps (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 1 ≤ p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) :
    (∀ i < n, Integrable (fun ω => max ((n : ℝ) * (discreteTransportCost n m
      (Function.update (fun j => X j ω) i (X (n + i) ω)) (fun j => Y j ω) -
        discreteTransportCost n m (fun j => X j ω) (fun j => Y j ω))) 0 ^ p) μ) ∧
    (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) * (discreteTransportCost n m
      (Function.update (fun j => X j ω) i (X (n + i) ω)) (fun j => Y j ω) -
        discreteTransportCost n m (fun j => X j ω) (fun j => Y j ω))) 0 ^ p ∂μ ≤
      3 ^ p * (2 ^ p * 3 ^ (2 * p) * (2 * ∫ ω, dist (X 0 ω) o ^ (2 * p) ∂μ) +
        ∫ ω, dist (Y 0 ω) o ^ (2 * p) ∂μ + 1) := by
  have hsX : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hsY : Measurable fun ω => fun j => Y j ω := measurable_pi_iff.2 hYm
  have hdm : Measurable fun u : E => dist u o ^ (2 * p) :=
    (continuous_id.dist continuous_const).measurable.pow_const _
  set MP := ∫ ω, dist (X 0 ω) o ^ (2 * p) ∂μ with hMP
  set MQ := ∫ ω, dist (Y 0 ω) o ^ (2 * p) ∂μ with hMQ
  have hGk := integrable_dist_rpow_comp hXid hPq
  have hHk := integrable_dist_rpow_comp hYid hQq
  set F : ℕ → Ω → ℝ := fun i ω => max ((n : ℝ) * (discreteTransportCost n m
      (Function.update (fun j => X j ω) i (X (n + i) ω)) (fun j => Y j ω) -
        discreteTransportCost n m (fun j => X j ω) (fun j => Y j ω))) 0 ^ p with hF
  set B : Ω → ℝ := fun ω => 3 ^ p * (2 ^ p * 3 ^ (2 * p) * ((n : ℝ)⁻¹ *
      ∑ i ∈ range n, (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p))) +
        (m : ℝ)⁻¹ * ∑ j ∈ range m, dist (Y j ω) o ^ (2 * p) + 1) with hB
  have hF0 : ∀ i ω, 0 ≤ F i ω := fun i ω => Real.rpow_nonneg (le_max_right _ _) _
  have hFm : ∀ i, Measurable (F i) := fun i =>
    ((measurable_const.mul ((measurable_comp_two_sample measurable_discreteTransportCost
      discreteTransportCost_congr_dependsOn ((measurable_update_copy n i).comp hsX) hsY n
        m).sub (measurable_comp_two_sample measurable_discreteTransportCost
          discreteTransportCost_congr_dependsOn hsX hsY n m))).max
            measurable_const).pow_const p
  have hBi : Integrable B μ :=
    (((((integrable_finsetSum _ fun i _ => (hGk (n + i)).1.add (hGk i).1).const_mul
      _).const_mul _).add ((integrable_finsetSum _ fun j _ => (hHk j).1).const_mul _)).add
        (integrable_const _)).const_mul _
  have hFB : ∀ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, F i ω ≤ B ω := by
    intro ω
    have := isProbabilityMeasure_empiricalMeasure (fun j : Fin m => Y j ω) hm
    have hQq' : Integrable (fun u => dist u o ^ (2 * p))
        (empiricalMeasure (fun j : Fin m => Y j ω)) := integrable_empiricalMeasure _ hdm
    have h := avg_rpow_max_update_sub_le hp hQq' hn (fun j => X j ω)
    rw [integral_empiricalMeasure _ hdm,
      Fin.sum_univ_eq_sum_range (fun j => dist (Y j ω) o ^ (2 * p)) m] at h
    simp only [hF, hB, discreteTransportCost_eq_empiricalTransportCost hn hm]
    exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hFi : ∀ i < n, Integrable (F i) μ := by
    intro i hi
    refine (hBi.const_mul (n : ℝ)).mono' (hFm i).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 i ω)]
    have h1 : F i ω ≤ ∑ j ∈ range n, F j ω :=
      single_le_sum (fun j _ => hF0 j ω) (mem_range.2 hi)
    have h3 : ∑ j ∈ range n, F j ω ≤ (n : ℝ) * B ω := by
      rw [← inv_mul_le_iff₀ hn']
      exact hFB ω
    linarith
  refine ⟨hFi, ?_⟩
  have hint : (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, F i ω ∂μ =
      ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, F i ω ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ fun i hi => hFi i (mem_range.1 hi)]
  have hGs : ∀ i, Integrable (fun ω => dist (X (n + i) ω) o ^ (2 * p) +
      dist (X i ω) o ^ (2 * p)) μ := fun i => (hGk (n + i)).1.add (hGk i).1
  have hSi : Integrable (fun ω => ∑ i ∈ range n,
      (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p))) μ :=
    integrable_finsetSum _ fun i _ => hGs i
  have hTi : Integrable (fun ω => ∑ j ∈ range m, dist (Y j ω) o ^ (2 * p)) μ :=
    integrable_finsetSum _ fun j _ => (hHk j).1
  have hSint : ∫ ω, ∑ i ∈ range n,
      (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p)) ∂μ = n * (2 * MP) := by
    rw [integral_finsetSum _ fun i _ => hGs i]
    rw [sum_congr rfl fun i _ => (by
      rw [integral_add (hGk (n + i)).1 (hGk i).1, (hGk (n + i)).2, (hGk i).2] :
        ∫ ω, (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p)) ∂μ = MP + MP)]
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  have hTint : ∫ ω, ∑ j ∈ range m, dist (Y j ω) o ^ (2 * p) ∂μ = m * MQ := by
    rw [integral_finsetSum _ fun j _ => (hHk j).1, sum_congr rfl fun j _ => (hHk j).2,
      sum_const, card_range, nsmul_eq_mul]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hBint : ∫ ω, B ω ∂μ = 3 ^ p * (2 ^ p * 3 ^ (2 * p) * (2 * MP) + MQ + 1) := by
    have h1 : Integrable (fun ω => 2 ^ p * 3 ^ (2 * p) * ((n : ℝ)⁻¹ * ∑ i ∈ range n,
        (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p)))) μ :=
      (hSi.const_mul _).const_mul _
    have h2 : Integrable (fun ω => (m : ℝ)⁻¹ * ∑ j ∈ range m, dist (Y j ω) o ^ (2 * p)) μ :=
      hTi.const_mul _
    have h12 : Integrable (fun ω => 2 ^ p * 3 ^ (2 * p) * ((n : ℝ)⁻¹ * ∑ i ∈ range n,
        (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p))) +
          (m : ℝ)⁻¹ * ∑ j ∈ range m, dist (Y j ω) o ^ (2 * p)) μ := h1.add h2
    simp only [hB]
    rw [integral_const_mul, integral_add h12 (integrable_const _),
      integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul, hSint,
      hTint]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp
  rw [hint, ← hBint]
  exact integral_mono ((integrable_finsetSum _ fun i hi => hFi i (mem_range.1 hi)).const_mul _)
    hBi hFB

/-- `f^r ≤ 1 + f^q` for `0 ≤ r ≤ q`: a finite `q`-th moment gives a finite `r`-th moment. -/
private theorem integrable_rpow_le_of_rpow {f : Ω → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    {r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hq : Integrable (fun ω => f ω ^ q) μ) :
    Integrable (fun ω => f ω ^ r) μ := by
  refine ((integrable_const 1).add hq).mono' (hfm.pow_const r).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf0 ω) r)]
  show f ω ^ r ≤ 1 + f ω ^ q
  rcases le_total (f ω) 1 with h | h
  · linarith [Real.rpow_le_one (hf0 ω) h hr, Real.rpow_nonneg (hf0 ω) q]
  · linarith [Real.rpow_le_rpow_of_exponent_le h hrq]

/-- A `p`-th absolute moment with `p ≥ 2` gives square integrability. -/
private theorem memLp_two_of_integrable_abs_rpow {f : Ω → ℝ} (hfm : Measurable f) {p : ℝ}
    (hp : 2 ≤ p) (hf : Integrable (fun ω => |f ω| ^ p) μ) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2 ?_
  refine (integrable_rpow_le_of_rpow (f := fun ω => |f ω|) (continuous_abs.measurable.comp hfm)
    (fun ω => abs_nonneg (f ω)) (r := 2) (by norm_num)
    hp hf).congr (Eventually.of_forall fun ω => ?_)
  simp only [Real.rpow_two, sq_abs]

/-- `W₂²(Pₙ, Qₘ)` is square integrable under moments of order `2p ≥ 4` of `P` and `Q`. -/
theorem memLp_two_discreteTransportCost (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 ≤ p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ) (n m : ℕ) :
    MemLp (fun ω => discreteTransportCost n m (fun j => X j ω) (fun j => Y j ω)) 2 μ := by
  have hsX : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hsY : Measurable fun ω => fun j => Y j ω := measurable_pi_iff.2 hYm
  have hTm := measurable_comp_two_sample measurable_discreteTransportCost
    discreteTransportCost_congr_dependsOn hsX hsY n m
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [discreteTransportCost_of_eq_zero (Or.inl hn)]
    exact memLp_const 0
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp only [discreteTransportCost_of_eq_zero (Or.inr hm)]
    exact memLp_const 0
  have h4 : ∀ (Z : ℕ → Ω → E), (∀ j, Measurable (Z j)) →
      (∀ j, IdentDistrib (Z j) (Z 0) μ μ) →
      Integrable (fun ω => dist (Z 0 ω) o ^ (2 * p)) μ →
      ∀ j, MemLp (fun ω => dist (Z j ω) o ^ 2) 2 μ := by
    intro Z hZm hZid hZq j
    have hq4 : Integrable (fun ω => dist (Z 0 ω) o ^ (4 : ℝ)) μ :=
      integrable_rpow_le_of_rpow ((hZm 0).dist measurable_const) (fun _ => dist_nonneg)
        (by norm_num) (by linarith) hZq
    refine (memLp_two_iff_integrable_sq
      (((hZm j).dist measurable_const).pow_const 2).aestronglyMeasurable).2 ?_
    refine ((integrable_dist_rpow_comp hZid hq4 j).1).congr
      (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← pow_mul, ← Real.rpow_natCast]
    norm_num
  have hX4 := h4 X hXm hXid hPq
  have hY4 := h4 Y hYm hYid hQq
  have hU : MemLp (fun ω => ∑ i ∈ range n, ∑ j ∈ range m, (n : ℝ)⁻¹ * (m : ℝ)⁻¹ *
      (2 * dist (X i ω) o ^ 2 + 2 * dist (Y j ω) o ^ 2)) 2 μ :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      (((hX4 i).const_mul 2).add ((hY4 j).const_mul 2)).const_mul _
  refine hU.of_le hTm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have h0 := discreteTransportCost_nonneg n m (fun j => X j ω) (fun j => Y j ω)
  have h1 := discreteTransportCost_le_const hn hm (fun j => X j ω) (fun j => Y j ω)
  have h2 : ∑ i ∈ range n, ∑ j ∈ range m, (n : ℝ)⁻¹ * (m : ℝ)⁻¹ * dist (X i ω) (Y j ω) ^ 2 ≤
      ∑ i ∈ range n, ∑ j ∈ range m, (n : ℝ)⁻¹ * (m : ℝ)⁻¹ *
        (2 * dist (X i ω) o ^ 2 + 2 * dist (Y j ω) o ^ 2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht := dist_triangle_right (X i ω) (Y j ω) o
    have ht2 : dist (X i ω) (Y j ω) ^ 2 ≤ (dist (X i ω) o + dist (Y j ω) o) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg ht 2
    nlinarith [sq_nonneg (dist (X i ω) o - dist (Y j ω) o)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
  exact (h1.trans h2).trans (le_abs_self _)

end Moment

/-! ### The stability (9) with a varying target -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **(9) along one sample path, uniformly on compact sets, with a varying target.** Let `P`
satisfy (3) relative to `S_P`, let `φ₀` be convex on the interior of `S_P` with
`(Id, ∇φ₀)_# P` the unique optimal plan `π` from `P` to `Q`, let `x` be a sample path whose
empirical measures of sizes `N k ≥ 1` converge to `P` in `W₂`, and let probability measures
`Qₖ` with finite second moments, carried by `S`, converge to `Q` in `W₂`. Then there are
constants `c k` such that, for every compact `K` in the interior of `S_P`, eventually `K` lies in
the domain of `hₖ = cTransformOn S ψₖ` (`ψₖ` the optimal target potential of
`W₂²(P_{N k}, Qₖ)`) and `hₖ − (‖·‖² − 2φ₀) − c k → 0` uniformly on `K`. This is Theorem 2.8
(p. 935) with both marginals converging. -/
theorem exists_forall_isCompact_eventually_abs_cTransformOn_sub_le_of_tendsto
    (μH : Measure E) [μH.IsAddHaarMeasure] {P Q : Measure E} {Qs : ℕ → Measure E}
    (hQs : ∀ k, IsProbabilityMeasure (Qs k)) {o : E}
    (hQs2 : ∀ k, Integrable (fun y => dist y o ^ 2) (Qs k)) {S : Set E}
    (hS : ∀ k, Qs k Sᶜ = 0) {SP : Set E} (hP : PosDensityOnConvex μH P SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) {π : ProbabilityMeasure (E × E)}
    (hπ : IsQuadOptimalPlan π P Q)
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' P Q → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1) {N : ℕ → ℕ}
    (hN : ∀ k, 0 < N k) {x : ℕ → E}
    (hx : Tendsto (fun k => quadTransportCost (empiricalMeasure (fun j : Fin (N k) => x j)) P)
      atTop (𝓝 0))
    (hQ : Tendsto (fun k => quadTransportCost (Qs k) Q) atTop (𝓝 0)) :
    ∃ c : ℕ → ℝ, ∀ K : Set E, IsCompact K → K ⊆ interior SP → ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ y ∈ K, y ∈ cTransformDom S (empiricalTargetPot (Qs k) (N k) x) ∧
        |cTransformOn S (empiricalTargetPot (Qs k) (N k) x) y - (‖y‖ ^ 2 - 2 * φ₀ y) - c k|
          ≤ ε := by
  classical
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at h
    have h0 := hS 0
    have := hQs 0
    rw [h, Set.compl_empty, measure_univ] at h0
    exact one_ne_zero h0
  have hopt : ∀ k, ∃ πk : ProbabilityMeasure (E × E),
      IsQuadOptimalPlan πk (empiricalMeasure (fun j : Fin (N k) => x j)) (Qs k) ∧
      ∀ᵐ p ∂(πk : Measure (E × E)), p.2 ∈ subdiffOn
        (cTransformDom S (empiricalTargetPot (Qs k) (N k) x))
        (empiricalSamplePot S (Qs k) (N k) x) p.1 := fun k => by
    have := hQs k
    have : NeZero (N k) := ⟨(hN k).ne'⟩
    exact exists_isQuadOptimalPlan_ae_mem_subdiffOn (hQs2 k) (hS k) x
  choose πs hπs hsub using hopt
  obtain ⟨a, ha⟩ := exists_tendsto_sub_of_tendsto_quadTransportCost' μH hP hφ₀ hx hQ hπs hπ
    huniq hgrad (D := fun k => cTransformDom S (empiricalTargetPot (Qs k) (N k) x))
    (ψs := fun k => empiricalSamplePot S (Qs k) (N k) x)
    (fun k => convexOn_halfSqSubCTransform _) hsub
  refine ⟨fun k => -2 * a k, fun K hK hKA ε hε => ?_⟩
  have hunif := eventually_forall_mem_abs_sub_le_of_convexOn isOpen_interior
    (hφ₀.continuousOn isOpen_interior) (fun k => convexOn_halfSqSubCTransform _) ha hK hKA
    (half_pos hε)
  filter_upwards [hunif] with k hk y hy
  obtain ⟨hdom, habs⟩ := hk y hy
  refine ⟨hdom, ?_⟩
  simp only [halfSqSubCTransform] at habs
  have e : cTransformOn S (empiricalTargetPot (Qs k) (N k) x) y - (‖y‖ ^ 2 - 2 * φ₀ y) -
      -2 * a k = -2 * ((‖y‖ ^ 2 - cTransformOn S (empiricalTargetPot (Qs k) (N k) x) y) / 2 -
        a k - φ₀ y) := by ring
  rw [e, abs_mul, abs_neg, abs_two]
  linarith

/-- **`discreteTransportCost` is `W₂²(Pₙ, Qₘ)`**: for `n, m ≥ 1`, the coupling-matrix cost
equals the quadratic transportation cost between the empirical measures
`Pₙ = n⁻¹ ∑_{i<n} δ_{xᵢ}` and `Qₘ = m⁻¹ ∑_{j<m} δ_{yⱼ}`. -/
theorem discreteTransportCost_eq_quadTransportCost {n m : ℕ} [NeZero n] (hm : 0 < m)
    (x y : ℕ → E) :
    discreteTransportCost n m x y =
      (quadTransportCost (empiricalMeasure (fun j : Fin n => x j))
        (empiricalMeasure (fun j : Fin m => y j))).toReal := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have := isProbabilityMeasure_empiricalMeasure (fun j : Fin m => y j) hm
  rw [quadTransportCost_empiricalMeasure (o := y 0) (integrable_empiricalMeasure _
    ((continuous_id.dist continuous_const).measurable.pow_const 2)) x,
    ENNReal.toReal_ofReal (empiricalTransportCost_nonneg _ _ _),
    discreteTransportCost_eq_empiricalTransportCost hn hm]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : ℕ → Ω → E}

/-- **Convergence in probability of the first sample's increments** (proof of Theorem 3.3,
pp. 942–944, with the argument of Theorem 3.2, pp. 940–941): under (3) for `P`, a Brenier
potential `φ₀` from `P` to `Q` (measurable here), finite second moments, and `n_k, m_k → ∞`,
for every `ε > 0`,
`n⁻¹ ∑_{i<n} P(n (Rₙ,ₘ(X, Y) − Rₙ,ₘ(Xⁱ, Y)) > ε) → 0` along `(n_k, m_k)`, for any measurable
`c₀`. The sandwich is the one-sample dual sandwich with target `Qₘ`, and the stability is
`exists_forall_isCompact_eventually_abs_cTransformOn_sub_le_of_tendsto` with the strong laws
for both samples. -/
theorem tendsto_avg_measureReal_remainderIncrX₂_discreteTransportCost
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k)) (hXind : iIndepFun X μ)
    (hYind : iIndepFun Y μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E}
    (hP2 : Integrable (fun ω => dist (X 0 ω) o ^ 2) μ)
    (hQ2 : Integrable (fun ω => dist (Y 0 ω) o ^ 2) μ) (μH : Measure E) [μH.IsAddHaarMeasure]
    {SP : Set E} (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) {φ₀ : E → ℝ}
    (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀) {c₀ : E → ℝ}
    (hc₀m : Measurable c₀) {π : ProbabilityMeasure (E × E)}
    (hπ : IsQuadOptimalPlan π (μ.map (X 0)) (μ.map (Y 0)))
    (huniq : ∀ π' : Measure (E × E), IsQuadOptimalPlan π' (μ.map (X 0)) (μ.map (Y 0)) → π' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1) {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i ∈ range (n k), μ.real {ω | ε < remainderIncrX₂
      discreteTransportCost (fun u => ‖u‖ ^ 2 - 2 * φ₀ u) c₀ (n k) (m k) i (fun j => X j ω)
        (fun j => Y j ω)}) atTop (𝓝 0) := by
  set a₀ : E → ℝ := fun u => ‖u‖ ^ 2 - 2 * φ₀ u with ha₀
  have ha₀m : Measurable a₀ := (continuous_norm.measurable.pow_const 2).sub (hφ₀m.const_mul 2)
  have hsX : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hsY : Measurable fun ω => fun j => Y j ω := measurable_pi_iff.2 hYm
  have hd2 : Measurable fun u : E => dist u o ^ 2 :=
    (continuous_id.dist continuous_const).measurable.pow_const 2
  refine tendsto_avg_measureReal_lt_of_sandwich hXm hXid (N := n)
    (V := fun k i ω => remainderIncrX₂ discreteTransportCost a₀ c₀ (n k) (m k) i
      (fun j => X j ω) (fun j => Y j ω))
    (fun k i => measurable_const.mul ((measurable_remainder₂_comp
      measurable_discreteTransportCost discreteTransportCost_congr_dependsOn ha₀m hc₀m hsX hsY
        _ _).sub (measurable_remainder₂_comp measurable_discreteTransportCost
          discreteTransportCost_congr_dependsOn ha₀m hc₀m
            ((measurable_update_copy (n k) i).comp hsX) hsY _ _)))
    (D := fun k ω u => cTransformOn Set.univ (empiricalTargetPot
      (empiricalMeasure (fun j : Fin (m k) => Y j ω)) (n k) (fun j => X j ω)) u - a₀ u)
    (dom := fun k ω => cTransformDom Set.univ (empiricalTargetPot
      (empiricalMeasure (fun j : Fin (m k) => Y j ω)) (n k) (fun j => X j ω))) ?_ ?_ hε
  · filter_upwards [hm.eventually_gt_atTop 0] with k hmk i ω hi hz
    have := isProbabilityMeasure_empiricalMeasure (fun j : Fin (m k) => Y j ω) hmk
    have hQ2' : Integrable (fun u => dist u o ^ 2)
        (empiricalMeasure (fun j : Fin (m k) => Y j ω)) := integrable_empiricalMeasure _ hd2
    have hs := natCast_mul_sub_update_le_cTransformOn hQ2' (S := Set.univ) (by simp) hi
      (fun j => X j ω) hz
    have he := remainderIncrX₂_eq (T := discreteTransportCost) (a₀ := a₀) (c₀ := c₀)
      (m := m k) hi (fun j => X j ω) (fun j => Y j ω)
    rw [discreteTransportCost_eq_empiricalTransportCost (by omega) hmk,
      discreteTransportCost_eq_empiricalTransportCost (by omega) hmk] at he
    show remainderIncrX₂ discreteTransportCost a₀ c₀ (n k) (m k) i (fun j => X j ω)
      (fun j => Y j ω) ≤ _
    rw [he]
    beta_reduce at hs ⊢
    linarith
  · intro η hη
    have : IsProbabilityMeasure (μ.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
    obtain ⟨K, hKc, hKA, hKη⟩ := exists_isCompact_subset_interior_measureReal_compl_le μH hP hη
    refine ⟨K, hKc.measurableSet, ?_, ?_⟩
    · have e : {ω | X 0 ω ∉ K} = X 0 ⁻¹' Kᶜ := rfl
      rw [e, ← map_measureReal_apply (hXm 0) hKc.measurableSet.compl]
      exact hKη
    have hlawX := empiricalQuadStrongLaw E Ω μ X hXm hXind hXid ⟨o, hP2⟩
    have hlawY := empiricalQuadStrongLaw E Ω μ Y hYm hYind hYid ⟨o, hQ2⟩
    have hN' : Tendsto (fun k => max (n k) 1) atTop atTop :=
      tendsto_atTop_mono (fun k => le_max_left _ _) hn
    have hM' : Tendsto (fun k => max (m k) 1) atTop atTop :=
      tendsto_atTop_mono (fun k => le_max_left _ _) hm
    filter_upwards [hlawX, hlawY] with ω hωX hωY
    obtain ⟨c, hc⟩ := exists_forall_isCompact_eventually_abs_cTransformOn_sub_le_of_tendsto μH
      (Qs := fun k => empiricalMeasure (fun j : Fin (max (m k) 1) => Y j ω))
      (fun k => isProbabilityMeasure_empiricalMeasure _ (lt_max_of_lt_right one_pos))
      (fun k => integrable_empiricalMeasure _ hd2) (S := Set.univ) (fun k => by simp) hP hφ₀ hπ
      huniq hgrad (N := fun k => max (n k) 1) (fun k => lt_max_of_lt_right one_pos)
      (x := fun j => X j ω) (hωX.comp hN') (hωY.comp hM')
    refine ⟨c, fun ε' hε' => ?_⟩
    filter_upwards [hc K hKc hKA ε' hε', hn.eventually_ge_atTop 1, hm.eventually_ge_atTop 1]
      with k hk h1 h2 u hu
    have e1 : max (n k) 1 = n k := max_eq_left h1
    have e2 : max (m k) 1 = m k := max_eq_left h2
    rw [e1, e2] at hk
    exact hk u hu

end Stability

/-! ### Theorems 3.3 and 4.1 for `W₂²(Pₙ, Qₘ)` -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second sample's increment of `W₂²(Pₙ, Qₘ)` is the first sample's increment of the
transposed statistic `W₂²(Qₘ, Pₙ)`, with the roles of `a₀` and `c₀` exchanged. -/
theorem remainderIncrY₂_discreteTransportCost {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a₀ c₀ : E → ℝ) (j : ℕ) (x y : ℕ → E) :
    remainderIncrY₂ discreteTransportCost a₀ c₀ n m j x y =
      remainderIncrX₂ discreteTransportCost c₀ a₀ m n j y x := by
  rw [remainderIncrY₂_eq_remainderIncrX₂_swap]
  simp only [remainderIncrX₂, remainder₂, discreteTransportCost_comm hn hm]

/-- Theorem 3.3 with measurable potentials (the general form follows by modification). -/
private theorem tendsto_mul_variance_remainder₂_discreteTransportCost_aux
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {φ₀ ψ₀ : E → ℝ} (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hφ₀m : Measurable φ₀)
    (hψ₀ : ConvexOn ℝ (interior SQ) ψ₀) (hψ₀m : Measurable ψ₀)
    {π π' : ProbabilityMeasure (E × E)}
    (hπ : IsQuadOptimalPlan π (μ.map (X 0)) (μ.map (Y 0)))
    (huniq : ∀ π'' : Measure (E × E), IsQuadOptimalPlan π'' (μ.map (X 0)) (μ.map (Y 0)) →
      π'' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    (hπ' : IsQuadOptimalPlan π' (μ.map (Y 0)) (μ.map (X 0)))
    (huniq' : ∀ π'' : Measure (E × E), IsQuadOptimalPlan π'' (μ.map (Y 0)) (μ.map (X 0)) →
      π'' = π')
    (hgrad' : ∀ᵐ z ∂(π' : Measure (E × E)), z.2 = gradient ψ₀ z.1)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ discreteTransportCost (fun u => ‖u‖ ^ 2 - 2 * φ₀ u)
        (fun u => ‖u‖ ^ 2 - 2 * ψ₀ u) (n k) (m k) (fun j => X j ω) (fun j => Y j ω); μ])
      atTop (𝓝 0) := by
  set a₀ : E → ℝ := fun u => ‖u‖ ^ 2 - 2 * φ₀ u with ha₀
  set c₀ : E → ℝ := fun u => ‖u‖ ^ 2 - 2 * ψ₀ u with hc₀
  have ha₀m : Measurable a₀ := (continuous_norm.measurable.pow_const 2).sub (hφ₀m.const_mul 2)
  have hc₀m : Measurable c₀ := (continuous_norm.measurable.pow_const 2).sub (hψ₀m.const_mul 2)
  have hXind : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hYind : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  have hp0 : (0 : ℝ) < p := by linarith
  have hdq : Measurable fun u : E => dist u o ^ (2 * p) :=
    (continuous_id.dist continuous_const).measurable.pow_const _
  have hPq' : Integrable (fun u => dist u o ^ (2 * p)) (μ.map (X 0)) :=
    (integrable_map_measure hdq.aestronglyMeasurable (hXm 0).aemeasurable).2 hPq
  have hQq' : Integrable (fun u => dist u o ^ (2 * p)) (μ.map (Y 0)) :=
    (integrable_map_measure hdq.aestronglyMeasurable (hYm 0).aemeasurable).2 hQq
  have ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ :=
    integrable_abs_sq_sub_two_mul_rpow_of_brenier (hXm 0) hp0 hQq' hPq μH hP hφ₀ hφ₀m hπ.1 hgrad
  have hc₀p : Integrable (fun ω => |c₀ (Y 0 ω)| ^ p) μ :=
    integrable_abs_sq_sub_two_mul_rpow_of_brenier (X := Y) (hYm 0) hp0 hPq' hQq μH hQ hψ₀ hψ₀m
      hπ'.1 hgrad'
  have h2le : ∀ ω (Z : ℕ → Ω → E), dist (Z 0 ω) o ^ (2 : ℝ) ≤ 1 + dist (Z 0 ω) o ^ (2 * p) := by
    intro ω Z
    rcases le_total (dist (Z 0 ω) o) 1 with h | h
    · linarith [Real.rpow_le_one dist_nonneg h (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_nonneg (dist_nonneg (x := Z 0 ω) (y := o)) (2 * p)]
    · linarith [Real.rpow_le_rpow_of_exponent_le h (by linarith : (2 : ℝ) ≤ 2 * p)]
  have hsq : ∀ (Z : ℕ → Ω → E), Measurable (Z 0) →
      Integrable (fun ω => dist (Z 0 ω) o ^ (2 * p)) μ →
      Integrable (fun ω => dist (Z 0 ω) o ^ 2) μ := by
    intro Z hZ hZq
    refine ((integrable_const 1).add hZq).mono' ((hZ.dist measurable_const).pow_const
      2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.rpow_two]
    exact h2le ω Z
  have hP2 := hsq X (hXm 0) hPq
  have hQ2 := hsq Y (hYm 0) hQq
  have hpos : ∀ᶠ k in atTop, 0 < n k ∧ 0 < m k :=
    (hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)
  -- the moment inputs
  have hmomX := fun k (h : 0 < n k ∧ 0 < m k) => discreteTransportCost_moment_hyps hXm hYm hXid
    hYid (o := o) (p := p) (by linarith) hPq hQq h.1 h.2
  have hmomY := fun k (h : 0 < n k ∧ 0 < m k) => discreteTransportCost_moment_hyps hYm hXm hYid
    hXid (o := o) (p := p) (by linarith) hQq hPq h.2 h.1
  set Cy := 3 ^ p * (2 ^ p * 3 ^ (2 * p) * (2 * ∫ ω, dist (Y 0 ω) o ^ (2 * p) ∂μ) +
    ∫ ω, dist (X 0 ω) o ^ (2 * p) ∂μ + 1) with hCy
  refine tendsto_mul_variance_remainder₂_of_moment hXm hYm hXY hXid hYid
    measurable_discreteTransportCost discreteTransportCost_congr_dependsOn ha₀m hc₀m hp ha₀p
    hc₀p (Eventually.of_forall fun k => (memLp_two_discreteTransportCost hXm hYm hXid hYid
      hp.le hPq hQq (n k) (m k)).integrable_sq)
    (hpos.mono fun k h => (hmomX k h).1) (hpos.mono fun k h => (hmomX k h).2)
    ?_ (Cy := Cy) (hpos.mono fun k h => ?_)
    (fun ε hε => tendsto_avg_measureReal_remainderIncrX₂_discreteTransportCost hXm hYm hXind
      hYind hXid hYid hP2 hQ2 μH hP hφ₀ hφ₀m hc₀m hπ huniq hgrad hn hm hε) ?_
  · filter_upwards [hpos] with k h i hi
    have := (hmomY k h).1 i hi
    simpa only [discreteTransportCost_comm h.1 h.2] using this
  · have := (hmomY k h).2
    simpa only [discreteTransportCost_comm h.1 h.2] using this
  · intro ε hε
    have h := tendsto_avg_measureReal_remainderIncrX₂_discreteTransportCost hYm hXm hYind hXind
      hYid hXid hQ2 hP2 μH hQ hψ₀ hψ₀m ha₀m hπ' huniq' hgrad' hm hn hε
    refine h.congr' ?_
    filter_upwards [hpos] with k hk
    simp only [remainderIncrY₂_discreteTransportCost hk.1 hk.2]
    rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem remainder₂_indicator_eq {SP SQ : Set E} (φ₀ ψ₀ : E → ℝ) (n m : ℕ)
    {x y : ℕ → E} (hx : ∀ j, x j ∈ interior SP) (hy : ∀ j, y j ∈ interior SQ) :
    remainder₂ discreteTransportCost (fun u => ‖u‖ ^ 2 - 2 * (interior SP).indicator φ₀ u)
      (fun u => ‖u‖ ^ 2 - 2 * (interior SQ).indicator ψ₀ u) n m x y =
    remainder₂ discreteTransportCost (fun u => ‖u‖ ^ 2 - 2 * φ₀ u)
      (fun u => ‖u‖ ^ 2 - 2 * ψ₀ u) n m x y := by
  have h1 : ∑ j ∈ range n, (‖x j‖ ^ 2 - 2 * (interior SP).indicator φ₀ (x j)) =
      ∑ j ∈ range n, (‖x j‖ ^ 2 - 2 * φ₀ (x j)) :=
    sum_congr rfl fun j _ => by rw [Set.indicator_of_mem (hx j)]
  have h2 : ∑ j ∈ range m, (‖y j‖ ^ 2 - 2 * (interior SQ).indicator ψ₀ (y j)) =
      ∑ j ∈ range m, (‖y j‖ ^ 2 - 2 * ψ₀ (y j)) :=
    sum_congr rfl fun j _ => by rw [Set.indicator_of_mem (hy j)]
  simp only [remainder₂, h1, h2]

/-- **Theorem 3.3** (p. 942), **second claim, for `W₂²(Pₙ, Qₘ)` with unbounded supports**: for
independent i.i.d. samples `X₀, X₁, … ~ P` and `Y₀, Y₁, … ~ Q` in a finite-dimensional real
inner product space, with moments of order `2p > 4`, `P` and `Q` satisfying (3) relative to
convex `S_P`, `S_Q`, Brenier potentials `φ₀` (convex on the interior of `S_P`, with
`(Id, ∇φ₀)_# P` the unique optimal plan from `P` to `Q`) and `ψ₀` (convex on the interior of
`S_Q`, with `(Id, ∇ψ₀)_# Q` the unique optimal plan from `Q` to `P`), and sizes
`n_k, m_k → ∞`,
`nm/(n+m) Var (W₂²(Pₙ, Qₘ) − n⁻¹ ∑ a₀(Xⱼ) − m⁻¹ ∑ c₀(Yₗ)) → 0` with `a₀ = ‖·‖² − 2φ₀`,
`c₀ = ‖·‖² − 2ψ₀`. No measurability of `φ₀`, `ψ₀` is assumed. Here `W₂²(Pₙ, Qₘ)` is
`discreteTransportCost`, equal to `quadTransportCost Pₙ Qₘ` by
`discreteTransportCost_eq_quadTransportCost`; `huniq'` is redundant (it follows from `huniq` by
transposition). -/
theorem tendsto_mul_variance_remainder₂_discreteTransportCost_of_brenier
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {φ₀ ψ₀ : E → ℝ} (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hψ₀ : ConvexOn ℝ (interior SQ) ψ₀)
    {π π' : ProbabilityMeasure (E × E)}
    (hπ : IsQuadOptimalPlan π (μ.map (X 0)) (μ.map (Y 0)))
    (huniq : ∀ π'' : Measure (E × E), IsQuadOptimalPlan π'' (μ.map (X 0)) (μ.map (Y 0)) →
      π'' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    (hπ' : IsQuadOptimalPlan π' (μ.map (Y 0)) (μ.map (X 0)))
    (huniq' : ∀ π'' : Measure (E × E), IsQuadOptimalPlan π'' (μ.map (Y 0)) (μ.map (X 0)) →
      π'' = π')
    (hgrad' : ∀ᵐ z ∂(π' : Measure (E × E)), z.2 = gradient ψ₀ z.1)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ discreteTransportCost (fun u => ‖u‖ ^ 2 - 2 * φ₀ u)
        (fun u => ‖u‖ ^ 2 - 2 * ψ₀ u) (n k) (m k) (fun j => X j ω) (fun j => Y j ω); μ])
      atTop (𝓝 0) := by
  have hXind : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hYind : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  have h := tendsto_mul_variance_remainder₂_discreteTransportCost_aux hXm hYm hXY hXid hYid hp
    hPq hQq μH hP hQ (convexOn_indicator_interior hφ₀)
    (measurable_indicator_interior_of_convexOn hφ₀) (convexOn_indicator_interior hψ₀)
    (measurable_indicator_interior_of_convexOn hψ₀) hπ huniq
    (ae_eq_gradient_indicator_interior μH hP hπ.1 hgrad) hπ' huniq'
    (ae_eq_gradient_indicator_interior μH hQ hπ'.1 hgrad') hn hm
  refine h.congr fun k => ?_
  congr 1
  refine variance_congr ?_
  filter_upwards [ae_forall_mem_interior_of_posDensityOnConvex hXm hXid μH hP,
    ae_forall_mem_interior_of_posDensityOnConvex hYm hYid μH hQ] with ω hωX hωY
  exact remainder₂_indicator_eq φ₀ ψ₀ (n k) (m k) hωX hωY

/-- `‖X₀‖² − 2 · 1_{int S_P} φ₀(X₀)` is square integrable for a Brenier potential `φ₀` from the
law of `X₀` to the law of `Y₀`, under moments of order `2p > 4`. -/
private theorem memLp_two_sq_sub_two_mul_indicator
    (hXm0 : Measurable (X 0)) (hYm0 : Measurable (Y 0)) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ) (μH : Measure E)
    [μH.IsAddHaarMeasure] {SP : Set E} (hP : PosDensityOnConvex μH (μ.map (X 0)) SP)
    {φ₀ : E → ℝ} (hφ₀ : ConvexOn ℝ (interior SP) φ₀) {π : Measure (E × E)}
    (hπ : IsCoupling π (μ.map (X 0)) (μ.map (Y 0))) (hgrad : ∀ᵐ z ∂π, z.2 = gradient φ₀ z.1) :
    MemLp (fun ω => ‖X 0 ω‖ ^ 2 - 2 * (interior SP).indicator φ₀ (X 0 ω)) 2 μ := by
  have hdq : Measurable fun u : E => dist u o ^ (2 * p) :=
    (continuous_id.dist continuous_const).measurable.pow_const _
  have hQq' : Integrable (fun u => dist u o ^ (2 * p)) (μ.map (Y 0)) :=
    (integrable_map_measure hdq.aestronglyMeasurable hYm0.aemeasurable).2 hQq
  have hm := measurable_indicator_interior_of_convexOn hφ₀
  exact memLp_two_of_integrable_abs_rpow
    (f := fun ω => ‖X 0 ω‖ ^ 2 - 2 * (interior SP).indicator φ₀ (X 0 ω))
    (((continuous_norm.measurable.pow_const 2).sub (hm.const_mul 2)).comp hXm0) hp.le
    (integrable_abs_sq_sub_two_mul_rpow_of_brenier hXm0 (by linarith) hQq' hPq μH hP
      (convexOn_indicator_interior hφ₀) hm hπ (ae_eq_gradient_indicator_interior μH hP hπ hgrad))

/-- **Theorem 4.1** (p. 944), **second part, variance limit, for `W₂²(Pₙ, Qₘ)` with unbounded
supports**: under the hypotheses of
`tendsto_mul_variance_remainder₂_discreteTransportCost_of_brenier` and
`n_k/(n_k + m_k) → ρ`,
`nm/(n+m) Var W₂²(Pₙ, Qₘ) → (1 − ρ) Var(‖X₀‖² − 2φ₀(X₀)) + ρ Var(‖Y₀‖² − 2ψ₀(Y₀))`, that is,
`(1 − ρ)σ²(P, Q) + ρσ²(Q, P)`. As in the remainder statement, `W₂²(Pₙ, Qₘ)` is
`discreteTransportCost` (see `discreteTransportCost_eq_quadTransportCost`). -/
theorem tendsto_mul_variance_discreteTransportCost_of_brenier
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {φ₀ ψ₀ : E → ℝ} (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hψ₀ : ConvexOn ℝ (interior SQ) ψ₀)
    {π π' : ProbabilityMeasure (E × E)}
    (hπ : IsQuadOptimalPlan π (μ.map (X 0)) (μ.map (Y 0)))
    (huniq : ∀ π'' : Measure (E × E), IsQuadOptimalPlan π'' (μ.map (X 0)) (μ.map (Y 0)) →
      π'' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    (hπ' : IsQuadOptimalPlan π' (μ.map (Y 0)) (μ.map (X 0)))
    (huniq' : ∀ π'' : Measure (E × E), IsQuadOptimalPlan π'' (μ.map (Y 0)) (μ.map (X 0)) →
      π'' = π')
    (hgrad' : ∀ᵐ z ∂(π' : Measure (E × E)), z.2 = gradient ψ₀ z.1)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ)) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => discreteTransportCost (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ])
      atTop (𝓝 ((1 - ρ) * Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ] +
        ρ * Var[fun ω => ‖Y 0 ω‖ ^ 2 - 2 * ψ₀ (Y 0 ω); μ])) := by
  rw [← variance_sq_sub_two_mul_indicator_interior_eq hXm hXid μH hP φ₀,
    ← variance_sq_sub_two_mul_indicator_interior_eq hYm hYid μH hQ ψ₀]
  have hmφ := measurable_indicator_interior_of_convexOn hφ₀
  have hmψ := measurable_indicator_interior_of_convexOn hψ₀
  exact tendsto_mul_variance₂_of_remainder
    (a₀ := fun u => ‖u‖ ^ 2 - 2 * (interior SP).indicator φ₀ u)
    (c₀ := fun u => ‖u‖ ^ 2 - 2 * (interior SQ).indicator ψ₀ u) hXm hYm hXY hXid hYid
    ((continuous_norm.measurable.pow_const 2).sub (hmφ.const_mul 2))
    ((continuous_norm.measurable.pow_const 2).sub (hmψ.const_mul 2))
    (memLp_two_sq_sub_two_mul_indicator (hXm 0) (hYm 0) hp hPq hQq μH hP hφ₀ hπ.1 hgrad)
    (memLp_two_sq_sub_two_mul_indicator (hYm 0) (hXm 0) hp hQq hPq μH hQ hψ₀ hπ'.1 hgrad')
    (fun k => memLp_two_discreteTransportCost hXm hYm hXid hYid hp.le hPq hQq (n k) (m k))
    hn hm hρ (tendsto_mul_variance_remainder₂_discreteTransportCost_aux hXm hYm hXY hXid hYid
      hp hPq hQq μH hP hQ (convexOn_indicator_interior hφ₀) hmφ
      (convexOn_indicator_interior hψ₀) hmψ hπ huniq
      (ae_eq_gradient_indicator_interior μH hP hπ.1 hgrad) hπ' huniq'
      (ae_eq_gradient_indicator_interior μH hQ hπ'.1 hgrad') hn hm)

/-- **Theorem 4.1** (p. 944), **second part, CLT, for `W₂²(Pₙ, Qₘ)` with unbounded supports**:
under the hypotheses of `tendsto_mul_variance_discreteTransportCost_of_brenier`,
`√(nm/(n+m)) (W₂²(Pₙ, Qₘ) − E W₂²(Pₙ, Qₘ)) ⇝ N(0, (1 − ρ)σ²(P, Q) + ρσ²(Q, P))`, with
`σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))` and `σ²(Q, P) = Var(‖Y₀‖² − 2ψ₀(Y₀))`; `W₂²(Pₙ, Qₘ)` is
`discreteTransportCost` (see `discreteTransportCost_eq_quadTransportCost`). -/
theorem tendstoInDistribution_discreteTransportCost_of_brenier
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) {o : E} {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ)
    (hQq : Integrable (fun ω => dist (Y 0 ω) o ^ (2 * p)) μ)
    (μH : Measure E) [μH.IsAddHaarMeasure] {SP SQ : Set E}
    (hP : PosDensityOnConvex μH (μ.map (X 0)) SP) (hQ : PosDensityOnConvex μH (μ.map (Y 0)) SQ)
    {φ₀ ψ₀ : E → ℝ} (hφ₀ : ConvexOn ℝ (interior SP) φ₀) (hψ₀ : ConvexOn ℝ (interior SQ) ψ₀)
    {π π' : ProbabilityMeasure (E × E)}
    (hπ : IsQuadOptimalPlan π (μ.map (X 0)) (μ.map (Y 0)))
    (huniq : ∀ π'' : Measure (E × E), IsQuadOptimalPlan π'' (μ.map (X 0)) (μ.map (Y 0)) →
      π'' = π)
    (hgrad : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = gradient φ₀ z.1)
    (hπ' : IsQuadOptimalPlan π' (μ.map (Y 0)) (μ.map (X 0)))
    (huniq' : ∀ π'' : Measure (E × E), IsQuadOptimalPlan π'' (μ.map (Y 0)) (μ.map (X 0)) →
      π'' = π')
    (hgrad' : ∀ᵐ z ∂(π' : Measure (E × E)), z.2 = gradient ψ₀ z.1)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ((1 - ρ) * Var[fun ω => ‖X 0 ω‖ ^ 2 - 2 * φ₀ (X 0 ω); μ] +
      ρ * Var[fun ω => ‖Y 0 ω‖ ^ 2 - 2 * ψ₀ (Y 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
      (discreteTransportCost (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
        ∫ ω', discreteTransportCost (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ))
      atTop Z (fun _ => μ) P' := by
  rw [← variance_sq_sub_two_mul_indicator_interior_eq hXm hXid μH hP φ₀,
    ← variance_sq_sub_two_mul_indicator_interior_eq hYm hYid μH hQ ψ₀] at hZ
  have hmφ := measurable_indicator_interior_of_convexOn hφ₀
  have hmψ := measurable_indicator_interior_of_convexOn hψ₀
  exact tendstoInDistribution_two_sample_of_remainder
    (a₀ := fun u => ‖u‖ ^ 2 - 2 * (interior SP).indicator φ₀ u)
    (c₀ := fun u => ‖u‖ ^ 2 - 2 * (interior SQ).indicator ψ₀ u) hXm hYm hXY hXid hYid
    ((continuous_norm.measurable.pow_const 2).sub (hmφ.const_mul 2))
    ((continuous_norm.measurable.pow_const 2).sub (hmψ.const_mul 2))
    (memLp_two_sq_sub_two_mul_indicator (hXm 0) (hYm 0) hp hPq hQq μH hP hφ₀ hπ.1 hgrad)
    (memLp_two_sq_sub_two_mul_indicator (hYm 0) (hXm 0) hp hQq hPq μH hQ hψ₀ hπ'.1 hgrad')
    (fun k => memLp_two_discreteTransportCost hXm hYm hXid hYid hp.le hPq hQq (n k) (m k))
    hn hm hρ (tendsto_mul_variance_remainder₂_discreteTransportCost_aux hXm hYm hXY hXid hYid
      hp hPq hQq μH hP hQ (convexOn_indicator_interior hφ₀) hmφ
      (convexOn_indicator_interior hψ₀) hmψ hπ huniq
      (ae_eq_gradient_indicator_interior μH hP hπ.1 hgrad) hπ' huniq'
      (ae_eq_gradient_indicator_interior μH hQ hπ'.1 hgrad') hn hm) hZ

end Main

/-! ### Non-vacuity: a Gaussian sample and a translated Gaussian sample -/

section ShiftExample

/-- The Gaussian law `N(a, 1)` satisfies condition (3) on the whole line. -/
private theorem posDensityOnConvex_gaussianReal_mean (a : ℝ) :
    PosDensityOnConvex (volume : Measure ℝ) (gaussianReal a 1) Set.univ :=
  ⟨convex_univ, by simp, ⟨gaussianPDF a 1, measurable_gaussianPDF a 1,
    gaussianReal_of_var_ne_zero a one_ne_zero, fun x _ => gaussianPDF_pos a one_ne_zero x⟩⟩

/-- **Non-vacuity of the two-sample CLT**: let `ω` have i.i.d. `N(1, 1)` coordinates, let
`Xⱼ = ω_{2j} ~ P = N(1, 1)` and `Yₗ = ω_{2l+1} + v ~ Q = N(1 + v, 1)` (independent samples), and
let `n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`. The Brenier potentials are
`φ₀(x) = x²/2 + v x` (optimal map `x ↦ x + v`) and `ψ₀(y) = y²/2 − v y` (optimal map
`y ↦ y − v`), and `tendstoInDistribution_discreteTransportCost_of_brenier` gives
`√(nm/(n+m)) (W₂²(Pₙ, Qₘ) − E W₂²(Pₙ, Qₘ)) ⇝ N(0, 4v²)`: here
`σ²(P, Q) = Var(−2v X₀) = 4v²` and `σ²(Q, P) = Var(2v Y₀) = 4v²`. -/
theorem tendstoInDistribution_discreteTransportCost_shift_gaussian (v : ℝ) {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) {ρ : ℝ}
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (4 * v ^ 2).toNNReal) P') :
    TendstoInDistribution (fun k (ω : ℕ → ℝ) => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
      (discreteTransportCost (n k) (m k) (fun j => ω (2 * j)) (fun l => ω (2 * l + 1) + v) -
        ∫ ω', discreteTransportCost (n k) (m k) (fun j => ω' (2 * j))
          (fun l => ω' (2 * l + 1) + v) ∂iidGaussianLaw)) atTop Z (fun _ => iidGaussianLaw)
      P' := by
  obtain ⟨hUm, hU, hUid, hmap⟩ := iidGaussianLaw_hyps
  obtain ⟨-, -, hvar⟩ := iidGaussianLaw_moments
  set P := gaussianReal 1 1 with hP
  have hmv : ∀ c : ℝ, Measurable fun x : ℝ => x + c := fun c => by fun_prop
  have hXm : ∀ j, Measurable fun ω : ℕ → ℝ => ω (2 * j) := fun j => hUm _
  have hYm : ∀ l, Measurable fun ω : ℕ → ℝ => ω (2 * l + 1) + v := fun l => (hUm _).add_const v
  have hXid : ∀ j, IdentDistrib (fun ω : ℕ → ℝ => ω (2 * j)) (fun ω => ω (2 * 0))
      iidGaussianLaw iidGaussianLaw := fun j => (hUid (2 * j)).trans (hUid (2 * 0)).symm
  have hYid : ∀ l, IdentDistrib (fun ω : ℕ → ℝ => ω (2 * l + 1) + v)
      (fun ω => ω (2 * 0 + 1) + v) iidGaussianLaw iidGaussianLaw := fun l =>
    ((hUid (2 * l + 1)).trans (hUid (2 * 0 + 1)).symm).comp (hmv v)
  have hXY : iIndepFun (Sum.elim (fun j (ω : ℕ → ℝ) => ω (2 * j))
      (fun l (ω : ℕ → ℝ) => ω (2 * l + 1) + v)) iidGaussianLaw := by
    let e : ℕ ⊕ ℕ → ℕ := Sum.elim (fun j => 2 * j) (fun k => 2 * k + 1)
    have he : Function.Injective e := by
      rintro (a | a) (b | b) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      · rw [show a = b by omega]
      · omega
      · omega
      · rw [show a = b by omega]
    have h1 := (hU.precomp he).comp
      (fun s => Sum.elim (fun _ => fun x : ℝ => x) (fun _ => fun x : ℝ => x + v) s)
      (fun s => by rcases s with s | s
                   · exact measurable_id
                   · exact hmv v)
    convert h1 using 1
    funext s
    rcases s with s | s <;> rfl
  have hlaw1 : iidGaussianLaw.map (fun ω : ℕ → ℝ => ω 1) = P := by
    rw [(hUid 1).map_eq, hmap]
  have hlawX : iidGaussianLaw.map (fun ω : ℕ → ℝ => ω (2 * 0)) = P := hmap
  have hlawY : iidGaussianLaw.map (fun ω : ℕ → ℝ => ω (2 * 0 + 1) + v) =
      P.map fun x => x + v := by
    rw [← hlaw1, Measure.map_map (hmv v) (hUm 1)]
    rfl
  -- moments and the laws
  have hP2 : Integrable (fun x : ℝ => x ^ 2) P :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 (memLp_id_gaussianReal 2)
  have hP1 : Integrable id P :=
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hP2).integrable one_le_two
  have hQe : P.map (fun x => x + v) = gaussianReal (1 + v) 1 := by
    rw [hP, gaussianReal_map_add_const]
  have : IsProbabilityMeasure (P.map fun x => x + v) := by rw [hQe]; infer_instance
  have hQ2 : Integrable (fun x : ℝ => x ^ 2) (P.map fun x => x + v) := by
    rw [hQe]
    exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 (memLp_id_gaussianReal 2)
  have hQ1 : Integrable id (P.map fun x => x + v) :=
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hQ2).integrable one_le_two
  have hback : (P.map fun x => x + v).map (fun x => x + -v) = P := by
    have e : ((fun x : ℝ => x + -v) ∘ fun x => x + v) = id := by
      funext x
      simp
    rw [Measure.map_map (hmv _) (hmv _), e, Measure.map_id]
  have hQq : Integrable (fun ω : ℕ → ℝ => dist (ω (2 * 0 + 1) + v) 0 ^ (2 * 3 : ℝ))
      iidGaussianLaw := by
    have hd : Measurable fun y : ℝ => dist y 0 ^ (2 * 3 : ℝ) :=
      (measurable_id.dist measurable_const).pow_const _
    refine (integrable_map_measure hd.aestronglyMeasurable (hYm 0).aemeasurable).1 ?_
    rw [hlawY, hQe]
    exact integrable_dist_rpow_six_gaussianReal _
  -- the optimal plans
  have hopt := isQuadOptimalPlan_shiftPlan P hP1 0 v
  rw [map_add_zero] at hopt
  have hplan : ((shiftPlan P 0 v : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) =
      P.map fun x => (x, x + v) := by
    simp [shiftPlan]
  have hopt' := isQuadOptimalPlan_shiftPlan (P.map fun x => x + v) hQ1 0 (-v)
  rw [map_add_zero, hback] at hopt'
  have hplan' : ((shiftPlan (P.map fun x => x + v) 0 (-v) : ProbabilityMeasure (ℝ × ℝ)) :
      Measure (ℝ × ℝ)) = (P.map fun x => x + v).map fun x => (x, x + -v) := by
    simp [shiftPlan]
  -- the variances
  have hinner : ∀ w y : ℝ, ⟪w, y⟫ = w * y := fun w y => by simp [mul_comm]
  have ha₀ : ∀ y : ℝ, ‖y‖ ^ 2 - 2 * (‖y‖ ^ 2 / 2 + ⟪v, y⟫) = -2 * v * y := fun y => by
    rw [hinner]; ring
  have hc₀ : ∀ y : ℝ, ‖y‖ ^ 2 - 2 * (‖y‖ ^ 2 / 2 + ⟪-v, y⟫) = 2 * v * y := fun y => by
    rw [hinner]; ring
  have hVX : Var[fun ω : ℕ → ℝ => ‖ω (2 * 0)‖ ^ 2 - 2 * (‖ω (2 * 0)‖ ^ 2 / 2 + ⟪v, ω (2 * 0)⟫);
      iidGaussianLaw] = 4 * v ^ 2 := by
    simp_rw [ha₀]
    rw [variance_const_mul]
    rw [show (fun ω : ℕ → ℝ => ω (2 * 0)) = fun ω => ω 0 from rfl, hvar]
    ring
  have hVY : Var[fun ω : ℕ → ℝ => ‖ω (2 * 0 + 1) + v‖ ^ 2 -
      2 * (‖ω (2 * 0 + 1) + v‖ ^ 2 / 2 + ⟪-v, ω (2 * 0 + 1) + v⟫); iidGaussianLaw] =
      4 * v ^ 2 := by
    simp_rw [hc₀]
    have e : (fun ω : ℕ → ℝ => 2 * v * (ω (2 * 0 + 1) + v)) =
        fun ω => 2 * v * ω 1 + 2 * v * v := by
      funext ω
      ring
    rw [e, variance_add_const ((hUm 1).const_mul _).aestronglyMeasurable, variance_const_mul,
      (hUid 1).variance_eq, hvar]
    ring
  have hZ' : HasLaw Z (gaussianReal 0 ((1 - ρ) * Var[fun ω : ℕ → ℝ => ‖ω (2 * 0)‖ ^ 2 -
      2 * (‖ω (2 * 0)‖ ^ 2 / 2 + ⟪v, ω (2 * 0)⟫); iidGaussianLaw] +
      ρ * Var[fun ω : ℕ → ℝ => ‖ω (2 * 0 + 1) + v‖ ^ 2 -
        2 * (‖ω (2 * 0 + 1) + v‖ ^ 2 / 2 + ⟪-v, ω (2 * 0 + 1) + v⟫);
          iidGaussianLaw]).toNNReal) P' := by
    rw [hVX, hVY, show (1 - ρ) * (4 * v ^ 2) + ρ * (4 * v ^ 2) = 4 * v ^ 2 by ring]
    exact hZ
  have hgr : ∀ w : ℝ, gradient (fun x : ℝ => ‖x‖ ^ 2 / 2 + ⟪w, x⟫) =
      fun x => x + w := fun w => funext fun x => gradient_halfSqNorm_add_inner w x
  refine tendstoInDistribution_discreteTransportCost_of_brenier
    (X := fun j (ω : ℕ → ℝ) => ω (2 * j)) (Y := fun l (ω : ℕ → ℝ) => ω (2 * l + 1) + v)
    (o := 0) (p := 3) (φ₀ := fun x : ℝ => ‖x‖ ^ 2 / 2 + ⟪v, x⟫)
    (ψ₀ := fun x : ℝ => ‖x‖ ^ 2 / 2 + ⟪-v, x⟫) (π := shiftPlan P 0 v)
    (π' := shiftPlan (P.map fun x => x + v) 0 (-v))
    hXm hYm hXY hXid hYid (by norm_num) iidGaussianLaw_sixth_moment hQq volume
    (by rw [hlawX]; exact posDensityOnConvex_gaussianReal_mean 1)
    (by rw [hlawY, hQe]; exact posDensityOnConvex_gaussianReal_mean _)
    ((convexOn_halfSqNorm _ convex_univ.interior).add
      ((innerSL ℝ v).toLinearMap.convexOn convex_univ.interior))
    ((convexOn_halfSqNorm _ convex_univ.interior).add
      ((innerSL ℝ (-v)).toLinearMap.convexOn convex_univ.interior))
    (by rw [hlawX, hlawY]; exact hopt) ?_ ?_ (by rw [hlawX, hlawY]; exact hopt') ?_ ?_ hn hm hρ
    hZ'
  · intro π'' h
    rw [hlawX, hlawY] at h
    rw [eq_map_add_of_isQuadOptimalPlan hP2 v h, hplan]
  · rw [hplan, hgr]
    have hm2 : Measurable fun x : ℝ => (x, x + v) := measurable_id.prodMk (hmv v)
    rw [ae_map_iff hm2.aemeasurable (measurableSet_eq_fun measurable_snd
      (measurable_fst.add_const v))]
    exact Eventually.of_forall fun x => rfl
  · intro π'' h
    rw [hlawX, hlawY] at h
    have h' : IsQuadOptimalPlan π'' (P.map fun x => x + v)
        ((P.map fun x => x + v).map fun x => x + -v) := by
      rw [hback]
      exact h
    rw [eq_map_add_of_isQuadOptimalPlan hQ2 (-v) h', hplan']
  · rw [hplan', hgr]
    have hm2 : Measurable fun x : ℝ => (x, x + -v) := measurable_id.prodMk (hmv (-v))
    rw [ae_map_iff hm2.aemeasurable (measurableSet_eq_fun measurable_snd
      (measurable_fst.add_const (-v)))]
    exact Eventually.of_forall fun x => rfl

end ShiftExample

end EmpiricalProcess.DelBarrioLoubes
