/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesPrimal

/-!
# del Barrio and Loubes (2019), Theorem 3.3, first claim: the two-sample variance bound

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 3.3 (p. 942), first claim: if `P` and `Q` have densities and finite fourth moments,
`X₁, …, Xₙ` are i.i.d. `P`, `Y₁, …, Y_m` are i.i.d. `Q`, independent of the `Xᵢ`, then
`Var W₂²(Pₙ, Q_m) ≤ C(P, Q)/n + C(Q, P)/m`, with `C` as in Theorem 3.1. This file proves it in
a second-countable pseudometric space, without densities.

## The discrete transport cost

A *coupling matrix* of size `n × m` (`IsCouplingMatrix`) is `M : ℕ → ℕ → ℝ` with `M i j ≥ 0`,
row sums `∑_{j<m} M i j = 1/n` (`i < n`) and column sums `∑_{i<n} M i j = 1/m` (`j < m`);
its cost is `matrixCost n m M x y = ∑_{i<n} ∑_{j<m} M i j d(xᵢ, yⱼ)²`, and
`discreteTransportCost n m x y` is the infimum of the cost over coupling matrices, i.e. the
quadratic transportation cost `W₂²(Pₙ, Q_m)` between the empirical measures of
`x₀, …, x_{n-1}` and `y₀, …, y_{m-1}` (a coupling of two empirical measures is such a matrix;
atoms with multiplicity are split, as in the paper's `π_{i,j}`, p. 942; the identification is
`discreteTransportCost_eq_quadTransportCost` in
`EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleUnbounded`). It is symmetric under
transposition (`discreteTransportCost_comm`).

## Main declarations

* `isTransportPlan_matrixPlan`, `planCost_matrixPlan` — a coupling matrix defines a transport
  plan for the empirical measure `Q_m` (`seqEmpiricalMeasure m y`) with the same cost; so the
  primal sandwich of Theorem 3.1 applies to the `x`-coordinates (pp. 942–943).
* `sum_sq_max_update_left_le`, `sum_sq_max_update_right_le` — the deterministic bounds for
  replacing the `x`- and the `y`-coordinates.
* `variance_discreteTransportCost_le` — **Theorem 3.3, first claim**.

## Deviations

* `ℝᵈ` is replaced by a second-countable pseudometric space with base point `o`; no densities
  are assumed (near-optimal coupling matrices are used instead of optimal ones).
* The sample is one independent sequence `W₀, W₁, …` with `Wᵢ ~ P` (`i < n`) and
  `W_{n+j} ~ Q` (`j < m`), the coordinates `W_{n+m+k}`, `k < n + m`, being the independent
  copies used in the Efron–Stein inequality (same laws as `W_k`).
* The paper bounds the cross term `E[(∑ dᵢ⁴)^{1/2} (∫ ‖y‖⁴ dQ_m)^{1/2}]` by exchangeability and
  independence; here it is bounded by the Cauchy–Schwarz inequality
  `E[√A √B] ≤ (E A)^{1/2} (E B)^{1/2}` (`integral_sqrt_mul_sqrt_le`), with the same constant.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

section Cost

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- A coupling matrix of size `n × m`: nonnegative entries, row sums `1/n` and column sums
`1/m`. Entries outside `[0, n) × [0, m)` are irrelevant except for nonnegativity. -/
structure IsCouplingMatrix (n m : ℕ) (M : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  row : ∀ i < n, ∑ j ∈ range m, M i j = (n : ℝ)⁻¹
  col : ∀ j < m, ∑ i ∈ range n, M i j = (m : ℝ)⁻¹

/-- The cost `∑_{i<n} ∑_{j<m} M i j d(xᵢ, yⱼ)²` of a coupling matrix. -/
noncomputable def matrixCost (n m : ℕ) (M : ℕ → ℕ → ℝ) (x y : ℕ → E) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range m, M i j * dist (x i) (y j) ^ 2

/-- The quadratic transport cost `W₂²(Pₙ, Q_m)` between the empirical measures of
`x₀, …, x_{n-1}` and `y₀, …, y_{m-1}`: the infimum of `matrixCost` over coupling matrices
(identified with `quadTransportCost` for `n, m ≥ 1` by `discreteTransportCost_eq_quadTransportCost`
in `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleUnbounded`). -/
noncomputable def discreteTransportCost (n m : ℕ) (x y : ℕ → E) : ℝ :=
  ⨅ M : {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M}, matrixCost n m M.1 x y

omit [MeasurableSpace E] in
theorem matrixCost_nonneg {n m : ℕ} {M : ℕ → ℕ → ℝ} (hM : IsCouplingMatrix n m M)
    (x y : ℕ → E) : 0 ≤ matrixCost n m M x y :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hM.nonneg i j) (sq_nonneg _)

omit [MeasurableSpace E] in
theorem bddBelow_matrixCost (n m : ℕ) (x y : ℕ → E) :
    BddBelow (Set.range fun M : {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M} =>
      matrixCost n m M.1 x y) :=
  ⟨0, by rintro _ ⟨M, rfl⟩; exact matrixCost_nonneg M.2 _ _⟩

omit [MeasurableSpace E] in
theorem discreteTransportCost_nonneg (n m : ℕ) (x y : ℕ → E) :
    0 ≤ discreteTransportCost n m x y := by
  rcases isEmpty_or_nonempty {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M} with h | h
  · simp [discreteTransportCost]
  · exact le_ciInf fun M => matrixCost_nonneg M.2 _ _

omit [MeasurableSpace E] in
theorem discreteTransportCost_le_matrixCost {n m : ℕ} {M : ℕ → ℕ → ℝ}
    (hM : IsCouplingMatrix n m M) (x y : ℕ → E) :
    discreteTransportCost n m x y ≤ matrixCost n m M x y :=
  ciInf_le (bddBelow_matrixCost n m x y) ⟨M, hM⟩

/-- The independent coupling `M i j = 1/(nm)`. -/
theorem isCouplingMatrix_const {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsCouplingMatrix n m (fun _ _ => (n : ℝ)⁻¹ * (m : ℝ)⁻¹) where
  nonneg _ _ := by positivity
  row _ _ := by
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
  col _ _ := by
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp

theorem isCouplingMatrix_transpose {n m : ℕ} {M : ℕ → ℕ → ℝ} (hM : IsCouplingMatrix n m M) :
    IsCouplingMatrix m n (fun j i => M i j) where
  nonneg j i := hM.nonneg i j
  row j hj := hM.col j hj
  col i hi := hM.row i hi

omit [MeasurableSpace E] in
theorem matrixCost_transpose (n m : ℕ) (M : ℕ → ℕ → ℝ) (x y : ℕ → E) :
    matrixCost m n (fun j i => M i j) y x = matrixCost n m M x y := by
  simp only [matrixCost]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [dist_comm]

omit [MeasurableSpace E] in
theorem discreteTransportCost_le_comm (n m : ℕ) (x y : ℕ → E)
    [Nonempty {M : ℕ → ℕ → ℝ // IsCouplingMatrix m n M}] :
    discreteTransportCost n m x y ≤ discreteTransportCost m n y x := by
  refine le_ciInf fun M => ?_
  have := discreteTransportCost_le_matrixCost (isCouplingMatrix_transpose M.2) x y
  simpa [matrixCost_transpose] using this

omit [MeasurableSpace E] in
/-- Symmetry: `W₂²(Pₙ, Q_m) = W₂²(Q_m, Pₙ)`. -/
theorem discreteTransportCost_comm {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (x y : ℕ → E) :
    discreteTransportCost n m x y = discreteTransportCost m n y x := by
  have : Nonempty {M : ℕ → ℕ → ℝ // IsCouplingMatrix m n M} :=
    ⟨⟨_, isCouplingMatrix_const hm hn⟩⟩
  have : Nonempty {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M} :=
    ⟨⟨_, isCouplingMatrix_const hn hm⟩⟩
  exact le_antisymm (discreteTransportCost_le_comm n m x y)
    (discreteTransportCost_le_comm m n y x)

/-- The empirical measure `m⁻¹ ∑_{j<m} δ_{yⱼ}`. -/
noncomputable def seqEmpiricalMeasure (m : ℕ) (y : ℕ → E) : Measure E :=
  ∑ j ∈ range m, (m : ℝ≥0∞)⁻¹ • Measure.dirac (y j)

/-- The transport plan of a coupling matrix: `πᵢ = ∑_{j<m} M i j δ_{yⱼ}`. -/
noncomputable def matrixPlan (m : ℕ) (M : ℕ → ℕ → ℝ) (y : ℕ → E) : ℕ → Measure E :=
  fun i => ∑ j ∈ range m, ENNReal.ofReal (M i j) • Measure.dirac (y j)

omit [PseudoMetricSpace E] in
theorem isProbabilityMeasure_seqEmpiricalMeasure {m : ℕ} (hm : 0 < m) (y : ℕ → E) :
    IsProbabilityMeasure (seqEmpiricalMeasure m y) := by
  constructor
  simp only [seqEmpiricalMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, sum_const, card_range, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top m)

omit [PseudoMetricSpace E] in
theorem isTransportPlan_matrixPlan {n m : ℕ} {M : ℕ → ℕ → ℝ} (hM : IsCouplingMatrix n m M)
    (hn : 0 < n) (y : ℕ → E) :
    IsTransportPlan (seqEmpiricalMeasure m y) n (matrixPlan m M y) where
  mass i hi := by
    simp only [matrixPlan, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hM.nonneg i j, hM.row i hi,
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  sum := by
    simp only [matrixPlan, seqEmpiricalMeasure]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hM.nonneg i j,
      hM.col j (mem_range.1 hj), ENNReal.ofReal_inv_of_pos (by
        have := mem_range.1 hj
        exact_mod_cast (by omega : 0 < m)), ENNReal.ofReal_natCast]

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
theorem integrable_seqEmpiricalMeasure {m : ℕ} (y : ℕ → E) {g : E → ℝ} (hg : Continuous g) :
    Integrable g (seqEmpiricalMeasure m y) := by
  refine (integrable_finsetSum_measure).2 fun j hj => ?_
  have : m ≠ 0 := by have := mem_range.1 hj; omega
  exact (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure
    (ENNReal.inv_ne_top.2 (by exact_mod_cast this))

omit [SecondCountableTopology E] in
theorem integral_seqEmpiricalMeasure {m : ℕ} (y : ℕ → E) {g : E → ℝ} (hg : Continuous g) :
    ∫ v, g v ∂(seqEmpiricalMeasure m y) = (m : ℝ)⁻¹ * ∑ j ∈ range m, g (y j) := by
  rw [seqEmpiricalMeasure, integral_finsetSum_measure fun j hj =>
    (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure
      (ENNReal.inv_ne_top.2 (by have := mem_range.1 hj; exact_mod_cast (by omega : m ≠ 0))),
    mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hg.stronglyMeasurable, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

omit [SecondCountableTopology E] in
theorem planCost_matrixPlan {n m : ℕ} {M : ℕ → ℕ → ℝ} (hM : IsCouplingMatrix n m M)
    (x y : ℕ → E) : planCost (matrixPlan m M y) n x = matrixCost n m M x y := by
  refine sum_congr rfl fun i _ => ?_
  have hg : Continuous fun v => dist (x i) v ^ 2 := by fun_prop
  rw [matrixPlan, integral_finsetSum_measure fun j _ =>
    (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure (by simp)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hg.stronglyMeasurable, smul_eq_mul,
    ENNReal.toReal_ofReal (hM.nonneg i j)]

omit [SecondCountableTopology E] in
/-- **Deterministic bound for the first sample** (proof of Theorem 3.3, pp. 942–943):
`∑_{i<n} (W₂²(Pₙ with xᵢ ↦ zᵢ, Q_m) − W₂²(Pₙ, Q_m))²₊ ≤ transportBoundAt Q_m o n x z`. -/
theorem sum_sq_max_update_left_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (o : E)
    (x y z : ℕ → E) :
    ∑ i ∈ range n, max (discreteTransportCost n m (Function.update x i (z i)) y -
      discreteTransportCost n m x y) 0 ^ 2 ≤
      transportBoundAt (seqEmpiricalMeasure m y) o n x z := by
  have := isProbabilityMeasure_seqEmpiricalMeasure hm y
  have : Nonempty {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M} :=
    ⟨⟨_, isCouplingMatrix_const hn hm⟩⟩
  refine sum_sq_max_update_sub_le_of (F := fun x => discreteTransportCost n m x y)
    (integrable_seqEmpiricalMeasure y (by fun_prop)) (fun x ε hε => ?_) x z
  obtain ⟨⟨M, hM⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
    (discreteTransportCost n m x y) hε)
  refine ⟨matrixPlan m M y, isTransportPlan_matrixPlan hM hn y, ?_, fun x' => ?_⟩
  · rw [planCost_matrixPlan hM]
    exact hlt
  · rw [planCost_matrixPlan hM]
    exact discreteTransportCost_le_matrixCost hM x' y

omit [SecondCountableTopology E] in
/-- **Deterministic bound for the second sample**:
`∑_{j<m} (W₂²(Pₙ, Q_m with yⱼ ↦ wⱼ) − W₂²(Pₙ, Q_m))²₊ ≤ transportBoundAt Pₙ o m y w`. -/
theorem sum_sq_max_update_right_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (o : E)
    (x y w : ℕ → E) :
    ∑ j ∈ range m, max (discreteTransportCost n m x (Function.update y j (w j)) -
      discreteTransportCost n m x y) 0 ^ 2 ≤
      transportBoundAt (seqEmpiricalMeasure n x) o m y w := by
  simp_rw [discreteTransportCost_comm hn hm]
  exact sum_sq_max_update_left_le hm hn o y x w

omit [OpensMeasurableSpace E] [SecondCountableTopology E] [MeasurableSpace E] in
/-- The cost of the independent coupling bounds `W₂²(Pₙ, Q_m)`. -/
theorem discreteTransportCost_le_const {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (x y : ℕ → E) :
    discreteTransportCost n m x y ≤
      ∑ i ∈ range n, ∑ j ∈ range m, (n : ℝ)⁻¹ * (m : ℝ)⁻¹ * dist (x i) (y j) ^ 2 :=
  discreteTransportCost_le_matrixCost (isCouplingMatrix_const hn hm) x y

omit [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] in
theorem continuous_matrixCost (n m : ℕ) (M : ℕ → ℕ → ℝ) :
    Continuous fun w : ℕ → E => matrixCost n m M w (fun j => w (n + j)) := by
  simp only [matrixCost]
  refine continuous_finsetSum (range n) (f := fun i (w : ℕ → E) =>
    ∑ j ∈ range m, M i j * dist (w i) (w (n + j)) ^ 2) fun i _ => ?_
  refine continuous_finsetSum (range m) (f := fun j (w : ℕ → E) =>
    M i j * dist (w i) (w (n + j)) ^ 2) fun j _ => ?_
  have h1 : Continuous fun w : ℕ → E => w i := continuous_apply i
  have h2 : Continuous fun w : ℕ → E => w (n + j) := continuous_apply (n + j)
  exact continuous_const.mul ((h1.dist h2).pow 2)

/-- The two-sample cost as a function of the pooled sample `w`, with `x = (w₀, …, w_{n-1})`
and `y = (wₙ, …, w_{n+m-1})`, is upper semicontinuous, hence measurable. -/
theorem measurable_discreteTransportCost (n m : ℕ) :
    Measurable fun w : ℕ → E => discreteTransportCost n m w (fun j => w (n + j)) := by
  rcases isEmpty_or_nonempty {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M} with h | h
  · have : (fun w : ℕ → E => discreteTransportCost n m w (fun j => w (n + j))) =
        fun _ => 0 := by
      funext w
      simp [discreteTransportCost]
    rw [this]
    exact measurable_const
  · refine measurable_of_Iio fun c => ?_
    have : (fun w : ℕ → E => discreteTransportCost n m w (fun j => w (n + j))) ⁻¹'
        Set.Iio c = ⋃ M : {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M},
          {w | matrixCost n m M.1 w (fun j => w (n + j)) < c} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ciInf_lt_iff (bddBelow_matrixCost n m _ _)
    rw [this]
    have ho : ∀ M : {M : ℕ → ℕ → ℝ // IsCouplingMatrix n m M},
        IsOpen {w : ℕ → E | matrixCost n m M.1 w (fun j => w (n + j)) < c} := fun M =>
      isOpen_lt (continuous_matrixCost n m M.1) continuous_const
    exact (isOpen_iUnion ho).measurableSet

omit [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] in
theorem discreteTransportCost_dependsOn (n m : ℕ) :
    DependsOn (fun w : ℕ → E => discreteTransportCost n m w (fun j => w (n + j)))
      (range (n + m) : Set ℕ) := by
  intro w w' h
  simp only [discreteTransportCost, matrixCost]
  congr 1
  funext M
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := mem_range.1 hi
  have hj' := mem_range.1 hj
  rw [h i (by simp; omega), h (n + j) (by simp; omega)]

end Cost

/-! ### Cauchy–Schwarz for square roots -/

section CS

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- `E[√A √B] ≤ (E A)^{1/2} (E B)^{1/2}` for nonnegative integrable `A`, `B`. -/
theorem integral_sqrt_mul_sqrt_le {A B : α → ℝ} (hA : Integrable A ν) (hB : Integrable B ν)
    (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x) :
    ∫ x, Real.sqrt (A x) * Real.sqrt (B x) ∂ν ≤
      Real.sqrt (∫ x, A x ∂ν) * Real.sqrt (∫ x, B x ∂ν) := by
  have hmA : MemLp (fun x => Real.sqrt (A x)) (ENNReal.ofReal 2) ν := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    refine (memLp_two_iff_integrable_sq
      (hA.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable).2 ?_
    exact hA.congr (Eventually.of_forall fun x => (Real.sq_sqrt (hA0 x)).symm)
  have hmB : MemLp (fun x => Real.sqrt (B x)) (ENNReal.ofReal 2) ν := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    refine (memLp_two_iff_integrable_sq
      (hB.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable).2 ?_
    exact hB.congr (Eventually.of_forall fun x => (Real.sq_sqrt (hB0 x)).symm)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg (A x))
    (Eventually.of_forall fun x => Real.sqrt_nonneg (B x)) hmA hmB
  have eA : ∀ x, Real.sqrt (A x) ^ (2 : ℝ) = A x := fun x => by
    rw [Real.rpow_two, Real.sq_sqrt (hA0 x)]
  have eB : ∀ x, Real.sqrt (B x) ^ (2 : ℝ) = B x := fun x => by
    rw [Real.rpow_two, Real.sq_sqrt (hB0 x)]
  simp only [eA, eB] at h
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h

/-- `√A √B` is integrable for nonnegative integrable `A`, `B`. -/
theorem integrable_sqrt_mul_sqrt {A B : α → ℝ} (hA : Integrable A ν) (hB : Integrable B ν)
    (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x) :
    Integrable (fun x => Real.sqrt (A x) * Real.sqrt (B x)) ν := by
  refine ((hA.add hB).div_const 2).mono'
    (hA.aestronglyMeasurable.aemeasurable.sqrt.mul
      hB.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [Real.sq_sqrt (hA0 x), Real.sq_sqrt (hB0 x),
    sq_nonneg (Real.sqrt (A x) - Real.sqrt (B x))]

end CS

/-! ### Theorem 3.3, first claim -/

section Probability

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Ω → E}

omit [OpensMeasurableSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] [PseudoMetricSpace E] in
theorem integrable_comp_of_map_eq (hWm : ∀ k, Measurable (W k)) {k : ℕ} {R : Measure E}
    (hk : μ.map (W k) = R) {g : E → ℝ} (hg : Measurable g) (hint : Integrable g R) :
    Integrable (fun ω => g (W k ω)) μ := by
  rw [← hk] at hint
  exact (integrable_map_measure hg.aestronglyMeasurable (hWm k).aemeasurable).1 hint

omit [OpensMeasurableSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] [PseudoMetricSpace E] in
theorem integral_comp_of_map_eq (hWm : ∀ k, Measurable (W k)) {k : ℕ} {R : Measure E}
    (hk : μ.map (W k) = R) {g : E → ℝ} (hg : Measurable g) :
    ∫ ω, g (W k ω) ∂μ = ∫ y, g y ∂R := by
  rw [← hk, integral_map (hWm k).aemeasurable hg.aestronglyMeasurable]

omit [OpensMeasurableSpace E] [SecondCountableTopology E] [PseudoMetricSpace E] in
theorem integral_pair_of_map_eq (hWm : ∀ k, Measurable (W k)) (hW : iIndepFun W μ)
    {j k : ℕ} (hjk : j ≠ k) {R : Measure E} (hj : μ.map (W j) = R) (hk : μ.map (W k) = R)
    {h : E × E → ℝ} (hh : Measurable h) :
    ∫ ω, h (W j ω, W k ω) ∂μ = ∫ p, h p ∂(R.prod R) := by
  have e := integral_map (μ := μ) ((hWm j).prodMk (hWm k)).aemeasurable
    (f := h) hh.aestronglyMeasurable
  rw [← e, (hW.indepFun hjk).map_prod_eq_prod_map_map (hWm j).aemeasurable
    (hWm k).aemeasurable, hj, hk]

omit [IsProbabilityMeasure μ] in
/-- Fourth moments of the coordinates with a law of finite fourth moment. -/
theorem integrable_dist_pow_four_of_map_eq (hWm : ∀ k, Measurable (W k)) {k : ℕ}
    {R : Measure E} (hk : μ.map (W k) = R) {o : E} (hR4 : Integrable (fun y => dist y o ^ 4) R) :
    Integrable (fun ω => dist (W k ω) o ^ 4) μ :=
  integrable_comp_of_map_eq hWm hk ((measurable_id.dist measurable_const).pow_const 4) hR4

omit [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
/-- A nonnegative measurable function bounded by `(d(Wⱼ, o) + d(Wₖ, o))⁴` is integrable when
`Wⱼ` and `Wₖ` have finite fourth moments. -/
theorem integrable_of_le_add_pow_four' {o : E} {j k : ℕ}
    (hj4 : Integrable (fun ω => dist (W j ω) o ^ 4) μ)
    (hk4 : Integrable (fun ω => dist (W k ω) o ^ 4) μ) {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g μ) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgle : ∀ ω, g ω ≤ (dist (W j ω) o + dist (W k ω) o) ^ 4) : Integrable g μ := by
  refine ((hj4.add hk4).const_mul 8).mono' hg (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]
  exact (hgle ω).trans add_pow_four_le

variable {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {o : E}

/-- The hypotheses on the index maps: `a i` (first sample) and `a' i` (its copy) carry law `P`
and are distinct, `b j` (second sample) carries law `Q`. -/
structure IndexLaws (μ : Measure Ω) (W : ℕ → Ω → E) (P Q : Measure E) (n m : ℕ)
    (a a' b : ℕ → ℕ) : Prop where
  ne : ∀ i < n, a' i ≠ a i
  lawA : ∀ i < n, μ.map (W (a i)) = P
  lawA' : ∀ i < n, μ.map (W (a' i)) = P
  lawB : ∀ j < m, μ.map (W (b j)) = Q

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] in
theorem integrable_transportBoundAt (hWm : ∀ k, Measurable (W k))
    (hP4 : Integrable (fun y => dist y o ^ 4) P) (hQ4 : Integrable (fun y => dist y o ^ 4) Q)
    {n m : ℕ} {a a' b : ℕ → ℕ} (hL : IndexLaws μ W P Q n m a a' b) :
    Integrable (fun ω => transportBoundAt (seqEmpiricalMeasure m (fun j => W (b j) ω)) o n
      (fun i => W (a i) ω) (fun i => W (a' i) ω)) μ := by
  have hd : ∀ i j, Measurable fun ω => dist (W i ω) (W j ω) := fun i j =>
    (hWm i).dist (hWm j)
  have ho : ∀ i, Measurable fun ω => dist (W i ω) o := fun i => (hWm i).dist measurable_const
  have hA4 : ∀ i < n, Integrable (fun ω => dist (W (a i) ω) o ^ 4) μ := fun i hi =>
    integrable_dist_pow_four_of_map_eq hWm (hL.lawA i hi) hP4
  have hA'4 : ∀ i < n, Integrable (fun ω => dist (W (a' i) ω) o ^ 4) μ := fun i hi =>
    integrable_dist_pow_four_of_map_eq hWm (hL.lawA' i hi) hP4
  have hB4 : ∀ j < m, Integrable (fun ω => dist (W (b j) ω) o ^ 4) μ := fun j hj =>
    integrable_dist_pow_four_of_map_eq hWm (hL.lawB j hj) hQ4
  have h22 : ∀ i ∈ range n, Integrable (fun ω => dist (W (a' i) ω) (W (a i) ω) ^ 2 *
      (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2) μ := fun i hi =>
    integrable_of_le_add_pow_four' (hA'4 i (mem_range.1 hi)) (hA4 i (mem_range.1 hi))
      (((hd _ _).pow_const 2).mul (((ho _).add (ho _)).pow_const 2)).aestronglyMeasurable
      (fun ω => by positivity) fun ω => by
        have := pow_le_pow_left₀ dist_nonneg (dist_triangle_right (W (a' i) ω) (W (a i) ω) o) 2
        calc _ ≤ (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 *
              (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 :=
              mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ = _ := by ring
  have hS : Integrable (fun ω => ∑ i ∈ range n, dist (W (a' i) ω) (W (a i) ω) ^ 4) μ :=
    integrable_finsetSum _ fun i hi => integrable_of_le_add_pow_four'
      (hA'4 i (mem_range.1 hi)) (hA4 i (mem_range.1 hi))
      ((hd _ _).pow_const 4).aestronglyMeasurable (fun ω => by positivity) fun ω =>
        pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ _) 4
  have hB : Integrable (fun ω => (m : ℝ)⁻¹ * ∑ j ∈ range m, dist (W (b j) ω) o ^ 4) μ :=
    (integrable_finsetSum _ fun j hj => hB4 j (mem_range.1 hj)).const_mul _
  have hprod := integrable_sqrt_mul_sqrt hS hB (fun ω => sum_nonneg fun _ _ => by positivity)
    (fun ω => mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
  have heq : ∀ ω, transportBoundAt (seqEmpiricalMeasure m (fun j => W (b j) ω)) o n
      (fun i => W (a i) ω) (fun i => W (a' i) ω) =
      2 * ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ range n, dist (W (a' i) ω) (W (a i) ω) ^ 2 *
        (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 +
      8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3) *
        (Real.sqrt (∑ i ∈ range n, dist (W (a' i) ω) (W (a i) ω) ^ 4) *
          Real.sqrt ((m : ℝ)⁻¹ * ∑ j ∈ range m, dist (W (b j) ω) o ^ 4)) := by
    intro ω
    simp only [transportBoundAt]
    rw [integral_seqEmpiricalMeasure _ (by fun_prop)]
    ring
  simp_rw [heq]
  exact ((integrable_finsetSum _ h22).const_mul _).add (hprod.const_mul _)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The expectation of the two-sample deterministic bound is at most `C(P, Q)/n`. -/
theorem integral_transportBoundAt_le (hWm : ∀ k, Measurable (W k)) (hW : iIndepFun W μ)
    (hP4 : Integrable (fun y => dist y o ^ 4) P) (hQ4 : Integrable (fun y => dist y o ^ 4) Q)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {a a' b : ℕ → ℕ} (hL : IndexLaws μ W P Q n m a a' b) :
    ∫ ω, transportBoundAt (seqEmpiricalMeasure m (fun j => W (b j) ω)) o n
      (fun i => W (a i) ω) (fun i => W (a' i) ω) ∂μ ≤ transportVarConst P Q o / n := by
  set K := ∫ p, dist p.1 p.2 ^ 2 * dist p.1 o ^ 2 ∂(P.prod P)
  set K4 := ∫ p, dist p.1 p.2 ^ 4 ∂(P.prod P)
  set M4 := ∫ y, dist y o ^ 4 ∂Q
  have hd : ∀ i j, Measurable fun ω => dist (W i ω) (W j ω) := fun i j =>
    (hWm i).dist (hWm j)
  have ho : ∀ i, Measurable fun ω => dist (W i ω) o := fun i => (hWm i).dist measurable_const
  have hpd : Measurable fun p : E × E => dist p.1 p.2 := measurable_fst.dist measurable_snd
  have hpo : Measurable fun p : E × E => dist p.1 o := measurable_fst.dist measurable_const
  have hA4 : ∀ i < n, Integrable (fun ω => dist (W (a i) ω) o ^ 4) μ := fun i hi =>
    integrable_dist_pow_four_of_map_eq hWm (hL.lawA i hi) hP4
  have hA'4 : ∀ i < n, Integrable (fun ω => dist (W (a' i) ω) o ^ 4) μ := fun i hi =>
    integrable_dist_pow_four_of_map_eq hWm (hL.lawA' i hi) hP4
  -- the first term
  have hT1 : ∀ i ∈ range n, ∫ ω, dist (W (a' i) ω) (W (a i) ω) ^ 2 *
      (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 ∂μ ≤ 4 * K := by
    intro i hi
    have hi' := mem_range.1 hi
    have hK1 : ∫ ω, dist (W (a' i) ω) (W (a i) ω) ^ 2 * dist (W (a' i) ω) o ^ 2 ∂μ = K :=
      integral_pair_of_map_eq hWm hW (hL.ne i hi') (hL.lawA' i hi') (hL.lawA i hi')
        (h := fun p => dist p.1 p.2 ^ 2 * dist p.1 o ^ 2) ((hpd.pow_const 2).mul (hpo.pow_const 2))
    have hK2 : ∫ ω, dist (W (a' i) ω) (W (a i) ω) ^ 2 * dist (W (a i) ω) o ^ 2 ∂μ = K := by
      have := integral_pair_of_map_eq hWm hW (hL.ne i hi').symm (hL.lawA i hi')
        (hL.lawA' i hi') (h := fun p => dist p.1 p.2 ^ 2 * dist p.1 o ^ 2)
        ((hpd.pow_const 2).mul (hpo.pow_const 2))
      have e : (fun ω => dist (W (a' i) ω) (W (a i) ω) ^ 2 * dist (W (a i) ω) o ^ 2) =
          fun ω => dist (W (a i) ω) (W (a' i) ω) ^ 2 * dist (W (a i) ω) o ^ 2 := by
        funext ω
        rw [dist_comm (W (a' i) ω)]
      rw [e]
      exact this
    have hbd : ∀ ω, dist (W (a' i) ω) (W (a i) ω) ≤ dist (W (a' i) ω) o + dist (W (a i) ω) o :=
      fun ω => dist_triangle_right _ _ _
    have iA : Integrable (fun ω => dist (W (a' i) ω) (W (a i) ω) ^ 2 *
        dist (W (a' i) ω) o ^ 2) μ :=
      integrable_of_le_add_pow_four' (hA'4 i hi') (hA4 i hi')
        (((hd _ _).pow_const 2).mul ((ho _).pow_const 2)).aestronglyMeasurable
        (fun ω => by positivity) fun ω => by
          have h1 := pow_le_pow_left₀ dist_nonneg (hbd ω) 2
          have h2 : dist (W (a' i) ω) o ^ 2 ≤ (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg (by linarith [dist_nonneg (x := W (a i) ω) (y := o)]) 2
          calc _ ≤ (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 *
                (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 :=
                mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
            _ = _ := by ring
    have iB : Integrable (fun ω => dist (W (a' i) ω) (W (a i) ω) ^ 2 *
        dist (W (a i) ω) o ^ 2) μ :=
      integrable_of_le_add_pow_four' (hA'4 i hi') (hA4 i hi')
        (((hd _ _).pow_const 2).mul ((ho _).pow_const 2)).aestronglyMeasurable
        (fun ω => by positivity) fun ω => by
          have h1 := pow_le_pow_left₀ dist_nonneg (hbd ω) 2
          have h2 : dist (W (a i) ω) o ^ 2 ≤ (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg
              (by linarith [dist_nonneg (x := W (a' i) ω) (y := o)]) 2
          calc _ ≤ (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 *
                (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 :=
                mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
            _ = _ := by ring
    have i22 : Integrable (fun ω => dist (W (a' i) ω) (W (a i) ω) ^ 2 *
        (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2) μ :=
      integrable_of_le_add_pow_four' (hA'4 i hi') (hA4 i hi')
        (((hd _ _).pow_const 2).mul (((ho _).add (ho _)).pow_const 2)).aestronglyMeasurable
        (fun ω => by positivity) fun ω => by
          have := pow_le_pow_left₀ dist_nonneg (hbd ω) 2
          calc _ ≤ (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 *
                (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 :=
                mul_le_mul_of_nonneg_right this (sq_nonneg _)
            _ = _ := by ring
    calc _ ≤ ∫ ω, (2 * (dist (W (a' i) ω) (W (a i) ω) ^ 2 * dist (W (a' i) ω) o ^ 2) +
          2 * (dist (W (a' i) ω) (W (a i) ω) ^ 2 * dist (W (a i) ω) o ^ 2)) ∂μ := by
          refine integral_mono i22 ((iA.const_mul 2).add (iB.const_mul 2)) fun ω => ?_
          have h0 := sq_nonneg (dist (W (a' i) ω) (W (a i) ω))
          have : (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 ≤
              2 * dist (W (a' i) ω) o ^ 2 + 2 * dist (W (a i) ω) o ^ 2 := by
            nlinarith [sq_nonneg (dist (W (a' i) ω) o - dist (W (a i) ω) o)]
          nlinarith [mul_le_mul_of_nonneg_left this h0]
      _ = 4 * K := by
          rw [integral_add (iA.const_mul 2) (iB.const_mul 2), integral_const_mul,
            integral_const_mul, hK1, hK2]
          ring
  -- the second term
  have hS : Integrable (fun ω => ∑ i ∈ range n, dist (W (a' i) ω) (W (a i) ω) ^ 4) μ :=
    integrable_finsetSum _ fun i hi => integrable_of_le_add_pow_four'
      (hA'4 i (mem_range.1 hi)) (hA4 i (mem_range.1 hi))
      ((hd _ _).pow_const 4).aestronglyMeasurable (fun ω => by positivity) fun ω =>
        pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ _) 4
  have hB : Integrable (fun ω => (m : ℝ)⁻¹ * ∑ j ∈ range m, dist (W (b j) ω) o ^ 4) μ :=
    (integrable_finsetSum _ fun j hj =>
      integrable_dist_pow_four_of_map_eq hWm (hL.lawB j (mem_range.1 hj)) hQ4).const_mul _
  have hES : ∫ ω, ∑ i ∈ range n, dist (W (a' i) ω) (W (a i) ω) ^ 4 ∂μ = n * K4 := by
    rw [integral_finsetSum _ fun i hi => integrable_of_le_add_pow_four'
      (hA'4 i (mem_range.1 hi)) (hA4 i (mem_range.1 hi))
      ((hd _ _).pow_const 4).aestronglyMeasurable (fun ω => by positivity) fun ω =>
        pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ _) 4]
    rw [sum_congr rfl fun i hi => integral_pair_of_map_eq hWm hW (hL.ne i (mem_range.1 hi))
      (hL.lawA' i (mem_range.1 hi)) (hL.lawA i (mem_range.1 hi))
      (h := fun p => dist p.1 p.2 ^ 4) (hpd.pow_const 4)]
    simp [K4]
  have hEB : ∫ ω, (m : ℝ)⁻¹ * ∑ j ∈ range m, dist (W (b j) ω) o ^ 4 ∂μ = M4 := by
    rw [integral_const_mul, integral_finsetSum _ fun j hj =>
      integrable_dist_pow_four_of_map_eq hWm (hL.lawB j (mem_range.1 hj)) hQ4]
    have hj4 : ∀ j ∈ range m, ∫ ω, dist (W (b j) ω) o ^ 4 ∂μ = M4 := fun j hj =>
      integral_comp_of_map_eq hWm (hL.lawB j (mem_range.1 hj)) (g := fun y => dist y o ^ 4)
        ((measurable_id.dist measurable_const).pow_const 4)
    rw [sum_congr rfl hj4, sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_mul]
  have hT2 := integral_sqrt_mul_sqrt_le hS hB (fun ω => sum_nonneg fun _ _ => by positivity)
    (fun ω => mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
  rw [hES, hEB] at hT2
  -- assembly
  have hK0 : 0 ≤ K := integral_nonneg fun _ => by positivity
  have hsqrt : Real.sqrt (((n : ℝ)⁻¹) ^ 3) * Real.sqrt (n * K4) =
      (n : ℝ)⁻¹ * Real.sqrt K4 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : ((n : ℝ)⁻¹) ^ 3 * (n * K4) = ((n : ℝ)⁻¹) ^ 2 * K4 := by
      field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hint := integrable_transportBoundAt hWm hP4 hQ4 hL
  have heq : ∀ ω, transportBoundAt (seqEmpiricalMeasure m (fun j => W (b j) ω)) o n
      (fun i => W (a i) ω) (fun i => W (a' i) ω) =
      2 * ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ range n, dist (W (a' i) ω) (W (a i) ω) ^ 2 *
        (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 +
      8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3) *
        (Real.sqrt (∑ i ∈ range n, dist (W (a' i) ω) (W (a i) ω) ^ 4) *
          Real.sqrt ((m : ℝ)⁻¹ * ∑ j ∈ range m, dist (W (b j) ω) o ^ 4)) := by
    intro ω
    simp only [transportBoundAt]
    rw [integral_seqEmpiricalMeasure _ (by fun_prop)]
    ring
  have h22 : ∀ i ∈ range n, Integrable (fun ω => dist (W (a' i) ω) (W (a i) ω) ^ 2 *
      (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2) μ := fun i hi =>
    integrable_of_le_add_pow_four' (hA'4 i (mem_range.1 hi)) (hA4 i (mem_range.1 hi))
      (((hd _ _).pow_const 2).mul (((ho _).add (ho _)).pow_const 2)).aestronglyMeasurable
      (fun ω => by positivity) fun ω => by
        have := pow_le_pow_left₀ dist_nonneg (dist_triangle_right (W (a' i) ω) (W (a i) ω) o) 2
        calc _ ≤ (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 *
              (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 :=
              mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ = _ := by ring
  have hprod := integrable_sqrt_mul_sqrt hS hB (fun ω => sum_nonneg fun _ _ => by positivity)
    (fun ω => mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
  simp_rw [heq]
  rw [integral_add ((integrable_finsetSum _ h22).const_mul _) (hprod.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ h22]
  have h1 : ∑ i ∈ range n, ∫ ω, dist (W (a' i) ω) (W (a i) ω) ^ 2 *
      (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 ∂μ ≤ n * (4 * K) := by
    calc _ ≤ ∑ _i ∈ range n, 4 * K := sum_le_sum hT1
      _ = n * (4 * K) := by simp
  have h1' : 2 * ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ range n, ∫ ω, dist (W (a' i) ω) (W (a i) ω) ^ 2 *
      (dist (W (a' i) ω) o + dist (W (a i) ω) o) ^ 2 ∂μ ≤ 2 * ((n : ℝ)⁻¹) ^ 2 * (n * (4 * K)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2 : 8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3) * ∫ ω,
      Real.sqrt (∑ i ∈ range n, dist (W (a' i) ω) (W (a i) ω) ^ 4) *
      Real.sqrt ((m : ℝ)⁻¹ * ∑ j ∈ range m, dist (W (b j) ω) o ^ 4) ∂μ ≤
      8 * ((n : ℝ)⁻¹ * Real.sqrt K4) * Real.sqrt M4 := by
    rw [← hsqrt]
    have := mul_le_mul_of_nonneg_left hT2 (by positivity :
      (0 : ℝ) ≤ 8 * Real.sqrt (((n : ℝ)⁻¹) ^ 3))
    nlinarith
  have hfin : 2 * ((n : ℝ)⁻¹) ^ 2 * (n * (4 * K)) + 8 * ((n : ℝ)⁻¹ * Real.sqrt K4) *
      Real.sqrt M4 = transportVarConst P Q o / n := by
    simp only [transportVarConst]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  linarith

omit [OpensMeasurableSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] [MeasurableSpace E] in
theorem discreteTransportCost_congr {n m : ℕ} {x x' y y' : ℕ → E} (hx : ∀ i < n, x i = x' i)
    (hy : ∀ j < m, y j = y' j) :
    discreteTransportCost n m x y = discreteTransportCost n m x' y' := by
  simp only [discreteTransportCost, matrixCost]
  congr 1
  funext M
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [hx i (mem_range.1 hi), hy j (mem_range.1 hj)]

omit [SecondCountableTopology E] in
/-- The pooled deterministic bound: the sum over all `n + m` coordinates of the squared
positive increments is at most the sum of the bounds for the two samples. -/
theorem sum_sq_max_update_pooled_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (o : E) (w : ℕ → E) :
    ∑ k ∈ range (n + m), max (discreteTransportCost n m (Function.update w k (w (n + m + k)))
      (fun j => Function.update w k (w (n + m + k)) (n + j)) -
      discreteTransportCost n m w (fun j => w (n + j))) 0 ^ 2 ≤
    transportBoundAt (seqEmpiricalMeasure m (fun j => w (n + j))) o n w
        (fun i => w (n + m + i)) +
      transportBoundAt (seqEmpiricalMeasure n w) o m (fun j => w (n + j))
        (fun j => w (n + m + (n + j))) := by
  rw [sum_range_add]
  refine add_le_add ?_ ?_
  · refine le_of_eq_of_le (sum_congr rfl fun i hi => ?_)
      (sum_sq_max_update_left_le hn hm o w (fun j => w (n + j)) (fun i => w (n + m + i)))
    have hi' := mem_range.1 hi
    congr 3
    exact discreteTransportCost_congr (fun _ _ => rfl) fun j _ => by
      rw [Function.update_of_ne (by omega)]
  · refine le_of_eq_of_le (sum_congr rfl fun j hj => ?_)
      (sum_sq_max_update_right_le hn hm o w (fun j => w (n + j))
        (fun j => w (n + m + (n + j))))
    have hj' := mem_range.1 hj
    congr 3
    refine discreteTransportCost_congr (fun i hi => Function.update_of_ne (by omega) _ _)
      fun j' _ => ?_
    rcases eq_or_ne j' j with rfl | hne
    · simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hne]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- **Theorem 3.3, first claim** (del Barrio and Loubes (2019), p. 942): let `W₀, W₁, …` be
independent, with `Wᵢ ~ P` for `i < n` (the first sample), `W_{n+j} ~ Q` for `j < m` (the second
sample), and copies `W_{n+m+k}` with the law of `W_k` for `k < n + m`. If `P` and `Q` have finite
fourth moments about `o`, then
`Var W₂²(Pₙ, Q_m) ≤ C(P, Q)/n + C(Q, P)/m`, `C = transportVarConst`, where `W₂²(Pₙ, Q_m)` is the
discrete transport cost of `(W₀, …, W_{n-1})` and `(Wₙ, …, W_{n+m-1})`. No densities are
assumed; `ℝᵈ` is replaced by a second-countable pseudometric space. The copies only serve the
Efron–Stein argument and do not enter the statistic. -/
theorem variance_discreteTransportCost_le (hWm : ∀ k, Measurable (W k)) (hW : iIndepFun W μ)
    (hP4 : Integrable (fun y => dist y o ^ 4) P) (hQ4 : Integrable (fun y => dist y o ^ 4) Q)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hPlaw : ∀ i < n, μ.map (W i) = P ∧ μ.map (W (n + m + i)) = P)
    (hQlaw : ∀ j < m, μ.map (W (n + j)) = Q ∧ μ.map (W (n + m + (n + j))) = Q) :
    ∫ ω, (discreteTransportCost n m (fun k => W k ω) (fun j => W (n + j) ω) -
        ∫ ω', discreteTransportCost n m (fun k => W k ω') (fun j => W (n + j) ω') ∂μ) ^ 2 ∂μ ≤
      transportVarConst P Q o / n + transportVarConst Q P o / m := by
  set f : (ℕ → E) → ℝ := fun w => discreteTransportCost n m w (fun j => w (n + j)) with hf_def
  have hfm : Measurable f := measurable_discreteTransportCost n m
  have hfd : DependsOn f (range (n + m) : Set ℕ) := discreteTransportCost_dependsOn n m
  have hsample : Measurable fun ω k => W k ω := measurable_pi_iff.2 hWm
  have hcopy : ∀ k < n + m, μ.map (W (n + m + k)) = μ.map (W k) := by
    intro k hk
    rcases lt_or_ge k n with hkn | hkn
    · rw [(hPlaw k hkn).1, (hPlaw k hkn).2]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [(hQlaw j (by omega)).1, (hQlaw j (by omega)).2]
  -- square integrability
  have hpair4 : ∀ i < n, ∀ j < m,
      Integrable (fun ω => dist (W i ω) (W (n + j) ω) ^ 4) μ := fun i hi j hj =>
    integrable_of_le_add_pow_four' (integrable_dist_pow_four_of_map_eq hWm (hPlaw i hi).1 hP4)
      (integrable_dist_pow_four_of_map_eq hWm (hQlaw j hj).1 hQ4)
      (((hWm _).dist (hWm _)).pow_const 4).aestronglyMeasurable (fun ω => by positivity)
      fun ω => pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ _) 4
  have hU : MemLp (fun ω => ∑ i ∈ range n, ∑ j ∈ range m,
      (n : ℝ)⁻¹ * (m : ℝ)⁻¹ * dist (W i ω) (W (n + j) ω) ^ 2) 2 μ := by
    refine memLp_finsetSum _ fun i hi => memLp_finsetSum _ fun j hj => ?_
    refine MemLp.const_mul ?_ _
    refine (memLp_two_iff_integrable_sq
      (((hWm _).dist (hWm _)).pow_const 2).aestronglyMeasurable).2 ?_
    simpa [← pow_mul] using hpair4 i (mem_range.1 hi) j (mem_range.1 hj)
  have hf2 : Integrable (fun ω => f (fun k => W k ω) ^ 2) μ := by
    refine hU.integrable_sq.mono' ((hfm.comp hsample).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (discreteTransportCost_nonneg n m _ _)]
    exact pow_le_pow_left₀ (discreteTransportCost_nonneg n m _ _)
      (discreteTransportCost_le_const hn hm _ _) 2
  -- Efron–Stein over the `n + m` coordinates
  refine (variance_le_sum_posPart hWm hW hcopy hfm hfd hf2).trans ?_
  rw [← integral_finsetSum _ fun k hk =>
    integrable_sq_max_update_sub hWm hW (mem_range.1 hk) (hcopy k (mem_range.1 hk)) hfm hfd hf2]
  have hLX : IndexLaws μ W P Q n m (fun i => i) (fun i => n + m + i) (fun j => n + j) :=
    { ne := fun i _ => by omega
      lawA := fun i hi => (hPlaw i hi).1
      lawA' := fun i hi => (hPlaw i hi).2
      lawB := fun j hj => (hQlaw j hj).1 }
  have hLY : IndexLaws μ W Q P m n (fun j => n + j) (fun j => n + m + (n + j)) (fun i => i) :=
    { ne := fun j _ => by omega
      lawA := fun j hj => (hQlaw j hj).1
      lawA' := fun j hj => (hQlaw j hj).2
      lawB := fun i hi => (hPlaw i hi).1 }
  have iX := integrable_transportBoundAt hWm hP4 hQ4 hLX
  have iY := integrable_transportBoundAt hWm hQ4 hP4 hLY
  calc _ ≤ ∫ ω, (transportBoundAt (seqEmpiricalMeasure m (fun j => W (n + j) ω)) o n
          (fun i => W i ω) (fun i => W (n + m + i) ω) +
        transportBoundAt (seqEmpiricalMeasure n (fun i => W i ω)) o m (fun j => W (n + j) ω)
          (fun j => W (n + m + (n + j)) ω)) ∂μ := by
        refine integral_mono (integrable_finsetSum _ fun k hk => integrable_sq_max_update_sub
          hWm hW (mem_range.1 hk) (hcopy k (mem_range.1 hk)) hfm hfd hf2) (iX.add iY)
          fun ω => ?_
        exact sum_sq_max_update_pooled_le hn hm o (fun k => W k ω)
    _ = ∫ ω, transportBoundAt (seqEmpiricalMeasure m (fun j => W (n + j) ω)) o n
          (fun i => W i ω) (fun i => W (n + m + i) ω) ∂μ +
        ∫ ω, transportBoundAt (seqEmpiricalMeasure n (fun i => W i ω)) o m (fun j => W (n + j) ω)
          (fun j => W (n + m + (n + j)) ω) ∂μ := integral_add iX iY
    _ ≤ _ := add_le_add (integral_transportBoundAt_le hWm hW hP4 hQ4 hn hm hLX)
        (integral_transportBoundAt_le hWm hW hQ4 hP4 hm hn hLY)

end Probability

/-- Non-vacuity of `variance_discreteTransportCost_le`: the coordinates of the product of
standard Gaussian laws on `ℝ` satisfy its hypotheses with `P = Q = N(0, 1)`. -/
example {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∫ w, (discreteTransportCost n m w (fun j => w (n + j)) -
        ∫ w', discreteTransportCost n m w' (fun j => w' (n + j))
          ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) ^ 2
          ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) ≤
      transportVarConst (gaussianReal 0 1) (gaussianReal 0 1) 0 / n +
        transportVarConst (gaussianReal 0 1) (gaussianReal 0 1) 0 / m := by
  have hm4 : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)
  have h4 : Integrable (fun y : ℝ => dist y 0 ^ 4) (gaussianReal 0 1) := by
    simpa [Real.dist_eq, Real.norm_eq_abs] using hm4.integrable_norm_pow (by norm_num)
  have hX : iIndepFun (fun i (x : ℕ → ℝ) => x i)
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) :=
    iIndepFun_infinitePi (X := fun _ (y : ℝ) => y) fun _ => measurable_id
  have hmap : ∀ k, (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map
      (fun x : ℕ → ℝ => x k) = gaussianReal 0 1 := fun k => Measure.infinitePi_map_eval _ k
  exact variance_discreteTransportCost_le (W := fun k (x : ℕ → ℝ) => x k)
    (fun k => measurable_pi_apply k) hX h4 h4 hn hm (fun i _ => ⟨hmap _, hmap _⟩)
    (fun j _ => ⟨hmap _, hmap _⟩)

end EmpiricalProcess.DelBarrioLoubes
