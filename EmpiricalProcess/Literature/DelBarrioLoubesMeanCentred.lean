/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesGeneralCost
import Mathlib.Probability.Moments.SubGaussian

/-!
# del Barrio and Loubes (2019), Remark 4.4 for finitely supported `P`

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Remark 4.4 (p. 949) states that, in the setting of Theorem 4.3 (finitely supported `P`) and if
`Q` has a finite moment of order `4 + δ`, the linearization of Theorem 3.2 can be adapted to give
`n Var(W₂²(Pₙ, Q)) → σ²(P, Q)` and `√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`. The
paper gives no proof. This file proves both statements for the semi-discrete transport cost
with a general measurable integrable cost and no assumption on ties, from the deterministic
core of Theorem 4.3 (`exists_pos_abs_semiDiscreteCost_sub_le_general`), a uniform bound on the
cost and Hoeffding's inequality.

## Main declarations

* `costBound`, `abs_semiDiscreteCost_le` — `|𝒯_c(q, Q)| ≤ ∑ᵢ |∫ c i dQ| + |∫ min_j c j dQ|` for
  every probability vector `q`.
* `measureReal_le_abs_empiricalFreq_sub_le` — Hoeffding's inequality for an empirical
  frequency: `P(|p̂ₙ,ᵢ − pᵢ| ≥ δ) ≤ 2 exp(−2nδ²)`.
* `tendsto_mul_integral_sq_costRemainder` — the remainder
  `Rₙ = 𝒯_c(p̂ₙ, Q) − 𝒯_c(p, Q) − ∑ᵢ (p̂ₙ,ᵢ − pᵢ) g₀ᵢ` satisfies `n E Rₙ² → 0`.
* `tendsto_mul_variance_semiDiscreteCost` — **Remark 4.4, first claim**:
  `n Var 𝒯_c(p̂ₙ, Q) → Var g₀(X₀)`.
* `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_integral` — **Remark 4.4, second
  claim**: `√n (𝒯_c(p̂ₙ, Q) − E 𝒯_c(p̂ₙ, Q)) ⇝ N(0, Var g₀(X₀))`.
* `tendsto_mul_variance_semiDiscreteCost_sq`,
  `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_integral_sq` — both claims for the
  quadratic cost under (3) and a finite second moment, with no uniqueness hypothesis.
* `tendsto_mul_variance_dirac_twoPoint` — non-vacuity with ties: `Q = δ₀`, atoms `0, 1`,
  weights `p₀, 1 − p₀`; the variance limit is `p₀ (1 − p₀) > 0`.

## Deviations

* The paper's hypothesis is a finite moment of order `4 + δ` of `Q` (quadratic cost); here the
  costs only need to be `Q`-integrable (a finite second moment for the quadratic cost), since
  for finitely supported `P` the cost is bounded uniformly over the probability vectors.
* Uniqueness of the optimal potential up to constants is a hypothesis (`huniq`), as in
  `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_general`; under the paper's condition
  (3) it holds by `exists_const_of_isMaxOn_sq`, and in general under the connectedness
  condition of `exists_const_of_isMaxOn_of_isPreconnected`.
* The paper suggests adapting the Efron–Stein linearization of Theorem 3.2. Here the proof uses
  the differentiability of `q ↦ 𝒯_c(q, Q)` at `p` on the event `maxᵢ |p̂ₙ,ᵢ − pᵢ| < δ` and the
  uniform bound together with Hoeffding's inequality on its complement.
* The paper's example in the second paragraph of Remark 4.4 (the centring `E W₂²(Pₙ, Q)` cannot
  be replaced by `W₂²(P, Q)` when `P = Q` is uniform on a cube of dimension `d ≥ 5`) concerns a
  `P` without finite support; it is formalized, through a deterministic lower bound on the
  cost, in `EmpiricalProcess.Literature.DelBarrioLoubesCentring`. For finitely supported `P`
  both centrings are valid (Theorem 4.3 and the result here).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒴] {Q : Measure 𝒴}
  {c : ι → 𝒴 → ℝ} {p : ι → ℝ}

/-! ### A uniform bound on the transport cost -/

/-- The bound `∑ᵢ |∫ c i dQ| + |∫ min_j c j dQ|` on the transport cost from any probability
vector (`abs_semiDiscreteCost_le`). -/
noncomputable def costBound (c : ι → 𝒴 → ℝ) (Q : Measure 𝒴) : ℝ :=
  ∑ i, |∫ y, c i y ∂Q| + |∫ y, cMin c 0 y ∂Q|

/-- **A uniform bound on the transport cost**: `|𝒯_c(q, Q)| ≤ costBound c Q` for every
probability vector `q`. The lower bound is weak duality at the potential `0`, the upper bound
the cost of the independent plan `πᵢ = qᵢ Q`. -/
theorem abs_semiDiscreteCost_le [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    |semiDiscreteCost Q q c| ≤ costBound c Q := by
  have hlow := semiDiscreteDual_le_semiDiscreteCost hcm hci hq hq1 0
  have hup := semiDiscreteCost_le_planCost hcm hci hq (isSemiDiscretePlan_smul hq hq1)
  have hpc : semiDiscretePlanCost c (fun i => ENNReal.ofReal (q i) • Q) =
      ∑ i, q i * ∫ y, c i y ∂Q := by
    simp only [semiDiscretePlanCost, integral_smul_measure, ENNReal.toReal_ofReal (hq _),
      smul_eq_mul]
  have hq_le : ∀ i, q i ≤ 1 := fun i => by
    rw [← hq1]
    exact single_le_sum (f := q) (fun j _ => hq j) (mem_univ i)
  have h1 : ∑ i, q i * ∫ y, c i y ∂Q ≤ ∑ i, |∫ y, c i y ∂Q| := by
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (hq i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hq_le i)
  have h0 : semiDiscreteDual q c Q 0 = ∫ y, cMin c 0 y ∂Q := by simp [semiDiscreteDual]
  have hs : 0 ≤ ∑ i, |∫ y, c i y ∂Q| := sum_nonneg fun i _ => abs_nonneg _
  rw [h0] at hlow
  rw [hpc] at hup
  unfold costBound
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (∫ y, cMin c 0 y ∂Q)]
  · linarith [abs_nonneg (∫ y, cMin c 0 y ∂Q)]

theorem costBound_nonneg [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) : 0 ≤ costBound c Q := by
  have hq : ∀ _i : ι, (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  have hq1 : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  exact (abs_nonneg _).trans (abs_semiDiscreteCost_le hcm hci hq hq1)

/-- The remainder `𝒯_c(q, Q) − 𝒯_c(p, Q) − ∑ᵢ (qᵢ − pᵢ) g₀ᵢ` of the linearization of the
transport cost at `p`. -/
noncomputable def costRemainder (Q : Measure 𝒴) (c : ι → 𝒴 → ℝ) (p g₀ q : ι → ℝ) : ℝ :=
  semiDiscreteCost Q q c - semiDiscreteCost Q p c - ∑ i, (q i - p i) * g₀ i

theorem abs_costRemainder_le [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (g₀ : ι → ℝ)
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    |costRemainder Q c p g₀ q| ≤ 2 * costBound c Q + ∑ i, |g₀ i| := by
  have hle : ∀ (r : ι → ℝ), (∀ i, 0 ≤ r i) → ∑ i, r i = 1 → ∀ i, r i ≤ 1 := fun r hr hr1 i => by
    rw [← hr1]
    exact single_le_sum (f := r) (fun j _ => hr j) (mem_univ i)
  have hlin : |∑ i, (q i - p i) * g₀ i| ≤ ∑ i, |g₀ i| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [hq i, hp i, hle q hq hq1 i, hle p hp hp1 i]
  have h1 := abs_semiDiscreteCost_le hcm hci hq hq1
  have h2 := abs_semiDiscreteCost_le hcm hci hp hp1
  unfold costRemainder
  calc |semiDiscreteCost Q q c - semiDiscreteCost Q p c - ∑ i, (q i - p i) * g₀ i|
      ≤ |semiDiscreteCost Q q c| + |semiDiscreteCost Q p c| + |∑ i, (q i - p i) * g₀ i| :=
        (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by linarith

/-! ### Hoeffding's inequality for the empirical frequencies -/

section Probability

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ι}

omit [Nonempty ι] in
/-- **Hoeffding's inequality for an empirical frequency**:
`P(|p̂ₙ,ᵢ − pᵢ| ≥ δ) ≤ 2 exp(−2nδ²)` for i.i.d. `X₀, X₁, …` with `P(X₀ = i) = pᵢ`. -/
theorem measureReal_le_abs_empiricalFreq_sub_le (hXm : ∀ j, Measurable (X j))
    (hX : iIndepFun X μ) (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i) (i : ι) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ |empiricalFreq n (fun j => X j ω) i - p i|} ≤
      2 * Real.exp (-2 * n * δ ^ 2) := by
  set f : ι → ℝ := ({i} : Set ι).indicator 1 with hf
  have hfm : Measurable f := measurable_of_countable f
  have hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ ({i} : Set ι)
    · simp [hf, Set.indicator_of_mem hx]
    · simp [hf, Set.indicator_of_notMem hx]
  have hEf : ∀ j, μ[fun ω => f (X j ω)] = p i := fun j => by
    have h := ((hident j).comp hfm).integral_eq
    simp only [Function.comp_def] at h
    rw [h, integral_indicator_comp hXm i, hlaw i]
  set c₀ : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 with hc₀
  have hc₀r : (c₀ : ℝ) = 1 / 4 := by
    simp only [hc₀, sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num
  have hsub : ∀ j, HasSubgaussianMGF (fun ω => f (X j ω) - p i) c₀ μ := fun j => by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun ω => f (X j ω)) (a := 0) (b := 1)
      (hfm.comp (hXm j)).aemeasurable (ae_of_all _ fun ω => hf01 (X j ω))
    rwa [hEf j] at h
  have hind : iIndepFun (fun j ω => f (X j ω) - p i) μ :=
    iIndepFun.comp hX (fun _ x => f x - p i) fun _ => hfm.sub measurable_const
  have hind' : iIndepFun (fun j ω => -(f (X j ω) - p i)) μ :=
    iIndepFun.comp hX (fun _ x => -(f x - p i)) fun _ => (hfm.sub measurable_const).neg
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum : ∀ ω, (n : ℝ) * (empiricalFreq n (fun j => X j ω) i - p i) =
      ∑ j ∈ range n, (f (X j ω) - p i) := fun ω => by
    simp only [empiricalFreq, empiricalMean, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
  have hexp : Real.exp (-((n : ℝ) * δ) ^ 2 / (2 * n * c₀)) = Real.exp (-2 * n * δ ^ 2) := by
    congr 1
    rw [hc₀r]
    field_simp
    ring
  have hnd : 0 ≤ (n : ℝ) * δ := mul_nonneg hnR.le hδ
  have hA := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (c := c₀) (n := n)
    (fun j _ => hsub j) hnd
  have hB := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind' (c := c₀) (n := n)
    (fun j _ => (hsub j).neg) hnd
  rw [hexp] at hA hB
  have hsubset : {ω | δ ≤ |empiricalFreq n (fun j => X j ω) i - p i|} ⊆
      {ω | (n : ℝ) * δ ≤ ∑ j ∈ range n, (f (X j ω) - p i)} ∪
        {ω | (n : ℝ) * δ ≤ ∑ j ∈ range n, -(f (X j ω) - p i)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [sum_neg_distrib, ← hsum ω]
    rcases le_abs'.1 hω with h | h
    · right
      nlinarith
    · left
      nlinarith
  calc μ.real {ω | δ ≤ |empiricalFreq n (fun j => X j ω) i - p i|}
      ≤ μ.real ({ω | (n : ℝ) * δ ≤ ∑ j ∈ range n, (f (X j ω) - p i)} ∪
        {ω | (n : ℝ) * δ ≤ ∑ j ∈ range n, -(f (X j ω) - p i)}) := measureReal_mono hsubset
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * n * δ ^ 2) + Real.exp (-2 * n * δ ^ 2) := add_le_add hA hB
    _ = 2 * Real.exp (-2 * n * δ ^ 2) := by ring

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [IsProbabilityMeasure μ] in
theorem tendsto_natCast_mul_exp_neg {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-b * n)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
  have h2 := h.const_mul b⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, pow_one]
  field_simp

/-! ### The remainder is negligible in `L²` -/

/-- **`n E Rₙ² → 0`**: for the remainder `Rₙ = 𝒯_c(p̂ₙ, Q) − 𝒯_c(p, Q) − ∑ᵢ (p̂ₙ,ᵢ − pᵢ) g₀ᵢ`
of the linearization at `p`, under the hypotheses of
`tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_general`. -/
theorem tendsto_mul_integral_sq_costRemainder [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i)
    (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₀)
    (huniq : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → ∃ C : ℝ, ∀ i, g i = g₀ i + C) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∫ ω, costRemainder Q c p g₀ (empiricalFreq n fun j => X j ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hp1 := sum_eq_one_of_measureReal_preimage (hXm 0) hlaw
  set M : ℝ := 2 * costBound c Q + ∑ i, |g₀ i| with hM
  set R : ℕ → Ω → ℝ := fun n ω => costRemainder Q c p g₀ (empiricalFreq n fun j => X j ω)
    with hR
  have hRm : ∀ n, Measurable (R n) := fun n =>
    measurable_comp_empiricalFreq hXm (costRemainder Q c p g₀) n
  have hRb : ∀ n, 0 < n → ∀ ω, |R n ω| ≤ M := fun n hn ω =>
    abs_costRemainder_le hcm hci (fun i => (hp i).le) hp1 g₀ (empiricalFreq_nonneg n _)
      (sum_empiricalFreq hn _)
  have hR2i : ∀ n, 0 < n → Integrable (fun ω => R n ω ^ 2) μ := fun n hn =>
    integrable_of_abs_le ((hRm n).pow_const 2) (C := M ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hRb n hn ω) 2
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards with n
    exact ha.trans_le (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun ω => sq_nonneg _))
  set k : ℝ := (Fintype.card ι : ℝ)
  have hk : 1 ≤ k := by
    simp only [k]
    exact_mod_cast Fintype.card_pos
  set ε := min 1 (a / (4 * k ^ 2))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε2 : ε ^ 2 * k ^ 2 ≤ a / 4 := by
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε ≤ a / (4 * k ^ 2) := min_le_right _ _
    have h3 : ε ^ 2 ≤ ε := by nlinarith
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  obtain ⟨δ, hδ, hδq⟩ := exists_pos_abs_semiDiscreteCost_sub_le_general hcm hci hp hp1 hg₀ huniq hε
  have htail := (tendsto_natCast_mul_exp_neg (b := 2 * δ ^ 2) (by positivity)).const_mul
    (2 * k * M ^ 2)
  rw [mul_zero] at htail
  filter_upwards [eventually_gt_atTop 0, htail.eventually (gt_mem_nhds (half_pos ha))] with n hn
    hntail
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Δ : Ω → ι → ℝ := fun ω i => empiricalFreq n (fun j => X j ω) i - p i with hΔ
  set S : Ω → ℝ := fun ω => ∑ i, Δ ω i ^ 2 with hS
  have hΔb : ∀ ω i, |Δ ω i| ≤ 1 + |p i| := fun ω i =>
    (abs_sub _ _).trans (add_le_add_left (abs_empiricalFreq_le _ _ _) _)
  have hSm : Measurable S := measurable_comp_empiricalFreq hXm (fun q => ∑ i, (q i - p i) ^ 2) n
  have hSi : Integrable S μ := by
    refine integrable_of_abs_le hSm (C := ∑ i, (1 + |p i|) ^ 2) fun ω => ?_
    rw [abs_of_nonneg (sum_nonneg fun i _ => sq_nonneg _)]
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hΔb ω i) 2
  have hES : ∫ ω, S ω ∂μ ≤ k * (n : ℝ)⁻¹ := by
    have hint : ∀ i, Integrable (fun ω => Δ ω i ^ 2) μ := fun i =>
      integrable_of_abs_le ((measurable_comp_empiricalFreq hXm
        (fun q => (q i - p i) ^ 2) n)) (C := (1 + |p i|) ^ 2) fun ω => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hΔb ω i) 2
    rw [hS, integral_finsetSum _ fun i _ => hint i]
    calc ∑ i, ∫ ω, Δ ω i ^ 2 ∂μ ≤ ∑ _i : ι, (n : ℝ)⁻¹ := sum_le_sum fun i _ =>
          integral_sq_empiricalFreq_sub_le hXm hX hident hlaw i hn
      _ = k * (n : ℝ)⁻¹ := by simp [k]
  set bad : Set Ω := ⋃ i, {ω | δ ≤ |Δ ω i|} with hbad
  have hbadm : MeasurableSet bad := MeasurableSet.iUnion fun i =>
    measurableSet_le measurable_const
      (measurable_comp_empiricalFreq hXm (fun q => |q i - p i|) n)
  have hbadμ : μ.real bad ≤ k * (2 * Real.exp (-2 * n * δ ^ 2)) := by
    calc μ.real bad ≤ ∑ i, μ.real {ω | δ ≤ |Δ ω i|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : ι, 2 * Real.exp (-2 * n * δ ^ 2) := sum_le_sum fun i _ =>
          measureReal_le_abs_empiricalFreq_sub_le hXm hX hident hlaw i hn hδ.le
      _ = k * (2 * Real.exp (-2 * n * δ ^ 2)) := by simp [k]
  -- the pointwise bound
  have hpt : ∀ ω, R n ω ^ 2 ≤ ε ^ 2 * k * S ω + bad.indicator (fun _ => M ^ 2) ω := by
    intro ω
    by_cases hgood : ∀ i, |Δ ω i| < δ
    · have hω : ω ∉ bad := by
        simp only [hbad, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le]
        exact hgood
      rw [Set.indicator_of_notMem hω, add_zero]
      have hq := hδq (empiricalFreq n fun j => X j ω) (sum_empiricalFreq hn _) hgood
      have h3 : (∑ i, |Δ ω i|) ^ 2 ≤ k * S ω := by
        have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |Δ ω i|)
        simpa [k, sq_abs] using this
      have h4 : R n ω ^ 2 ≤ (ε * ∑ i, |Δ ω i|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hq 2
      calc R n ω ^ 2 ≤ (ε * ∑ i, |Δ ω i|) ^ 2 := h4
        _ = ε ^ 2 * (∑ i, |Δ ω i|) ^ 2 := by ring
        _ ≤ ε ^ 2 * (k * S ω) := by gcongr
        _ = ε ^ 2 * k * S ω := by ring
    · push Not at hgood
      obtain ⟨i, hi⟩ := hgood
      have hω : ω ∈ bad := Set.mem_iUnion.2 ⟨i, hi⟩
      rw [Set.indicator_of_mem hω]
      have h1 : R n ω ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hRb n hn ω) 2
      have h2 : 0 ≤ ε ^ 2 * k * S ω :=
        mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _)
      linarith
  have hind : Integrable (bad.indicator fun _ => M ^ 2) μ :=
    (integrable_const (M ^ 2)).indicator hbadm
  have hint : ∫ ω, R n ω ^ 2 ∂μ ≤
      ∫ ω, (ε ^ 2 * k * S ω + bad.indicator (fun _ => M ^ 2) ω) ∂μ :=
    integral_mono (hR2i n hn) ((hSi.const_mul (ε ^ 2 * k)).add hind) hpt
  rw [integral_add (hSi.const_mul _) hind, integral_const_mul, integral_indicator_const _ hbadm,
    smul_eq_mul] at hint
  have hM0 : 0 ≤ M ^ 2 := sq_nonneg _
  have e1 : (n : ℝ) * (ε ^ 2 * k * ∫ ω, S ω ∂μ) ≤ a / 4 := by
    calc (n : ℝ) * (ε ^ 2 * k * ∫ ω, S ω ∂μ) ≤ (n : ℝ) * (ε ^ 2 * k * (k * (n : ℝ)⁻¹)) := by
          gcongr
      _ = ε ^ 2 * k ^ 2 := by field_simp
      _ ≤ a / 4 := hε2
  have e2 : (n : ℝ) * (μ.real bad * M ^ 2) ≤
      2 * k * M ^ 2 * ((n : ℝ) * Real.exp (-(2 * δ ^ 2) * n)) := by
    have : -(2 * δ ^ 2) * (n : ℝ) = -2 * n * δ ^ 2 := by ring
    rw [this]
    calc (n : ℝ) * (μ.real bad * M ^ 2)
        ≤ (n : ℝ) * (k * (2 * Real.exp (-2 * n * δ ^ 2)) * M ^ 2) := by gcongr
      _ = _ := by ring
  have e3 : (n : ℝ) * ∫ ω, R n ω ^ 2 ∂μ ≤
      (n : ℝ) * (ε ^ 2 * k * ∫ ω, S ω ∂μ) + (n : ℝ) * (μ.real bad * M ^ 2) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hint hnR.le
  have : 2 * k * M ^ 2 * ((n : ℝ) * Real.exp (-(2 * δ ^ 2) * n)) < a / 2 := hntail
  simp only [hR] at e3
  linarith

/-! ### Remark 4.4 -/

omit [Nonempty ι] in
theorem integral_empiricalFreq (hXm : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i)
    (i : ι) {n : ℕ} (hn : 0 < n) : ∫ ω, empiricalFreq n (fun j => X j ω) i ∂μ = p i := by
  have hfm : Measurable (({i} : Set ι).indicator (1 : ι → ℝ)) := measurable_of_countable _
  have hint : ∀ j, Integrable (fun ω => ({i} : Set ι).indicator (1 : ι → ℝ) (X j ω)) μ :=
    fun j => integrable_of_abs_le (hfm.comp (hXm j)) fun ω => abs_singleton_indicator_le_one _ _
  have hE : ∀ j, ∫ ω, ({i} : Set ι).indicator (1 : ι → ℝ) (X j ω) ∂μ = p i := fun j => by
    have h := ((hident j).comp hfm).integral_eq
    simp only [Function.comp_def] at h
    rw [h, integral_indicator_comp hXm i, hlaw i]
  simp only [empiricalFreq, empiricalMean]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hint j]
  simp only [hE, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- The `L²` linearization behind Remark 4.4: with `ξⱼ = g₀(Xⱼ)`,
`E[√n(𝒯_c(p̂ₙ, Q) − E 𝒯_c(p̂ₙ, Q)) − n^{-1/2}(∑_{j<n} ξⱼ − n E ξ₀)]² → 0`. -/
theorem tendsto_integral_sq_sqrt_mul_semiDiscreteCost_sub_sub [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i)
    (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₀)
    (huniq : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → ∃ C : ℝ, ∀ i, g i = g₀ i + C) :
    Tendsto (fun n : ℕ => ∫ ω, (Real.sqrt n *
        (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c -
          ∫ ω', semiDiscreteCost Q (empiricalFreq n fun j => X j ω') c ∂μ) -
        (Real.sqrt n)⁻¹ * (∑ k ∈ range n, g₀ (X k ω) - n * ∫ ω', g₀ (X 0 ω') ∂μ)) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hp1 := sum_eq_one_of_measureReal_preimage (hXm 0) hlaw
  have hmain := tendsto_mul_integral_sq_costRemainder hcm hci hp hXm hX hident hlaw hg₀ huniq
  set R : ℕ → Ω → ℝ := fun n ω => costRemainder Q c p g₀ (empiricalFreq n fun j => X j ω)
    with hR
  set T : ℕ → Ω → ℝ := fun n ω => semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c
    with hT
  set L : ℕ → Ω → ℝ := fun n ω => ∑ i, (empiricalFreq n (fun j => X j ω) i - p i) * g₀ i
    with hL
  have hTRL : ∀ n ω, T n ω = semiDiscreteCost Q p c + L n ω + R n ω := fun n ω => by
    simp only [hT, hR, hL, costRemainder]
    ring
  have hRm : ∀ n, Measurable (R n) := fun n =>
    measurable_comp_empiricalFreq hXm (costRemainder Q c p g₀) n
  have hRb : ∀ n, 0 < n → ∀ ω, |R n ω| ≤ 2 * costBound c Q + ∑ i, |g₀ i| := fun n hn ω =>
    abs_costRemainder_le hcm hci (fun i => (hp i).le) hp1 g₀ (empiricalFreq_nonneg n _)
      (sum_empiricalFreq hn _)
  have hRi : ∀ n, 0 < n → Integrable (R n) μ := fun n hn =>
    integrable_of_abs_le (hRm n) (hRb n hn)
  have hLi : ∀ n, Integrable (L n) μ := fun n =>
    integrable_finsetSum _ fun i _ => ((integrable_of_abs_le
      (measurable_comp_empiricalFreq hXm (fun q => q i) n)
      fun ω => abs_empiricalFreq_le n _ i).sub (integrable_const _)).mul_const _
  have hEL : ∀ n, 0 < n → ∫ ω, L n ω ∂μ = 0 := fun n hn => by
    have hfi : ∀ i, Integrable (fun ω => empiricalFreq n (fun j => X j ω) i) μ := fun i =>
      integrable_of_abs_le (measurable_comp_empiricalFreq hXm (fun q => q i) n)
        fun ω => abs_empiricalFreq_le n _ i
    simp only [hL]
    rw [integral_finsetSum]
    swap
    · intro i _
      exact ((hfi i).sub (integrable_const _)).mul_const _
    refine sum_eq_zero fun i _ => ?_
    rw [integral_mul_const, integral_sub (hfi i) (integrable_const _),
      integral_empiricalFreq hXm hident hlaw i hn, integral_const]
    simp
  have hET : ∀ n, 0 < n → ∫ ω, T n ω ∂μ = semiDiscreteCost Q p c + ∫ ω, R n ω ∂μ :=
    fun n hn => by
      simp_rw [hTRL]
      have h1 : ∫ ω, (semiDiscreteCost Q p c + L n ω + R n ω) ∂μ =
          ∫ ω, (semiDiscreteCost Q p c + L n ω) ∂μ + ∫ ω, R n ω ∂μ :=
        integral_add ((integrable_const _).add (hLi n)) (hRi n hn)
      have h2 : ∫ ω, (semiDiscreteCost Q p c + L n ω) ∂μ =
          ∫ _ω, semiDiscreteCost Q p c ∂μ + ∫ ω, L n ω ∂μ :=
        integral_add (integrable_const _) (hLi n)
      rw [h1, h2, hEL n hn, integral_const]
      simp
  -- the linear term
  have hE : ∫ ω, g₀ (X 0 ω) ∂μ = ∑ i, p i * g₀ i := by
    have hindi : ∀ i, Integrable (fun ω => ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω)) μ :=
      fun i => integrable_of_abs_le
        ((measurable_of_countable (({i} : Set ι).indicator (1 : ι → ℝ))).comp (hXm 0))
        fun ω => abs_singleton_indicator_le_one _ _
    have : (fun ω => g₀ (X 0 ω)) =
        fun ω => ∑ i, ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω) * g₀ i :=
      funext fun ω => (sum_indicator_mul g₀ (X 0 ω)).symm
    rw [this, integral_finsetSum _ fun i _ => (hindi i).mul_const _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_indicator_comp hXm i, hlaw i]
  have hlin : ∀ (n : ℕ) (ω : Ω), Real.sqrt n * L n ω =
      (Real.sqrt n)⁻¹ * (∑ k ∈ range n, g₀ (X k ω) - n * ∫ ω', g₀ (X 0 ω') ∂μ) := by
    intro n ω
    have h1 : L n ω = empiricalMean g₀ n (fun j => X j ω) - ∑ i, p i * g₀ i := by
      simp only [hL]
      rw [← sum_empiricalFreq_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h1, hE, empiricalMean]
    calc Real.sqrt n * ((n : ℝ)⁻¹ * ∑ j ∈ range n, g₀ (X j ω) - ∑ i, p i * g₀ i)
        = (Real.sqrt n * (n : ℝ)⁻¹) * ∑ j ∈ range n, g₀ (X j ω) -
            Real.sqrt n * ∑ i, p i * g₀ i := by ring
      _ = (Real.sqrt n)⁻¹ * ∑ j ∈ range n, g₀ (X j ω) -
            ((Real.sqrt n)⁻¹ * n) * ∑ i, p i * g₀ i := by
          rw [sqrt_mul_inv, ← sqrt_eq_inv_sqrt_mul]
      _ = _ := by ring
  -- the difference is `√n (Rₙ − E Rₙ)`
  have hD : ∀ n : ℕ, 0 < n → ∀ ω, Real.sqrt n * (T n ω - ∫ ω', T n ω' ∂μ) -
      (Real.sqrt n)⁻¹ * (∑ k ∈ range n, g₀ (X k ω) - n * ∫ ω', g₀ (X 0 ω') ∂μ) =
      Real.sqrt n * (R n ω - ∫ ω', R n ω' ∂μ) := fun n hn ω => by
    rw [← hlin, hET n hn, hTRL]
    ring
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _)
    ?_ hmain
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpt : ∀ ω, (Real.sqrt n * (T n ω - ∫ ω', T n ω' ∂μ) -
      (Real.sqrt n)⁻¹ * (∑ k ∈ range n, g₀ (X k ω) - n * ∫ ω', g₀ (X 0 ω') ∂μ)) ^ 2 =
      (n : ℝ) * (R n ω - ∫ ω', R n ω' ∂μ) ^ 2 := fun ω => by
    rw [hD n hn ω, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine (integral_congr_ae (Eventually.of_forall hpt)).trans_le ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [← variance_eq_integral (hRm n).aemeasurable]
  exact variance_le_expectation_sq (hRm n).aestronglyMeasurable

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem exists_abs_semiDiscreteCost_empiricalFreq_le [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (n : ℕ) :
    ∃ C, ∀ x : ℕ → ι, |semiDiscreteCost Q (empiricalFreq n x) c| ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨|semiDiscreteCost Q (fun _ => 0) c|, fun x => le_of_eq ?_⟩
    congr 3
    funext i
    simp [empiricalFreq, empiricalMean]
  · exact ⟨costBound c Q, fun x =>
      abs_semiDiscreteCost_le hcm hci (empiricalFreq_nonneg n x) (sum_empiricalFreq hn x)⟩

/-- **Remark 4.4** (p. 949), first claim, for finitely supported `P`:
`n Var 𝒯_c(p̂ₙ, Q) → Var g₀(X₀)`, under the hypotheses of
`tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_general` (general measurable
`Q`-integrable cost, no assumption on ties, uniqueness of the optimal potential up to
constants). The paper assumes a finite moment of order `4 + δ` of `Q`. -/
theorem tendsto_mul_variance_semiDiscreteCost [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i)
    (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₀)
    (huniq : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → ∃ C : ℝ, ∀ i, g i = g₀ i + C) :
    Tendsto (fun n : ℕ => (n : ℝ) *
        Var[fun ω => semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c; μ])
      atTop (𝓝 (Var[fun ω => g₀ (X 0 ω); μ])) := by
  let ξ : ℕ → Ω → ℝ := fun k ω => g₀ (X k ω)
  have hg₀m : Measurable g₀ := measurable_of_countable g₀
  have hξ2 : MemLp (ξ 0) 2 μ := MemLp.of_bound (hg₀m.comp (hXm 0)).aestronglyMeasurable
    (∑ i, |g₀ i|) (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using single_le_sum (f := fun i => |g₀ i|)
        (fun _ _ => abs_nonneg _) (mem_univ (X 0 ω)))
  have hξ2' : ∀ k, MemLp (ξ k) 2 μ := fun k => MemLp.of_bound
    (hg₀m.comp (hXm k)).aestronglyMeasurable (∑ i, |g₀ i|) (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using single_le_sum (f := fun i => |g₀ i|)
        (fun _ _ => abs_nonneg _) (mem_univ (X k ω)))
  have hξind : iIndepFun ξ μ := iIndepFun.comp hX (fun _ => g₀) fun _ => hg₀m
  have hξid : ∀ k, IdentDistrib (ξ k) (ξ 0) μ μ := fun k => (hident k).comp hg₀m
  set T : ℕ → Ω → ℝ := fun n ω => semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c
    with hT
  have hTL : ∀ n, MemLp (T n) 2 μ := fun n => by
    obtain ⟨C, hC⟩ := exists_abs_semiDiscreteCost_empiricalFreq_le hcm hci (Q := Q) n
    exact MemLp.of_bound (measurable_comp_empiricalFreq hXm
      (fun q => semiDiscreteCost Q q c) n).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC _)
  set U : ℕ → Ω → ℝ := fun n ω =>
    (Real.sqrt n)⁻¹ * (∑ k ∈ range n, ξ k ω - n * ∫ ω', ξ 0 ω' ∂μ) with hU
  set W : ℕ → Ω → ℝ := fun n ω => Real.sqrt n * (T n ω - ∫ ω', T n ω' ∂μ) with hW
  have hWL : ∀ n, MemLp (W n) 2 μ := fun n => ((hTL n).sub (memLp_const _)).const_mul _
  have hUL : ∀ n, MemLp (U n) 2 μ := fun n =>
    ((memLp_finsetSum _ fun i _ => hξ2' i).sub (memLp_const _)).const_mul _
  have hDL : ∀ n, MemLp (fun ω => W n ω - U n ω) 2 μ := fun n => (hWL n).sub (hUL n)
  have hvar : ∀ n : ℕ, (n : ℝ) * Var[T n; μ] = ∫ ω, (U n ω + (W n ω - U n ω)) ^ 2 ∂μ := by
    intro n
    rw [variance_eq_integral (hTL n).aestronglyMeasurable.aemeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hW, add_sub_cancel]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hvar' : ∀ n : ℕ, (n : ℝ) *
      Var[fun ω => semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c; μ] =
      ∫ ω, (U n ω + (W n ω - U n ω)) ^ 2 ∂μ := hvar
  simp_rw [hvar']
  refine tendsto_integral_sq_add (fun n => (hUL n).integrable_sq) (fun n => (hDL n).integrable_sq)
    (fun n => ((hUL n).add (hDL n)).integrable_sq) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (integral_sq_inv_sqrt_mul_sum_sub hξ2 hξind hξid hn).symm
  · exact tendsto_integral_sq_sqrt_mul_semiDiscreteCost_sub_sub hcm hci hp hXm hX hident hlaw
      hg₀ huniq

/-- **Remark 4.4** (p. 949), second claim, for finitely supported `P`: the CLT centred at the
mean, `√n (𝒯_c(p̂ₙ, Q) − E 𝒯_c(p̂ₙ, Q)) ⇝ N(0, Var g₀(X₀))`, under the hypotheses of
`tendsto_mul_variance_semiDiscreteCost`. -/
theorem tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_integral [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hp : ∀ i, 0 < p i)
    (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₀)
    (huniq : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → ∃ C : ℝ, ∀ i, g i = g₀ i + C)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => g₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c -
          ∫ ω', semiDiscreteCost Q (empiricalFreq n fun j => X j ω') c ∂μ))
      atTop Y (fun _ => μ) P' := by
  let ξ : ℕ → Ω → ℝ := fun k ω => g₀ (X k ω)
  have hg₀m : Measurable g₀ := measurable_of_countable g₀
  have hξ2 : MemLp (ξ 0) 2 μ := MemLp.of_bound (hg₀m.comp (hXm 0)).aestronglyMeasurable
    (∑ i, |g₀ i|) (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using single_le_sum (f := fun i => |g₀ i|)
        (fun _ _ => abs_nonneg _) (mem_univ (X 0 ω)))
  have hξind : iIndepFun ξ μ := iIndepFun.comp hX (fun _ => g₀) fun _ => hg₀m
  have hξid : ∀ k, IdentDistrib (ξ k) (ξ 0) μ μ := fun k => (hident k).comp hg₀m
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := μ) (X := ξ) hY hξ2 hξind hξid
  have hTm : ∀ n, Measurable fun ω => semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c :=
    fun n => measurable_comp_empiricalFreq hXm (fun q => semiDiscreteCost Q q c) n
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Y hclt ?_ fun n =>
    (measurable_const.mul ((hTm n).sub measurable_const)).aemeasurable
  refine tendstoInMeasure_zero_of_integral_sq (fun n => ?_)
    (tendsto_integral_sq_sqrt_mul_semiDiscreteCost_sub_sub hcm hci hp hXm hX hident hlaw hg₀
      huniq)
  obtain ⟨C, hC⟩ := exists_abs_semiDiscreteCost_empiricalFreq_le hcm hci (Q := Q) n
  have hTL : MemLp (fun ω => semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c) 2 μ :=
    MemLp.of_bound (hTm n).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC _)
  have hUL : MemLp (fun ω => (Real.sqrt n)⁻¹ * (∑ k ∈ range n, ξ k ω - n * ∫ ω', ξ 0 ω' ∂μ))
      2 μ := ((memLp_finsetSum _ fun k _ => MemLp.of_bound
        (hg₀m.comp (hXm k)).aestronglyMeasurable (∑ i, |g₀ i|)
        (Eventually.of_forall fun ω => by
          simpa [Real.norm_eq_abs] using single_le_sum (f := fun i => |g₀ i|)
            (fun _ _ => abs_nonneg _) (mem_univ (X k ω)))).sub (memLp_const _)).const_mul _
  exact (((hTL.sub (memLp_const _)).const_mul _).sub hUL).integrable_sq

end Probability

/-! ### The quadratic cost (the paper's setting) -/

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} {S : Set E}
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ι}

/-- **Remark 4.4** (p. 949), first claim, in the paper's setting for finitely supported `P`:
for the quadratic cost, `Q` satisfying (3) with a finite second moment, atoms `xᵢ` that need not
be distinct, all `pᵢ > 0` and an optimal potential `g₀`, `n Var W₂²(P̂ₙ, Q) → Var g₀(X₀)`.
Uniqueness of the potential up to constants is `exists_const_of_isMaxOn_sq`. The paper assumes a
finite moment of order `4 + δ`. Non-vacuity: `posDensityOnConvex_uniformIcc01` with two
distinct atoms. -/
theorem tendsto_mul_variance_semiDiscreteCost_sq (μ : Measure E) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure Q] (hQ : PosDensityOnConvex μ Q S)
    (h2 : Integrable (fun y => ‖y‖ ^ 2) Q) {x : ι → E}
    (hp : ∀ i, 0 < p i) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hlaw : ∀ i, P.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p (fun i y => ‖x i - y‖ ^ 2) Q) Set.univ g₀) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => semiDiscreteCost Q
        (empiricalFreq n fun j => X j ω) (fun i y => ‖x i - y‖ ^ 2); P])
      atTop (𝓝 (Var[fun ω => g₀ (X 0 ω); P])) :=
  tendsto_mul_variance_semiDiscreteCost
    (fun _ => ((continuous_const.sub continuous_id).norm.pow 2).measurable)
    (fun i => integrable_norm_sub_sq h2 (x i)) hp hXm hX hident hlaw hg₀
    (fun _ hg => exists_const_of_isMaxOn_sq μ hQ h2 hp
      (sum_eq_one_of_measureReal_preimage (hXm 0) hlaw) hg₀ hg)

/-- **Remark 4.4** (p. 949), second claim, in the paper's setting for finitely supported `P`:
under the hypotheses of `tendsto_mul_variance_semiDiscreteCost_sq`,
`√n (W₂²(P̂ₙ, Q) − E W₂²(P̂ₙ, Q)) ⇝ N(0, Var g₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_integral_sq (μ : Measure E)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure Q] (hQ : PosDensityOnConvex μ Q S)
    (h2 : Integrable (fun y => ‖y‖ ^ 2) Q) {x : ι → E}
    (hp : ∀ i, 0 < p i) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hlaw : ∀ i, P.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p (fun i y => ‖x i - y‖ ^ 2) Q) Set.univ g₀)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => g₀ (X 0 ω); P]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) (fun i y => ‖x i - y‖ ^ 2) -
          ∫ ω', semiDiscreteCost Q (empiricalFreq n fun j => X j ω')
            (fun i y => ‖x i - y‖ ^ 2) ∂P))
      atTop Y (fun _ => P) P' :=
  tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_integral
    (fun _ => ((continuous_const.sub continuous_id).norm.pow 2).measurable)
    (fun i => integrable_norm_sub_sq h2 (x i)) hp hXm hX hident hlaw hg₀
    (fun _ hg => exists_const_of_isMaxOn_sq μ hQ h2 hp
      (sum_eq_one_of_measureReal_preimage (hXm 0) hlaw) hg₀ hg) hY

end Quadratic

/-! ### Non-vacuity with ties -/

section DiracExample

/-- **Remark 4.4, non-vacuity with ties**: for `Q = δ₀`, atoms `0, 1`, weights `p₀, 1 − p₀`
(`0 < p₀ < 1`) and the quadratic cost, `n Var 𝒯(p̂ₙ, δ₀) → p₀ (1 − p₀)`, a nonzero limit,
although all the mass of `Q` lies on a tie (`not_noTies_dirac_twoPoint`). -/
theorem tendsto_mul_variance_dirac_twoPoint {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 2} (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = (![p₀, 1 - p₀] : Fin 2 → ℝ) i) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => semiDiscreteCost (Measure.dirac (0 : ℝ))
        (empiricalFreq n fun j => X j ω) twoPointCost; μ]) atTop (𝓝 (p₀ * (1 - p₀))) := by
  obtain ⟨g₀, hg₀, hdiff, huniq⟩ := dirac_twoPoint_optimalPotential h0 h1
  have hp : ∀ i, 0 < (![p₀, 1 - p₀] : Fin 2 → ℝ) i := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h0, by linarith⟩
  have hvar : Var[fun ω => g₀ (X 0 ω); μ] = p₀ * (1 - p₀) := by
    rw [variance_comp_fin_two (hXm 0) (by simpa using hlaw 0) g₀, hdiff]
    ring
  rw [← hvar]
  exact tendsto_mul_variance_semiDiscreteCost measurable_twoPointCost
    integrable_twoPointCost_dirac hp hXm hX hident hlaw hg₀ huniq

end DiracExample

end EmpiricalProcess.DelBarrioLoubes
