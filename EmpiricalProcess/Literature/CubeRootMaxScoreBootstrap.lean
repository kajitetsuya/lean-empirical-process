/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScore
import EmpiricalProcess.Literature.CubeRootThresholdBootstrap

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1: the bootstrap for maximum score

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (10) (p. 2210), for the
maximum score estimator of Section 4.1 (pp. 2211–2212) with one free coefficient (`d = 1`), and
its Supplemental Material, Section A.2 (Condition MS and Corollary MS, pp. 14–17).

`EmpiricalProcess.Literature.CubeRootMaxScore` proves display (9) for
`m_MS(z, θ) = (2y − 1) 1(x₁ + x₂θ ≥ 0)` through the representation
`m_MS = c + τ 1(t ≤ θ) + σ 1(x₂ < 0, x₁ + x₂θ = 0)` (`msCrit_eq`), whose last (tie) term vanishes
for every `θ` outside a null event of the data. (The tie term arises from the threshold
representation used here; the paper verifies CRA for `m_MS` directly.) In a bootstrap sample
the same data point is drawn repeatedly, so the tie term of `M̂*ₙ` at a given `θ` is bounded by
the largest multiplicity of a resampled index divided by `n`. This file shows that the largest
multiplicity in Efron's resampling is `o_P(n^{1/3})` (from the bound `P(max ≥ k) ≤ n/k!`), so the
tie term is `o_P(rₙ⁻²)`, and deduces display (10) for the paper's estimator, reshaped bootstrap
criterion and numerical derivative estimator from the threshold version
`condWeakConvOuterProb_thrBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootThresholdBootstrap`).

## Main declarations

* `bootCount`, `efronMeasure_le_bootCount_le`, `efronMeasure_exists_le_bootCount_le`,
  `tendsto_efronMeasure_exists_le_bootCount`: multiplicities in Efron's resampling,
  `P(#{j : w_j = i} ≥ k) ≤ 1/k!`, `P(max_i #{j : w_j = i} ≥ k) ≤ n/k!`, and
  `P(max_i #{j : w_j = i} ≥ c n^{1/3}) → 0`.
* `abs_sum_msTie_boot_le`, `abs_reshape_msCrit_sub_le`, `abs_ndHessian_msCrit_sub_le`: the effect
  of the tie term on the bootstrap criterion, the reshaped criterion and `H̃ₙ^{ND}`.
* `condWeakConvOuterProb_msBootstrap_argmax`: **Theorem 1, display (10), for the maximum score
  estimator**, with no literature hypotheses.
* `msSampleMax`, `msBootMax`: a measurable exact maximizer of `M̂ₙ` and a measurable near
  maximizer of the reshaped bootstrap criterion over `Θ = [a, b]` (`exists_ermCand_sub_eq_of_ne`:
  candidate points for step criteria whose values at the jumps are arbitrary).
* `condWeakConvOuterProb_msExample_bootstrap_argmax`: display (10) for the concrete law
  `msExample` of `weakConv_msExample_argmax`, with no hypotheses.

## Deviations

* Condition MS is used in the form of `weakConv_msEstimator_argmax` (see
  `EmpiricalProcess.Literature.CubeRootMaxScore`).
* The estimator of `H₀` is the generic numerical derivative estimator `H̃ₙ^{ND}` of Section 3.1,
  not the example-specific kernel estimator `H̃ₙ^{MS}` or the plug-in estimator of p. 2212.
* The conclusion is existential in the limit process, as in `weakConv_msEstimator_argmax`.

## Not formalized

Lemma MS (ii) and Sections 4.2–4.3. Lemma MS (i) for `H̃ₙ^{MS}` (under a stronger bandwidth
condition) and display (10) with `H̃ₙ^{MS}` are in
`EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessian` and
`EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap`. Display (9) for `d ≥ 1` is in
`EmpiricalProcess.Literature.CubeRootMaxScoreMulti`, and display (10) for `d ≥ 1` is
`condWeakConvOuterProb_msVecBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreMultiBootstrap`).
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal Nat

/-! ### Multiplicities in Efron's resampling -/

section Multiplicity

/-- The number of times the index `i` is drawn by the resampling map `w`:
`#{j : w j = i}`. -/
def bootCount {n : ℕ} (w : Fin n → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => w j = i).card

/-- `P(w_j = i for all j ∈ S) = n^{−|S|}` under Efron's resampling measure. -/
theorem efronMeasure_forall_mem_eq {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    efronMeasure n {w | ∀ j ∈ S, w j = i} = ((n : ℝ≥0∞)⁻¹) ^ S.card := by
  classical
  have hn : Nonempty (Fin n) := ⟨i⟩
  have hset : {w : Fin n → Fin n | ∀ j ∈ S, w j = i} =
      Set.pi univ fun j => if j ∈ S then ({i} : Set (Fin n)) else univ := by
    ext w
    simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
    refine ⟨fun h j => ?_, fun h j hj => ?_⟩
    · by_cases hj : j ∈ S
      · simp [hj, h j hj]
      · simp [hj]
    · simpa [hj] using h j
  have hsing : unifLaw (id : Fin n → Fin n) {i} = (n : ℝ≥0∞)⁻¹ := by
    simp only [unifLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Fintype.card_fin, smul_eq_mul, id]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  have : ∀ _ : Fin n, IsProbabilityMeasure (unifLaw (id : Fin n → Fin n)) := fun _ =>
    isProbabilityMeasure_unifLaw _
  rw [hset, efronMeasure, Measure.pi_pi]
  have : ∀ j, unifLaw (id : Fin n → Fin n) (if j ∈ S then ({i} : Set (Fin n)) else univ) =
      if j ∈ S then (n : ℝ≥0∞)⁻¹ else 1 := by
    intro j
    split_ifs
    · exact hsing
    · exact unifLaw_univ _
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **A tail bound for the multiplicity of a resampled index**:
`P(#{j : w_j = i} ≥ k) ≤ C(n, k) n^{−k} ≤ 1/k!`. -/
theorem efronMeasure_le_bootCount_le {n : ℕ} (i : Fin n) (k : ℕ) :
    efronMeasure n {w | k ≤ bootCount w i} ≤ ENNReal.ofReal (1 / (k ! : ℝ)) := by
  classical
  have hn : 0 < n := Fin.pos i
  have hsub : {w : Fin n → Fin n | k ≤ bootCount w i} ⊆
      ⋃ S ∈ Finset.univ.powersetCard k, {w | ∀ j ∈ S, w j = i} := by
    intro w hw
    obtain ⟨S, hS, hSk⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ.filter fun j : Fin n => w j = i) hw
    refine mem_iUnion₂.2 ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hSk⟩, ?_⟩
    intro j hj
    exact (Finset.mem_filter.1 (hS hj)).2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp_rw [efronMeasure_forall_mem_eq]
  have hcard : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ((n : ℝ≥0∞)⁻¹) ^ S.card =
      ((n : ℝ≥0∞)⁻¹) ^ k := fun S hS => by rw [(Finset.mem_powersetCard.1 hS).2]
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : ((n.choose k : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹) ^ k =
      ENNReal.ofReal ((n.choose k : ℝ) * ((n : ℝ)⁻¹) ^ k) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow
      (inv_nonneg.2 hnpos.le), ENNReal.ofReal_inv_of_pos hnpos, ENNReal.ofReal_natCast]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := Nat.choose_le_pow_div (α := ℝ) k n
  have hk : (0 : ℝ) < k ! := Nat.cast_pos.2 (Nat.factorial_pos k)
  calc (n.choose k : ℝ) * ((n : ℝ)⁻¹) ^ k ≤ (n : ℝ) ^ k / k ! * ((n : ℝ)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ = 1 / k ! := by
        rw [inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (by positivity)]

/-- **The largest multiplicity in Efron's resampling**:
`P(max_i #{j : w_j = i} ≥ k) ≤ n/k!`. -/
theorem efronMeasure_exists_le_bootCount_le (n k : ℕ) :
    efronMeasure n {w | ∃ i, k ≤ bootCount w i} ≤ ENNReal.ofReal (n / (k ! : ℝ)) := by
  have hsub : {w : Fin n → Fin n | ∃ i, k ≤ bootCount w i} =
      ⋃ i, {w | k ≤ bootCount w i} := by ext; simp
  rw [hsub]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => efronMeasure_le_bootCount_le i k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **The largest multiplicity in Efron's resampling is `o_P(n^{1/3})`**: for every `c > 0`,
`P(max_i #{j : w_j = i} ≥ c n^{1/3}) → 0`, from the bound `n/k!` of
`efronMeasure_exists_le_bootCount_le` with `k = ⌈c n^{1/3}⌉`. -/
theorem tendsto_efronMeasure_exists_le_bootCount {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => efronMeasure n
      {w | ∃ i, c * (n : ℝ) ^ (1 / 3 : ℝ) ≤ bootCount w i}) atTop (𝓝 0) := by
  set k : ℕ → ℕ := fun n => ⌈c * (n : ℝ) ^ (1 / 3 : ℝ)⌉₊ with hkdef
  have hr : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp hr
  have hfac : Tendsto (fun n => (8 : ℝ) ^ k n / ((k n)! : ℝ) / c ^ 3) atTop (𝓝 0) := by
    have := ((FloorSemiring.tendsto_pow_div_factorial_atTop (8 : ℝ)).comp hk).div_const (c ^ 3)
    simpa using this
  have hbound : ∀ n : ℕ, (n : ℝ) / ((k n)! : ℝ) ≤ (8 : ℝ) ^ k n / ((k n)! : ℝ) / c ^ 3 := by
    intro n
    have hkf : (0 : ℝ) < (k n)! := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hc3 : 0 < c ^ 3 := by positivity
    have h1 : c * (n : ℝ) ^ (1 / 3 : ℝ) ≤ k n := Nat.le_ceil _
    have h3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    have h2 : c ^ 3 * n ≤ (k n : ℝ) ^ 3 := by
      rw [← h3, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 3
    have h4 : (k n : ℝ) ^ 3 ≤ 8 ^ k n := by
      have : (k n : ℝ) ≤ 2 ^ k n := by exact_mod_cast (Nat.lt_two_pow_self).le
      calc (k n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ k n) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ = 8 ^ k n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_div, div_le_div_iff₀ hkf (by positivity)]
    nlinarith
  have hreal : Tendsto (fun n : ℕ => (n : ℝ) / ((k n)! : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfac
      (fun n => by positivity) hbound
  have hE := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun _ => zero_le)
    fun n => (measure_mono fun w hw => ?_).trans (efronMeasure_exists_le_bootCount_le n (k n))
  obtain ⟨i, hi⟩ := hw
  exact ⟨i, Nat.ceil_le.2 hi⟩

end Multiplicity

/-! ### Ties in the bootstrap sample -/

section Ties

/-- The tie-free samples `msNoTies n` form a measurable set. -/
theorem measurableSet_msNoTies (n : ℕ) : MeasurableSet (msNoTies n) := by
  have : msNoTies n = ⋂ i : Fin n, ⋂ j : Fin n, {x : Fin n → Bool × ℝ × ℝ | i ≠ j →
      ¬ ((x i).2.2 < 0 ∧ (x j).2.2 < 0 ∧ msT (x i) = msT (x j))} := by
    ext x; simp [msNoTies]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, true_implies]
    refine MeasurableSet.compl (s := {x : Fin n → Bool × ℝ × ℝ | (x i).2.2 < 0 ∧
      (x j).2.2 < 0 ∧ msT (x i) = msT (x j)}) ?_
    have h1 : Measurable fun x : Fin n → Bool × ℝ × ℝ => (x i).2.2 := by fun_prop
    have h2 : Measurable fun x : Fin n → Bool × ℝ × ℝ => (x j).2.2 := by fun_prop
    exact (measurableSet_lt h1 (measurable_const (a := (0 : ℝ)))).inter
      ((measurableSet_lt h2 (measurable_const (a := (0 : ℝ)))).inter (measurableSet_eq_fun
        (measurable_msT.comp (measurable_pi_apply i))
        (measurable_msT.comp (measurable_pi_apply j))))

/-- **The tie term of a bootstrap sample**: outside ties in the data, at each `θ` the tie terms
of the bootstrap sample `x_{w_1}, …, x_{w_n}` come from a single data point, so
`|∑ⱼ σ_{w_j} 1(x₂_{w_j} < 0, x₁_{w_j} + x₂_{w_j}θ = 0)|` is at most its multiplicity
`#{j : w_j = i}`. -/
theorem abs_sum_msTie_boot_le {n : ℕ} {x : Fin n → Bool × ℝ × ℝ} (hx : x ∈ msNoTies n)
    (w : Fin n → Fin n) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i, (bootCount w i : ℝ) ≤ K) (θ : ℝ) :
    |∑ j, msTie θ (x (w j))| ≤ K := by
  classical
  by_cases h : ∃ j0, msTie θ (x (w j0)) ≠ 0
  · obtain ⟨j0, hj0⟩ := h
    have hfilt : ∑ j ∈ Finset.univ.filter (fun j => w j = w j0), msTie θ (x (w j)) =
        ∑ j, msTie θ (x (w j)) := by
      refine Finset.sum_filter_of_ne fun j _ hj => ?_
      by_contra hne
      have h1 := msTie_ne_zero hj
      have h2 := msTie_ne_zero hj0
      exact hx (w j) (w j0) hne ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩
    rw [← hfilt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => abs_msTie_le_one θ (x (w j))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hK (w j0)
  · push Not at h
    rw [Finset.sum_eq_zero fun j _ => h j, abs_zero]; exact hK0

/-- The paper's sample criterion is the threshold criterion plus the tie term. -/
theorem sampleMean_msCrit_eq {n : ℕ} (z : Fin n → Bool × ℝ × ℝ) (θ : ℝ) :
    sampleMean (fun z θ => msCrit θ z) z θ =
      sampleMean (fun z θ => thrCrit msC msTau msT θ z) z θ + (n : ℝ)⁻¹ * ∑ i, msTie θ (z i) := by
  unfold sampleMean
  simp_rw [msCrit_eq]
  rw [Finset.sum_add_distrib]; ring

/-- **The reshaped bootstrap criteria differ by the tie terms**: for the same `θ̂` and `H̃`,
`M̃*ₙ^{MS}(θ) − M̃*ₙ^{thr}(θ) = n⁻¹∑ⱼ tie(x_{w_j}) − n⁻¹∑ᵢ tie(xᵢ)`, bounded by `(K + 1)/n`
outside ties when every multiplicity is at most `K`. -/
theorem abs_reshape_msCrit_sub_le {n : ℕ} {x : Fin n → Bool × ℝ × ℝ} (hx : x ∈ msNoTies n)
    (w : Fin n → Fin n) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i, (bootCount w i : ℝ) ≤ K) (θh : ℝ)
    (H : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (θ : ℝ) :
    |reshape (sampleMean (fun z θ => msCrit θ z) (fun j => x (w j)))
        (sampleMean (fun z θ => msCrit θ z) x) θh H θ -
      reshape (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun j => x (w j)))
        (sampleMean (fun z θ => thrCrit msC msTau msT θ z) x) θh H θ| ≤ (K + 1) / n := by
  have e : reshape (sampleMean (fun z θ => msCrit θ z) (fun j => x (w j)))
        (sampleMean (fun z θ => msCrit θ z) x) θh H θ -
      reshape (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun j => x (w j)))
        (sampleMean (fun z θ => thrCrit msC msTau msT θ z) x) θh H θ =
      (n : ℝ)⁻¹ * ∑ j, msTie θ (x (w j)) - (n : ℝ)⁻¹ * ∑ i, msTie θ (x i) := by
    unfold reshape
    rw [sampleMean_msCrit_eq, sampleMean_msCrit_eq]; ring
  rw [e]
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have h1 : |(n : ℝ)⁻¹ * ∑ j, msTie θ (x (w j))| ≤ (n : ℝ)⁻¹ * K := by
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (abs_sum_msTie_boot_le hx w hK0 hK θ) hn
  have h2 : |(n : ℝ)⁻¹ * ∑ i, msTie θ (x i)| ≤ (n : ℝ)⁻¹ * 1 := by
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (abs_sum_msTie_le_one hx θ) hn
  calc _ ≤ |(n : ℝ)⁻¹ * ∑ j, msTie θ (x (w j))| + |(n : ℝ)⁻¹ * ∑ i, msTie θ (x i)| :=
        abs_sub _ _
    _ ≤ (n : ℝ)⁻¹ * K + (n : ℝ)⁻¹ * 1 := add_le_add h1 h2
    _ = (K + 1) / n := by ring

/-- **The numerical derivative estimators differ by at most `1/(nε²)`** outside ties:
`|H̃^{ND}(M̂ₙ^{MS}) − H̃^{ND}(M̂ₙ^{thr})| ≤ 1/(nε²)`. -/
theorem abs_ndHessian_msCrit_sub_le {n : ℕ} {x : Fin n → Bool × ℝ × ℝ} (hx : x ∈ msNoTies n)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |ndHessian (sampleMean (fun z θ => msCrit θ z) x) θ ε -
      ndHessian (sampleMean (fun z θ => thrCrit msC msTau msT θ z) x) θ ε| ≤
        1 / (n * ε ^ 2) := by
  set D : ℝ → ℝ := fun u => sampleMean (fun z θ => msCrit θ z) x u -
    sampleMean (fun z θ => thrCrit msC msTau msT θ z) x u with hD
  have hDb : ∀ u, |D u| ≤ (n : ℝ)⁻¹ := fun u => abs_sampleMean_msCrit_sub_le hx u
  have e : ndHessian (sampleMean (fun z θ => msCrit θ z) x) θ ε -
      ndHessian (sampleMean (fun z θ => thrCrit msC msTau msT θ z) x) θ ε =
      -(D (θ + 2 * ε) - 2 * D θ + D (θ - 2 * ε)) / (4 * ε ^ 2) := by
    simp only [ndHessian, hD]; ring
  have hε2 : 0 < 4 * ε ^ 2 := by positivity
  rw [e, abs_div, abs_neg, abs_of_pos hε2]
  have h1 := hDb (θ + 2 * ε)
  have h2 := hDb θ
  have h3 := hDb (θ - 2 * ε)
  have hsum : |D (θ + 2 * ε) - 2 * D θ + D (θ - 2 * ε)| ≤ 4 * (n : ℝ)⁻¹ := by
    rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, mul_zero] at hsum
    simp only [Nat.cast_zero, zero_mul, div_zero]
    rw [div_le_iff₀ hε2]; linarith [abs_nonneg (D (θ + 2 * ε) - 2 * D θ + D (θ - 2 * ε))]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [div_le_div_iff₀ hε2 (by positivity)]
  calc |D (θ + 2 * ε) - 2 * D θ + D (θ - 2 * ε)| * (n * ε ^ 2) ≤
      4 * (n : ℝ)⁻¹ * (n * ε ^ 2) := by gcongr
    _ = 1 * (4 * ε ^ 2) := by field_simp

/-- `2/n ≤ ε/(n^{1/3})²` for all large `n`. -/
private theorem eventually_two_div_le_div_rpow_sq {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 / (n : ℝ) ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (2 / ε), eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hεr : 2 ≤ ε * r := by
    rw [div_le_iff₀ hε] at hn; linarith
  rw [← hr3, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 hεr)]

end Ties

/-! ### Display (10) for the maximum score estimator -/

section Display10

/-- **Theorem 1, display (10), for the maximum score estimator of Section 4.1 with one free
coefficient** (Cattaneo, Jansson and Nagasawa (2020), pp. 2210–2212; Corollary MS,
Supplemental Material p. 15): `z = (y, x₁, x₂)`, `m_MS(z, θ) = (2y − 1) 1(x₁ + x₂θ ≥ 0)`
(`msCrit`), `qₙ = 1`, `rₙ = n^{1/3}`. For i.i.d. data `Xᵢ ∼ P` on `(Ω, μ)`, a measurable
`θ̂ₙ ∈ Θ` maximizing `M̂ₙ(θ) = n⁻¹∑ᵢ m_MS(Xᵢ, θ)` up to `o_P(rₙ⁻²)`, the numerical derivative
estimator `H̃ₙ = −(M̂ₙ(θ̂ₙ + 2εₙ) − 2M̂ₙ(θ̂ₙ) + M̂ₙ(θ̂ₙ − 2εₙ))/(4εₙ²)` of Section 3.1
(`ndHessianBilin`; `εₙ → 0`, `n^{1/3}εₙ → ∞`, i.e. `nεₙ³ → ∞` as on p. 2212), Efron's
resampling `w ∼ efronMeasure n` and a jointly measurable `θ̃*ₙ ∈ Θ` maximizing the paper's
reshaped bootstrap criterion `M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½H̃ₙ(θ − θ̂ₙ)²` (with `m_MS`
throughout) up to `o_P(rₙ⁻²)`, there are a probability space `(Ω', P')`, a two-sided Brownian
motion `G₀` with variance parameter `f(θ₀)` (covariance `f(θ₀) min(|s|, |u|) 1(sgn s = sgn u)`,
every path continuous) and a measurable `sl`, almost surely the unique maximizer of
`s ↦ G₀(s) + ½ d'(θ₀) s²`, such that `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P sl` conditionally on the data, in
outer probability. By `weakConv_msEstimator_argmax` the same law is the limit of
`n^{1/3}(θ̂ₙ − θ₀)`.

**Conditions**: those of `weakConv_msEstimator_argmax` (a form of Condition MS, p. 14), on
`F(θ) = P(x₂ ≠ 0, −x₁/x₂ ≤ θ)` (`msF`) and `M_MS(θ) = E m_MS(z, θ)`.

**Method.** `m_MS = c + τ 1(t ≤ θ) + tie` (`msCrit_eq`), and
`condWeakConvOuterProb_thrBootstrap_argmax` applies to the threshold part with
`F_{|τ|} = F_{τ²} = F`. The tie term needs no condition beyond the continuity of `F`: outside
the null event of ties in the data (`measure_msNoTies_compl`), at each `θ` the tie terms of the
bootstrap sample come from a single data point, so they change `M̂*ₙ` by at most
`max_i #{j : w_j = i}/n` (`abs_sum_msTie_boot_le`), which is `o_P(n^{−2/3})` because the
largest multiplicity in Efron's resampling is `o_P(n^{1/3})`
(`tendsto_efronMeasure_exists_le_bootCount`); they change `M̂ₙ` by at most `1/n` and `H̃ₙ` by at
most `1/(nεₙ²) → 0` (`abs_ndHessian_msCrit_sub_le`). Hence near maximizers of the paper's
criteria are near maximizers of the threshold criteria, and `H̃ₙ − H̃ₙ^{ND,thr} →_P 0`.
The tie term arises from the threshold representation used here; the paper verifies CRA for
`m_MS` directly.

**Literature input.** None.

**Deviations.** As in `weakConv_msEstimator_argmax`; the Hessian estimator is the generic
`H̃ₙ^{ND}`, not the example-specific kernel estimator `H̃ₙ^{MS}` or the plug-in estimator of
p. 2212.

**Non-vacuity.** `condWeakConvOuterProb_msExample_bootstrap_argmax`. -/
theorem condWeakConvOuterProb_msBootstrap_argmax (P : Measure (Bool × ℝ × ℝ))
    [IsProbabilityMeasure P]
    {Θ : Set ℝ} (hΘ : IsCompact Θ) {θ0 η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    (hF : Continuous (msF P)) {f : ℝ → ℝ} (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (msF P) (f θ) θ)
    (hfc : ContinuousOn f (ball θ0 η)) {d d' : ℝ → ℝ}
    (hDd : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ∫ z, msCrit θ z ∂P) (d θ) θ)
    (hdd : ∀ θ ∈ ball θ0 η, HasDerivAt d (d' θ) θ) (hd'c : ContinuousAt d' θ0)
    (hd'0 : d' θ0 ≠ 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCrit θ z ∂P < ∫ z, msCrit θ0 z ∂P)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × ℝ} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → ℝ} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msCrit (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCrit θ (X i ω)}) atTop (𝓝 0))
    {εn : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < εn n) (hε0 : Tendsto εn atTop (𝓝 0))
    (hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * εn n) atTop atTop)
    {θt : ∀ n, Ω → (Fin n → Fin n) → ℝ} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (ndHessianBilin (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (εn n)) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (ndHessianBilin (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (εn n)) θ}) atTop (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov (f θ0)) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
        G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2) ∧
      CondWeakConvOuterProb μ
        (fun n ω => (efronMeasure n).map fun w =>
          (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) := by
  have hXn : ∀ n, Measurable fun ω (i : Fin n) => X i ω := fun n =>
    measurable_pi_iff.mpr fun (i : Fin n) => hX i
  have hnull : ∀ n, μ {ω | (fun i : Fin n => X i ω) ∉ msNoTies n} = 0 := by
    intro n
    change μ ((fun ω (i : Fin n) => X i ω) ⁻¹' (msNoTies n)ᶜ) = 0
    rw [← Measure.map_apply (hXn n) (measurableSet_msNoTies n).compl, hlawn n]
    exact measure_msNoTies_compl P hF n
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hr3 : ∀ n : ℕ, ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := fun n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  -- the population conditions for the threshold part
  have hM : (fun θ => ∫ z, msCrit θ z ∂P) = fun θ => ∫ z, thrCrit msC msTau msT θ z ∂P :=
    funext fun θ => integral_msCrit_eq P hF θ
  have hF1 := thrCdf_abs_msTau P
  have hF2 := thrCdf_sq_msTau P
  have hF' : Continuous (thrCdf P (fun z => |msTau z|) msT) := by rw [hF1]; exact hF
  have hFd' : ∀ θ ∈ ball θ0 η, HasDerivAt (thrCdf P (fun z => |msTau z|) msT) (f θ) θ := by
    rw [hF1]; exact hFd
  have hFd2 : ∀ θ ∈ ball θ0 η, HasDerivAt (thrCdf P (fun z => msTau z ^ 2) msT) (f θ) θ := by
    rw [hF2]; exact hFd
  have hf2c : ContinuousAt f θ0 := hfc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hη))
  have hDd' : ∀ θ ∈ ball θ0 η,
      HasDerivAt (fun θ => ∫ z, thrCrit msC msTau msT θ z ∂P) (d θ) θ := by
    rw [← hM]; exact hDd
  have huniq' : ∀ θ ∈ Θ, θ ≠ θ0 →
      ∫ z, thrCrit msC msTau msT θ z ∂P < ∫ z, thrCrit msC msTau msT θ0 z ∂P := by
    intro θ hθ hne
    rw [← integral_msCrit_eq P hF, ← integral_msCrit_eq P hF]
    exact huniq θ hθ hne
  -- near maximization of `θ̂ₙ` for the threshold criterion
  have hnear' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, thrCrit msC msTau msT (θhat n ω) (X i ω) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, thrCrit msC msTau msT θ (X i ω)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hnear (ε / 2) (by linarith)) (Eventually.of_forall fun n => zero_le) ?_
    filter_upwards [eventually_two_div_le_div_rpow_sq (half_pos hε)] with n hn
    set r := (n : ℝ) ^ (1 / 3 : ℝ)
    refine (measure_mono (t := {ω | ∃ θ ∈ Θ,
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCrit (θhat n ω) (X i ω) + ε / 2 / r ^ 2 <
          (n : ℝ)⁻¹ * ∑ i : Fin n, msCrit θ (X i ω)} ∪
        {ω | (fun i : Fin n => X i ω) ∉ msNoTies n}) ?_).trans
      ((measure_union_le _ _).trans ?_)
    · rintro ω ⟨θ, hθ, hlt⟩
      by_cases hx : (fun i : Fin n => X i ω) ∈ msNoTies n
      · left
        refine ⟨θ, hθ, ?_⟩
        have h1 := abs_le.1 (abs_sampleMean_msCrit_sub_le hx (θhat n ω))
        have h2 := abs_le.1 (abs_sampleMean_msCrit_sub_le hx θ)
        beta_reduce at h1 h2
        have h3 : 2 * (n : ℝ)⁻¹ ≤ ε / 2 / r ^ 2 := by
          rw [← div_eq_mul_inv]; exact hn
        have h4 : ε / r ^ 2 = ε / 2 / r ^ 2 + ε / 2 / r ^ 2 := by ring
        linarith
      · right; exact hx
    · rw [hnull n, add_zero]
  -- the Hessian estimators
  have hHt : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ε <
      |ndHessian (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i ω)) (θhat n ω)
          (εn n) -
        ndHessian (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun i : Fin n => X i ω))
          (θhat n ω) (εn n)|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrε.eventually_ge_atTop (1 / ε + 1), hr.eventually_ge_atTop 1, hεpos,
      eventually_gt_atTop 0] with n h1 h2 h3 h4
    symm
    refine measure_mono_null (fun ω hω => ?_) (hnull n)
    intro hx
    have hb := abs_ndHessian_msCrit_sub_le hx (θhat n ω) h3
    set r := (n : ℝ) ^ (1 / 3 : ℝ)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h4
    have hpos : 0 < (n : ℝ) * εn n ^ 2 := by positivity
    have key : 1 / ((n : ℝ) * εn n ^ 2) < ε := by
      rw [div_lt_iff₀ hpos]
      have e : (n : ℝ) * εn n ^ 2 = r * (r * εn n) ^ 2 := by rw [← hr3 n]; ring
      rw [e]
      have hA : 1 ≤ 1 / ε + 1 := by have := one_div_pos.2 hε; linarith
      have s1 : 1 / ε + 1 ≤ (r * εn n) ^ 2 := by nlinarith
      have s2 : (r * εn n) ^ 2 ≤ r * (r * εn n) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h2
      have s3 : ε * (1 / ε + 1) = 1 + ε := by field_simp
      nlinarith
    exact absurd (lt_of_lt_of_le hω hb) (not_lt.2 key.le)
  -- near maximization of `θ̃*ₙ` for the threshold criterion
  have hnearb' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1)
          (ndHessianBilin (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (εn n)) (θt n p.1 p.2) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1)
          (ndHessianBilin (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (εn n)) θ}) atTop (𝓝 0) := by
    intro ε hε
    have hcount := tendsto_efronMeasure_exists_le_bootCount (c := ε / 8) (by positivity)
    have h := (hnearb (ε / 2) (half_pos hε)).add hcount
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun n => zero_le) ?_
    filter_upwards [eventually_two_div_le_div_rpow_sq (ε := ε / 4) (by positivity),
      eventually_gt_atTop 0] with n hn hn0
    set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
    set H : (Ω × (Fin n → Fin n)) → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun p =>
      ndHessianBilin (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i p.1))
        (θhat n p.1) (εn n) with hHdef
    set A := {p : Ω × (Fin n → Fin n) | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (H p) (θt n p.1 p.2) + ε / 2 / r ^ 2 <
        reshape (sampleMean (fun z θ => msCrit θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (H p) θ} with hAdef
    set B : Set (Ω × (Fin n → Fin n)) :=
      {ω | (fun i : Fin n => X i ω) ∉ msNoTies n} ×ˢ univ with hBdef
    set C : Set (Ω × (Fin n → Fin n)) :=
      univ ×ˢ {w | ∃ i, ε / 8 * r ≤ bootCount w i} with hCdef
    have hsub : {p : Ω × (Fin n → Fin n) | ∃ θ ∈ Θ,
        reshape (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (H p) (θt n p.1 p.2) + ε / r ^ 2 <
        reshape (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => thrCrit msC msTau msT θ z) (fun i : Fin n => X i p.1))
          (θhat n p.1) (H p) θ} ⊆ A ∪ B ∪ C := by
      rintro p ⟨θ, hθ, hlt⟩
      by_cases hx : (fun i : Fin n => X i p.1) ∈ msNoTies n
      · by_cases hw : ∀ i, (bootCount p.2 i : ℝ) < ε / 8 * r
        · left; left
          refine ⟨θ, hθ, ?_⟩
          have hK0 : 0 ≤ ε / 8 * r := by positivity
          have h1 := abs_le.1 (abs_reshape_msCrit_sub_le hx p.2 hK0 (fun i => (hw i).le)
            (θhat n p.1) (H p) (θt n p.1 p.2))
          have h2 := abs_le.1 (abs_reshape_msCrit_sub_le hx p.2 hK0 (fun i => (hw i).le)
            (θhat n p.1) (H p) θ)
          beta_reduce at h1 h2
          have hr3' : r ^ 3 = n := hr3 n
          have hD : (ε / 8 * r + 1) / n = ε / 8 / r ^ 2 + 1 / n := by
            rw [← hr3']; field_simp
          have h3 : 2 / (n : ℝ) ≤ ε / 4 / r ^ 2 := hn
          have h4 : ε / r ^ 2 = 2 * (ε / 2 / r ^ 2) := by ring
          have h5 : ε / 2 / r ^ 2 = 4 * (ε / 8 / r ^ 2) := by ring
          have h6 : ε / 4 / r ^ 2 = 2 * (ε / 8 / r ^ 2) := by ring
          have h7 : 2 / (n : ℝ) = 2 * (1 / n) := by ring
          linarith
        · right
          push Not at hw
          exact ⟨mem_univ _, hw⟩
      · left; right
        exact ⟨hx, mem_univ _⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)))
    · rw [hBdef, Measure.prod_prod, hnull n, zero_mul, add_zero]
    · rw [hCdef, Measure.prod_prod, measure_univ, one_mul]
  exact condWeakConvOuterProb_thrBootstrap_argmax P measurable_msC measurable_msTau
    measurable_msT abs_msC_le_one abs_msTau_le_one hΘ hη hint hF' hFd' hfc hFd2 hf2c hDd' hdd
    hd'c hd'0 huniq' hX hlawn hθhatm hθhatΘ hnear' hεpos hε0 hrε
    (Ht := fun n ω => ndHessian (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => X i ω))
      (θhat n ω) (εn n)) hHt hθtm hθtΘ hnearb'

end Display10

/-! ### Candidates for criteria with closed steps -/

section Candidates

/-- **The candidates represent a step criterion with values at the jumps**: if `f − g` takes
the same value at `θ, θ'` whenever no `xᵢ` equals `θ` or `θ'` and `{i : xᵢ < θ} = {i : xᵢ < θ'}`,
and `g` is continuous, then for `θ ∈ [a, b]` and `τ > 0` some candidate `c` of `ermCand` has
`f(θ) − g(θ) = f(c) − g(c)` and `|g(c) − g(θ)| < τ`. (Compared with `exists_ermCand_sub_eq`,
`f − g` may take arbitrary values at the points `xᵢ`, which are candidates themselves.) -/
theorem exists_ermCand_sub_eq_of_ne {a b : ℝ} {n : ℕ} (x : Fin n → ℝ) {f g : ℝ → ℝ}
    (hstep : ∀ θ θ', (∀ i, x i ≠ θ) → (∀ i, x i ≠ θ') → (∀ i, x i < θ ↔ x i < θ') →
      f θ - g θ = f θ' - g θ')
    (hg : Continuous g) {θ : ℝ} (hθ : θ ∈ Icc a b) {τ : ℝ} (hτ : 0 < τ) :
    ∃ k, f θ - g θ = f (ermCand a b x k) - g (ermCand a b x k) ∧
      |g (ermCand a b x k) - g θ| < τ := by
  by_cases h1 : ∃ i, x i = θ
  · obtain ⟨i, hi⟩ := h1
    refine ⟨i, ?_⟩
    have : ermCand a b x i = θ := by
      simp only [ermCand, i.2, ↓reduceDIte, Fin.eta, hi]
      rw [min_eq_right hθ.2, max_eq_right hθ.1]
    rw [this, sub_self, abs_zero]; exact ⟨rfl, hτ⟩
  by_cases h2 : θ = b
  · refine ⟨n, ?_⟩
    have : ermCand a b x n = θ := by simp [ermCand, h2]
    rw [this, sub_self, abs_zero]; exact ⟨rfl, hτ⟩
  have hθb : θ < b := lt_of_le_of_ne hθ.2 h2
  simp only [not_exists] at h1
  have hF : IsClosed (range x) := (finite_range x).isClosed
  have hθF : θ ∈ (range x)ᶜ := by
    rintro ⟨i, hi⟩; exact h1 i hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl θ hθF
  obtain ⟨ρ, hρ, hgc⟩ := Metric.continuous_iff.1 hg θ τ hτ
  set t := min (min b (θ + ε)) (θ + ρ) with htdef
  have hθt : θ < t := lt_min (lt_min hθb (by linarith)) (by linarith)
  obtain ⟨q, hθq, hqt⟩ := exists_rat_btwn hθt
  have hqb : (q : ℝ) ≤ b := (hqt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hqε : (q : ℝ) < θ + ε := hqt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hqρ : (q : ℝ) < θ + ρ := hqt.trans_le (min_le_right _ _)
  obtain ⟨j, hj⟩ := (Denumerable.eqv ℚ).symm.surjective q
  change Denumerable.ofNat ℚ j = q at hj
  refine ⟨n + 1 + j, ?_⟩
  have hcq : ermCand a b x (n + 1 + j) = q := by
    have hk1 : ¬ (n + 1 + j < n) := by omega
    have hk2 : n + 1 + j ≠ n := by omega
    have hk3 : n + 1 + j - n - 1 = j := by omega
    simp only [ermCand, hk1, hk2, ↓reduceDIte, ↓reduceIte, hk3, hj]
    rw [min_eq_right hqb, max_eq_right (hθ.1.trans hθq.le)]
  rw [hcq]
  have hnotin : ∀ y, θ ≤ y → y < θ + ε → y ∉ range x := by
    intro y h1y h2y
    have hmem : y ∈ ball θ ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    exact hball hmem
  have hiff : ∀ i, x i < θ ↔ x i < q := by
    intro i
    refine ⟨fun h => h.trans hθq, fun h => ?_⟩
    by_contra hle
    rw [not_lt] at hle
    exact hnotin (x i) hle (h.trans hqε) ⟨i, rfl⟩
  have hqne : ∀ i, x i ≠ q := fun i hi =>
    hnotin q hθq.le hqε ⟨i, hi⟩
  refine ⟨hstep θ q h1 hqne hiff, ?_⟩
  have hgq : dist (g q) (g θ) < τ := hgc q (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rwa [Real.dist_eq] at hgq

/-- **The candidates approximate such a criterion from above**: under the hypotheses of
`exists_ermCand_sub_eq_of_ne`, some candidate `c` has `f(θ) ≤ f(c) + τ`. -/
theorem exists_ermCand_ge_of_ne {a b : ℝ} {n : ℕ} (x : Fin n → ℝ) {f g : ℝ → ℝ}
    (hstep : ∀ θ θ', (∀ i, x i ≠ θ) → (∀ i, x i ≠ θ') → (∀ i, x i < θ ↔ x i < θ') →
      f θ - g θ = f θ' - g θ')
    (hg : Continuous g) {θ : ℝ} (hθ : θ ∈ Icc a b) {τ : ℝ} (hτ : 0 < τ) :
    ∃ k, f θ ≤ f (ermCand a b x k) + τ := by
  obtain ⟨k, h1, h2⟩ := exists_ermCand_sub_eq_of_ne x hstep hg hθ hτ
  refine ⟨k, ?_⟩
  rw [abs_lt] at h2
  linarith

end Candidates

/-! ### Measurable estimators for maximum score on `Θ = [a, b]` -/

section Estimators

/-- `m_MS(z, θ)` depends on `θ` only through `1(t(z) < θ)` away from `θ = t(z)`. -/
theorem msCrit_eq_of_msT {θ θ' : ℝ} {z : Bool × ℝ × ℝ} (h1 : msT z ≠ θ) (h2 : msT z ≠ θ')
    (h : msT z < θ ↔ msT z < θ') : msCrit θ z = msCrit θ' z := by
  have ht : ∀ u, msT z ≠ u → msTie u z = 0 := fun u hu => by
    by_contra hc; exact hu (msTie_ne_zero hc).2
  rw [msCrit_eq, msCrit_eq, ht θ h1, ht θ' h2]
  simp only [thrCrit, add_zero]
  rcases lt_or_gt_of_ne h1 with hl | hl
  · rw [leInd_of_le hl.le, leInd_of_le (h.1 hl).le]
  · have hl' : θ' < msT z := lt_of_le_of_ne (not_lt.1 fun h' => (not_lt.2 hl.le) (h.2 h'))
      (Ne.symm h2)
    rw [leInd_of_lt hl, leInd_of_lt hl']

/-- `M̂ₙ(θ) = M̂ₙ(θ′)` when no threshold `t(zᵢ)` equals `θ` or `θ′` and
`{i : t(zᵢ) < θ} = {i : t(zᵢ) < θ′}`. -/
theorem sampleMean_msCrit_eq_of_msT {n : ℕ} {z : Fin n → Bool × ℝ × ℝ} {θ θ' : ℝ}
    (h1 : ∀ i, msT (z i) ≠ θ) (h2 : ∀ i, msT (z i) ≠ θ')
    (h : ∀ i, msT (z i) < θ ↔ msT (z i) < θ') :
    sampleMean (fun z θ => msCrit θ z) z θ = sampleMean (fun z θ => msCrit θ z) z θ' := by
  unfold sampleMean
  congr 1
  exact Finset.sum_congr rfl fun i _ => msCrit_eq_of_msT (h1 i) (h2 i) (h i)

/-- `y ↦ m_MS(z(y), c(y))` is measurable for measurable `c` and `z`. -/
theorem measurable_msCrit_comp {β : Type*} [MeasurableSpace β] {c : β → ℝ}
    {z : β → Bool × ℝ × ℝ} (hc : Measurable c) (hz : Measurable z) :
    Measurable fun y => msCrit (c y) (z y) := by
  unfold msCrit
  have hb : Measurable fun y => boolSign (z y).1 := measurable_boolSign_fst.comp hz
  have hs : Measurable fun y => (z y).2.1 + (z y).2.2 * c y := by fun_prop
  exact hb.mul (Measurable.ite (measurableSet_le measurable_const hs) measurable_const
    measurable_const)

/-- `y ↦ M̂ₙ(c(y))` for the sample `x(y)` is measurable for measurable `c` and `x`. -/
theorem measurable_sampleMean_msCrit_comp {β : Type*} [MeasurableSpace β] {n : ℕ}
    {c : β → ℝ} {x : β → Fin n → Bool × ℝ × ℝ} (hc : Measurable c) (hx : Measurable x) :
    Measurable fun y => sampleMean (fun z θ => msCrit θ z) (x y) (c y) := by
  unfold sampleMean
  exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    measurable_msCrit_comp hc ((measurable_pi_apply i).comp hx))

/-- The maximum score sample criterion is bounded: `|M̂ₙ(θ)| ≤ 1`. -/
theorem abs_sampleMean_msCrit_le_one {n : ℕ} (x : Fin n → Bool × ℝ × ℝ) (θ : ℝ) :
    |sampleMean (fun z θ => msCrit θ z) x θ| ≤ 1 := by
  unfold sampleMean
  refine abs_inv_mul_sum_le_one (g := msCrit θ) (fun z => ?_) x
  rw [msCrit, abs_mul, abs_boolSign, one_mul]; split_ifs <;> norm_num

/-- The thresholds `(t(x₁(y)), …, t(xₙ(y)))` depend measurably on `y`. -/
theorem measurable_msT_comp_pi {β : Type*} [MeasurableSpace β] {n : ℕ}
    {x : β → Fin n → Bool × ℝ × ℝ} (hx : Measurable x) :
    Measurable fun y (i : Fin n) => msT (x y i) :=
  measurable_pi_iff.mpr fun i => measurable_msT.comp ((measurable_pi_apply i).comp hx)

/-- The resample `(x_{w 1}, …, x_{w n})` is a measurable function of `(x, w)`. -/
theorem measurable_resample {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ} :
    Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) => fun j => p.1 (p.2 j) := by
  refine measurable_pi_iff.mpr fun j => ?_
  exact measurable_from_prod_countable_left fun w => measurable_pi_apply (w j)

/-- **Exact maximizers of the maximum score criterion over `[a, b]` can be chosen measurably in
the sample.** -/
theorem exists_measurable_isMaxOn_sampleMean_msCrit {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∃ g : (Fin n → Bool × ℝ × ℝ) → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc a b) ∧
      ∀ x, ∀ θ ∈ Icc a b, sampleMean (fun z θ => msCrit θ z) x θ ≤
        sampleMean (fun z θ => msCrit θ z) x (g x) := by
  have hstep : ∀ x : Fin n → Bool × ℝ × ℝ, ∀ θ θ', (∀ i, msT (x i) ≠ θ) →
      (∀ i, msT (x i) ≠ θ') → (∀ i, msT (x i) < θ ↔ msT (x i) < θ') →
      sampleMean (fun z θ => msCrit θ z) x θ - (fun _ : ℝ => (0 : ℝ)) θ =
        sampleMean (fun z θ => msCrit θ z) x θ' - (fun _ : ℝ => (0 : ℝ)) θ' :=
    fun x θ θ' h1 h2 h => by rw [sampleMean_msCrit_eq_of_msT h1 h2 h]
  have hcm : ∀ k, Measurable fun x : Fin n → Bool × ℝ × ℝ =>
      ermCand a b (fun i => msT (x i)) k :=
    fun k => measurable_ermCand a b (measurable_msT_comp_pi measurable_id) k
  refine exists_measurable_isMaxOn_of_approx
    (f := fun x θ => sampleMean (fun z θ => msCrit θ z) x θ)
    (c := fun k x => ermCand a b (fun i => msT (x i)) k) hcm
    (fun k x => ermCand_mem hab _ k)
    (fun k => measurable_sampleMean_msCrit_comp (hcm k) measurable_id)
    (fun x θ hθ τ hτ => exists_ermCand_ge_of_ne (fun i => msT (x i)) (hstep x)
      continuous_const hθ hτ)
    (fun x => ?_)
  obtain ⟨θs, hθs, hmax⟩ := exists_isMaxOn_sampleMean_msCrit (nonempty_Icc.2 hab) n x
  obtain ⟨k, hk, -⟩ := exists_ermCand_sub_eq_of_ne (a := a) (b := b) (fun i => msT (x i))
    (hstep x) continuous_const hθs one_pos
  refine ⟨k, fun j => ?_⟩
  have h1 := hmax _ (ermCand_mem hab (fun i => msT (x i)) j)
  simp only [sub_zero] at hk
  change sampleMean _ x _ ≤ sampleMean _ x _
  rw [← hk]
  exact h1

/-- A measurable exact maximizer `θ̂ₙ` of `M̂ₙ(θ) = n⁻¹∑ᵢ m_MS(zᵢ, θ)` over `[a, b]`. -/
noncomputable def msSampleMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) : (Fin n → Bool × ℝ × ℝ) → ℝ :=
  Classical.choose (exists_measurable_isMaxOn_sampleMean_msCrit hab n)

/-- `msSampleMax` is measurable. -/
theorem measurable_msSampleMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Measurable (msSampleMax hab n) :=
  (Classical.choose_spec (exists_measurable_isMaxOn_sampleMean_msCrit hab n)).1

/-- `msSampleMax` takes values in `[a, b]`. -/
theorem msSampleMax_mem {a b : ℝ} (hab : a ≤ b) (n : ℕ) (x : Fin n → Bool × ℝ × ℝ) :
    msSampleMax hab n x ∈ Icc a b :=
  (Classical.choose_spec (exists_measurable_isMaxOn_sampleMean_msCrit hab n)).2.1 x

/-- `msSampleMax` maximizes `M̂ₙ` over `[a, b]`. -/
theorem sampleMean_le_msSampleMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) (x : Fin n → Bool × ℝ × ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc a b) :
    sampleMean (fun z θ => msCrit θ z) x θ ≤
      sampleMean (fun z θ => msCrit θ z) x (msSampleMax hab n x) :=
  (Classical.choose_spec (exists_measurable_isMaxOn_sampleMean_msCrit hab n)).2.2 x θ hθ

/-- The paper's reshaped bootstrap criterion `M̃*ₙ(θ) = M̂*ₙ(θ) − M̂ₙ(θ) − ½H̃ₙ(θ − θ̂ₙ)²` for the
maximum score criterion, the data `x`, the resampling `w` (`p = (x, w)`), an estimator
`θ̂ₙ = θh(x)` and the numerical derivative estimator `H̃ₙ` with step `ε`. -/
noncomputable def msBootCrit {n : ℕ} (θh : (Fin n → Bool × ℝ × ℝ) → ℝ) (ε : ℝ)
    (p : (Fin n → Bool × ℝ × ℝ) × (Fin n → Fin n)) (θ : ℝ) : ℝ :=
  reshape (sampleMean (fun z θ => msCrit θ z) (fun j => p.1 (p.2 j)))
    (sampleMean (fun z θ => msCrit θ z) p.1) (θh p.1)
    (ndHessianBilin (sampleMean (fun z θ => msCrit θ z) p.1) (θh p.1) ε) θ

/-- **Near maximizers of the reshaped bootstrap criterion over `[a, b]` can be chosen
measurably** in the data and the resampling, for every tolerance `tol > 0`. -/
theorem exists_measurable_near_max_msBootCrit {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {θh : (Fin n → Bool × ℝ × ℝ) → ℝ} (hθh : Measurable θh) (hθhΘ : ∀ x, θh x ∈ Icc a b)
    (ε : ℝ) {tol : ℝ} (htol : 0 < tol) :
    ∃ g : (Fin n → Bool × ℝ × ℝ) × (Fin n → Fin n) → ℝ, Measurable g ∧
      (∀ p, g p ∈ Icc a b) ∧
      ∀ p, ∀ θ ∈ Icc a b, msBootCrit θh ε p θ ≤ msBootCrit θh ε p (g p) + tol := by
  have hθ1 : Measurable fun p : (Fin n → Bool × ℝ × ℝ) × (Fin n → Fin n) => θh p.1 :=
    hθh.comp measurable_fst
  have hHt : Measurable fun p : (Fin n → Bool × ℝ × ℝ) × (Fin n → Fin n) =>
      ndHessian (sampleMean (fun z θ => msCrit θ z) p.1) (θh p.1) ε := by
    unfold ndHessian
    have h1 := measurable_sampleMean_msCrit_comp (hθ1.add_const (2 * ε)) measurable_fst
    have h0 := measurable_sampleMean_msCrit_comp hθ1 measurable_fst
    have h2 := measurable_sampleMean_msCrit_comp (hθ1.sub_const (2 * ε)) measurable_fst
    exact ((h1.sub (h0.const_mul 2)).add h2).neg.div_const _
  have hcm : ∀ k, Measurable fun p : (Fin n → Bool × ℝ × ℝ) × (Fin n → Fin n) =>
      ermCand a b (fun i => msT (p.1 i)) k :=
    fun k => measurable_ermCand a b (measurable_msT_comp_pi measurable_fst) k
  refine exists_measurable_near_max_of_approx (f := msBootCrit θh ε)
    (c := fun k p => ermCand a b (fun i => msT (p.1 i)) k) hcm
    (fun k p => ermCand_mem hab _ k) (fun k => ?_) (fun p θ hθ τ hτ => ?_) (fun p => ?_) htol
  · simp only [msBootCrit, reshape, quadDrift_ndHessianBilin]
    exact ((measurable_sampleMean_msCrit_comp (hcm k) measurable_resample).sub
      (measurable_sampleMean_msCrit_comp (hcm k) measurable_fst)).add
      (measurable_const.mul (hHt.mul (((hcm k).sub hθ1).mul ((hcm k).sub hθ1))))
  · refine exists_ermCand_ge_of_ne (fun i => msT (p.1 i)) (f := msBootCrit θh ε p)
      (g := fun θ => quadDrift (θh p.1)
        (ndHessianBilin (sampleMean (fun z θ => msCrit θ z) p.1) (θh p.1) ε) θ)
      (fun θ θ' h1 h2 h => ?_) ?_ hθ hτ
    · simp only [msBootCrit, reshape]
      rw [sampleMean_msCrit_eq_of_msT (z := fun j => p.1 (p.2 j)) (fun j => h1 (p.2 j))
          (fun j => h2 (p.2 j)) (fun j => h (p.2 j)),
        sampleMean_msCrit_eq_of_msT (z := p.1) h1 h2 h]
      ring
    · simp only [quadDrift_ndHessianBilin]
      fun_prop
  · refine ⟨2 + 1 / 2 * |ndHessian (sampleMean (fun z θ => msCrit θ z) p.1) (θh p.1) ε| *
      (b - a) ^ 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    set c := ermCand a b (fun i => msT (p.1 i)) k
    set h := ndHessian (sampleMean (fun z θ => msCrit θ z) p.1) (θh p.1) ε
    have hc := ermCand_mem hab (fun i => msT (p.1 i)) k
    have hθ := hθhΘ p.1
    have hu : (c - θh p.1) * (c - θh p.1) ≤ (b - a) ^ 2 := by
      have h1 : |c - θh p.1| ≤ b - a := by
        rw [abs_le]; constructor <;> linarith [hc.1, hc.2, hθ.1, hθ.2]
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hq : -(1 / 2) * (h * ((c - θh p.1) * (c - θh p.1))) ≤ 1 / 2 * |h| * (b - a) ^ 2 := by
      have h0 : 0 ≤ (c - θh p.1) * (c - θh p.1) := mul_self_nonneg _
      nlinarith [neg_abs_le h, abs_nonneg h]
    have h1 := abs_sampleMean_msCrit_le_one (fun j => p.1 (p.2 j)) c
    have h2 := abs_sampleMean_msCrit_le_one p.1 c
    rw [abs_le] at h1 h2
    simp only [msBootCrit, reshape, quadDrift_ndHessianBilin]
    linarith

/-- A measurable near maximizer `θ̃*ₙ` (within `tol`) of the reshaped bootstrap criterion for
maximum score over `[a, b]`, with `θ̂ₙ = msSampleMax` and the numerical derivative estimator with
step `ε`. -/
noncomputable def msBootMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ε tol : ℝ) (htol : 0 < tol) :
    (Fin n → Bool × ℝ × ℝ) × (Fin n → Fin n) → ℝ :=
  Classical.choose (exists_measurable_near_max_msBootCrit hab (measurable_msSampleMax hab n)
    (msSampleMax_mem hab n) ε htol)

/-- `msBootMax` is jointly measurable in the data and the resampling. -/
theorem measurable_msBootMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ε tol : ℝ) (htol : 0 < tol) :
    Measurable (msBootMax hab n ε tol htol) :=
  (Classical.choose_spec (exists_measurable_near_max_msBootCrit hab
    (measurable_msSampleMax hab n) (msSampleMax_mem hab n) ε htol)).1

/-- `msBootMax` takes values in `[a, b]`. -/
theorem msBootMax_mem {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ε tol : ℝ) (htol : 0 < tol)
    (p : (Fin n → Bool × ℝ × ℝ) × (Fin n → Fin n)) : msBootMax hab n ε tol htol p ∈ Icc a b :=
  (Classical.choose_spec (exists_measurable_near_max_msBootCrit hab
    (measurable_msSampleMax hab n) (msSampleMax_mem hab n) ε htol)).2.1 p

/-- `msBootMax` maximizes the reshaped bootstrap criterion over `[a, b]` up to `tol`. -/
theorem msBootCrit_le_msBootMax {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ε tol : ℝ) (htol : 0 < tol)
    (p : (Fin n → Bool × ℝ × ℝ) × (Fin n → Fin n)) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    msBootCrit (msSampleMax hab n) ε p θ ≤
      msBootCrit (msSampleMax hab n) ε p (msBootMax hab n ε tol htol p) + tol :=
  (Classical.choose_spec (exists_measurable_near_max_msBootCrit hab
    (measurable_msSampleMax hab n) (msSampleMax_mem hab n) ε htol)).2.2 p θ hθ

end Estimators

/-! ### The concrete model -/

section Example

/-- **Display (10) for the concrete maximum score model `msExample`, with no hypotheses**
(`x₂ = ±1` with probability `1/2` each, `x₁ ~ Uniform[−1, 1]` independent,
`P(y = 1 | x) = (1 + x₁)/2`; `Θ = [−1, 1]`, `θ₀ = 0`, `f(θ₀) = 1/2`, `H₀ = 1/2`): on the
canonical space `(ℕ → Bool × ℝ × ℝ, msExample^∞)` with `Xᵢ(ω) = ωᵢ`, the measurable exact
maximizer `θ̂ₙ = msSampleMax` of the paper's criterion, the numerical derivative estimator with
`εₙ = n^{−1/4}` and the measurable near maximizer `θ̃*ₙ = msBootMax` of the paper's reshaped
bootstrap criterion (tolerance `ermBootTol n = o(n^{−2/3})`), there are a probability space
`(Ω', P')`, a two-sided Brownian motion `G₀` with variance parameter `1/2` (covariance
`½ min(|s|, |u|) 1(sgn s = sgn u)`, every path continuous) and a measurable `sl`, almost surely
the unique maximizer of `s ↦ G₀(s) − s²/4`, with `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P sl` conditionally on the
data. This is the bootstrap counterpart of `weakConv_msExample_argmax`. -/
theorem condWeakConvOuterProb_msExample_bootstrap_argmax :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov 2⁻¹) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 / 4 < G0 ω (sl ω) - sl ω ^ 2 / 4) ∧
      CondWeakConvOuterProb (Measure.infinitePi fun _ : ℕ => msExample)
        (fun n ω => (efronMeasure n).map fun w => (n : ℝ) ^ (1 / 3 : ℝ) •
          (msBootMax (by norm_num : (-1 : ℝ) ≤ 1) n ((n : ℝ) ^ (-(1 / 4 : ℝ))) (ermBootTol n)
            (ermBootTol_pos n) ((fun i => ω i), w) -
            msSampleMax (by norm_num : (-1 : ℝ) ≤ 1) n fun i => ω i))
        atTop (P'.map sl) := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hF, hFd, hfc, hDd, hdd, hd'c, hη, hd'0, hint, hΘ, huniq⟩ := msExample_conditions
  have hX : ∀ i : ℕ, Measurable fun ω : ℕ → Bool × ℝ × ℝ => ω i := fun i =>
    measurable_pi_apply i
  have hlawn : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ => msExample).map
      (fun ω (i : Fin n) => ω i) = Measure.pi fun _ => msExample := fun n =>
    Measure.map_infinitePi_fin_eq_pi msExample n
  have hXn : ∀ n, Measurable fun ω : ℕ → Bool × ℝ × ℝ => fun i : Fin n => ω i := fun n =>
    measurable_pi_iff.mpr fun (i : Fin n) => hX i
  -- the tuning sequence `εₙ = n^{−1/4}`
  have hεpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
  have hε0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop
      atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    rw [← Real.rpow_add (Nat.cast_pos.2 hn)]
    norm_num
  have hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      (Measure.infinitePi fun _ : ℕ => msExample) {ω | ∃ θ ∈ Icc (-1 : ℝ) 1,
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCrit (msSampleMax hab n fun i => ω i) (ω i) +
          ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, msCrit θ (ω i)})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine Eq.trans ?_ (measure_empty (μ := Measure.infinitePi fun _ : ℕ => msExample))
    apply congrArg (fun s => (Measure.infinitePi fun _ : ℕ => msExample) s)
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
    intro θ hθ
    have h := sampleMean_le_msSampleMax hab n (fun i => ω i) hθ
    have : 0 ≤ ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := div_nonneg hε.le (sq_nonneg _)
    exact h.trans (le_add_of_nonneg_right this)
  have hnearb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      ((Measure.infinitePi fun _ : ℕ => msExample).prod (efronMeasure n))
        {p | ∃ θ ∈ Icc (-1 : ℝ) 1,
          reshape (sampleMean (fun z θ => msCrit θ z) (fun j : Fin n => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => p.1 i))
            (msSampleMax hab n fun i => p.1 i)
            (ndHessianBilin (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => p.1 i))
              (msSampleMax hab n fun i => p.1 i) ((n : ℝ) ^ (-(1 / 4 : ℝ))))
            (msBootMax hab n ((n : ℝ) ^ (-(1 / 4 : ℝ))) (ermBootTol n) (ermBootTol_pos n)
              ((fun i => p.1 i), p.2)) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          reshape (sampleMean (fun z θ => msCrit θ z) (fun j : Fin n => p.1 (p.2 j)))
            (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => p.1 i))
            (msSampleMax hab n fun i => p.1 i)
            (ndHessianBilin (sampleMean (fun z θ => msCrit θ z) (fun i : Fin n => p.1 i))
              (msSampleMax hab n fun i => p.1 i) ((n : ℝ) ^ (-(1 / 4 : ℝ)))) θ})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ermBootTol_le hε] with n hn
    symm
    refine measure_mono_null (fun p hp => ?_)
      (measure_empty (μ := (Measure.infinitePi fun _ : ℕ => msExample).prod (efronMeasure n)))
    obtain ⟨θ, hθ, hlt⟩ := hp
    have h := msBootCrit_le_msBootMax hab n ((n : ℝ) ^ (-(1 / 4 : ℝ)))
      (ermBootTol n) (ermBootTol_pos n) ((fun i => p.1 i), p.2) hθ
    exact absurd hlt (not_lt.2 (h.trans (add_le_add le_rfl hn)))
  obtain ⟨Ω', _, P', G0, sl, hP', hG0c, hG0, hslm, hmax, hw⟩ :=
    condWeakConvOuterProb_msBootstrap_argmax msExample hΘ hη hint hF hFd hfc hDd hdd hd'c hd'0
      huniq (Ω := ℕ → Bool × ℝ × ℝ) (μ := Measure.infinitePi fun _ : ℕ => msExample)
      (X := fun i (ω : ℕ → Bool × ℝ × ℝ) => ω i) hX hlawn
      (θhat := fun n (ω : ℕ → Bool × ℝ × ℝ) => msSampleMax hab n fun i => ω i)
      (fun n => (measurable_msSampleMax hab n).comp (hXn n))
      (fun n ω => msSampleMax_mem hab n _) hnear hεpos hε0 hrε
      (θt := fun n (ω : ℕ → Bool × ℝ × ℝ) w => msBootMax hab n ((n : ℝ) ^ (-(1 / 4 : ℝ)))
        (ermBootTol n) (ermBootTol_pos n) ((fun i => ω i), w))
      (fun n => (measurable_msBootMax hab n _ _ _).comp
        (((hXn n).comp measurable_fst).prodMk measurable_snd))
      (fun n ω w => msBootMax_mem hab n _ _ _ _) hnearb
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm, ?_, hw⟩
  filter_upwards [hmax] with ω h s hs
  have e : ∀ u : ℝ, G0 ω u + -2⁻¹ * u ^ 2 / 2 = G0 ω u - u ^ 2 / 4 := fun u => by ring
  simpa only [e] using h s hs

end Example

end CubeRoot

end EmpiricalProcess
