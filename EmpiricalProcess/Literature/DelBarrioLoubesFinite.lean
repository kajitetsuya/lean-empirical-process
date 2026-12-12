/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesDiscrete
import EmpiricalProcess.Literature.DelBarrioLoubesQuadratic

/-!
# del Barrio and Loubes (2019), Theorem 4.3: the CLT for finitely supported `P`

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 4.3 (p. 948): if `P` has finite support and `Q` satisfies condition (3) and has a
finite fourth moment, then `√n (W₂²(Pₙ, Q) − W₂²(P, Q)) ⇝ N(0, σ²(P, Q))`. The proof writes
`W₂²(q, Q)` as a maximum over potentials of a function affine in the weights `q`, uses the
uniqueness of the optimal potential (Proposition 4.2) to obtain consistency of the empirical
optimal potentials, and concludes by the multivariate CLT for the empirical frequencies.

This file proves the result for the semi-discrete transport cost of
`EmpiricalProcess.Literature.DelBarrioLoubesDiscrete` with a general cost, using the duality
proved there, and centred at the population cost (unlike the abstract Theorem 4.1, which is
centred at the mean).

## Main declarations

* `exists_pos_abs_semiDiscreteCost_sub_le` — the deterministic core: if the optimal potential
  `g₀` of `p` is unique up to an additive constant, `q ↦ 𝒯_c(q, Q)` is differentiable at `p`
  along the simplex with gradient `g₀`. The sandwich
  `∑ᵢ (qᵢ − pᵢ) g₀ᵢ ≤ 𝒯(q) − 𝒯(p) ≤ ∑ᵢ (qᵢ − pᵢ) g_qᵢ` (display (14) and the following lines of
  the paper) is combined with the convergence of normalised optimal potentials `g_q → g₀`,
  proved by compactness (the coercivity bound of the discrete file is uniform in `q`).
* `empiricalFreq` — the empirical frequencies `p̂ₙ,ᵢ = n⁻¹ #{j < n : Xⱼ = i}`.
* `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub` — **Theorem 4.3**:
  `√n (𝒯_c(p̂ₙ, Q) − 𝒯_c(p, Q)) ⇝ N(0, Var g₀(X₀))`. The linear term
  `√n ∑ᵢ (p̂ₙ,ᵢ − pᵢ) g₀ᵢ = n^{-1/2} ∑_{j<n} (g₀(Xⱼ) − E g₀(X₀))` is handled by Mathlib's scalar
  CLT, the remainder by Chebyshev's inequality (`E(p̂ₙ,ᵢ − pᵢ)² ≤ 1/n`) and Slutsky's lemma.
* `twoPoint_optimalPotential`, `tendstoInDistribution_twoPoint` — non-vacuity:
  `P = p₀ δ₀ + (1 − p₀) δ₁`, `Q` uniform on `[0, 1]`, quadratic cost; every hypothesis is
  verified, the optimal potential has `g₀ 0 − g₀ 1 = 2p₀ − 1`, and the limit is
  `N(0, (2p₀ − 1)² p₀ (1 − p₀))` (`variance_comp_fin_two`), nondegenerate for `p₀ ≠ 1/2`.

## Deviations and hypotheses

* **Uniqueness of the optimal potential is a hypothesis** (`huniq`): every maximizer of `Φ_p` is
  `g₀ + C`. For the quadratic cost on `ℝᵈ` with `Q` satisfying (3) this is the last assertion of
  Proposition 4.2 (p. 945; proof p. 946, resting on the uniqueness of the optimal map and on the
  polyhedral structure of the cells; see also the remark on p. 948 deriving uniqueness of the
  potential from Theorem 2.1, meaning Corollary 2.2). It is discharged in
  `EmpiricalProcess.Literature.DelBarrioLoubesUniqueness`, which proves it under (3) with a
  finite second moment and states Theorem 4.3 without it
  (`tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_sq`). In the two-point example it is
  also proved directly here.
* `NoTies` enters only through the duality `semiDiscreteCost_eq_of_isMaxOn`, applied at weights
  that are all positive (`q ≥ minᵢ pᵢ / 2`). With the duality without `NoTies` for positive
  weights (`EmpiricalProcess.Literature.DelBarrioLoubesDuality`) the results are restated
  without `NoTies` in `EmpiricalProcess.Literature.DelBarrioLoubesGeneralCost`.
* `Q` needs integrable costs (for the quadratic cost, a finite second moment) and no mass on ties
  (`NoTies`, implied by a density); the paper's finite fourth moment is not needed. The cost is
  general and `Q` lives on an arbitrary measurable space.
* The paper's multivariate CLT and almost-sure representation (Skorokhod) are replaced by the
  scalar CLT for `g₀(Xⱼ)` and a direct bound on the remainder in probability; no subsequence
  argument is used.
* The sample space of `P` is the index set `ι` of the atoms (`Xⱼ` takes the value `i` when the
  `j`-th observation is `xᵢ`); `pᵢ = P(X₀ = i) > 0` for every `i`.
* Minor typos in the paper: the statement of Theorem 4.3 refers to itself for `σ²(P, Q)` (the
  proof refers to Theorem 3.1, the definition being that of Theorem 4.1); the proof cites
  "Theorem 4.2" for Proposition 4.2 and writes `z ∈ ℝᵈ` for `z ∈ ℝᵏ`.
* Remark 4.4 (variance limit and CLT centred at the mean) is proved for finitely supported `P`
  in `EmpiricalProcess.Literature.DelBarrioLoubesMeanCentred`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒴] {Q : Measure 𝒴}
  {c : ι → 𝒴 → ℝ} {p : ι → ℝ}

/-! ### Differentiability of the transport cost in the weights -/

omit [Nonempty ι] in
theorem sum_sub_mul_sub_const {q p : ι → ℝ} (hq : ∑ i, q i = 1) (hp : ∑ i, p i = 1)
    (g : ι → ℝ) (t : ℝ) :
    ∑ i, (q i - p i) * (g - (fun _ => t : ι → ℝ)) i = ∑ i, (q i - p i) * g i := by
  have h0 : ∑ i, (q i - p i) = 0 := by rw [sum_sub_distrib, hq, hp, sub_self]
  calc ∑ i, (q i - p i) * (g - (fun _ => t : ι → ℝ)) i
      = ∑ i, (q i - p i) * g i - (∑ i, (q i - p i)) * t := by
        rw [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    _ = ∑ i, (q i - p i) * g i := by rw [h0, zero_mul, sub_zero]

/-- **Differentiability of the transport cost in the weights** (the deterministic core of the
proof of Theorem 4.3, pp. 948–949): if the optimal potential `g₀` for `p` is unique up to an
additive constant, then `q ↦ 𝒯_c(q, Q)` is differentiable at `p` along the simplex with
gradient `g₀`: for every `ε > 0` there is `δ > 0` with
`|𝒯_c(q, Q) − 𝒯_c(p, Q) − ∑ᵢ (qᵢ − pᵢ) g₀ᵢ| ≤ ε ∑ᵢ |qᵢ − pᵢ|` for all probability vectors `q`
with `|qᵢ − pᵢ| < δ`. The paper proves the corresponding probabilistic statement along the
empirical frequencies by a subsequence argument; here a compactness argument on normalised
potentials is used. -/
theorem exists_pos_abs_semiDiscreteCost_sub_le [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hties : NoTies Q c)
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {g₀ : ι → ℝ}
    (hg₀ : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₀)
    (huniq : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → ∃ C : ℝ, ∀ i, g i = g₀ i + C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → (∀ i, |q i - p i| < δ) →
      |semiDiscreteCost Q q c - semiDiscreteCost Q p c - ∑ i, (q i - p i) * g₀ i| ≤
        ε * ∑ i, |q i - p i| := by
  set i₀ : ι := Classical.arbitrary ι
  set gs : ι → ℝ := g₀ - (fun _ => g₀ i₀ : ι → ℝ) with hgs
  have hgs0 : gs i₀ = 0 := by simp [gs]
  have hgsmax : IsMaxOn (semiDiscreteDual p c Q) Set.univ gs := by
    intro g hg
    show semiDiscreteDual p c Q g ≤ semiDiscreteDual p c Q gs
    rw [hgs, semiDiscreteDual_sub_const hp1 hcm hci]
    exact hg₀ hg
  have huniq' : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → g i₀ = 0 → g = gs := by
    intro g hg h0
    obtain ⟨C, hC⟩ := huniq g hg
    have hC0 : C = - g₀ i₀ := by have := hC i₀; linarith
    funext i
    rw [hC i, hC0]
    simp only [gs, Pi.sub_apply]
    ring
  obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι)) p
  set m := univ.inf' univ_nonempty p / 2 with hmdef
  have hm : 0 < m := by rw [hmdef, hk]; exact half_pos (hp k)
  have hpm2 : ∀ i, 2 * m ≤ p i := fun i => by
    rw [hmdef]
    linarith [inf'_le p (mem_univ i)]
  have hpm : ∀ i, m ≤ p i := fun i => by linarith [hpm2 i]
  set B := dualBound c Q m
  have hB : 0 ≤ B := by
    simpa using sub_le_dualBound hcm hci hm hpm hp1 (g := 0) le_rfl i₀ i₀
  set K := Metric.closedBall (0 : ι → ℝ) B ∩ {g | g i₀ = 0}
  have hmemK : ∀ q : ι → ℝ, (∀ i, m ≤ q i) → ∑ i, q i = 1 → ∀ g,
      semiDiscreteDual q c Q 0 ≤ semiDiscreteDual q c Q g → g i₀ = 0 → g ∈ K := by
    intro q hq hq1 g hg h0
    refine ⟨?_, h0⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
    intro l
    have h1 := sub_le_dualBound hcm hci hm hq hq1 hg i₀ l
    have h2 := sub_le_dualBound hcm hci hm hq hq1 hg l i₀
    rw [h0] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hgsK : gs ∈ K := hmemK p hpm hp1 gs (hgsmax (Set.mem_univ 0)) hgs0
  set S := K ∩ {g | ε ≤ ‖g - gs‖}
  have hS : IsCompact S :=
    ((isCompact_closedBall 0 B).inter_right
      (isClosed_eq (continuous_apply i₀) continuous_const)).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨η, hη, hηS⟩ : ∃ η > 0, ∀ g ∈ S,
      η ≤ semiDiscreteDual p c Q gs - semiDiscreteDual p c Q g := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun g hg => by rw [he] at hg; exact hg.elim⟩
    obtain ⟨g₁, hg₁S, hg₁⟩ := hS.exists_isMinOn hne
      ((continuous_const.sub (continuous_semiDiscreteDual hcm hci p)).continuousOn)
    refine ⟨semiDiscreteDual p c Q gs - semiDiscreteDual p c Q g₁, ?_, fun g hg => hg₁ hg⟩
    have hle : semiDiscreteDual p c Q g₁ ≤ semiDiscreteDual p c Q gs := hgsmax (Set.mem_univ g₁)
    rcases hle.lt_or_eq with hlt | heq
    · linarith
    · exfalso
      have hmax : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₁ := fun g hg => by
        show semiDiscreteDual p c Q g ≤ semiDiscreteDual p c Q g₁
        rw [heq]
        exact hgsmax hg
      have h1 := huniq' g₁ hmax hg₁S.1.2
      have h2 : ε ≤ ‖g₁ - gs‖ := hg₁S.2
      rw [h1, sub_self, norm_zero] at h2
      linarith
  set kc : ℝ := (Fintype.card ι : ℝ)
  have hA : 0 ≤ kc * B := mul_nonneg (Nat.cast_nonneg _) hB
  set δ := min m (η / (2 * (kc * B + 1)))
  have hδ : 0 < δ := lt_min hm (div_pos hη (by linarith))
  refine ⟨δ, hδ, fun q hq0 hq1 hqp => ?_⟩
  have hqm : ∀ i, m ≤ q i := fun i => by
    have h1 := (abs_lt.1 (hqp i)).1
    have h3 : δ ≤ m := min_le_left _ _
    linarith [hpm2 i]
  have hqpos : ∀ i, 0 < q i := fun i => hm.trans_le (hqm i)
  obtain ⟨gq, hgq0, hgqmax⟩ := exists_isMaxOn_semiDiscreteDual hcm hci hqpos hq1 i₀
  have hgqK : gq ∈ K := hmemK q hqm hq1 gq (hgqmax (Set.mem_univ 0)) hgq0
  have hpert : ∀ g ∈ K, |∑ i, (q i - p i) * g i| < η / 2 := by
    intro g hg
    have hgB : ∀ i, |g i| ≤ B := fun i => by
      have h := hg.1
      rw [mem_closedBall_zero_iff] at h
      have := norm_le_pi_norm g i
      rw [Real.norm_eq_abs] at this
      linarith
    calc |∑ i, (q i - p i) * g i| ≤ ∑ i, |q i - p i| * |g i| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ _i : ι, δ * B := sum_le_sum fun i _ =>
          mul_le_mul (hqp i).le (hgB i) (abs_nonneg _) hδ.le
      _ = kc * B * δ := by simp only [sum_const, card_univ, nsmul_eq_mul, kc]; ring
      _ ≤ kc * B * (η / (2 * (kc * B + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA
      _ = η / 2 * (kc * B / (kc * B + 1)) := by
          field_simp
      _ < η / 2 * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (by linarith))
          (half_pos hη)
      _ = η / 2 := mul_one _
  have hclose : ‖gq - gs‖ < ε := by
    by_contra hge
    push Not at hge
    have h1 := hηS gq ⟨hgqK, hge⟩
    have h2 : semiDiscreteDual q c Q gs ≤ semiDiscreteDual q c Q gq := hgqmax (Set.mem_univ gs)
    have h3 := semiDiscreteDual_sub_semiDiscreteDual (c := c) (Q := Q) q p gq
    have h4 := semiDiscreteDual_sub_semiDiscreteDual (c := c) (Q := Q) q p gs
    have h5 := abs_lt.1 (hpert gq hgqK)
    have h6 := abs_lt.1 (hpert gs hgsK)
    linarith [h5.1, h5.2, h6.1, h6.2]
  have hWq := (semiDiscreteCost_eq_of_isMaxOn hcm hci hties hq0 hq1 hgqmax).1
  have hWp := (semiDiscreteCost_eq_of_isMaxOn hcm hci hties (fun i => (hp i).le) hp1 hgsmax).1
  have hlow : semiDiscreteDual q c Q gs ≤ semiDiscreteDual q c Q gq := hgqmax (Set.mem_univ gs)
  have hup : semiDiscreteDual p c Q gq ≤ semiDiscreteDual p c Q gs := hgsmax (Set.mem_univ gq)
  have hlin : ∑ i, (q i - p i) * gs i = ∑ i, (q i - p i) * g₀ i :=
    sum_sub_mul_sub_const hq1 hp1 g₀ (g₀ i₀)
  have hdiff : |∑ i, (q i - p i) * gq i - ∑ i, (q i - p i) * gs i| ≤ ε * ∑ i, |q i - p i| := by
    rw [← sum_sub_distrib]
    calc |∑ i, ((q i - p i) * gq i - (q i - p i) * gs i)|
        ≤ ∑ i, |q i - p i| * |gq i - gs i| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun i _ => by rw [← mul_sub, abs_mul]
      _ ≤ ∑ i, |q i - p i| * ε := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (by
            have := norm_le_pi_norm (gq - gs) i
            simp only [Pi.sub_apply, Real.norm_eq_abs] at this
            linarith) (abs_nonneg _)
      _ = ε * ∑ i, |q i - p i| := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => mul_comm _ _
  have e1 := semiDiscreteDual_sub_semiDiscreteDual (c := c) (Q := Q) q p gq
  have e2 := semiDiscreteDual_sub_semiDiscreteDual (c := c) (Q := Q) q p gs
  have hnn : 0 ≤ ε * ∑ i, |q i - p i| := mul_nonneg hε.le (sum_nonneg fun i _ => abs_nonneg _)
  rw [hWq, hWp, ← hlin, abs_le]
  have := abs_le.1 hdiff
  constructor <;> linarith [this.1, this.2]

/-! ### Empirical frequencies -/

/-- The empirical frequency `n⁻¹ #{j < n : xⱼ = i}` of the atom `i`. -/
noncomputable def empiricalFreq (n : ℕ) (x : ℕ → ι) (i : ι) : ℝ :=
  empiricalMean (({i} : Set ι).indicator 1) n x

omit [Fintype ι] [Nonempty ι] in
theorem abs_singleton_indicator_le_one (s : Set ι) (y : ι) : |s.indicator (1 : ι → ℝ) y| ≤ 1 := by
  by_cases h : y ∈ s
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

omit [Nonempty ι] in
theorem sum_indicator_mul (g : ι → ℝ) (y : ι) :
    ∑ i, ({i} : Set ι).indicator (1 : ι → ℝ) y * g i = g y := by
  rw [Finset.sum_eq_single y (fun i _ hi => by
    rw [Set.indicator_of_notMem (fun h => hi (Set.mem_singleton_iff.1 h).symm), zero_mul])
    (by simp)]
  rw [Set.indicator_of_mem (Set.mem_singleton y), Pi.one_apply, one_mul]

omit [Nonempty ι] in
theorem sum_empiricalFreq_mul (g : ι → ℝ) (n : ℕ) (x : ℕ → ι) :
    ∑ i, empiricalFreq n x i * g i = empiricalMean g n x := by
  simp only [empiricalFreq, empiricalMean, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_indicator_mul g (x j), mul_sum]
  exact sum_congr rfl fun i _ => by ring

omit [Nonempty ι] in
theorem sum_empiricalFreq {n : ℕ} (hn : 0 < n) (x : ℕ → ι) : ∑ i, empiricalFreq n x i = 1 := by
  have h := sum_empiricalFreq_mul (fun _ => (1 : ℝ)) n x
  simp only [mul_one] at h
  rw [h, empiricalMean]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne'

omit [Fintype ι] [Nonempty ι] in
theorem empiricalFreq_nonneg (n : ℕ) (x : ℕ → ι) (i : ι) : 0 ≤ empiricalFreq n x i :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _)

omit [Fintype ι] [Nonempty ι] in
theorem abs_empiricalFreq_le (n : ℕ) (x : ℕ → ι) (i : ι) : |empiricalFreq n x i| ≤ 1 :=
  abs_inv_mul_sum_le (abs_singleton_indicator_le_one _) n x

section Probability

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ι}

omit [Nonempty ι] [IsProbabilityMeasure μ] in
theorem measurable_comp_empiricalFreq (hXm : ∀ j, Measurable (X j)) {β : Type*}
    [MeasurableSpace β] (F : (ι → ℝ) → β) (n : ℕ) :
    Measurable fun ω => F (empiricalFreq n fun j => X j ω) := by
  have : (fun ω => F (empiricalFreq n fun j => X j ω)) =
      (fun v : Fin n → ι => F fun i => (n : ℝ)⁻¹ * ∑ j : Fin n, ({i} : Set ι).indicator 1 (v j))
        ∘ (fun ω (j : Fin n) => X j ω) := by
    funext ω
    simp only [Function.comp]
    congr 1
    funext i
    rw [empiricalFreq, empiricalMean, Finset.sum_range]
  rw [this]
  exact (measurable_of_countable _).comp (measurable_pi_iff.2 fun j => hXm j)

omit [Fintype ι] [Nonempty ι] [IsProbabilityMeasure μ] in
theorem integral_indicator_comp (hXm : ∀ j, Measurable (X j)) (i : ι) :
    ∫ ω, ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω) ∂μ = μ.real (X 0 ⁻¹' {i}) := by
  have : (fun ω => ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω)) =
      (X 0 ⁻¹' {i}).indicator 1 := by
    funext ω
    rw [← Set.indicator_comp_right]
    rfl
  rw [this, integral_indicator_one (hXm 0 (measurableSet_singleton i))]

omit [Nonempty ι] in
/-- `E(p̂ₙ,ᵢ − pᵢ)² ≤ 1/n` for the empirical frequencies of an i.i.d. sample. -/
theorem integral_sq_empiricalFreq_sub_le (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i)
    (i : ι) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (empiricalFreq n (fun j => X j ω) i - p i) ^ 2 ∂μ ≤ (n : ℝ)⁻¹ := by
  have h := integral_sq_empiricalMean_sub hXm hX hident (h := ({i} : Set ι).indicator 1)
    (measurable_of_countable _) (H := 1) (abs_singleton_indicator_le_one _) hn
  rw [integral_indicator_comp hXm i, hlaw i] at h
  simp only [empiricalFreq]
  rw [h]
  have hv : Var[fun ω => ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω); μ] ≤ 1 := by
    have := variance_le_sq_of_bounded (μ := μ) (a := 0) (b := 1)
      (X := fun ω => ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω))
      (Eventually.of_forall fun ω => by
        by_cases hω : X 0 ω ∈ ({i} : Set ι)
        · simp [Set.indicator_of_mem hω]
        · simp [Set.indicator_of_notMem hω])
      ((measurable_of_countable (({i} : Set ι).indicator (1 : ι → ℝ))).comp (hXm 0)).aemeasurable
    linarith
  calc (n : ℝ)⁻¹ * Var[fun ω => ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω); μ]
      ≤ (n : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hv (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = (n : ℝ)⁻¹ := mul_one _

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [IsProbabilityMeasure μ] in
/-- Markov's inequality in real form: `μ{a ≤ f} ≤ E f / a` for `f ≥ 0` and `a > 0`. -/
theorem measureReal_le_integral_div {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f μ)
    {a : ℝ} (ha : 0 < a) : μ.real {ω | a ≤ f ω} ≤ (∫ ω, f ω ∂μ) / a := by
  rw [le_div_iff₀ ha, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf0) hfi a

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [IsProbabilityMeasure μ] in
theorem sqrt_eq_inv_sqrt_mul (n : ℕ) : Real.sqrt n = (Real.sqrt n)⁻¹ * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← sqrt_mul_inv, mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne', mul_one]

/-- **Theorem 4.3** (p. 948): the CLT for the transport cost from a finitely supported `P`,
centred at the population cost. Let `P = ∑ᵢ pᵢ δ_{xᵢ}` with all `pᵢ > 0`, let `X₀, X₁, …` be
i.i.d. with `P(X₀ = i) = pᵢ`, and let `p̂ₙ` be the empirical frequencies. If the costs
`c i = c(xᵢ, ·)` are measurable and `Q`-integrable, `Q` puts no mass on ties, and the optimal
potential `g₀` of `p` is unique up to an additive constant, then
`√n (𝒯_c(p̂ₙ, Q) − 𝒯_c(p, Q)) ⇝ N(0, Var g₀(X₀))`.

For the quadratic cost `c(x, y) = ‖x − y‖²` on `ℝᵈ` this is the paper's Theorem 4.3 with
`g₀ᵢ = ‖xᵢ‖² − 2zᵢ`, where `z` minimizes `V` in Proposition 4.2 and `zᵢ = φ₀(xᵢ)` for an
optimal potential `φ₀` from `P` to `Q` (p. 948). Hence
`Var g₀(X₀) = ∫ (‖x‖² − 2φ₀)² dP − (∫ (‖x‖² − 2φ₀) dP)²`, the `σ²(P, Q)` of Theorem 4.1.
The paper assumes that `Q` satisfies its condition (3) and has a finite fourth moment; here
`Q` only needs integrable costs (a finite second moment for the quadratic cost) and no mass on
ties (implied by a density), while uniqueness of the optimal potential up to constants, which
the paper derives from (3) in Proposition 4.2 (p. 945), is the hypothesis `huniq`. -/
theorem tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q) (hties : NoTies Q c)
    (hp : ∀ i, 0 < p i) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₀)
    (huniq : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → ∃ C : ℝ, ∀ i, g i = g₀ i + C)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => g₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c - semiDiscreteCost Q p c))
      atTop Y (fun _ => μ) P' := by
  have hp1 : ∑ i, p i = 1 := by
    calc ∑ i, p i = ∑ i, μ.real (X 0 ⁻¹' {i}) := sum_congr rfl fun i _ => (hlaw i).symm
      _ = μ.real (X 0 ⁻¹' ↑(univ : Finset ι)) :=
          sum_measureReal_preimage_singleton _ fun i _ => hXm 0 (measurableSet_singleton i)
      _ = 1 := by simp
  -- the linear term and the classical CLT
  let ξ : ℕ → Ω → ℝ := fun k ω => g₀ (X k ω)
  have hg₀m : Measurable g₀ := measurable_of_countable g₀
  have hg₀H : ∀ i, |g₀ i| ≤ ∑ i, |g₀ i| := fun i =>
    single_le_sum (f := fun i => |g₀ i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hξ2 : MemLp (ξ 0) 2 μ := MemLp.of_bound (hg₀m.comp (hXm 0)).aestronglyMeasurable
    (∑ i, |g₀ i|) (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hg₀H (X 0 ω))
  have hξind : iIndepFun ξ μ := iIndepFun.comp hX (fun _ => g₀) fun _ => hg₀m
  have hξid : ∀ k, IdentDistrib (ξ k) (ξ 0) μ μ := fun k => (hident k).comp hg₀m
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := μ) (X := ξ) hY hξ2 hξind hξid
  have hindi : ∀ i, Integrable (fun ω => ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω)) μ :=
    fun i => integrable_of_abs_le
      ((measurable_of_countable (({i} : Set ι).indicator (1 : ι → ℝ))).comp (hXm 0))
      fun ω => abs_singleton_indicator_le_one _ _
  have hE : ∫ ω, ξ 0 ω ∂μ = ∑ i, p i * g₀ i := by
    have : (fun ω => ξ 0 ω) =
        fun ω => ∑ i, ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω) * g₀ i :=
      funext fun ω => (sum_indicator_mul g₀ (X 0 ω)).symm
    rw [this, integral_finsetSum _ fun i _ => (hindi i).mul_const _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_indicator_comp hXm i, hlaw i]
  have hlin : ∀ (n : ℕ) (ω : Ω),
      Real.sqrt n * ∑ i, (empiricalFreq n (fun j => X j ω) i - p i) * g₀ i =
        (Real.sqrt n)⁻¹ * (∑ k ∈ range n, ξ k ω - n * ∫ ω', ξ 0 ω' ∂μ) := by
    intro n ω
    have h1 : ∑ i, (empiricalFreq n (fun j => X j ω) i - p i) * g₀ i =
        empiricalMean g₀ n (fun j => X j ω) - ∑ i, p i * g₀ i := by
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
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Y hclt ?_ fun n =>
    (measurable_const.mul ((measurable_comp_empiricalFreq hXm
      (fun q => semiDiscreteCost Q q c) n).sub measurable_const)).aemeasurable
  -- the remainder
  set D : ℕ → Ω → ℝ := fun n ω => semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c -
    semiDiscreteCost Q p c - ∑ i, (empiricalFreq n (fun j => X j ω) i - p i) * g₀ i with hD
  have hfun : ((fun (n : ℕ) ω => Real.sqrt n *
      (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c - semiDiscreteCost Q p c)) -
      fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ k ∈ range n, ξ k ω - n * ∫ ω', ξ 0 ω' ∂μ)) =
      fun (n : ℕ) ω => Real.sqrt n * D n ω := by
    funext n ω
    simp only [Pi.sub_apply, hD]
    rw [← hlin n ω]
    ring
  rw [hfun, tendstoInMeasure_iff_dist]
  intro η hη
  have key : Tendsto (fun n : ℕ => μ.real {ω | η ≤ dist (Real.sqrt n * D n ω)
      ((0 : Ω → ℝ) ω)}) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le measureReal_nonneg, fun a ha => ?_⟩
    set k : ℝ := (Fintype.card ι : ℝ)
    have hk : 1 ≤ k := by
      simp only [k]
      exact_mod_cast Fintype.card_pos
    set ε := min 1 (a * η ^ 2 / (4 * k ^ 2))
    have hε : 0 < ε := lt_min one_pos (by positivity)
    obtain ⟨δ, hδ, hδq⟩ :=
      exists_pos_abs_semiDiscreteCost_sub_le hcm hci hties hp hp1 hg₀ huniq hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * k / (a * δ ^ 2))
    filter_upwards [eventually_gt_atTop N] with n hn
    have hn0 : 0 < n := (Nat.zero_le N).trans_lt hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    set Δ : Ω → ι → ℝ := fun ω i => empiricalFreq n (fun j => X j ω) i - p i with hΔ
    set S : Ω → ℝ := fun ω => ∑ i, Δ ω i ^ 2 with hS
    have hS0 : ∀ ω, 0 ≤ S ω := fun ω => sum_nonneg fun i _ => sq_nonneg _
    have hSm : Measurable S :=
      measurable_comp_empiricalFreq hXm (fun q => ∑ i, (q i - p i) ^ 2) n
    have hΔb : ∀ ω i, |Δ ω i| ≤ 1 + |p i| := fun ω i =>
      (abs_sub _ _).trans (add_le_add_left (abs_empiricalFreq_le _ _ _) _)
    have hSi : Integrable S μ := by
      refine integrable_of_abs_le hSm (C := ∑ i, (1 + |p i|) ^ 2) fun ω => ?_
      rw [abs_of_nonneg (hS0 ω)]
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
            integral_sq_empiricalFreq_sub_le hXm hX hident hlaw i hn0
        _ = k * (n : ℝ)⁻¹ := by simp [k]
    -- the two bad events
    have hsub : {ω | η ≤ dist (Real.sqrt n * D n ω) ((0 : Ω → ℝ) ω)} ⊆
        {ω | δ ^ 2 ≤ S ω} ∪ {ω | η ^ 2 ≤ (n * ε ^ 2 * k) * S ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω
      by_cases hgood : ∀ i, |Δ ω i| < δ
      · right
        have hq := hδq (empiricalFreq n fun j => X j ω) (empiricalFreq_nonneg n _)
          (sum_empiricalFreq hn0 _) hgood
        have h1 : η ≤ Real.sqrt n * (ε * ∑ i, |Δ ω i|) := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hω
          exact hω.trans (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))
        have h2 := pow_le_pow_left₀ hη.le h1 2
        have h3 : (∑ i, |Δ ω i|) ^ 2 ≤ k * S ω := by
          have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |Δ ω i|)
          simpa [k, sq_abs] using this
        simp only [Set.mem_ofPred_eq]
        rw [mul_pow, mul_pow, Real.sq_sqrt hnR.le] at h2
        have h4 : 0 ≤ (n : ℝ) * ε ^ 2 := by positivity
        calc η ^ 2 ≤ n * (ε ^ 2 * (∑ i, |Δ ω i|) ^ 2) := by linarith
          _ ≤ n * (ε ^ 2 * (k * S ω)) := by gcongr
          _ = n * ε ^ 2 * k * S ω := by ring
      · left
        push Not at hgood
        obtain ⟨i, hi⟩ := hgood
        simp only [Set.mem_ofPred_eq]
        calc δ ^ 2 ≤ |Δ ω i| ^ 2 := pow_le_pow_left₀ hδ.le hi 2
          _ = Δ ω i ^ 2 := sq_abs _
          _ ≤ S ω := single_le_sum (f := fun i => Δ ω i ^ 2) (fun i _ => sq_nonneg _)
              (mem_univ i)
    have hb1 : μ.real {ω | δ ^ 2 ≤ S ω} < a / 2 := by
      have h1 := measureReal_le_integral_div hS0 hSi (pow_pos hδ 2)
      have h2 : (∫ ω, S ω ∂μ) / δ ^ 2 ≤ k * (n : ℝ)⁻¹ / δ ^ 2 :=
        div_le_div_of_nonneg_right hES (sq_nonneg _)
      have hnN : 2 * k / (a * δ ^ 2) < n := hN.trans (by exact_mod_cast hn)
      rw [div_lt_iff₀ (by positivity)] at hnN
      have h3 : k * (n : ℝ)⁻¹ / δ ^ 2 < a / 2 := by
        rw [div_lt_iff₀ (by positivity), ← div_eq_mul_inv, div_lt_iff₀ hnR]
        nlinarith
      linarith
    have hb2 : μ.real {ω | η ^ 2 ≤ (n * ε ^ 2 * k) * S ω} < a / 2 := by
      have hF0 : ∀ ω, 0 ≤ (n * ε ^ 2 * k) * S ω := fun ω =>
        mul_nonneg (by positivity) (hS0 ω)
      have h1 := measureReal_le_integral_div hF0 (hSi.const_mul _) (pow_pos hη 2)
      rw [integral_const_mul] at h1
      have h2 : (n * ε ^ 2 * k) * ∫ ω, S ω ∂μ ≤ ε ^ 2 * k ^ 2 := by
        calc (n * ε ^ 2 * k) * ∫ ω, S ω ∂μ ≤ (n * ε ^ 2 * k) * (k * (n : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hES (by positivity)
          _ = ε ^ 2 * k ^ 2 := by field_simp
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ a * η ^ 2 / (4 * k ^ 2) := min_le_right _ _
      have h3 : ε ^ 2 * k ^ 2 ≤ a / 4 * η ^ 2 := by
        have : ε ^ 2 ≤ ε := by nlinarith
        rw [le_div_iff₀ (by positivity)] at hε2
        nlinarith
      have h4 : (n * ε ^ 2 * k) * (∫ ω, S ω ∂μ) / η ^ 2 ≤ a / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    calc μ.real {ω | η ≤ dist (Real.sqrt n * D n ω) ((0 : Ω → ℝ) ω)}
        ≤ μ.real ({ω | δ ^ 2 ≤ S ω} ∪ {ω | η ^ 2 ≤ (n * ε ^ 2 * k) * S ω}) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | δ ^ 2 ≤ S ω} + μ.real {ω | η ^ 2 ≤ (n * ε ^ 2 * k) * S ω} :=
          measureReal_union_le _ _
      _ < a := by linarith
  have := ENNReal.tendsto_ofReal key
  rw [ENNReal.ofReal_zero] at this
  exact this.congr fun n => ofReal_measureReal

end Probability

/-! ### Non-vacuity: two atoms against the uniform law on `[0, 1]` -/

section TwoPoint

/-- The quadratic cost `(y − xᵢ)²` from the atoms `x₀ = 0`, `x₁ = 1` of `ℝ`. -/
noncomputable def twoPointCost (i : Fin 2) (y : ℝ) : ℝ := (y - ((i : ℕ) : ℝ)) ^ 2

/-- The uniform law on `[0, 1]`. -/
noncomputable def uniformIcc01 : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure uniformIcc01 := ⟨by simp [uniformIcc01, Real.volume_Icc]⟩

instance : NullSingletonClass uniformIcc01 := by
  unfold uniformIcc01
  infer_instance

theorem measureReal_unitUniform_Iio (a : ℝ) : uniformIcc01.real (Set.Iio a) = max 0 (min a 1) := by
  rw [uniformIcc01, measureReal_restrict_apply measurableSet_Iio]
  rcases le_or_gt a 0 with ha | ha
  · have : Set.Iio a ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun y ⟨h1, h2⟩ => by
        have : y < a := h1
        linarith [h2.1]
    rw [this, measureReal_empty, max_eq_left ((min_le_left a 1).trans ha)]
  rcases le_or_gt a 1 with hb | hb
  · have : Set.Iio a ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 a := by
      ext y
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, by linarith⟩
    rw [this, Real.volume_real_Ico_of_le ha.le, min_eq_left hb, max_eq_right ha.le, sub_zero]
  · have : Set.Iio a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
      Set.inter_eq_right.2 fun y hy => (hy.2.trans_lt hb : y < a)
    rw [this, Real.volume_real_Icc_of_le zero_le_one, min_eq_right hb.le,
      max_eq_right zero_le_one, sub_zero]

theorem openCell_twoPointCost_zero (g : Fin 2 → ℝ) :
    openCell twoPointCost g 0 = Set.Iio ((1 + g 0 - g 1) / 2) := by
  ext y
  simp only [openCell, Set.mem_ofPred_eq, Set.mem_Iio, Fin.forall_fin_two, twoPointCost]
  simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, one_ne_zero, not_false_eq_true,
    forall_const, true_and, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  constructor <;> intro h <;> nlinarith [h]

theorem eq_of_max_zero_min_one_eq {a t : ℝ} (h : max 0 (min a 1) = t) (ht0 : 0 < t)
    (ht1 : t < 1) : a = t := by
  rcases le_total a 1 with h1 | h1
  · rw [min_eq_left h1] at h
    rcases le_total a 0 with h2 | h2
    · rw [max_eq_left h2] at h
      linarith
    · rwa [max_eq_right h2] at h
  · rw [min_eq_right h1, max_eq_right zero_le_one] at h
    linarith

theorem measurable_twoPointCost (i : Fin 2) : Measurable (twoPointCost i) :=
  (measurable_id.sub_const _).pow_const 2

theorem integrable_twoPointCost (i : Fin 2) : Integrable (twoPointCost i) uniformIcc01 := by
  rw [uniformIcc01]
  exact ((continuous_id.sub continuous_const).pow 2).integrableOn_Icc

theorem noTies_twoPointCost : NoTies uniformIcc01 twoPointCost :=
  noTies_sq (x := fun i : Fin 2 => ((i : ℕ) : ℝ))
    fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h)

/-- **Non-vacuity of Theorem 4.3**: for `P = p₀ δ₀ + (1 − p₀) δ₁` with `0 < p₀ < 1` and `Q` uniform
on `[0, 1]`, the optimal potential exists, satisfies `g₀ 0 − g₀ 1 = 2p₀ − 1` (the cell of `0` is
`[0, p₀)`), and is unique up to an additive constant; all hypotheses of
`tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub` hold. -/
theorem twoPoint_optimalPotential {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1) :
    ∃ g₀ : Fin 2 → ℝ,
      IsMaxOn (semiDiscreteDual ![p₀, 1 - p₀] twoPointCost uniformIcc01) Set.univ g₀ ∧
      g₀ 0 - g₀ 1 = 2 * p₀ - 1 ∧
      ∀ g, IsMaxOn (semiDiscreteDual ![p₀, 1 - p₀] twoPointCost uniformIcc01) Set.univ g →
        ∃ C : ℝ, ∀ i, g i = g₀ i + C := by
  have hp : ∀ i, 0 < (![p₀, 1 - p₀] : Fin 2 → ℝ) i := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h0, by linarith⟩
  have hp1 : ∑ i, (![p₀, 1 - p₀] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
  have key : ∀ g, IsMaxOn (semiDiscreteDual ![p₀, 1 - p₀] twoPointCost uniformIcc01)
      Set.univ g → g 0 - g 1 = 2 * p₀ - 1 := by
    intro g hg
    have hm := measureReal_openCell_eq measurable_twoPointCost integrable_twoPointCost
      noTies_twoPointCost hg 0
    rw [openCell_twoPointCost_zero, measureReal_unitUniform_Iio] at hm
    have := eq_of_max_zero_min_one_eq hm h0 h1
    simp only [Matrix.cons_val_zero] at this
    linarith
  obtain ⟨g₀, -, hg₀⟩ := exists_isMaxOn_semiDiscreteDual measurable_twoPointCost
    integrable_twoPointCost hp hp1 0
  refine ⟨g₀, hg₀, key g₀ hg₀, fun g hg => ⟨g 1 - g₀ 1, ?_⟩⟩
  have e1 := key g hg
  have e2 := key g₀ hg₀
  intro i
  fin_cases i
  · simp only [Fin.zero_eta]
    linarith
  · simp only [Fin.mk_one]
    ring

/-- The variance of a function of a two-valued random variable:
`Var g(Z) = (g 0 − g 1)² p₀ (1 − p₀)` when `P(Z = 0) = p₀`. -/
theorem variance_comp_fin_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → Fin 2} (hZ : Measurable Z) {p₀ : ℝ}
    (hlaw : μ.real (Z ⁻¹' {0}) = p₀) (g : Fin 2 → ℝ) :
    Var[fun ω => g (Z ω); μ] = (g 0 - g 1) ^ 2 * (p₀ * (1 - p₀)) := by
  set I : Ω → ℝ := fun ω => ({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) (Z ω) with hI
  have hgi : ∀ i : Fin 2,
      g i = (g 0 - g 1) * ({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) i + g 1 := by
    intro i
    fin_cases i <;> simp
  have hg : (fun ω => g (Z ω)) = fun ω => (g 0 - g 1) * I ω + g 1 :=
    funext fun ω => hgi (Z ω)
  have hIm : Measurable I :=
    (measurable_of_countable (({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ))).comp hZ
  rw [hg, variance_add_const (X := fun ω => (g 0 - g 1) * I ω)
    (hIm.const_mul (g 0 - g 1)).aestronglyMeasurable, variance_const_mul]
  congr 1
  have hI2 : MemLp I 2 μ := MemLp.of_bound hIm.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_singleton_indicator_le_one ({0} : Set (Fin 2)) (Z ω))
  rw [variance_eq_sub hI2]
  have hsq : I ^ 2 = I := by
    funext ω
    simp only [Pi.pow_apply, hI]
    generalize Z ω = i
    fin_cases i <;> simp
  have hE : ∫ ω, I ω ∂μ = p₀ := by
    have : I = (Z ⁻¹' {0}).indicator 1 := by
      funext ω
      show ({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) (Z ω) = _
      rw [← Set.indicator_comp_right]
      rfl
    rw [this, integral_indicator_one (hZ (measurableSet_singleton 0)), hlaw]
  rw [hsq, hE]
  ring

/-- **Theorem 4.3 in the two-point example**: for i.i.d. `X₀, X₁, …` with
`P(X₀ = 0) = p₀ ∈ (0, 1)`, `P(X₀ = 1) = 1 − p₀`, and `Q` uniform on `[0, 1]`,
`√n (𝒯(p̂ₙ, Q) − 𝒯(p, Q)) ⇝ N(0, (2p₀ − 1)² p₀ (1 − p₀))`; the limit variance is nonzero for
`p₀ ≠ 1/2`. -/
theorem tendstoInDistribution_twoPoint {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 2} (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = (![p₀, 1 - p₀] : Fin 2 → ℝ) i)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 ((2 * p₀ - 1) ^ 2 * (p₀ * (1 - p₀))).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost uniformIcc01 (empiricalFreq n fun j => X j ω) twoPointCost -
          semiDiscreteCost uniformIcc01 ![p₀, 1 - p₀] twoPointCost))
      atTop Y (fun _ => μ) P' := by
  obtain ⟨g₀, hg₀, hdiff, huniq⟩ := twoPoint_optimalPotential h0 h1
  have hp : ∀ i, 0 < (![p₀, 1 - p₀] : Fin 2 → ℝ) i := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h0, by linarith⟩
  have hvar : Var[fun ω => g₀ (X 0 ω); μ] = (2 * p₀ - 1) ^ 2 * (p₀ * (1 - p₀)) := by
    rw [variance_comp_fin_two (hXm 0) (by simpa using hlaw 0) g₀, hdiff]
  rw [← hvar] at hY
  exact tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub measurable_twoPointCost
    integrable_twoPointCost noTies_twoPointCost hp hXm hX hident hlaw hg₀ huniq hY

end TwoPoint

end EmpiricalProcess.DelBarrioLoubes
