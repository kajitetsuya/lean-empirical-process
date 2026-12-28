/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.FiniteDimensional
import DependentEmpiricalProcess.MixingArray
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Finite-dimensional limits of sequential empirical processes of triangular arrays

The rows `X n 0, X n 1, …` of the array are strongly mixing with a common rate, pairwise stationary, and may have
different distributions. The covariances of the functions at each lag converge.

* `tendstoInDistribution_of_forall_inner`: the theorem of Cramér and Wold on varying probability spaces.
* `tendsto_integral_sum_mul_sum_div`: the covariances of partial sums over the first `⌊N s⌋` and `⌊N t⌋` variables.
* `tendstoInDistribution_partialSums`: the joint limit of the partial sums of several functions at several times. The
  limit is normal with covariances `min s t` times the long-run covariances.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology StrongMixing LongRunVariance FunctionalLimit
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace DependentEmpiricalProcess

/-- **The Cramér-Wold theorem** for random vectors on different probability spaces along a countably generated filter. -/
theorem tendstoInDistribution_of_forall_inner {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : ∀ n, Ω n → E} {Z' : Ω' → E}
    (hZ : ∀ n, AEMeasurable (Z n) (μ n)) (hZ' : AEMeasurable Z' ν)
    (h : ∀ v, TendstoInDistribution (fun n ω => ⟪Z n ω, v⟫_ℝ) l (fun ω => ⟪Z' ω, v⟫_ℝ) μ ν) :
    TendstoInDistribution Z l Z' μ ν := by
  refine ⟨hZ, hZ', tendsto_of_seq_tendsto fun u hu => ?_⟩
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun v => ?_
  have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 ((h v).tendsto.comp hu)) 1
  change Tendsto (fun n => charFun ((μ (u n)).map fun ω => ⟪Z (u n) ω, v⟫_ℝ) 1) atTop
    (𝓝 (charFun (ν.map fun ω => ⟪Z' ω, v⟫_ℝ) 1)) at h1
  change Tendsto (fun n => charFun ((μ (u n)).map (Z (u n))) v) atTop (𝓝 (charFun (ν.map Z') v))
  rw [charFun_map_eq_charFun_map_inner_one hZ']
  refine h1.congr fun n => ?_
  rw [charFun_map_eq_charFun_map_inner_one (hZ (u n))]

section Covariance

theorem sum_sum_ite_sub_eq (γ : ℕ → ℝ) (a c : ℕ) :
    ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range c, (if i ≤ j then γ (j - i) else 0) =
      ∑ k ∈ Finset.range c, (min a (c - k) : ℕ) * γ k := by
  have h1 : ∀ i, ∑ j ∈ Finset.range c, (if i ≤ j then γ (j - i) else 0) =
      ∑ k ∈ Finset.range c, if i + k < c then γ k else 0 := fun i => by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun j => j - i) (fun k => i + k) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
      simp only [Finset.mem_filter, Finset.mem_range] <;> intros <;> omega
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [show (Finset.range a).filter (fun i => i + k < c) = Finset.range (min a (c - k)) by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {U V : ℕ → Ω → ℝ} {γ γ' : ℕ → ℝ}

/-- The covariance of the partial sums of two jointly stationary sequences. -/
theorem integral_sum_mul_sum_eq (hU : ∀ i, MemLp (U i) 2 μ) (hV : ∀ i, MemLp (V i) 2 μ)
    (hγ : ∀ s k, ∫ ω, U s ω * V (s + k) ω ∂μ = γ k) (hγ' : ∀ s k, ∫ ω, V s ω * U (s + k) ω ∂μ = γ' k) (a c : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range a, U i ω) * ∑ j ∈ Finset.range c, V j ω ∂μ =
      ∑' k, ((min a (c - k) : ℕ) : ℝ) * γ k + ∑' k, ((min c (a - (k + 1)) : ℕ) : ℝ) * γ' (k + 1) := by
  have hI : ∀ i j, Integrable (fun ω => U i ω * V j ω) μ := fun i j => (hU i).integrable_mul (hV j)
  have e1 : ∀ i j, ∫ ω, U i ω * V j ω ∂μ =
      (if i ≤ j then γ (j - i) else 0) + if j + 1 ≤ i then γ' (i - (j + 1) + 1) else 0 := fun i j => by
    rcases Nat.lt_or_ge j i with h | h
    · rw [ite_eq_right (by omega), ite_eq_left (Nat.succ_le_of_lt h), zero_add, ← hγ' j]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [show j + (i - (j + 1) + 1) = i by omega, mul_comm]
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero, ← hγ i, show i + (j - i) = j by omega]
  have e2 : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range c, (if j + 1 ≤ i then γ' (i - (j + 1) + 1) else 0) =
      ∑ k ∈ Finset.range a, ((min c (a - (k + 1)) : ℕ) : ℝ) * γ' (k + 1) := by
    have h1 : ∀ j, ∑ i ∈ Finset.range a, (if j + 1 ≤ i then γ' (i - (j + 1) + 1) else 0) =
        ∑ k ∈ Finset.range a, if j + (k + 1) < a then γ' (k + 1) else 0 := fun j => by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun i => i - (j + 1)) (fun k => j + 1 + k) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
        simp only [Finset.mem_filter, Finset.mem_range] <;> intros <;> omega
    rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [show (Finset.range c).filter (fun j => j + (k + 1) < a) = Finset.range (min c (a - (k + 1))) by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp_rw [integral_finsetSum _ fun j _ => hI _ j, e1, Finset.sum_add_distrib]
  rw [sum_sum_ite_sub_eq, e2]
  congr 1
  · refine (tsum_eq_sum fun k hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    simp [Nat.sub_eq_zero_of_le hk]
  · refine (tsum_eq_sum fun k hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    simp [Nat.sub_eq_zero_of_le (hk.trans (Nat.le_succ k))]

end Covariance

section Array

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}

theorem tendsto_floor_mul_div (hN : Tendsto N l atTop) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => (⌊(N n : ℝ) * s⌋₊ : ℝ) / N n) l (𝓝 s) := by
  have h := (tendsto_nat_floor_mul_div_atTop hs).comp (tendsto_natCast_atTop_atTop.comp hN)
  exact h.congr fun n => by simp [mul_comm]

theorem natFloor_mul_le_self {n : ℕ} {s : ℝ} (hs : s ≤ 1) : ⌊(n : ℝ) * s⌋₊ ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg n) hs)

theorem tendsto_min_sub_div (hN : Tendsto N l atTop) {a c : ι → ℕ} {s t : ℝ}
    (ha : Tendsto (fun n => (a n : ℝ) / N n) l (𝓝 s)) (hc : Tendsto (fun n => (c n : ℝ) / N n) l (𝓝 t)) (ht : 0 ≤ t)
    (k : ℕ) : Tendsto (fun n => ((min (a n) (c n - k) : ℕ) : ℝ) / N n) l (𝓝 (min s t)) := by
  have h1 : Tendsto (fun n => (k : ℝ) / N n) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  have h2 := ha.min ((hc.sub h1).max (tendsto_const_nhds (x := (0 : ℝ))))
  rw [sub_zero] at h2
  have h3 : min s (max t 0) = min s t := by
    rw [max_eq_left ht]
  rw [h3] at h2
  refine h2.congr fun n => ?_
  have hN0 : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
  rw [Nat.cast_min, ← min_div_div_right hN0]
  congr 1
  rw [← sub_div, ← zero_div (N n : ℝ), max_div_div_right hN0]
  congr 1
  rcases le_total (c n) k with h | h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (by rw [sub_nonpos]; exact_mod_cast h)]; simp
  · rw [Nat.cast_sub h, max_eq_left (by rw [sub_nonneg]; exact_mod_cast h)]

variable {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}

/-- **The covariances of partial sums** of two sequences that are jointly stationary in every row, when the covariances
at each lag converge and are dominated. -/
theorem tendsto_integral_sum_mul_sum_div (hN : Tendsto N l atTop) {U V : ∀ n, ℕ → Ω n → ℝ} {γ γ' : ι → ℕ → ℝ} {Γ Γ' g : ℕ → ℝ}
    (hU : ∀ n i, MemLp (U n i) 2 (μ n)) (hV : ∀ n i, MemLp (V n i) 2 (μ n))
    (hγ : ∀ n s k, ∫ ω, U n s ω * V n (s + k) ω ∂μ n = γ n k) (hγ' : ∀ n s k, ∫ ω, V n s ω * U n (s + k) ω ∂μ n = γ' n k)
    (hg : Summable g) (hγg : ∀ n k, |γ n k| ≤ g k) (hγg' : ∀ n k, |γ' n k| ≤ g k)
    (hΓ : ∀ k, Tendsto (fun n => γ n k) l (𝓝 (Γ k))) (hΓ' : ∀ k, Tendsto (fun n => γ' n k) l (𝓝 (Γ' k)))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => (∫ ω, (∑ i ∈ Finset.range ⌊(N n : ℝ) * s⌋₊, U n i ω) *
      ∑ j ∈ Finset.range ⌊(N n : ℝ) * t⌋₊, V n j ω ∂μ n) / N n) l
      (𝓝 (min s t * (∑' k, Γ k + ∑' k, Γ' (k + 1)))) := by
  have hle : ∀ {n m : ℕ} {a : ℝ}, m ≤ n → |(m : ℝ) / n * a| ≤ |a| := fun {n m a} h => by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _))
  have hfs := tendsto_floor_mul_div hN hs.1
  have hft := tendsto_floor_mul_div hN ht.1
  have h1 : Tendsto (fun n => ∑' k, ((min ⌊(N n : ℝ) * s⌋₊ (⌊(N n : ℝ) * t⌋₊ - k) : ℕ) : ℝ) / N n * γ n k) l
      (𝓝 (∑' k, min s t * Γ k)) :=
    tendsto_tsum_of_dominated_convergence hg (fun k => (tendsto_min_sub_div hN hfs hft ht.1 k).mul (hΓ k))
      (.of_forall fun n k => (hle ((min_le_left _ _).trans (natFloor_mul_le_self hs.2))).trans (hγg n k))
  have h2 : Tendsto (fun n => ∑' k, ((min ⌊(N n : ℝ) * t⌋₊ (⌊(N n : ℝ) * s⌋₊ - (k + 1)) : ℕ) : ℝ) / N n * γ' n (k + 1)) l
      (𝓝 (∑' k, min t s * Γ' (k + 1))) :=
    tendsto_tsum_of_dominated_convergence ((summable_nat_add_iff 1).2 hg)
      (fun k => (tendsto_min_sub_div hN hft hfs hs.1 (k + 1)).mul (hΓ' (k + 1)))
      (.of_forall fun n k => (hle ((min_le_left _ _).trans (natFloor_mul_le_self ht.2))).trans (hγg' n (k + 1)))
  have h3 := h1.add h2
  rw [tsum_mul_left, tsum_mul_left, min_comm t s, ← mul_add] at h3
  refine h3.congr fun n => ?_
  rw [integral_sum_mul_sum_eq (hU n) (hV n) (hγ n) (hγ' n), add_div, ← tsum_div_const, ← tsum_div_const]
  congr 1 <;> exact tsum_congr fun k => by ring

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝒢 ℱ : ∀ n, ℕ → MeasurableSpace (Ω n)} {X : ∀ n, ℕ → Ω n → 𝒳} {b : ℕ → ℝ}
  {F : 𝒳 → ℝ} [∀ n, IsProbabilityMeasure (μ n)]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem IsStronglyMixing.rate_nonneg {n : ι} [IsProbabilityMeasure (μ n)]
    (hX : IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (k : ℕ) : 0 ≤ b k := by
  have := (hX.mixing 0 k).nonneg; linarith

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem IsStronglyMixing.antitone_rate {n : ι} (hX : IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) :
    Antitone b := fun i j h => by
  have h1 : b j / 2 ≤ b i / 2 := hX.rate_anti h
  linarith

/-- Lag covariances are dominated by the integrals of the squared quantile function of the envelope. -/
theorem abs_covariance_le (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2)
    (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) (hst : ∀ n, IsPairwiseStationary (μ n) (X n)) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ n k (h h' : 𝒳 → ℝ), Measurable h → Measurable h' → (∀ x, |h x| ≤ F x) → (∀ x, |h' x| ≤ F x) →
      |cov[fun ω => h (X n 0 ω), fun ω => h' (X n k ω); μ n]| ≤ g k := by
  obtain ⟨g, hg0, hg, hgle⟩ := hF.dominated
  have hP : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff ((hX n).measurable 0).aemeasurable).2 inferInstance
  refine ⟨fun k => 2 * g k, hg.mul_left 2, fun n k h h' hh hh' hhF hhF' => ?_⟩
  have hq : ∀ {f : 𝒳 → ℝ}, Measurable f → (∀ x, |f x| ≤ F x) → ∀ (i : ℕ) u,
      normQuantile (μ n) (fun ω => f (X n i ω)) u ≤ normQuantile ((μ n).map (X n 0)) F u := fun {f} hf hfF i u => by
    refine (tailQuantile_mono_ae (g := fun ω => ‖F (X n i ω)‖ₑ) (.of_forall fun ω => ?_) u).trans (le_of_eq ?_)
    · change ‖f (X n i ω)‖ₑ ≤ ‖F (X n i ω)‖ₑ
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF.nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hfF _)
    · refine congrFun (tailQuantile_eq_of_tail_eq fun t => ?_) u
      rw [← (hst n).map_eq i, Measure.map_apply ((hX n).measurable i) (measurableSet_lt measurable_const hF.measurable.eNorm)]
      rfl
  have hL : ∀ {f : 𝒳 → ℝ}, Measurable f → (∀ x, |f x| ≤ F x) → ∀ i, MemLp (fun ω => f (X n i ω)) 2 (μ n) :=
    fun {f} hf hfF i => by
      have h1 : MemLp f 2 ((μ n).map (X n i)) := by
        rw [(hst n).map_eq i]
        exact (hF.memLp_two n).mono' hf.aestronglyMeasurable (.of_forall hfF)
      exact h1.comp_of_map ((hX n).measurable i).aemeasurable
  have h1 := ((((hX n).mixing 0 k).levelMixingLE (show Measurable[ℱ n (0 + k)] fun ω => h' (X n k ω) from
    hh'.comp ((Nat.zero_add k).symm ▸ (hX n).measurable_future k))).tailMixingLE
      (hh.comp ((hX n).measurable_past 0))).ofReal_abs_covariance_le (hh.comp ((hX n).measurable 0)) (hh'.comp ((hX n).measurable k))
      ((hL hh hhF 0).integrable one_le_two) ((hL hh' hhF' k).integrable one_le_two)
      ((hL hh hhF 0).integrable_mul (hL hh' hhF' k))
  rw [covariance_eq_sub (hL hh hhF 0) (hL hh' hhF' k)]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (hg0 k)), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine h1.trans (mul_le_mul_right (le_trans ?_ (hgle n k)) _)
  rw [show 2 * (b k / 2) = b k by ring]
  refine lintegral_mono fun u => ?_
  rw [sq]
  exact mul_le_mul' (hq hh hhF 0 u) (hq hh' hhF' k u)

variable [l.IsCountablyGenerated] [l.NeBot]

/-- **The limits of weighted partial sums.** The weights depend on the function and on the time up to which it is
summed. -/
theorem tendstoInDistribution_weighted_partialSums {κ : Type*} [Fintype κ] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsPairwiseStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {h : κ → 𝒳 → ℝ}
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {s : κ → ℝ} (hs : ∀ j, s j ∈ Icc (0 : ℝ) 1) (v : κ → ℝ) {q : ℝ≥0}
    (hq : Tendsto (fun n => ∫ ω, (∑ j, v j * ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω)) ^ 2 ∂μ n) l
      (𝓝 (q : ℝ))) :
    TendstoInDistribution (fun n ω => ∑ j, v j * ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω)) l id μ
      (gaussianReal 0 q) := by
  classical
  obtain ⟨n₀⟩ : Nonempty ι := l.nonempty_of_neBot
  have hP : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff ((hX n).measurable 0).aemeasurable).2 inferInstance
  have hb0 : ∀ k, 0 ≤ b k := (hX n₀).rate_nonneg
  -- the envelope of the centered functions
  obtain ⟨C, hC0, hEF⟩ := hF.exists_forall_integral_le
  have hFi : ∀ n, Integrable F ((μ n).map (X n 0)) := fun n => (hF.memLp_two n).integrable one_le_two
  set V := ∑ j, |v j| with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set G : 𝒳 → ℝ := fun x => V * (F x + C) with hG
  have hGe : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b G := hF.mul_add hb0 hb hV0 hC0
  have hmap : ∀ n i, (μ n).map (X n i) = (μ n).map (X n 0) := fun n i => (hst n).map_eq i
  have hmean : ∀ n i j, |∫ ω, h j (X n i ω) ∂μ n| ≤ C := fun n i j => by
    rw [← integral_map (f := h j) ((hX n).measurable i).aemeasurable (hh j).aestronglyMeasurable, hmap]
    exact (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hFi n)
      (.of_forall (hhF j)))).trans (hEF n)
  let z : ∀ n, ℕ → Ω n → ℝ := fun n i ω => ∑ j, v j * if i < ⌊(N n : ℝ) * s j⌋₊ then h j (X n i ω) - ∫ ω, h j (X n i ω) ∂μ n else 0
  have hzG : ∀ n i ω, |z n i ω| ≤ G (X n i ω) := fun n i ω => by
    calc |z n i ω| ≤ ∑ j, |v j| * (F (X n i ω) + C) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := hF.nonneg (X n i ω)
          split_ifs
          · exact (abs_sub _ _).trans (add_le_add (hhF j _) (hmean n i j))
          · rw [abs_zero]; positivity
      _ = _ := by rw [← Finset.sum_mul]
  have hzm : ∀ (n i) {m : MeasurableSpace (Ω n)}, Measurable[m] (X n i) → Measurable[m] (z n i) := fun n i m hm => by
    refine Finset.measurable_fun_sum _ fun j _ => Measurable.const_mul ?_ _
    split_ifs
    · exact ((hh j).comp hm).sub_const _
    · exact measurable_const
  have hsum : ∀ n ω, ∑ i ∈ Finset.range (N n), z n i ω = ∑ j, v j * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω :=
    fun n ω => by
      simp only [z]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter, centeredSum]
      congr 2
      ext i
      have := natFloor_mul_le_self (n := N n) (hs j).2
      simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hhi : ∀ n i j, Integrable (fun ω => h j (X n i ω)) (μ n) := fun n i j => by
    have h1 : Integrable (h j) ((μ n).map (X n i)) := by
      rw [hmap]; exact (hFi n).mono' (hh j).aestronglyMeasurable (.of_forall (hhF j))
    exact (integrable_map_measure (hh j).aestronglyMeasurable ((hX n).measurable i).aemeasurable).1 h1
  let Y : ∀ n, ℤ → Ω n → ℝ := fun n t ω => (√(N n : ℝ))⁻¹ * z n t.toNat ω
  obtain ⟨g, hg0, hg, hgle⟩ := hGe.dominated
  have hGq : ∀ n i u, normQuantile (μ n) (fun ω => G (X n i ω)) u = normQuantile ((μ n).map (X n 0)) G u := fun n i u => by
    refine congrFun (tailQuantile_eq_of_tail_eq fun t => ?_) u
    rw [← hmap n i, Measure.map_apply ((hX n).measurable i) (measurableSet_lt measurable_const hGe.measurable.eNorm)]
    rfl
  have hGL : ∀ n i, MemLp (fun ω => G (X n i ω)) 2 (μ n) := fun n i => by
    have h1 := hGe.memLp_two n
    rw [← hmap n i] at h1
    exact h1.comp_of_map ((hX n).measurable i).aemeasurable
  have hzL : ∀ n i, MemLp (z n i) 2 (μ n) := fun n i =>
    (hGL n i).mono' (hzm n i ((hX n).measurable i)).aestronglyMeasurable (.of_forall fun ω => hzG n i ω)
  have harr : IsStrongMixingArray l μ (fun n => sequenceSigmaAlgebra (X n)) (fun _ k => b k / 2) N (fun n => (√(N n : ℝ))⁻¹) 1 g Y := by
    refine ⟨fun n t => ?_, fun n => alphaMixingLE_sequenceSigmaAlgebra (hX n).past_mono (hX n).future_anti (hX n).measurable_past
      (hX n).measurable_future (hX n).mixing, hg0, hg, fun n => by positivity, ?_, fun n => ?_, fun n t _ => (hzL n _).const_mul _,
      fun n t ht => ?_, fun n t _ => ?_, fun n t ht k => ?_, fun ε hε η hη => ?_⟩
    · unfold sequenceSigmaAlgebra
      split_ifs
      · exact ((hX n).measurable _).comap_le
      · exact bot_le
    · exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
    · rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact mul_inv_le_one
    · refine Measurable.stronglyMeasurable (Measurable.const_mul (hzm n _ ?_) _)
      rw [sequenceSigmaAlgebra, ite_eq_left (Finset.mem_Ico.1 ht).1]
      exact comap_measurable _
    · change ∫ ω, (√(N n : ℝ))⁻¹ * z n t.toNat ω ∂μ n = 0
      rw [integral_const_mul]
      refine mul_eq_zero_of_right _ ?_
      have hi : ∀ j, Integrable (fun ω => if t.toNat < ⌊(N n : ℝ) * s j⌋₊ then
          h j (X n t.toNat ω) - ∫ ω, h j (X n t.toNat ω) ∂μ n else 0) (μ n) := fun j => by
        split_ifs
        · exact (hhi n _ j).sub (integrable_const _)
        · exact integrable_zero _ _ _
      simp only [z]
      rw [integral_finsetSum _ fun j _ => (hi j).const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul]
      split_ifs
      · rw [integral_sub (hhi n _ j) (integrable_const _)]; simp
      · simp
    · have hN0 : (0 : ℝ) < N n := by
        have := Finset.mem_Ico.1 ht
        exact_mod_cast this.1.trans_lt this.2
      have hc : 0 < (√(N n : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hN0)
      have h1 : ∀ u, normQuantile (μ n) (Y n t) u ≤ ENNReal.ofReal (√(N n : ℝ))⁻¹ * normQuantile ((μ n).map (X n 0)) G u := fun u => by
        rw [← hGq n t.toNat, normQuantile, normQuantile, ← tailQuantile_const_mul _ (by simpa using hc) ENNReal.ofReal_ne_top]
        refine tailQuantile_mono_ae (.of_forall fun ω => ?_) u
        change ‖(√(N n : ℝ))⁻¹ * z n t.toNat ω‖ₑ ≤ _
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos hc, ENNReal.ofReal_mul hc.le, Real.eNorm_eq_ofReal_abs]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ((hzG n _ ω).trans (le_abs_self _))) _
      rw [show 2 * (b k / 2) = b k by ring, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hc.le]
      refine le_trans (lintegral_mono fun u => pow_le_pow_left (h1 u) 2) ?_
      simp_rw [mul_pow]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      exact mul_le_mul_right (hgle n k) _
    · obtain ⟨y, hy0, hy⟩ := hGe.exists_tail hη
      have h1 : Tendsto (fun n => ε * √(N n : ℝ)) l atTop :=
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul_atTop hε
      filter_upwards [h1.eventually_ge_atTop y] with n hn
      have hterm : ∀ t ∈ Finset.Ico 0 (N n : ℤ), tailSecondMoment (μ n) ε (Y n t) ≤ (N n : ℝ)⁻¹ * η := fun t ht => by
        have hN0 : (0 : ℝ) < N n := by
          have := Finset.mem_Ico.1 ht
          exact_mod_cast this.1.trans_lt this.2
        have hsN : 0 < √(N n : ℝ) := Real.sqrt_pos.2 hN0
        have hYm : Measurable (Y n t) := (hzm n _ ((hX n).measurable _)).const_mul _
        have hGm : Measurable fun ω => G (X n t.toNat ω) := hGe.measurable.comp ((hX n).measurable _)
        rw [tailSecondMoment, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) (hYm.norm.pow_const 2).aestronglyMeasurable]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        have hYabs : ∀ ω, ‖Y n t ω‖ ≤ (√(N n : ℝ))⁻¹ * G (X n t.toNat ω) := fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hsN)]
          exact mul_le_mul_of_nonneg_left (hzG n _ ω) (inv_pos.2 hsN).le
        calc ∫⁻ ω in {ω | ε < ‖Y n t ω‖}, ENNReal.ofReal (‖Y n t ω‖ ^ 2) ∂μ n
            ≤ ∫⁻ ω in {ω | y < G (X n t.toNat ω)}, ENNReal.ofReal (‖Y n t ω‖ ^ 2) ∂μ n := by
              refine lintegral_mono_set fun ω hω => ?_
              have h2 := lt_of_lt_of_le (show ε < ‖Y n t ω‖ from hω) (hYabs ω)
              rw [inv_mul_eq_div, lt_div_iff₀ hsN] at h2
              exact hn.trans_lt h2
          _ ≤ ∫⁻ ω in {ω | y < G (X n t.toNat ω)}, ENNReal.ofReal (N n : ℝ)⁻¹ * ‖G (X n t.toNat ω)‖ₑ ^ 2 ∂μ n := by
              refine lintegral_mono fun ω => ?_
              have hG0 := hGe.nonneg (X n t.toNat ω)
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hG0, ← ENNReal.ofReal_pow hG0, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (hYabs ω) 2).trans (le_of_eq ?_))
              rw [mul_pow, inv_pow, Real.sq_sqrt hN0.le]
          _ = ENNReal.ofReal (N n : ℝ)⁻¹ * ∫⁻ x in {x | y < G x}, ‖G x‖ₑ ^ 2 ∂(μ n).map (X n 0) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hmap n t.toNat,
                setLIntegral_map (measurableSet_lt measurable_const hGe.measurable) (hGe.measurable.eNorm.pow_const 2)
                  ((hX n).measurable _)]
              rfl
          _ ≤ _ := by
              rw [ENNReal.ofReal_mul (by positivity)]
              exact mul_le_mul_right (hy n) _
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, ← mul_assoc]
      simp only [sub_zero, Int.toNat_natCast]
      exact mul_le_of_le_one_left hη.le mul_inv_le_one
  have e : ∀ n ω, ∑ t ∈ Finset.Ico 0 (N n : ℤ), Y n t ω =
      ∑ j, v j * ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω) := fun n ω => by
    rw [sum_Ico_zero_intCast]
    simp only [Y, Int.toNat_natCast]
    rw [← Finset.mul_sum, hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfin := harr.tendstoInDistribution_sum (k := N) (fun _ => le_rfl) (v := q) (by simpa only [e] using hq)
  simpa only [e] using hfin

private theorem partialSums_aux {κ : Type*} [Fintype κ] [DecidableEq κ] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsPairwiseStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {h : κ → 𝒳 → ℝ}
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {Γ : ℕ → Matrix κ κ ℝ}
    (hΓ : ∀ k i j, Tendsto (fun n => cov[fun ω => h i (X n 0 ω), fun ω => h j (X n k ω); μ n]) l (𝓝 (Γ k i j)))
    {s : κ → ℝ} (hs : ∀ j, s j ∈ Icc (0 : ℝ) 1) :
    (Matrix.of fun i j => min (s i) (s j) * longRunCovariance Γ i j).PosSemidef ∧
    (∀ i j, Tendsto (fun n => ∫ ω, ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s i⌋₊ (h i) ω) *
      ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω) ∂μ n) l
      (𝓝 (min (s i) (s j) * longRunCovariance Γ i j))) ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 fun j =>
      (√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω) l id μ
      (multivariateGaussian 0 (Matrix.of fun i j => min (s i) (s j) * longRunCovariance Γ i j)) := by
  set M : Matrix κ κ ℝ := Matrix.of fun i j => min (s i) (s j) * longRunCovariance Γ i j with hM
  obtain ⟨g, hg, hgle⟩ := abs_covariance_le hX hF hst
  have hg' : ∀ n k i j, |cov[fun ω => h i (X n 0 ω), fun ω => h j (X n k ω); μ n]| ≤ g k := fun n k i j =>
    hgle n k _ _ (hh i) (hh j) (hhF i) (hhF j)
  have hΓg : ∀ k i j, |Γ k i j| ≤ g k := fun k i j =>
    le_of_tendsto' (hΓ k i j).abs fun n => hg' n k i j
  have hmap : ∀ n i, (μ n).map (X n i) = (μ n).map (X n 0) := fun n i => (hst n).map_eq i
  have hL : ∀ n i j, MemLp (fun ω => h j (X n i ω)) 2 (μ n) := fun n i j => by
    have h1 : MemLp (h j) 2 ((μ n).map (X n i)) := by
      rw [hmap]; exact (hF.memLp_two n).mono' (hh j).aestronglyMeasurable (.of_forall (hhF j))
    exact h1.comp_of_map ((hX n).measurable i).aemeasurable
  let U : κ → ∀ n, ℕ → Ω n → ℝ := fun j n i ω => h j (X n i ω) - ∫ ω, h j (X n i ω) ∂μ n
  have hU : ∀ j n i, MemLp (U j n i) 2 (μ n) := fun j n i => (hL n i j).sub (memLp_const _)
  have hUU : ∀ i j n s k, ∫ ω, U i n s ω * U j n (s + k) ω ∂μ n = cov[fun ω => h i (X n 0 ω), fun ω => h j (X n k ω); μ n] :=
    fun i j n s k => by
      have hm : ∀ (j : κ) (i : ℕ), ∫ ω, h j (X n i ω) ∂μ n = ∫ x, h j x ∂(μ n).map (X n 0) := fun j i => by
        rw [← hmap n i, integral_map ((hX n).measurable i).aemeasurable (hh j).aestronglyMeasurable]
      have h1 := (hst n s k).comp (u := fun p : 𝒳 × 𝒳 => (h i p.1 - ∫ y, h i y ∂(μ n).map (X n 0)) *
        (h j p.2 - ∫ y, h j y ∂(μ n).map (X n 0)))
        ((((hh i).comp measurable_fst).sub_const _).mul (((hh j).comp measurable_snd).sub_const _))
      rw [covariance]
      simp only [U, hm]
      exact h1.integral_eq
  have hcov : ∀ i j, Tendsto (fun n => ∫ ω, ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s i⌋₊ (h i) ω) *
      ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω) ∂μ n) l (𝓝 (M i j)) := fun i j => by
    have h1 := tendsto_integral_sum_mul_sum_div hN (hU i) (hU j) (hUU i j) (hUU j i) hg (fun n k => hg' n k i j)
      (fun n k => hg' n k j i) (fun k => hΓ k i j) (fun k => hΓ k j i) (hs i) (hs j)
    have hsm : ∀ i j, Summable fun k => Γ (k + 1) i j := fun i j =>
      .of_norm_bounded ((summable_nat_add_iff 1).2 hg) fun k => hΓg (k + 1) i j
    have e1 : ∑' k, Γ k i j + ∑' k, Γ (k + 1) j i = longRunCovariance Γ i j := by
      rw [longRunCovariance, Matrix.of_apply, (hsm i j).tsum_add (hsm j i),
        ((summable_nat_add_iff 1).1 (hsm i j)).tsum_eq_zero_add, add_assoc]
    rw [e1] at h1
    refine h1.congr fun n => ?_
    rw [div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have e2 : (√(N n : ℝ))⁻¹ * (√(N n : ℝ))⁻¹ = (N n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp only [centeredSum, U, ← e2]; ring
  have hSL : ∀ n (j : κ), MemLp (fun ω => (√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω) 2 (μ n) :=
    fun n j => (memLp_finsetSum _ fun i _ => hU j n i).const_mul _
  have hvar : ∀ v : κ → ℝ, Tendsto (fun n => ∫ ω, (∑ j, v j * ((√(N n : ℝ))⁻¹ *
      centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω)) ^ 2 ∂μ n) l (𝓝 (v ⬝ᵥ M *ᵥ v)) := fun v => by
    have h1 : Tendsto (fun n => ∑ i, ∑ j, v i * v j * ∫ ω, ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s i⌋₊ (h i) ω) *
        ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω) ∂μ n) l (𝓝 (∑ i, ∑ j, v i * v j * M i j)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hcov i j).const_mul _
    have e1 : ∑ i, ∑ j, v i * v j * M i j = v ⬝ᵥ M *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← e1]
    refine h1.congr fun n => ?_
    have hI : ∀ i j, Integrable (fun ω => v i * v j * (((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s i⌋₊ (h i) ω) *
        ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω))) (μ n) := fun i j =>
      ((hSL n i).integrable_mul (hSL n j)).const_mul _
    simp_rw [← integral_const_mul]
    simp_rw [← integral_finsetSum _ fun j _ => hI _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hq0 : ∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ M *ᵥ v := fun v => ge_of_tendsto' (hvar v) fun n => integral_nonneg fun _ => sq_nonneg _
  have hpsd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => by simpa using hq0 v
    ext i j
    simp only [hM, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, longRunCovariance]
    rw [min_comm]
    congr 1
    congr 1
    · refine tendsto_nhds_unique (hΓ 0 j i) ((hΓ 0 i j).congr fun n => covariance_comm _ _)
    · exact tsum_congr fun k => add_comm _ _
  have hSm : ∀ n (j : κ), Measurable fun ω => (√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω :=
    fun n j => (measurable_centeredSum (hX n).measurable _ (hh j)).const_mul _
  refine ⟨hpsd, hcov, tendstoInDistribution_of_forall_inner
    (fun n => ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (hSm n))).aemeasurable) measurable_id.aemeasurable fun v => ?_⟩
  have hlim := tendstoInDistribution_weighted_partialSums (q := (v ⬝ᵥ M *ᵥ v).toNNReal) hN hX hst hb hF hh hhF hs v
    (by rw [Real.coe_toNNReal _ (hq0 v)]; exact hvar v)
  have e : ∀ n ω, ⟪(WithLp.toLp 2 fun j => (√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω :
      EuclideanSpace ℝ κ), v⟫_ℝ = ∑ j, v j * ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω) := fun n ω => by
    simp [PiLp.inner_apply]
  have e2 : (multivariateGaussian 0 M).map (fun x => ⟪id x, v⟫_ℝ) = gaussianReal 0 (v ⬝ᵥ M *ᵥ v).toNNReal := by
    have := (measurePreserving_inner_multivariateGaussian (μ := 0) hpsd v).map_eq
    simpa [real_inner_comm] using this
  simp only [e]
  refine ⟨hlim.forall_aemeasurable, by fun_prop, ?_⟩
  convert hlim.tendsto using 2
  refine Subtype.ext ?_
  change (multivariateGaussian 0 M).map _ = (gaussianReal 0 _).map id
  rw [Measure.map_id]; exact e2

/-- **Finite-dimensional limits of the sequential empirical process** of a triangular array of strongly mixing rows. The
partial sums of the functions `h j` up to the times `s j` converge jointly to a normal distribution with the covariances
`min (s i) (s j)` times the long-run covariances of the functions. -/
theorem tendstoInDistribution_partialSums {κ : Type*} [Fintype κ] [DecidableEq κ] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsPairwiseStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {h : κ → 𝒳 → ℝ}
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {Γ : ℕ → Matrix κ κ ℝ}
    (hΓ : ∀ k i j, Tendsto (fun n => cov[fun ω => h i (X n 0 ω), fun ω => h j (X n k ω); μ n]) l (𝓝 (Γ k i j)))
    {s : κ → ℝ} (hs : ∀ j, s j ∈ Icc (0 : ℝ) 1) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 fun j =>
      (√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω) l id μ
      (multivariateGaussian 0 (Matrix.of fun i j => min (s i) (s j) * longRunCovariance Γ i j)) :=
  (partialSums_aux hN hX hst hb hF hh hhF hΓ hs).2.2

/-- **The limits of the covariances of the partial sums.** -/
theorem tendsto_integral_partialSum_mul_partialSum {κ : Type*} [Fintype κ] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsPairwiseStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {h : κ → 𝒳 → ℝ}
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {Γ : ℕ → Matrix κ κ ℝ}
    (hΓ : ∀ k i j, Tendsto (fun n => cov[fun ω => h i (X n 0 ω), fun ω => h j (X n k ω); μ n]) l (𝓝 (Γ k i j)))
    {s : κ → ℝ} (hs : ∀ j, s j ∈ Icc (0 : ℝ) 1) (i j : κ) :
    Tendsto (fun n => ∫ ω, ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s i⌋₊ (h i) ω) *
      ((√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s j⌋₊ (h j) ω) ∂μ n) l
      (𝓝 (min (s i) (s j) * longRunCovariance Γ i j)) := by
  classical
  exact (partialSums_aux hN hX hst hb hF hh hhF hΓ hs).2.1 i j

/-- The limiting covariances are positive semidefinite. -/
theorem posSemidef_min_mul_longRunCovariance {κ : Type*} [Fintype κ] (hN : Tendsto N l atTop)
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsPairwiseStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {h : κ → 𝒳 → ℝ}
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {Γ : ℕ → Matrix κ κ ℝ}
    (hΓ : ∀ k i j, Tendsto (fun n => cov[fun ω => h i (X n 0 ω), fun ω => h j (X n k ω); μ n]) l (𝓝 (Γ k i j)))
    {s : κ → ℝ} (hs : ∀ j, s j ∈ Icc (0 : ℝ) 1) :
    (Matrix.of fun i j => min (s i) (s j) * longRunCovariance Γ i j).PosSemidef := by
  classical
  exact (partialSums_aux (κ := κ) hN hX hst hb hF hh hhF hΓ hs).1

/-- **The limit of one partial sum** up to the time `s`. -/
theorem tendstoInDistribution_partialSum (hN : Tendsto N l atTop)
    (hX : ∀ n, IsStronglyMixing (μ n) (𝒢 n) (ℱ n) (X n) fun k => b k / 2) (hst : ∀ n, IsPairwiseStationary (μ n) (X n))
    (hb : Summable b) (hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) b F) {h : 𝒳 → ℝ}
    (hh : Measurable h) (hhF : ∀ x, |h x| ≤ F x) {γ : ℕ → ℝ}
    (hγ : ∀ k, Tendsto (fun n => cov[fun ω => h (X n 0 ω), fun ω => h (X n k ω); μ n]) l (𝓝 (γ k)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    TendstoInDistribution (fun n ω => (√(N n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(N n : ℝ) * s⌋₊ h ω) l id μ
      (gaussianReal 0 (s * (γ 0 + ∑' k, (γ (k + 1) + γ (k + 1)))).toNNReal) := by
  have h1 := tendstoInDistribution_partialSums (κ := Unit) (h := fun _ => h) (Γ := fun k => Matrix.of fun _ _ => γ k)
    (s := fun _ => s) hN hX hst hb hF (fun _ => hh) (fun _ => hhF) (fun k _ _ => hγ k) fun _ => hs
  have h2 := posSemidef_min_mul_longRunCovariance (κ := Unit) (h := fun _ => h) (Γ := fun k => Matrix.of fun _ _ => γ k)
    (s := fun _ => s) hN hX hst hb hF (fun _ => hh) (fun _ => hhF) (fun k _ _ => hγ k) fun _ => hs
  have h3 := h1.continuous_comp (g := fun v : EuclideanSpace ℝ Unit => v ()) (by fun_prop)
  have h4 := (measurePreserving_eval_multivariateGaussian (μ := 0) h2 (i := ())).map_eq
  refine ⟨h3.forall_aemeasurable, by fun_prop, ?_⟩
  convert h3.tendsto using 2
  · rfl
  · refine Subtype.ext ?_
    refine Eq.trans (Measure.map_id.trans ?_) h4.symm
    simp [longRunCovariance]

end Array

end DependentEmpiricalProcess
