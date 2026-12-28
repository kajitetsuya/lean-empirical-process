/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcessExamples.RenewalChain
import EmpiricalProcess.VC.Examples

/-!
# The bootstrap test for a structural break in a two-state Markov chain

A concrete dependent sequence for which every hypothesis of the test is proved, including the positive long-run variance. The
chain takes two values, and draws its state anew with probability `1 / 2` at each step.

* `longRunCovariance_chain`: the long-run variance of a bounded function `f` of the chain of
  `StrongMixingExamples.RenewalChain` is `Var f (1 + ρ) / (1 - ρ)`, where `ρ` is the probability of keeping the state.
* `longRunCovariance_two_state`: it is `3 / 4` for the indicator of one state of the two-state chain.
* `tendsto_measure_upperQuantile_lt_cusum_two_state`: the level of the test tends to `1 / 20`, with blocks of length `√n`, and
  `tendsto_measure_upperQuantile_lt_cusum_two_state_vc`, through the theorem for VC classes, with any allowed length.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing LongRunVariance
  DependentEmpiricalProcess DependentEmpiricalProcessExamples
  StrongMixingExamples.RenewalChain
open scoped ENNReal

namespace DependentEmpiricalProcessExamples.TwoStateChain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ζ : ℤ → Ω → Bool × ℝ}
  (hζ : ∀ t, Measurable (ζ t)) (hi : iIndepFun ζ μ) (hd : ∀ t, IdentDistrib (ζ t) (ζ 0) μ μ) {ρ : ℝ}
  (hρ : μ.real {ω | (ζ 0 ω).1 = false} = ρ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t ω, |(ζ t ω).2| ≤ M)

include hζ hi hd hρ hM hb

/-- The covariances of a bounded function of the renewal chain. -/
theorem covariance_comp_chain {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (k : ℕ) :
    cov[fun ω => f (chain ζ (0 : ℕ) ω), fun ω => f (chain ζ (k : ℕ) ω); μ] = ρ ^ k * Var[fun ω => f (chain ζ (0 : ℕ) ω); μ] := by
  have hm : ∀ t : ℤ, Measurable fun ω => f (chain ζ t ω) := fun t => hf.comp (measurable_chain hζ t)
  have hL : ∀ t : ℤ, MemLp (fun ω => f (chain ζ t ω)) 2 μ := fun t =>
    MemLp.of_bound (hm t).aestronglyMeasurable C (.of_forall fun ω => hC _)
  have hI : ∀ t : ℤ, Integrable (fun ω => f (chain ζ t ω)) μ := fun t => (hL t).integrable one_le_two
  set e := ∫ ω, f (chain ζ (0 : ℕ) ω) ∂μ with he
  let Y : Ω → ℝ := fun ω => f (chain ζ (0 : ℕ) ω) - e
  have hY0 : ∫ ω, Y ω ∂μ = 0 := by
    change ∫ ω, (f (chain ζ (0 : ℕ) ω) - e) ∂μ = 0
    rw [integral_sub (hI _) (integrable_const _)]; simp [he]
  have key : ∀ k : ℕ, cov[fun ω => f (chain ζ (0 : ℕ) ω), fun ω => f (chain ζ (k : ℕ) ω); μ] =
      ∫ ω, Y ω * f (chain ζ (k : ℕ) ω) ∂μ := fun k => by
    rw [covariance_eq_sub (hL _) (hL _)]
    change _ = ∫ ω, (f (chain ζ (0 : ℕ) ω) - e) * f (chain ζ (k : ℕ) ω) ∂μ
    simp only [sub_mul]
    have i1 : Integrable (fun ω => f (chain ζ (0 : ℕ) ω) * f (chain ζ (k : ℕ) ω)) μ := (hL _).integrable_mul (hL _)
    rw [integral_sub i1 ((hI _).const_mul _), integral_const_mul]
    rfl
  induction k with
  | zero => rw [pow_zero, one_mul, covariance_self (hm _).aemeasurable]
  | succ k ih =>
    have h := integral_mul_chain_succ hζ hi hd hρ hM hb (t := (k : ℤ)) (Y := Y)
      (((hf.comp (measurable_chain_inn (by simp)))).sub_const _) (C := C + |e|)
      (fun ω => (abs_sub _ _).trans (add_le_add (hC _) le_rfl)) hf (F := C) (fun x _ => hC x)
    rw [hY0, zero_mul, add_zero, ← key k, ih] at h
    rw [key, pow_succ, Nat.cast_succ, h]; ring

/-- **The long-run variance** of a bounded function of the chain is `Var f (1 + ρ) / (1 - ρ)`. -/
theorem longRunCovariance_chain (hρ1 : ρ < 1) {𝓕 : Set (ℝ → ℝ)} (f : 𝓕) (hf : Measurable f.1) {C : ℝ} (hC : ∀ x, |f.1 x| ≤ C) :
    longRunCovariance (lagCovariance μ (fun n : ℕ => chain ζ n) fun f : 𝓕 => (f : ℝ → ℝ)) f f =
      Var[fun ω => f.1 (chain ζ (0 : ℕ) ω); μ] * ((1 + ρ) / (1 - ρ)) := by
  have hρ0 : 0 ≤ ρ := hρ ▸ measureReal_nonneg
  have h := covariance_comp_chain hζ hi hd hρ hM hb hf hC
  simp only [longRunCovariance, lagCovariance, Matrix.of_apply]
  simp only [h]
  set V := Var[fun ω => f.1 (chain ζ (0 : ℕ) ω); μ]
  have e : ∀ k : ℕ, ρ ^ (k + 1) * V + ρ ^ (k + 1) * V = ρ ^ k * (2 * ρ * V) := fun k => by ring
  simp only [e]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1]
  have : 1 - ρ ≠ 0 := by linarith
  field_simp; ring

omit hζ hi hd hρ hM hb [IsProbabilityMeasure μ]

/-- The chain is at most `0` with probability `1 / 2`. -/
theorem prob_two_state : flips.real {ω | chain step (0 : ℕ) ω ∈ Iic (0 : ℝ)} = 1 / 2 := by
  have h := moment_chain measurable_step iIndepFun_step identDistrib_step keep_step zero_le_one abs_step_le
    (f := (Iic (0 : ℝ)).indicator 1) (measurable_one.indicator measurableSet_Iic) (F := 1) fun x _ => by
      simp only [indicator]; split_ifs <;> simp
  have h2 := integral_flips 0 fun d => if (toStep d).1 = true then (Iic (0 : ℝ)).indicator 1 (toStep d).2 else 0
  rw [integral_coins] at h2
  rw [show (∫ ω, (if (step 0 ω).1 = true then (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (step 0 ω).2 else 0) ∂flips) = 1 / 4 from
    h2.trans (by norm_num [toStep, indicator])] at h
  have hs : MeasurableSet {ω | chain step (0 : ℕ) ω ∈ Iic (0 : ℝ)} := measurable_chain measurable_step _ measurableSet_Iic
  rw [← integral_indicator_one hs]
  have : ∫ ω, {ω | chain step (0 : ℕ) ω ∈ Iic (0 : ℝ)}.indicator (1 : (ℤ → Bool × Bool) → ℝ) ω ∂flips =
    ∫ ω, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (chain step 0 ω) ∂flips := rfl
  rw [this]; linarith

/-- The long-run variance of `1{x ≤ 0}` for the two-state chain is `3 / 4`; for independent draws it would be `1 / 4`. -/
theorem longRunCovariance_two_state {𝓕 : Set (ℝ → ℝ)} (h : (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) ∈ 𝓕) :
    longRunCovariance (lagCovariance flips (fun n : ℕ => chain step n) fun f : 𝓕 => (f : ℝ → ℝ)) ⟨_, h⟩ ⟨_, h⟩ = 3 / 4 := by
  have hs : MeasurableSet {ω | chain step (0 : ℕ) ω ∈ Iic (0 : ℝ)} := measurable_chain measurable_step _ measurableSet_Iic
  rw [longRunCovariance_chain measurable_step iIndepFun_step identDistrib_step keep_step zero_le_one abs_step_le (by norm_num)
    ⟨_, h⟩ (measurable_one.indicator measurableSet_Iic) (C := 1) fun x => by simp only [indicator]; split_ifs <;> simp]
  have hL : MemLp ({ω | chain step (0 : ℕ) ω ∈ Iic (0 : ℝ)}.indicator (1 : (ℤ → Bool × Bool) → ℝ)) 2 flips :=
    (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have hsq : {ω | chain step (0 : ℕ) ω ∈ Iic (0 : ℝ)}.indicator (1 : (ℤ → Bool × Bool) → ℝ) * {ω | chain step (0 : ℕ) ω ∈ Iic (0 : ℝ)}.indicator 1 =
      {ω | chain step (0 : ℕ) ω ∈ Iic (0 : ℝ)}.indicator 1 := by
    ext ω; simp only [Pi.mul_apply, indicator_apply, Pi.one_apply]; split_ifs <;> simp
  have hV : Var[fun ω => (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (chain step (0 : ℕ) ω); flips] = 1 / 4 := by
    change Var[{ω | chain step (0 : ℕ) ω ∈ Iic (0 : ℝ)}.indicator (1 : (ℤ → Bool × Bool) → ℝ); flips] = _
    rw [← covariance_self (measurable_one.indicator hs).aemeasurable, covariance_eq_sub hL hL, hsq, integral_indicator_one hs,
      prob_two_state]
    norm_num
  rw [hV]; norm_num

/-- **Nothing is assumed**: the test for a break in the distribution function of the two-state chain, with level `1 / 20` and
blocks of length `√n`. -/
theorem tendsto_measure_upperQuantile_lt_cusum_two_state {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ))
    (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1) :
    Tendsto (fun n : ℕ => flips {ω | ∃ m ≤ n, ∃ u : ℝ,
      upperQuantile (blockBootCusumLaw (F := fun _ => 1) hf1 (fun i : Fin (n - n.sqrt + 1) => (i : ℕ)) n.sqrt (n / n.sqrt)
        fun i : ℕ => chain step i ω) (1 / 20) < (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, (Iic u).indicator (1 : ℝ → ℝ) (chain step i ω) -
          (m : ℝ) / n * ∑ i ∈ Finset.range n, (Iic u).indicator (1 : ℝ → ℝ) (chain step i ω)|}) atTop
      (𝓝 (ENNReal.ofReal (1 / 20))) := by
  have hu : (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) ∈ 𝓕 := h𝓕 ▸ mem_range_self 0
  have hs : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.2 fun K => by
    filter_upwards [eventually_ge_atTop (K * K)] with n hn using Nat.le_sqrt.2 hn
  refine RenewalChain.tendsto_measure_upperQuantile_lt_cusum_chain measurable_step
    iIndepFun_step identDistrib_step keep_step (by norm_num) h𝓕 hf1 ⟨⟨_, hu⟩, by rw [longRunCovariance_two_state]; norm_num⟩
    (by norm_num) (by norm_num) hs ?_
  have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 0 < √(n : ℝ) := Real.sqrt_pos.2 h0
  rw [div_le_iff₀ h0]
  calc (n.sqrt : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
    _ = (√(n : ℝ))⁻¹ * n := by rw [eq_inv_mul_iff_mul_eq₀ h2.ne', Real.mul_self_sqrt h0.le]

/-- The same with a VC class: half-lines, through the theorem for VC classes under absolute regularity. -/
theorem tendsto_measure_upperQuantile_lt_cusum_two_state_vc (hf1 : ∀ f ∈ indicatorClass (range (Iic : ℝ → Set ℝ)), ∀ x, |f x| ≤ 1) {ℓ : ℕ → ℕ}
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => flips {ω | ∃ m ≤ n, ∃ f ∈ indicatorClass (range (Iic : ℝ → Set ℝ)),
      upperQuantile (blockBootCusumLaw (F := fun _ => 1) hf1 (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
        fun i : ℕ => chain step i ω) (1 / 20) < (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, f (chain step i ω) -
          (m : ℝ) / n * ∑ i ∈ Finset.range n, f (chain step i ω)|}) atTop (𝓝 (ENNReal.ofReal (1 / 20))) := by
  have e : indicatorClass (range (Iic : ℝ → Set ℝ)) =
      range fun u : Unit → ℝ => (orthant (fun (_ : Unit) (y : ℝ) => y) u).indicator (1 : ℝ → ℝ) := by
    have h : ∀ u : Unit → ℝ, orthant (fun (_ : Unit) (y : ℝ) => y) u = Iic (u ()) := fun u => by
      ext y; exact ⟨fun h => h (), fun h _ => h⟩
    ext f
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨fun _ => u, by beta_reduce; rw [h]⟩
    · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u (), rfl⟩, by beta_reduce; rw [h]⟩
  have hu : (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) ∈ indicatorClass (range (Iic : ℝ → Set ℝ)) := ⟨_, ⟨0, rfl⟩, rfl⟩
  exact RenewalChain.tendsto_measure_upperQuantile_lt_cusum_chain_of_isVCClass measurable_step
    iIndepFun_step identDistrib_step keep_step (by norm_num) isVCClass_Iic (e ▸ isPointwiseMeasurable_orthant fun _ => measurable_id)
    hf1 ⟨⟨_, hu⟩, by rw [longRunCovariance_two_state]; norm_num⟩ (by norm_num) (by norm_num) hℓ hℓn

end DependentEmpiricalProcessExamples.TwoStateChain
