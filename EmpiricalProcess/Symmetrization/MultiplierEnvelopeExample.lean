/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.MultiplierEnvelope
import Mathlib.Probability.Distributions.Geometric

/-!
# A Donsker class without a square-integrable envelope

van der Vaart and Wellner (2023), remark after Theorem 2.5.6 (p. 194): a square-integrable
envelope "is not necessary for a class `𝓕` to be Donsker, though the envelope must possess a
weak second moment". This file gives an explicit example and uses it as a non-vacuity example
for the finite-envelope theorems of `EmpiricalProcess.Symmetrization.MultiplierEnvelope`.

## The example

On `ℕ` with the geometric law `P{k} = 2^{-(k+1)}` (`geometricHalfLaw`), the spikes
`f_k = c_k 1_{{k}}` with `c_k² = 2^{k+1}/(k+1)`, so that `P f_k² = 1/(k+1)`, form a Donsker class
(`isDonsker_spikeClass`). Every envelope `F ≥ sup_k |f_k|` satisfies `F(k) ≥ c_k`, hence
`P F² ≥ ∑ 1/(k+1) = ∞` (`not_memLp_two_of_spikeClass_envelope`). The minimal envelope is
integrable, `P F = ∑ (2^{-(k+1)}/(k+1))^{1/2} < ∞`.

## Proof of the Donsker property

Directly from the definition (`IsDonskerL2`, the criterion of p. 139): the members are in
`L₂(P)`, and `‖f_j − f_k‖_{P,2} ≥ (j + 1)^{-1/2}` for `j ≠ k`, so a small `L₂(P)`-distance forces
both indices to be large. For the asymptotic equicontinuity the indices are split at
`P{k} = 1/(Mn)`:
* for frequent cells (`n P{k} ≥ 1/M`) the fourth moment of the centered count,
  `E(∑ᵢ (1_A(Xᵢ) − P A))⁴ ≤ n P A + 3 n² (P A)²` (`integral_centeredCount_moments_le`), and
  Markov's inequality give `P(|𝔾ₙ f_k| > x/2) ≤ 16 (M + 3) x⁻⁴ (k + 1)⁻²`, summable in `k`;
* rare cells (`n P{k} < 1/M`) receive no observation outside an event of probability at most
  `n P{j : P{j} < 1/(Mn)} ≤ 2/M`, and then `|𝔾ₙ f_k| = √n c_k P{k} < M^{-1/2}`.

No chaining and no symmetrization are used.

The class is also an instance of the general criterion, Theorem 2.5.8 (p. 195: finite weak `L₂`
bracketing and `L₂(P)` entropy integrals, an envelope with a weak second moment):
`isDonsker_spikeClass_of_weakL2Bracketing` in `EmpiricalProcess.Donsker.WeakEnvelopeSpike`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Moments of a centered count -/

section Moments

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- The centered indicator `x ↦ 1_A(x) − P(A)`. -/
noncomputable def centeredIndicator (A : Set 𝒳) (x : 𝒳) : ℝ :=
  A.indicator (fun _ => (1 : ℝ)) x - P.real A

/-- The centered count `∑_{i < n} (1_A(Xᵢ) − P(A))` on the canonical sample. -/
noncomputable def centeredCount (A : Set 𝒳) (n : ℕ) (ω : ℕ → 𝒳) : ℝ :=
  ∑ i ∈ Finset.range n, centeredIndicator P A (ω i)

variable {P}

theorem abs_centeredIndicator_le (A : Set 𝒳) (x : 𝒳) : |centeredIndicator P A x| ≤ 1 := by
  have h0 : 0 ≤ P.real A := measureReal_nonneg
  have h1 : P.real A ≤ 1 := measureReal_le_one
  unfold centeredIndicator
  rw [abs_le]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    constructor <;> linarith
  · rw [indicator_of_notMem hx]
    constructor <;> linarith

omit [IsProbabilityMeasure P] in
theorem measurable_centeredIndicator {A : Set 𝒳} (hA : MeasurableSet A) :
    Measurable (centeredIndicator P A) :=
  (measurable_const.indicator hA).sub_const _

theorem integral_centeredIndicator {A : Set 𝒳} (hA : MeasurableSet A) :
    ∫ x, centeredIndicator P A x ∂P = 0 := by
  unfold centeredIndicator
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator hA) (integrable_const _),
    integral_indicator_const _ hA, smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul,
    sub_self]

theorem integral_centeredIndicator_sq_le {A : Set 𝒳} (hA : MeasurableSet A) :
    ∫ x, centeredIndicator P A x ^ 2 ∂P ≤ P.real A := by
  set p := P.real A with hp
  have h0 : 0 ≤ p := measureReal_nonneg
  have heq : ∀ x, centeredIndicator P A x ^ 2 =
      (1 - 2 * p) * A.indicator (fun _ => (1 : ℝ)) x + p ^ 2 := by
    intro x
    unfold centeredIndicator
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]; ring
    · rw [indicator_of_notMem hx]; ring
  simp_rw [heq]
  rw [integral_add (((integrable_const (1 : ℝ)).indicator hA).const_mul _) (integrable_const _),
    integral_const_mul, integral_indicator_const _ hA, smul_eq_mul, mul_one, integral_const,
    probReal_univ, one_smul]
  nlinarith

theorem integral_centeredIndicator_pow_four_le {A : Set 𝒳} (hA : MeasurableSet A) :
    ∫ x, centeredIndicator P A x ^ 4 ∂P ≤ P.real A := by
  have hm := measurable_centeredIndicator (P := P) hA
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
    (Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)) (Eventually.of_forall fun x => ?_))
    (integral_centeredIndicator_sq_le hA)
  · have h := abs_centeredIndicator_le (P := P) A x
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  · have h := abs_centeredIndicator_le (P := P) A x
    have h2 : centeredIndicator P A x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
    calc centeredIndicator P A x ^ 4 = centeredIndicator P A x ^ 2 * centeredIndicator P A x ^ 2 :=
          by ring
      _ ≤ 1 * centeredIndicator P A x ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := one_mul _

theorem abs_centeredCount_le (A : Set 𝒳) (n : ℕ) (ω : ℕ → 𝒳) : |centeredCount P A n ω| ≤ n := by
  unfold centeredCount
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range n, |centeredIndicator P A (ω i)| ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => abs_centeredIndicator_le A _
    _ = n := by simp

omit [IsProbabilityMeasure P] in
theorem measurable_centeredCount {A : Set 𝒳} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (centeredCount P A n) :=
  Finset.measurable_sum _ fun i _ => (measurable_centeredIndicator hA).comp (measurable_pi_apply i)

/-- **Second and fourth moments of a centered count**: under `P^∞`,
`E(∑_{i<n} (1_A(Xᵢ) − P A))² ≤ n P A` and `E(∑_{i<n} (1_A(Xᵢ) − P A))⁴ ≤ n P A + 3 n² (P A)²`
(the latter is the exact fourth central moment `n p(1 − p)(1 + 3(n − 2)p(1 − p))` of the
binomial law, bounded). Proof by induction on `n`, expanding `(S + Y)⁴` with `S` independent of
the new centered indicator `Y`. -/
theorem integral_centeredCount_moments_le {A : Set 𝒳} (hA : MeasurableSet A) (n : ℕ) :
    ∫ ω, centeredCount P A n ω ∂canonLaw P = 0 ∧
      ∫ ω, centeredCount P A n ω ^ 2 ∂canonLaw P ≤ n * P.real A ∧
      ∫ ω, centeredCount P A n ω ^ 4 ∂canonLaw P ≤
        n * P.real A + 3 * n ^ 2 * P.real A ^ 2 := by
  set p := P.real A with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hφ := measurable_centeredIndicator (P := P) hA
  set Y : ℕ → (ℕ → 𝒳) → ℝ := fun i => centeredIndicator P A ∘ canonSample i with hYdef
  have hYm : ∀ i, Measurable (Y i) := fun i => hφ.comp (measurable_canonSample i)
  have hYind : iIndepFun Y (canonLaw P) :=
    (iIndepFun_canonSample P).comp (fun _ => centeredIndicator P A) fun _ => hφ
  have hYb : ∀ i ω, |Y i ω| ≤ 1 := fun i ω => abs_centeredIndicator_le A _
  have hSm : ∀ m, Measurable (centeredCount P A m) := measurable_centeredCount hA
  have hind : ∀ m, IndepFun (centeredCount P A m) (Y m) (canonLaw P) := by
    intro m
    have h := hYind.indepFun_finsetSum_of_notMem hYm (Finset.notMem_range_self (n := m))
    convert h using 1
    funext ω
    simp only [centeredCount, Finset.sum_apply, hYdef, Function.comp_apply, canonSample]
  have hint : ∀ m (a b : ℕ), Integrable
      (fun ω => centeredCount P A m ω ^ a * Y m ω ^ b) (canonLaw P) := by
    intro m a b
    refine Integrable.of_bound ((((hSm m).pow_const a).mul ((hYm m).pow_const b))
      |>.aestronglyMeasurable) ((m : ℝ) ^ a) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    calc |centeredCount P A m ω| ^ a * |Y m ω| ^ b ≤ (m : ℝ) ^ a * 1 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_centeredCount_le A m ω) a)
            (pow_le_one₀ (abs_nonneg _) (hYb m ω)) (by positivity) (by positivity)
      _ = _ := mul_one _
  have hprod : ∀ m (a b : ℕ), ∫ ω, centeredCount P A m ω ^ a * Y m ω ^ b ∂canonLaw P =
      (∫ ω, centeredCount P A m ω ^ a ∂canonLaw P) * ∫ x, centeredIndicator P A x ^ b ∂P := by
    intro m a b
    have h := ((hind m).comp (measurable_id.pow_const a) (measurable_id.pow_const b))
      |>.integral_fun_mul_eq_mul_integral ((hSm m).pow_const a).aestronglyMeasurable
        ((hYm m).pow_const b).aestronglyMeasurable
    simp only [Function.comp_apply, id] at h
    rw [h]
    congr 1
    exact integral_comp_eval_canonLaw P (hφ.pow_const b).aestronglyMeasurable m
  have hY1 : ∫ x, centeredIndicator P A x ^ 1 ∂P = 0 := by
    simp only [pow_one]; exact integral_centeredIndicator hA
  have hY2 := integral_centeredIndicator_sq_le (P := P) hA
  have hY4 := integral_centeredIndicator_pow_four_le (P := P) hA
  have hY20 : 0 ≤ ∫ x, centeredIndicator P A x ^ 2 ∂P := integral_nonneg fun x => by positivity
  have hsucc : ∀ m, centeredCount P A (m + 1) = fun ω => centeredCount P A m ω + Y m ω := by
    intro m
    funext ω
    simp only [centeredCount, Finset.sum_range_succ, hYdef, Function.comp_apply, canonSample]
  induction n with
  | zero => simp [centeredCount]
  | succ m ih =>
    obtain ⟨ih1, ih2, ih4⟩ := ih
    have hS20 : 0 ≤ ∫ ω, centeredCount P A m ω ^ 2 ∂canonLaw P :=
      integral_nonneg fun ω => by positivity
    have e0 : ∀ a, (fun ω => centeredCount P A m ω ^ a) =
        fun ω => centeredCount P A m ω ^ a * Y m ω ^ 0 := by
      intro a; funext ω; ring
    have eY : ∀ b, ∫ ω, Y m ω ^ b ∂canonLaw P = ∫ x, centeredIndicator P A x ^ b ∂P :=
      fun b => integral_comp_eval_canonLaw P (hφ.pow_const b).aestronglyMeasurable m
    have iY : ∀ b, Integrable (fun ω => Y m ω ^ b) (canonLaw P) := by
      intro b
      have := hint m 0 b
      simpa using this
    have iS : ∀ a, Integrable (fun ω => centeredCount P A m ω ^ a) (canonLaw P) := by
      intro a
      rw [e0 a]; exact hint m a 0
    have hS1 : ∫ ω, centeredCount P A m ω ^ 1 ∂canonLaw P = 0 := by simpa using ih1
    rw [hsucc m]
    refine ⟨?_, ?_, ?_⟩
    · rw [integral_add (by simpa using iS 1) (by simpa using iY 1), ih1, zero_add]
      exact (integral_comp_eval_canonLaw P hφ.aestronglyMeasurable m).trans
        (integral_centeredIndicator hA)
    · have e : (fun ω => (centeredCount P A m ω + Y m ω) ^ 2) =
          (fun ω => centeredCount P A m ω ^ 2) +
            (fun ω => 2 * (centeredCount P A m ω ^ 1 * Y m ω ^ 1)) + fun ω => Y m ω ^ 2 := by
        funext ω; simp only [Pi.add_apply]; ring
      rw [e, integral_add' ((iS 2).add ((hint m 1 1).const_mul 2)) (iY 2),
        integral_add' (iS 2) ((hint m 1 1).const_mul 2), integral_const_mul, hprod, hS1, eY]
      push_cast
      nlinarith
    · have e : (fun ω => (centeredCount P A m ω + Y m ω) ^ 4) =
          (fun ω => centeredCount P A m ω ^ 4) +
            (fun ω => 4 * (centeredCount P A m ω ^ 3 * Y m ω ^ 1)) +
            (fun ω => 6 * (centeredCount P A m ω ^ 2 * Y m ω ^ 2)) +
            (fun ω => 4 * (centeredCount P A m ω ^ 1 * Y m ω ^ 3)) + fun ω => Y m ω ^ 4 := by
        funext ω; simp only [Pi.add_apply]; ring
      rw [e, integral_add' ((((iS 4).add ((hint m 3 1).const_mul 4)).add
          ((hint m 2 2).const_mul 6)).add ((hint m 1 3).const_mul 4)) (iY 4),
        integral_add' (((iS 4).add ((hint m 3 1).const_mul 4)).add
          ((hint m 2 2).const_mul 6)) ((hint m 1 3).const_mul 4),
        integral_add' ((iS 4).add ((hint m 3 1).const_mul 4)) ((hint m 2 2).const_mul 6),
        integral_add' (iS 4) ((hint m 3 1).const_mul 4), integral_const_mul,
        integral_const_mul, integral_const_mul, hprod, hprod, hprod, hS1, hY1, eY]
      push_cast
      have h6 : (∫ ω, centeredCount P A m ω ^ 2 ∂canonLaw P) *
          ∫ x, centeredIndicator P A x ^ 2 ∂P ≤ (m * p) * p :=
        mul_le_mul ih2 hY2 hY20 (by positivity)
      nlinarith

/-- **Markov's inequality with the fourth moment** for a scaled centered count:
`P^∞(t < |s ∑_{i<n} (1_A(Xᵢ) − P A)|) ≤ s⁴ (n P A + 3 n² (P A)²) / t⁴`. -/
theorem measure_lt_abs_mul_centeredCount_le {A : Set 𝒳} (hA : MeasurableSet A) (n : ℕ)
    (s : ℝ) {t : ℝ} (ht : 0 < t) :
    canonLaw P {ω | t < |s * centeredCount P A n ω|} ≤
      ENNReal.ofReal (s ^ 4 * (n * P.real A + 3 * n ^ 2 * P.real A ^ 2) / t ^ 4) := by
  have hSm := measurable_centeredCount (P := P) hA n
  have hint : Integrable (fun ω => (s * centeredCount P A n ω) ^ 4) (canonLaw P) := by
    refine Integrable.of_bound ((hSm.const_mul s).pow_const 4).aestronglyMeasurable
      ((|s| * n) ^ 4) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (abs_centeredCount_le A n ω) (abs_nonneg _)) 4
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := canonLaw P)
    (Eventually.of_forall fun ω => by positivity) hint (t ^ 4)
  have hmom := (integral_centeredCount_moments_le (P := P) hA n).2.2
  have heq : ∫ ω, (s * centeredCount P A n ω) ^ 4 ∂canonLaw P =
      s ^ 4 * ∫ ω, centeredCount P A n ω ^ 4 ∂canonLaw P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  have ht4 : 0 < t ^ 4 := by positivity
  calc canonLaw P {ω | t < |s * centeredCount P A n ω|}
      ≤ canonLaw P {ω | t ^ 4 ≤ (s * centeredCount P A n ω) ^ 4} := by
        refine measure_mono ?_
        intro ω hω
        change t < |s * centeredCount P A n ω| at hω
        change t ^ 4 ≤ (s * centeredCount P A n ω) ^ 4
        exact (pow_le_pow_left₀ ht.le hω.le 4).trans_eq
          (by rw [pow_abs, abs_of_nonneg (by positivity)])
    _ = ENNReal.ofReal ((canonLaw P).real {ω | t ^ 4 ≤ (s * centeredCount P A n ω) ^ 4}) :=
        (ofReal_measureReal).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ ht4, mul_comm]
        refine hmk.trans ?_
        rw [heq]
        exact mul_le_mul_of_nonneg_left hmom (by positivity)

end Moments

/-! ### The geometric law and the spikes -/

section Example

/-- The parameter `1/2` as an element of `[0, 1]`. -/
noncomputable def unitIntervalHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem unitIntervalHalf_ne_zero : unitIntervalHalf ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  norm_num [unitIntervalHalf] at this

/-- The geometric law on `ℕ` with `P{k} = 2^{-(k+1)}`. -/
noncomputable def geometricHalfLaw : Measure ℕ := geometricMeasure unitIntervalHalf

instance : IsProbabilityMeasure geometricHalfLaw := by
  unfold geometricHalfLaw; infer_instance

theorem unitIntervalHalf_geometric_weight (k : ℕ) :
    (1 - (unitIntervalHalf : ℝ)) ^ k * unitIntervalHalf = (1 / 2) ^ (k + 1) := by
  show (1 - 1 / 2 : ℝ) ^ k * (1 / 2) = _
  ring

theorem geometricHalfLaw_real_singleton (k : ℕ) :
    geometricHalfLaw.real {k} = (1 / 2) ^ (k + 1) := by
  rw [geometricHalfLaw, geometricMeasure_real_singleton unitIntervalHalf_ne_zero,
    unitIntervalHalf_geometric_weight]

theorem geometricHalfLaw_real_Ici (m : ℕ) : geometricHalfLaw.real (Ici m) = (1 / 2) ^ m := by
  induction m with
  | zero =>
    rw [show Ici (0 : ℕ) = univ from eq_univ_of_forall fun j => Nat.zero_le j, probReal_univ,
      pow_zero]
  | succ m ih =>
    have hU : Ici m = {m} ∪ Ici (m + 1) := by
      ext j; simp only [mem_Ici, mem_union, mem_singleton_iff]; omega
    have hd : Disjoint ({m} : Set ℕ) (Ici (m + 1)) :=
      disjoint_singleton_left.2 fun h => by simp at h
    rw [hU, measureReal_union hd measurableSet_Ici, geometricHalfLaw_real_singleton] at ih
    have h2 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by ring
    linarith

/-- **Rare cells carry little mass**: `P{j : P{j} < ε} ≤ 2ε` for the geometric law. -/
theorem geometricHalfLaw_setOf_lt_le {ε : ℝ} (hε : 0 < ε) :
    geometricHalfLaw {j | ((1 : ℝ) / 2) ^ (j + 1) < ε} ≤ ENNReal.ofReal (2 * ε) := by
  classical
  have hex : ∃ j : ℕ, ((1 : ℝ) / 2) ^ (j + 1) < ε := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
    exact ⟨j, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_succ j)) hj⟩
  have hS : {j | ((1 : ℝ) / 2) ^ (j + 1) < ε} = Ici (Nat.find hex) := by
    ext j
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · intro hj; exact Nat.find_min' hex hj
    · intro hj
      exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (Nat.find_spec hex)
  rw [hS, ← ofReal_measureReal, geometricHalfLaw_real_Ici]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Nat.find_spec hex
  have h2 : ((1 : ℝ) / 2) ^ (Nat.find hex) = 2 * (1 / 2) ^ (Nat.find hex + 1) := by ring
  linarith

/-- The spike heights `c_k = (2^{k+1}/(k+1))^{1/2}`, so that `c_k² P{k} = 1/(k+1)`. -/
noncomputable def spikeWeight (k : ℕ) : ℝ := √(2 ^ (k + 1) / (k + 1))

theorem spikeWeight_nonneg (k : ℕ) : 0 ≤ spikeWeight k := Real.sqrt_nonneg _

theorem spikeWeight_sq (k : ℕ) : spikeWeight k ^ 2 = 2 ^ (k + 1) / (k + 1) :=
  Real.sq_sqrt (by positivity)

theorem spikeWeight_sq_mul (k : ℕ) :
    spikeWeight k ^ 2 * (1 / 2) ^ (k + 1) = 1 / ((k : ℝ) + 1) := by
  rw [spikeWeight_sq, one_div_pow]
  field_simp

/-- The spike `f_k = c_k 1_{{k}}`. -/
noncomputable def spikeIndicator (k : ℕ) : ℕ → ℝ :=
  ({k} : Set ℕ).indicator fun _ => spikeWeight k

/-- The class of spikes `{c_k 1_{{k}} : k ∈ ℕ}`. -/
noncomputable def spikeClass : Set (ℕ → ℝ) := range spikeIndicator

theorem spikeIndicator_apply (k j : ℕ) :
    spikeIndicator k j = if j = k then spikeWeight k else 0 := by
  simp only [spikeIndicator, indicator_apply, mem_singleton_iff]

theorem integrable_spikeIndicator (k : ℕ) : Integrable (spikeIndicator k) geometricHalfLaw :=
  (integrable_const _).indicator (measurableSet_singleton k)

theorem integral_spikeIndicator (k : ℕ) :
    ∫ j, spikeIndicator k j ∂geometricHalfLaw = (1 / 2) ^ (k + 1) * spikeWeight k := by
  rw [spikeIndicator, integral_indicator_const _ (measurableSet_singleton k),
    geometricHalfLaw_real_singleton, smul_eq_mul]

theorem memLp_spikeIndicator (k : ℕ) : MemLp (spikeIndicator k) 2 geometricHalfLaw :=
  MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (spikeWeight k)
    (ae_of_all _ fun j => by
      rw [spikeIndicator_apply, Real.norm_eq_abs]
      split_ifs
      · exact (abs_of_nonneg (spikeWeight_nonneg k)).le
      · simpa using spikeWeight_nonneg k)

theorem eLpNorm_spikeIndicator (k : ℕ) :
    eLpNorm (spikeIndicator k) 2 geometricHalfLaw = ENNReal.ofReal √(1 / ((k : ℝ) + 1)) := by
  rw [eLpNorm_two_eq_ofReal_sqrt (memLp_spikeIndicator k)]
  have h : (fun j => spikeIndicator k j ^ 2) =
      ({k} : Set ℕ).indicator fun _ => spikeWeight k ^ 2 := by
    funext j
    simp only [spikeIndicator_apply, indicator_apply, mem_singleton_iff]
    split_ifs <;> simp
  rw [h, integral_indicator_const _ (measurableSet_singleton k), geometricHalfLaw_real_singleton,
    smul_eq_mul, mul_comm, spikeWeight_sq_mul]

theorem eLpNorm_spikeIndicator_le_eLpNorm_sub {j k : ℕ} (hjk : j ≠ k) :
    eLpNorm (spikeIndicator j) 2 geometricHalfLaw ≤
      eLpNorm (spikeIndicator j - spikeIndicator k) 2 geometricHalfLaw :=
  eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun l => by
    simp only [Pi.sub_apply, spikeIndicator_apply]
    split_ifs with h1 h2 <;> simp_all

/-- The empirical process of a spike is a scaled centered count. -/
theorem empProc_spikeIndicator (k n : ℕ) (ω : ℕ → ℕ) :
    empProc geometricHalfLaw (spikeIndicator k) (fun i : Fin n => ω i) =
      ((√(n : ℝ))⁻¹ * spikeWeight k) * centeredCount geometricHalfLaw {k} n ω := by
  rw [empProc, centeredCount, ← Fin.sum_univ_eq_sum_range
    (fun i => centeredIndicator geometricHalfLaw {k} (ω i)) n, mul_assoc,
    Finset.mul_sum (a := spikeWeight k)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_spikeIndicator, centeredIndicator, geometricHalfLaw_real_singleton,
    spikeIndicator_apply]
  simp only [indicator_apply, mem_singleton_iff]
  split_ifs <;> ring

theorem exists_sqrt_one_div_natCast_add_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, √(1 / ((K : ℝ) + 1)) < ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (pow_pos hε 2)
  exact ⟨K, (Real.sqrt_lt' hε).2 hK⟩

theorem sqrt_one_div_natCast_add_one_anti {j k : ℕ} (h : j ≤ k) :
    √(1 / ((k : ℝ) + 1)) ≤ √(1 / ((j : ℝ) + 1)) :=
  Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast by omega))

/-- The fourth-moment bound for a frequent cell: if `1/(Mn) ≤ p`, then
`s⁴ (n p + 3 n² p²) / (x/2)⁴ ≤ 16 (M + 3) x⁻⁴ (c² p)²` for `s = n^{-1/2} c`. -/
theorem spike_fourthMoment_bound_le {n p c M x : ℝ} (hn : 1 ≤ n) (hp : 0 < p) (hM : 0 < M)
    (hx : 0 < x) (hpn : 1 / (M * n) ≤ p) :
    ((√n)⁻¹ * c) ^ 4 * (n * p + 3 * n ^ 2 * p ^ 2) / (x / 2) ^ 4 ≤
      16 * (M + 3) / x ^ 4 * (c ^ 2 * p) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hs : ((√n)⁻¹ * c) ^ 4 = c ^ 4 / n ^ 2 := by
    rw [mul_pow, inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hn0.le]
    field_simp
  have h1 : 1 / n ≤ M * p := by
    rw [div_le_iff₀ (by positivity)] at hpn
    rw [div_le_iff₀ hn0]
    nlinarith
  have hc4 : 0 ≤ c ^ 4 * p := by positivity
  have key : c ^ 4 / n ^ 2 * (n * p + 3 * n ^ 2 * p ^ 2) ≤ (M + 3) * (c ^ 2 * p) ^ 2 := by
    have e : c ^ 4 / n ^ 2 * (n * p + 3 * n ^ 2 * p ^ 2) = c ^ 4 * p * (1 / n) +
        3 * (c ^ 2 * p) ^ 2 := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 hc4
    nlinarith
  rw [hs, div_le_iff₀ (by positivity)]
  calc c ^ 4 / n ^ 2 * (n * p + 3 * n ^ 2 * p ^ 2) ≤ (M + 3) * (c ^ 2 * p) ^ 2 := key
    _ = 16 * (M + 3) / x ^ 4 * (c ^ 2 * p) ^ 2 * (x / 2) ^ 4 := by
        field_simp
        ring

/-- **The spikes form a Donsker class in the `L₂(P)` form** (`IsDonskerL2`, the criterion of
p. 139): see the module docstring for the proof. -/
theorem isDonskerL2_spikeClass : IsDonskerL2 geometricHalfLaw spikeClass := by
  classical
  set P := geometricHalfLaw with hPdef
  have hiP : ∀ i, Integrable (spikeIndicator i) P := integrable_spikeIndicator
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact memLp_spikeIndicator k
  · intro ε hε
    obtain ⟨K, hK⟩ := exists_sqrt_one_div_natCast_add_one_lt (half_pos hε)
    refine ⟨(Finset.range (K + 1)).image spikeIndicator, ?_, ?_⟩
    · intro g hg
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨k, rfl⟩
    · rintro _ ⟨k, rfl⟩
      by_cases hk : k ≤ K
      · refine ⟨spikeIndicator k, Finset.mem_image_of_mem spikeIndicator
          (Finset.mem_range.2 (show k < K + 1 by omega)), ?_⟩
        rw [sub_self, eLpNorm_zero]
        exact ENNReal.ofReal_pos.2 hε
      · refine ⟨spikeIndicator K, Finset.mem_image_of_mem spikeIndicator
          (Finset.mem_range.2 (show K < K + 1 by omega)), ?_⟩
        calc eLpNorm (spikeIndicator k - spikeIndicator K) 2 P
            ≤ eLpNorm (spikeIndicator k) 2 P + eLpNorm (spikeIndicator K) 2 P :=
              eLpNorm_sub_le one_le_two
          _ = ENNReal.ofReal √(1 / ((k : ℝ) + 1)) + ENNReal.ofReal √(1 / ((K : ℝ) + 1)) := by
              rw [eLpNorm_spikeIndicator, eLpNorm_spikeIndicator]
          _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
              refine ENNReal.add_lt_add ?_ ?_
              · exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).2
                  ((sqrt_one_div_natCast_add_one_anti (by omega)).trans_lt hK)
              · exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).2 hK
          _ = ENNReal.ofReal ε := by
              rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · intro x hx η hη
    by_cases hηt : η = ⊤
    · exact ⟨1, one_pos, Eventually.of_forall fun n => hηt ▸ le_top⟩
    set e := η.toReal with hedef
    have he : 0 < e := ENNReal.toReal_pos hη.ne' hηt
    have hηe : η = ENNReal.ofReal e := (ENNReal.ofReal_toReal hηt).symm
    set M : ℝ := 4 / e + 4 / x ^ 2 + 1 with hM
    have hM0 : 0 < M := by positivity
    have hM1 : 2 / M ≤ e / 2 := by
      rw [div_le_iff₀ hM0]
      have : 4 / e * (e / 2) = 2 := by field_simp; norm_num
      have h4 : 0 ≤ 4 / x ^ 2 + 1 := by positivity
      nlinarith
    have hM2 : 1 / M < x ^ 2 / 4 := by
      rw [div_lt_iff₀ hM0]
      have : 4 / x ^ 2 * (x ^ 2 / 4) = 1 := by field_simp
      have h4 : 0 ≤ 4 / e := by positivity
      nlinarith [mul_pos (by positivity : (0 : ℝ) < x ^ 2 / 4) (by norm_num : (0 : ℝ) < 1)]
    set C : ℝ := 16 * (M + 3) / x ^ 4 with hC
    set a : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) with ha
    have hsum : ∑' k, a k ≠ ⊤ := by
      have hs : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
        have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
        simpa [Nat.cast_add, Nat.cast_one] using this
      rw [ha, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    have htail := ENNReal.Tendsto.const_mul (ENNReal.tendsto_sum_nat_add a hsum)
      (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal C)
    rw [mul_zero] at htail
    obtain ⟨K, hK⟩ := ((ENNReal.tendsto_nhds_zero.1 htail) (ENNReal.ofReal (e / 2))
      (ENNReal.ofReal_pos.2 (half_pos he))).exists
    refine ⟨√(1 / ((K : ℝ) + 1)), Real.sqrt_pos.2 (by positivity), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    set G : ℕ → (ℕ → ℕ) → ℝ := fun i ω =>
      ((√(n : ℝ))⁻¹ * spikeWeight i) * centeredCount P {i} n ω with hG
    set r : ℝ := 1 / (M * n) with hr
    have hr0 : 0 < r := by positivity
    set E2 : Set (ℕ → ℕ) :=
      ⋃ l ∈ Finset.range n, {ω | ω l ∈ {j : ℕ | ((1 : ℝ) / 2) ^ (j + 1) < r}} with hE2
    set T : ℕ → Set (ℕ → ℕ) := fun i =>
      {ω | r ≤ ((1 : ℝ) / 2) ^ (i + 1) ∧ x / 2 < |G i ω|} with hT
    -- Step A: the event is covered by `E2` and the frequent-cell events
    have hsub : {ω : ℕ → ℕ | ∃ f ∈ spikeClass, ∃ g ∈ spikeClass,
        eLpNorm (f - g) 2 P < ENNReal.ofReal √(1 / ((K : ℝ) + 1)) ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ⊆
          E2 ∪ ⋃ j, T (j + K) := by
      rintro ω ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, hd, hlt⟩
      have hemp : ∀ i, empProc P (spikeIndicator i) (fun l : Fin n => canonSample l ω) = G i ω :=
        fun i => empProc_spikeIndicator i n ω
      by_cases hjk : j = k
      · subst hjk
        rw [sub_self, empProc_zero, abs_zero] at hlt
        exact absurd hlt (not_lt.2 hx.le)
      have hlarge : ∀ i, eLpNorm (spikeIndicator i) 2 P < ENNReal.ofReal √(1 / ((K : ℝ) + 1)) →
          K < i := by
        intro i hi
        rw [eLpNorm_spikeIndicator,
          ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 (by positivity))] at hi
        by_contra hiK
        exact absurd hi (not_lt.2 (sqrt_one_div_natCast_add_one_anti (by omega)))
      have hjK : K < j := hlarge j ((eLpNorm_spikeIndicator_le_eLpNorm_sub hjk).trans_lt hd)
      have hkK : K < k := hlarge k (by
        refine lt_of_le_of_lt ?_ hd
        rw [eLpNorm_sub_comm]
        exact eLpNorm_spikeIndicator_le_eLpNorm_sub (Ne.symm hjk))
      have hdiff :
          empProc P (spikeIndicator j - spikeIndicator k) (fun i : Fin n => canonSample i ω) =
          G j ω - G k ω := by
        rw [← hemp j, ← hemp k]
        simp only [empProc, Pi.sub_apply, integral_sub (hiP j) (hiP k),
          ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hdiff] at hlt
      have hone : ∃ i, K < i ∧ x / 2 < |G i ω| := by
        by_contra hno
        push Not at hno
        have h1 := hno j hjK
        have h2 := hno k hkK
        have := abs_sub (G j ω) (G k ω)
        linarith
      obtain ⟨i, hiK, hi⟩ := hone
      by_cases hfreq : r ≤ ((1 : ℝ) / 2) ^ (i + 1)
      · refine Or.inr (mem_iUnion.2 ⟨i - K, ?_⟩)
        rw [Nat.sub_add_cancel hiK.le]
        exact ⟨hfreq, hi⟩
      · refine Or.inl ?_
        by_contra hE
        simp only [hE2, mem_iUnion, mem_ofPred_eq, Finset.mem_range, not_exists] at hE
        have hne : ∀ l ∈ Finset.range n, ω l ≠ i := fun l hl hli => by
          refine hE l (Finset.mem_range.1 hl) ?_
          rw [hli]; exact lt_of_not_ge hfreq
        have hcount : centeredCount P {i} n ω = -((n : ℝ) * ((1 : ℝ) / 2) ^ (i + 1)) := by
          rw [centeredCount, Finset.sum_congr rfl fun l hl => show
            centeredIndicator P {i} (ω l) = -((1 : ℝ) / 2) ^ (i + 1) by
              rw [centeredIndicator, indicator_of_notMem (by simpa using hne l hl),
                geometricHalfLaw_real_singleton]; ring]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        have hsq : G i ω ^ 2 < (x / 2) ^ 2 := by
          have hpi : ((1 : ℝ) / 2) ^ (i + 1) < r := lt_of_not_ge hfreq
          have hGsq : G i ω ^ 2 = (spikeWeight i ^ 2 * ((1 : ℝ) / 2) ^ (i + 1)) *
              ((n : ℝ) * ((1 : ℝ) / 2) ^ (i + 1)) := by
            rw [hG]
            simp only
            rw [hcount, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn0.le]
            field_simp
          rw [hGsq, spikeWeight_sq_mul]
          have hnp : (n : ℝ) * ((1 : ℝ) / 2) ^ (i + 1) < 1 / M := by
            calc (n : ℝ) * ((1 : ℝ) / 2) ^ (i + 1) < n * r := mul_lt_mul_of_pos_left hpi hn0
              _ = 1 / M := by rw [hr]; field_simp
          have hi1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
          have hnp0 : 0 ≤ (n : ℝ) * ((1 : ℝ) / 2) ^ (i + 1) := by positivity
          calc 1 / ((i : ℝ) + 1) * ((n : ℝ) * ((1 : ℝ) / 2) ^ (i + 1))
              ≤ 1 * ((n : ℝ) * ((1 : ℝ) / 2) ^ (i + 1)) :=
                mul_le_mul_of_nonneg_right hi1 hnp0
            _ < x ^ 2 / 4 := by rw [one_mul]; exact hnp.trans hM2
            _ = (x / 2) ^ 2 := by ring
        exact absurd hi (not_lt.2 (abs_lt_of_sq_lt_sq hsq (by positivity)).le)
    -- Step B: the rare cells
    have hE2le : canonLaw P E2 ≤ ENNReal.ofReal (2 / M) := by
      calc canonLaw P E2 ≤ ∑ l ∈ Finset.range n,
            canonLaw P {ω | ω l ∈ {j : ℕ | ((1 : ℝ) / 2) ^ (j + 1) < r}} :=
            measure_biUnion_finset_le _ _
        _ = ∑ _l ∈ Finset.range n, P {j : ℕ | ((1 : ℝ) / 2) ^ (j + 1) < r} := by
            refine Finset.sum_congr rfl fun l _ => ?_
            have h := Measure.map_apply (μ := canonLaw P) (measurable_canonSample l)
              (Set.to_countable {j : ℕ | ((1 : ℝ) / 2) ^ (j + 1) < r}).measurableSet
            rw [map_canonSample] at h
            exact h.symm
        _ ≤ ∑ _l ∈ Finset.range n, ENNReal.ofReal (2 * r) :=
            Finset.sum_le_sum fun l _ => geometricHalfLaw_setOf_lt_le hr0
        _ = ENNReal.ofReal (2 / M) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
            congr 1
            rw [hr]; field_simp
    -- Step C: the frequent cells
    have hTle : ∀ i, canonLaw P (T i) ≤ ENNReal.ofReal C * a i := by
      intro i
      by_cases hfreq : r ≤ ((1 : ℝ) / 2) ^ (i + 1)
      · calc canonLaw P (T i) ≤ canonLaw P {ω | x / 2 <
              |((√(n : ℝ))⁻¹ * spikeWeight i) * centeredCount P {i} n ω|} :=
              measure_mono fun ω hω => hω.2
          _ ≤ ENNReal.ofReal (((√(n : ℝ))⁻¹ * spikeWeight i) ^ 4 *
              (n * P.real {i} + 3 * n ^ 2 * P.real {i} ^ 2) / (x / 2) ^ 4) :=
              measure_lt_abs_mul_centeredCount_le (measurableSet_singleton i) n _ (half_pos hx)
          _ ≤ ENNReal.ofReal (C * (1 / ((i : ℝ) + 1) ^ 2)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [geometricHalfLaw_real_singleton]
              have h := spike_fourthMoment_bound_le hn'
                (by positivity : (0 : ℝ) < (1 / 2) ^ (i + 1)) hM0 hx (c := spikeWeight i) hfreq
              rw [spikeWeight_sq_mul] at h
              refine h.trans_eq ?_
              rw [hC, one_div_pow]
          _ = ENNReal.ofReal C * a i := ENNReal.ofReal_mul (by positivity)
      · have hT0 : T i = ∅ := eq_empty_of_forall_notMem fun ω hω => hfreq hω.1
        rw [hT0, measure_empty]
        exact bot_le
    -- Step D: assemble
    calc canonLaw P {ω : ℕ → ℕ | ∃ f ∈ spikeClass, ∃ g ∈ spikeClass,
          eLpNorm (f - g) 2 P < ENNReal.ofReal √(1 / ((K : ℝ) + 1)) ∧
          x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|}
        ≤ canonLaw P (E2 ∪ ⋃ j, T (j + K)) := measure_mono hsub
      _ ≤ canonLaw P E2 + ∑' j, canonLaw P (T (j + K)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
      _ ≤ ENNReal.ofReal (2 / M) + ∑' j, ENNReal.ofReal C * a (j + K) :=
          add_le_add hE2le (tsum_le_tsum fun j => hTle (j + K))
      _ = ENNReal.ofReal (2 / M) + ENNReal.ofReal C * ∑' j, a (j + K) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal hM1) hK
      _ = η := by
          rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le, add_halves, hηe]

theorem isPointwiseMeasurable_spikeClass : IsPointwiseMeasurable spikeClass :=
  ⟨fun f _ => measurable_of_countable f, spikeClass, subset_rfl, countable_range _,
    fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩

/-- The finite envelope `k ↦ c_k` of the spikes (the minimal envelope). -/
theorem spikeClass_le_spikeWeight : ∀ f ∈ spikeClass, ∀ z, |f z| ≤ spikeWeight z := by
  rintro _ ⟨k, rfl⟩ z
  rw [spikeIndicator_apply]
  split_ifs with h
  · subst h; exact (abs_of_nonneg (spikeWeight_nonneg _)).le
  · simpa using spikeWeight_nonneg z

/-- The minimal envelope is integrable: `P F = ∑ₖ 2^{-(k+1)} c_k ≤ ∑ₖ (3/4)^k`. -/
theorem integrable_spikeWeight : Integrable spikeWeight geometricHalfLaw := by
  rw [geometricHalfLaw, integrable_geometricMeasure_iff unitIntervalHalf_ne_zero]
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (geometricMeasure_nonneg _ k) (norm_nonneg _)) (fun k => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num))
  rw [unitIntervalHalf_geometric_weight, Real.norm_eq_abs, abs_of_nonneg (spikeWeight_nonneg k)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hpow : ((1 : ℝ) / 2) ^ (k + 1) * 2 ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc ((1 / 2) ^ (k + 1) * spikeWeight k) ^ 2
      = ((1 : ℝ) / 2) ^ (k + 1) * (((1 : ℝ) / 2) ^ (k + 1) * 2 ^ (k + 1)) / (k + 1) := by
        rw [mul_pow, spikeWeight_sq]; ring
    _ ≤ ((1 : ℝ) / 2) ^ (k + 1) := by
        rw [hpow, mul_one]
        exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    _ ≤ ((1 : ℝ) / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    _ ≤ ((9 : ℝ) / 16) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    _ = (((3 : ℝ) / 4) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **The spikes form a Donsker class** (`IsDonsker`, p. 130), although none of their envelopes
is square-integrable (`not_memLp_two_of_spikeClass_envelope`): the example behind the remark
after Theorem 2.5.6 (van der Vaart and Wellner (2023), p. 194). -/
theorem isDonsker_spikeClass : IsDonsker geometricHalfLaw spikeClass := by
  have : Nonempty spikeClass := ⟨⟨spikeIndicator 0, 0, rfl⟩⟩
  exact isDonskerL2_spikeClass.isDonsker isPointwiseMeasurable_spikeClass.1
    integrable_spikeWeight spikeClass_le_spikeWeight

/-- **No envelope of the spikes is square-integrable**: an envelope `F` satisfies `F(k) ≥ c_k`,
so `P F² ≥ ∑ₖ 2^{-(k+1)} c_k² = ∑ₖ 1/(k+1) = ∞`. -/
theorem not_memLp_two_of_spikeClass_envelope {H : ℕ → ℝ}
    (hH : ∀ f ∈ spikeClass, ∀ z, |f z| ≤ H z) : ¬ MemLp H 2 geometricHalfLaw := by
  intro h2
  have hi := h2.integrable_sq
  rw [geometricHalfLaw, integrable_geometricMeasure_iff unitIntervalHalf_ne_zero] at hi
  have hs : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hi
    have hk := hH (spikeIndicator k) ⟨k, rfl⟩ k
    simp only [spikeIndicator_apply, ↓reduceIte] at hk
    rw [abs_of_nonneg (spikeWeight_nonneg k)] at hk
    rw [unitIntervalHalf_geometric_weight, ← spikeWeight_sq_mul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (H k))]
    have h2k := pow_le_pow_left₀ (spikeWeight_nonneg k) hk 2
    have hp : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
    nlinarith
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  simpa [Nat.cast_add, Nat.cast_one] using hs

/-! ### Non-vacuity of the finite-envelope theorems -/

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- **Non-vacuity of `exists_integrable_envelope_of_weakConv_multProcCenteredLInfOf` and of
Theorem 2.9.2 under a finite envelope** (`isDonskerL2_of_weakConv_multProcCenteredLInfOf`): for
the spikes under the geometric law, with the finite envelope `k ↦ c_k` and the multipliers
`Po(1) − 1`, the centered multiplier process converges weakly in `ℓ^∞` to a tight limit, while
no envelope of the class is in `L₂(P)`. So the theorems with an `L₂(P)` envelope do not apply
to this class, while the finite-envelope ones do. -/
theorem exists_weakConv_multProcCenteredLInfOf_spikeClass :
    (∃ hB : IsPointwiseCenteredBounded geometricHalfLaw spikeClass,
      ∃ ν : Measure (LInf spikeClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf spikeClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw (poissonMultLaw.prod geometricHalfLaw))
        (fun n ω => multProcCenteredLInfOf geometricHalfLaw hB
          (fun i : Fin n => canonSample i ω)) atTop ν) ∧
      ∀ H : ℕ → ℝ, (∀ f ∈ spikeClass, ∀ z, |f z| ≤ H z) → ¬ MemLp H 2 geometricHalfLaw := by
  have : Nonempty spikeClass := ⟨⟨spikeIndicator 0, 0, rfl⟩⟩
  exact ⟨(isDonsker_iff_exists_weakConv_multProcCenteredLInfOf isPointwiseMeasurable_spikeClass
    spikeClass_le_spikeWeight poissonMultLaw integral_poissonMultLaw integral_sq_poissonMultLaw
    lorentzNorm_poissonMultLaw_ne_top).1 isDonsker_spikeClass,
    fun _ hH => not_memLp_two_of_spikeClass_envelope hH⟩

/-- **Non-vacuity of Theorem 3.7.1 under a finite envelope**
(`tfae_isDonsker_poissonMultProcOf_bootProcLInf`): for the spikes under the geometric law, with
the finite envelope `k ↦ c_k`, all three statements (Donsker, Poisson multiplier, Efron
bootstrap) hold, while no envelope of the class is in `L₂(P)`. The envelope `spikeWeight` is
integrable, so the example separates the finite-envelope theorems from those with an `L₂(P)`
envelope but not from those with an `L₁(P)` envelope; no example can, since under any of the
three statements an integrable envelope exists. -/
theorem tfae_isDonsker_poissonMultProcOf_bootProcLInf_spikeClass :
    IsDonsker geometricHalfLaw spikeClass ∧
      (∃ hB : IsPointwiseCenteredBounded geometricHalfLaw spikeClass,
        ∃ ν : Measure (LInf spikeClass), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf spikeClass), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw geometricHalfLaw)
          (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
          (fun n ω ξ => multProcCenteredLInfOf geometricHalfLaw hB
            (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν) ∧
      (∃ ν : Measure (LInf spikeClass), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf spikeClass), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw geometricHalfLaw)
          (fun n => unifLaw (id : (Fin n → Fin n) → _))
          (fun n ω I => bootProcLInf spikeClass_le_spikeWeight
            (fun i : Fin n => canonSample i ω) I) atTop ν) ∧
      ∀ H : ℕ → ℝ, (∀ f ∈ spikeClass, ∀ z, |f z| ≤ H z) → ¬ MemLp H 2 geometricHalfLaw := by
  have : Nonempty spikeClass := ⟨⟨spikeIndicator 0, 0, rfl⟩⟩
  have h := tfae_isDonsker_poissonMultProcOf_bootProcLInf (P := geometricHalfLaw)
    isPointwiseMeasurable_spikeClass spikeClass_le_spikeWeight
  exact ⟨isDonsker_spikeClass, (h.out 1 2).1 isDonsker_spikeClass,
    (h.out 1 3).1 isDonsker_spikeClass, fun _ hH => not_memLp_two_of_spikeClass_envelope hH⟩

end Example

end EmpiricalProcess
