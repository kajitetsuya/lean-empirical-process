/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.MeansSigned
import EmpiricalProcess.Weak.ExtendedContinuousMapping

/-!
# Dominated convergence of outer means under weak convergence

van der Vaart and Wellner (2023), Example 1.10.10, p. 62. The original maps need not be
measurable. Convergence of the dominating nonnegative outer means to a finite limit mean
implies asymptotic outer uniform integrability. This derived condition gives convergence
of signed extended-real outer means. Infinite outer means at early indices are allowed.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

private theorem outer_tail_le_twice_remainder {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (T : Ω → ℝ) {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η) :
    outerLIntegral μ (fun ω => {ω' | 2 * M < |T ω'|}.indicator
        (fun ω' => ENNReal.ofReal |T ω'|) ω) ≤
      2 * (outerLIntegral μ (fun ω => ENNReal.ofReal |T ω|) -
        ENNReal.ofReal (innerExp μ (fun ω => min |T ω| M) - η)) := by
  have hp : ∀ ω, {ω' | 2 * M < |T ω'|}.indicator
      (fun ω' => ENNReal.ofReal |T ω'|) ω ≤
        (2 : ℝ≥0∞) * ENNReal.ofReal (|T ω| - min |T ω| M) := by
    intro ω
    by_cases hω : 2 * M < |T ω|
    · rw [indicator_of_mem (show ω ∈ {ω' | 2 * M < |T ω'|} from hω),
        min_eq_right (by linarith : M ≤ |T ω|)]
      calc ENNReal.ofReal |T ω| ≤ ENNReal.ofReal (2 * (|T ω| - M)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = 2 * ENNReal.ofReal (|T ω| - M) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
    · rw [indicator_of_notMem (show ω ∉ {ω' | 2 * M < |T ω'|} from hω)]
      exact zero_le
  calc outerLIntegral μ _ ≤ outerLIntegral μ (fun ω =>
        (2 : ℝ≥0∞) * ENNReal.ofReal (|T ω| - min |T ω| M)) := outerLIntegral_mono hp
    _ ≤ 2 * outerLIntegral μ (fun ω => ENNReal.ofReal (|T ω| - min |T ω| M)) :=
      outerLIntegral_const_mul_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (outerLIntegral_sub_le
      (fun ω => le_min (abs_nonneg _) hM) (fun ω => min_le_left _ _)
      (fun ω => min_le_right _ _) hη) zero_le

section WeakMeans

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]
  {X : ∀ n, Ω n → D} {L : Measure D} [IsProbabilityMeasure L]

private theorem tendsto_innerExp_min (hX : WeakConv μ X atTop L) {g : D → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n => innerExp (μ n) (fun ω => min (g (X n ω)) M)) atTop
      (𝓝 (∫ x, min (g x) M ∂L)) := by
  have hb : ∃ C, ∀ x, |-(min (g x) M)| ≤ C := by
    refine ⟨M, fun x => ?_⟩
    rw [abs_neg, abs_of_nonneg (le_min (hg0 x) hM)]
    exact min_le_right _ _
  have hw : WeakConv μ X atTop (L.map (id : D → D)) := by simpa using hX
  have h := tendsto_outerExp_of_continuousAt hb
    (fun x (_ : x ∈ (univ : Set D)) =>
      ((hg.continuousAt.min continuousAt_const).neg)) measurable_id
    (fun _ => mem_univ _) hw
  simpa only [innerExp, integral_neg, neg_neg, id_eq] using h.neg

omit [IsProbabilityMeasure L] in
private theorem tendsto_integral_min_nat {g : D → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g L) :
    Tendsto (fun N : ℕ => ∫ x, min (g x) (N : ℝ) ∂L) atTop (𝓝 (∫ x, g x ∂L)) := by
  apply tendsto_integral_of_dominated_convergence g
  · intro N
    exact (hg.measurable.min measurable_const).aestronglyMeasurable
  · exact hgi
  · intro N
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 x) (Nat.cast_nonneg N))]
      exact min_le_left _ _
  · exact ae_of_all _ fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge (g x)
      have he : (fun k : ℕ => min (g x) (k : ℝ)) =ᶠ[atTop] fun _ => g x := by
        filter_upwards [eventually_ge_atTop N] with k hk
        exact min_eq_left (hN.trans (Nat.cast_le.mpr hk))
      exact tendsto_const_nhds.congr' he.symm

/-- Example 1.10.10 (p. 62): the printed convergence of nonnegative dominating outer
means implies asymptotic outer uniform integrability. No measurability of the original
maps or finiteness of their early outer means is assumed. -/
theorem unifIntegrable_of_weakConv_tendsto_outerLIntegral (hX : WeakConv μ X atTop L)
    {g : D → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hmean : Tendsto (fun n => outerLIntegral (μ n)
      (fun ω => ENNReal.ofReal (g (X n ω)))) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂L)))
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂L ≠ ⊤) :
    Tendsto (fun M : ℝ => limsup (fun n => outerLIntegral (μ n) fun ω =>
      {ω' | M < |g (X n ω')|}.indicator
        (fun ω' => ENNReal.ofReal |g (X n ω')|) ω) atTop) atTop (𝓝 0) := by
  let A : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (g x) ∂L
  let b : ℕ → ℝ := fun N => ∫ x, min (g x) (N : ℝ) ∂L
  let T : ℝ → ℝ≥0∞ := fun M => limsup (fun n => outerLIntegral (μ n) fun ω =>
    {ω' | M < |g (X n ω')|}.indicator
      (fun ω' => ENNReal.ofReal |g (X n ω')|) ω) atTop
  have hgi : Integrable g L := by
    refine ⟨hg.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)]
    exact hfin.lt_top
  have hb : Tendsto b atTop (𝓝 (∫ x, g x ∂L)) := tendsto_integral_min_nat hg hg0 hgi
  have hbA : Tendsto (fun N => ENNReal.ofReal (b N)) atTop (𝓝 A) := by
    have h := ENNReal.continuous_ofReal.tendsto (∫ x, g x ∂L) |>.comp hb
    simpa only [A, Function.comp_def,
      ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)] using h
  have hcut (N : ℕ) : T (2 * (N : ℝ)) ≤ 2 * (A - ENNReal.ofReal (b N)) := by
    have hi := tendsto_innerExp_min hX hg hg0 (Nat.cast_nonneg N)
    have he (η : ℝ) (hη : 0 < η) :
        T (2 * (N : ℝ)) ≤ 2 * (A - ENNReal.ofReal (b N - η)) := by
      let R : ℕ → ℝ≥0∞ := fun n => (2 : ℝ≥0∞) *
        (outerLIntegral (μ n) (fun ω => ENNReal.ofReal (g (X n ω))) -
          ENNReal.ofReal (innerExp (μ n) (fun ω => min (g (X n ω)) N) - η))
      have hlim : Tendsto R atTop (𝓝 (2 * (A - ENNReal.ofReal (b N - η)))) := by
        exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.sub hmean
          ((ENNReal.continuous_ofReal.tendsto _).comp (hi.sub_const η))
          (Or.inl hfin)) (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
      have hle : ∀ n, outerLIntegral (μ n) (fun ω =>
          {ω' | 2 * (N : ℝ) < |g (X n ω')|}.indicator
            (fun ω' => ENNReal.ofReal |g (X n ω')|) ω) ≤ R n := by
        intro n
        simpa only [R, abs_of_nonneg (hg0 _)] using
          outer_tail_le_twice_remainder (fun ω => g (X n ω)) (Nat.cast_nonneg N) hη
      exact (limsup_le_limsup (Eventually.of_forall hle)).trans_eq hlim.limsup_eq
    have hη : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun k : ℕ => (2 : ℝ≥0∞) *
        (A - ENNReal.ofReal (b N - 1 / ((k : ℝ) + 1)))) atTop
        (𝓝 (2 * (A - ENNReal.ofReal (b N)))) := by
      simpa only [A, Function.comp_def, sub_zero] using ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.sub tendsto_const_nhds
          ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hη))
          (Or.inl hfin)) (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    exact ge_of_tendsto' hlim (fun k => he _ (by positivity))
  have hr : Tendsto (fun N => (2 : ℝ≥0∞) * (A - ENNReal.ofReal (b N)))
      atTop (𝓝 0) := by
    simpa only [A, tsub_self, mul_zero] using
      ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.sub tendsto_const_nhds hbA (Or.inl hfin))
        (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  change Tendsto T atTop (𝓝 0)
  refine tendsto_order.mpr ⟨fun a ha =>
    (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ a from zero_le) ha).elim, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := (hr.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (2 * (N : ℝ))] with M hM
  have hterm (n : ℕ) :
      outerLIntegral (μ n) (fun ω => {ω' | M < |g (X n ω')|}.indicator
        (fun ω' => ENNReal.ofReal |g (X n ω')|) ω) ≤
      outerLIntegral (μ n) (fun ω => {ω' | 2 * (N : ℝ) < |g (X n ω')|}.indicator
        (fun ω' => ENNReal.ofReal |g (X n ω')|) ω) := by
    apply outerLIntegral_mono
    intro ω
    by_cases hω : M < |g (X n ω)|
    · simp only [indicator_of_mem (show ω ∈ {ω' | M < |g (X n ω')|} from hω),
        indicator_of_mem (show ω ∈ {ω' | 2 * (N : ℝ) < |g (X n ω')|} from
          lt_of_le_of_lt hM hω)]
      exact le_rfl
    · rw [indicator_of_notMem (show ω ∉ {ω' | M < |g (X n ω')|} from hω)]
      exact zero_le
  have hmono : T M ≤ T (2 * (N : ℝ)) :=
    limsup_le_limsup (Eventually.of_forall hterm)
  exact hmono.trans_lt ((hcut N).trans_lt hN)

/-- The literal arbitrary-map dominated outer-mean conclusion of Example 1.10.10
(p. 62). Properness at the Borel limit and asymptotic uniform integrability are derived
from the dominating outer means; the signed conclusion uses extended-real outer expectation. -/
theorem tendsto_erealOuterExp_of_weakConv_abs_le (hX : WeakConv μ X atTop L)
    {f g : D → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, |f x| ≤ g x)
    (hmean : Tendsto (fun n => outerLIntegral (μ n)
      (fun ω => ENNReal.ofReal (g (X n ω)))) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂L)))
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂L ≠ ⊤) :
    Tendsto (fun n => erealOuterExp (μ n) (fun ω => (f (X n ω) : EReal))) atTop
      (𝓝 ((∫ x, f x ∂L : ℝ) : EReal)) := by
  have hUI := unifIntegrable_of_weakConv_tendsto_outerLIntegral hX hg
    (fun x => (abs_nonneg _).trans (hfg x)) hmean hfin
  have hfUI := unifIntegrable_of_abs_le (fun n ω => hfg (X n ω)) hUI
  have hw : WeakConv μ X atTop (L.map (id : D → D)) := by simpa using hX
  simpa only [id_eq] using tendsto_erealOuterExp_of_unifIntegrable
    (fun x (_ : x ∈ (univ : Set D)) => hf.continuousAt) measurable_id
    (fun _ => mem_univ _) hw hfUI

end WeakMeans

end EmpiricalProcess
