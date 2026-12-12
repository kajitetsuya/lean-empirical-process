/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.MeansSigned

/-!
# Convergence of moments under weak convergence

van der Vaart and Wellner (2023), Example 1.11.4, p. 68: if `Xα ⇝ X` in `ℝ` and
`limsup E* |Xα|^p < ∞`, then `E* Xα^q → E X^q` for every `q < p` for which the statement makes
sense. The book's reason: `Xα^q` is asymptotically uniformly integrable, since
`limsup E* |Xα|^q 1{|Xα| > M} ≤ M^{q-p} limsup E* |Xα|^p`.

"For which the statement makes sense" is made precise in two forms: absolute moments
`E* |Xα|^q → E |X|^q` for every real `0 < q < p` (in `[0, ∞]`), and signed integer moments
`E* Xα^k → E X^k` for every natural `0 < k < p`, with the book's extended-real outer
expectation of a signed map. No measurability of `Xα` is assumed. For nonnegative `Xα` the
absolute form covers every real `0 < q < p`. The cases `q = 0` and `k = 0` are trivial
(`E* 1 = 1`) and omitted; `q < 0` is outside the book's uniform integrability argument.

## Main declarations

* `unifIntegrable_of_abs_le_rpow`: if `|Yα| ≤ |Vα|^q` and `limsup E* |Vα|^p < ∞` with
  `0 < q < p`, then `Yα` is asymptotically uniformly integrable.
* `tendsto_outerLIntegral_abs_rpow_of_limsup`: absolute moments.
* `tendsto_erealOuterExp_pow_of_limsup`: signed integer moments.

The uniform integrability step thresholds on `|Yα| > M` (the book's definition of asymptotic
uniform integrability, p. 68) rather than on `|Xα| > M` as in the displayed bound; this gives
the bound `M^{1 - p/q} limsup E* |Vα|^p`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal

private theorem le_rpow_mul_rpow {t M r : ℝ} (hM : 0 < M) (hMt : M < t) (hr : 1 < r) :
    t ≤ M ^ (1 - r) * t ^ r := by
  have ht : 0 < t := hM.trans hMt
  have h1 : M ^ (r - 1) ≤ t ^ (r - 1) :=
    Real.rpow_le_rpow hM.le hMt.le (by linarith)
  have h2 : t ^ r = t * t ^ (r - 1) := by
    rw [← Real.rpow_one_add' ht.le (by linarith)]
    congr 1
    ring
  have h3 : M ^ (1 - r) * M ^ (r - 1) = 1 := by
    rw [← Real.rpow_add hM]
    simp
  have h4 : 0 ≤ M ^ (1 - r) := Real.rpow_nonneg hM.le _
  calc t = M ^ (1 - r) * M ^ (r - 1) * t := by rw [h3, one_mul]
    _ ≤ M ^ (1 - r) * t ^ (r - 1) * t := by gcongr
    _ = M ^ (1 - r) * t ^ r := by rw [h2]; ring

private theorem indicator_le_rpow {y x M p q : ℝ} (hq : 0 < q) (hqp : q < p) (hM : 0 < M)
    (hyx : |y| ≤ |x| ^ q) :
    {y' : ℝ | M < |y'|}.indicator (fun y' => ENNReal.ofReal |y'|) y ≤
      ENNReal.ofReal (M ^ (1 - p / q)) * ENNReal.ofReal (|x| ^ p) := by
  by_cases hy : M < |y|
  · rw [indicator_of_mem (show y ∈ {y' : ℝ | M < |y'|} from hy),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
    refine ENNReal.ofReal_le_ofReal (hyx.trans ?_)
    have hr : 1 < p / q := (one_lt_div hq).2 hqp
    have key := le_rpow_mul_rpow hM (hy.trans_le hyx) hr
    rwa [← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ _ hq.ne'] at key
  · rw [indicator_of_notMem (show y ∉ {y' : ℝ | M < |y'|} from hy)]
    exact zero_le

section Moments

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- **Uniform integrability from a higher moment** (Example 1.11.4, p. 68): if `|Yα| ≤ |Vα|^q`
and `limsup E* |Vα|^p < ∞` with `0 < q < p`, then `Yα` is asymptotically uniformly
integrable: `limsup E* |Yα| 1{|Yα| > M} ≤ M^{1 - p/q} limsup E* |Vα|^p → 0`. -/
theorem unifIntegrable_of_abs_le_rpow {Y V : ∀ i, Ω i → ℝ} {p q : ℝ} (hq : 0 < q)
    (hqp : q < p) (hYV : ∀ i ω, |Y i ω| ≤ |V i ω| ^ q)
    (hV : limsup (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal (|V i ω| ^ p)) l ≠ ∞) :
    Tendsto (fun M : ℝ => limsup (fun i => outerLIntegral (μ i) fun ω =>
      {ω' | M < |Y i ω'|}.indicator (fun ω' => ENNReal.ofReal |Y i ω'|) ω) l) atTop (𝓝 0) := by
  set C := limsup (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal (|V i ω| ^ p)) l
  have hr : 0 < p / q - 1 := by rw [sub_pos]; exact (one_lt_div hq).2 hqp
  have hc : Tendsto (fun M : ℝ => ENNReal.ofReal (M ^ (1 - p / q))) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_rpow_neg_atTop hr)
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards with M
    simp only [Function.comp_apply, neg_sub]
  have hg : Tendsto (fun M : ℝ => ENNReal.ofReal (M ^ (1 - p / q)) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hc (Or.inr hV)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
  refine (outerLIntegral_mono fun ω => ?_).trans (outerLIntegral_const_mul_le _ _)
  exact indicator_le_rpow hq hqp hM (hYV i ω)

/-- **Example 1.11.4, absolute moments** (p. 68): if `Xα ⇝ L` in `ℝ` and
`limsup E* |Xα|^p < ∞`, then `E* |Xα|^q → ∫ |x|^q dL(x)` for every `0 < q < p`, with
`[0, ∞]`-valued outer expectations (Theorem 1.11.3 (i)). -/
theorem tendsto_outerLIntegral_abs_rpow_of_limsup {X : ∀ i, Ω i → ℝ} {L : Measure ℝ}
    [IsProbabilityMeasure L] {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hX : WeakConv μ X l L)
    (hp : limsup (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal (|X i ω| ^ p)) l ≠ ∞) :
    Tendsto (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal (|X i ω| ^ q)) l
      (𝓝 (∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂L)) := by
  have hUI := unifIntegrable_of_abs_le_rpow (Y := fun i ω => |X i ω| ^ q) hq hqp
    (fun i ω => (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)).le) hp
  have hXm : WeakConv μ X l (L.map id) := by rwa [Measure.map_id]
  exact tendsto_outerLIntegral_of_unifIntegrable (f := fun x : ℝ => |x| ^ q) (D0 := univ)
    (fun x => Real.rpow_nonneg (abs_nonneg x) q)
    (fun x _ => (continuous_abs.rpow_const fun _ => Or.inr hq.le).continuousAt)
    measurable_id (fun _ => mem_univ _) hXm hUI

/-- **Example 1.11.4, integer moments** (p. 68): if `Xα ⇝ L` in `ℝ` and
`limsup E* |Xα|^p < ∞`, then `E* Xα^k → ∫ x^k dL(x)` for every natural `0 < k < p`, with the
extended-real outer expectation of the signed maps `Xα^k` (Theorem 1.11.3 (i)). -/
theorem tendsto_erealOuterExp_pow_of_limsup {X : ∀ i, Ω i → ℝ} {L : Measure ℝ}
    [IsProbabilityMeasure L] {p : ℝ} {k : ℕ} (hk : 0 < k) (hkp : (k : ℝ) < p)
    (hX : WeakConv μ X l L)
    (hp : limsup (fun i => outerLIntegral (μ i) fun ω => ENNReal.ofReal (|X i ω| ^ p)) l ≠ ∞) :
    Tendsto (fun i => erealOuterExp (μ i) fun ω => ((X i ω ^ k : ℝ) : EReal)) l
      (𝓝 ((∫ x, x ^ k ∂L : ℝ) : EReal)) := by
  have hUI := unifIntegrable_of_abs_le_rpow (Y := fun i ω => X i ω ^ k)
    (by exact_mod_cast hk) hkp
    (fun i ω => by rw [abs_pow, Real.rpow_natCast]) hp
  have hXm : WeakConv μ X l (L.map id) := by rwa [Measure.map_id]
  exact tendsto_erealOuterExp_of_unifIntegrable (f := fun x : ℝ => x ^ k) (D0 := univ)
    (fun x _ => (continuous_pow k).continuousAt) measurable_id (fun _ => mem_univ _) hXm hUI

end Moments

end EmpiricalProcess
