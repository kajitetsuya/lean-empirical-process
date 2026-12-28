/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.RandomEntropyCountable

/-!
# Theorem 2.11.1 without the `θₙ → 0` hypothesis (separable processes)

van der Vaart and Wellner (2023), §2.11.1, Theorem 2.11.1 (random entropy CLT, p. 297; proof
pp. 297–298). The library proves the theorem for an arbitrary index set with
`θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` assumed (`exists_weakConv_of_randomEntropy`), and with that
convergence derived for a **countable** index set (`exists_weakConv_of_randomEntropy_countable`).
This file removes countability: the index set `T` may be uncountable, provided the processes are
separable in the following sense.

A set `T₀ ⊆ T` is a **path separant** of processes `Z₁, …, Z_m` on `𝒳^m` if for every sample
`x`, every `t ∈ T` and every `r > 0` there is `t' ∈ T₀` with `ρ(t, t') < r` and
`dₙ(t, t') = (∑ᵢ (Zᵢ(xᵢ, t) − Zᵢ(xᵢ, t'))²)^{1/2} < r` (`IsPathSeparant`). With a countable path
separant, every supremum over pairs `ρ(s, t) < δ` in the proof is a supremum over pairs from
`T₀`. Hence the book's measurability hypothesis (p. 296) holds: its part for signed sums of
increments (signs in `{−1, 1}`, the part the library's Theorem 2.11.1 uses) is proved here
(`measurable_indepSignedSup_closePairIncr_of_isPathSeparant`); its part for sums of squared
increments follows in the same way but is not formalized, since the proof does not use it.
Further, `θₙ` over `T` is dominated by `θₙ` over `T₀`, and the hypotheses of the theorem pass
from `T` to `T₀`, where the countable derivation of `θₙ → 0` applies.

## Main declarations

* `IsPathSeparant`: the separability condition.
* `isPathSeparant_of_continuous`: a dense subset is a path separant of processes with continuous
  paths.
* `indepSignedSup_closePairIncr_eq_of_isPathSeparant`,
  `measurable_indepSignedSup_closePairIncr_of_isPathSeparant`: the measurability hypothesis of
  p. 296 (signed sums of increments) holds for processes with a countable path separant.
* `tendsto_measure_dist_pathVec_of_randomEntropy_of_separant`: **`θₙ → 0` in probability**
  (p. 298) for processes with a countable path separant.
* `asymptoticallyEquicontinuous_of_randomEntropy_of_separant`,
  `exists_weakConv_of_randomEntropy_of_separant`: **Theorem 2.11.1** for processes with a
  countable path separant.
* `exists_weakConv_of_randomEntropy_of_continuous`: **Theorem 2.11.1 for processes with
  continuous paths** on a totally bounded `(T, ρ)`, with no measurability hypothesis on suprema.
* `exists_weakConv_unitInterval_randomEntropy_separant_example`: non-vacuity on the uncountable
  index set `[0, 1]`.
* `exists_weakConv_iid_of_randomEntropy`: **Example 2.11.3** (p. 299), the i.i.d. case: a
  pointwise separable class with a square-integrable envelope satisfying the random entropy
  condition in `L₂(ℙₙ)` is `P`-Donsker; non-vacuity in
  `exists_weakConv_iid_unitInterval_example`.

## Deviations (the library's own)

* A countable path separant strengthens the book's measurability hypotheses (p. 296): with
  measurable coordinates it implies them (all suprema reduce to countable ones), but not
  conversely (for example `Z(x, t) = 1{x = t}` on an uncountable `T`). So the results here are
  special cases of the book's Theorem 2.11.1 under a stronger hypothesis. For processes with
  continuous paths on a totally bounded index set a countable path separant always exists
  (`isPathSeparant_of_continuous`).
* The remaining hypotheses and conventions are those of
  `exists_weakConv_of_randomEntropy_countable`: a measurable envelope `G_{ni} ∈ L₂` for every `n`
  in the Lindeberg condition, entropy integrals with packing numbers and
  `ψ₂⁻¹(m) = √(log(1 + m))`.

## Not formalized

* `θₙ → 0` under the book's measurability hypotheses alone, without a countable path separant,
  is not in this file; it is `tendsto_measure_dist_pathVec_of_randomEntropy_of_measurable`
  (`EmpiricalProcess.Donsker.RandomEntropyMeasurable`), through Hoffmann-Jørgensen's inequality
  for nonnegative summands with measurable partial suprema.
* In Example 2.11.3, the remark that the uniform entropy condition (2.5.1) with a
  square-integrable envelope implies the random entropy condition (so that Theorem 2.11.1
  contains Theorem 2.5.2).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Path separants -/

section Separant

variable {T : Type*} [PseudoMetricSpace T]

/-- `T₀ ⊆ T` is a **path separant** of the processes `Zᵢ(xᵢ, t)`, `i < k`: for every sample `x`,
every `t ∈ T` and every `r > 0` there is `t' ∈ T₀` with `ρ(t, t') < r` and
`d(t, t') = ‖(Zᵢ(xᵢ, t) − Zᵢ(xᵢ, t'))ᵢ‖ < r`, the random semimetric of §2.11.1 (p. 297). -/
def IsPathSeparant {𝒳' : Type*} {k : ℕ} (W : Fin k → 𝒳' → T → ℝ) (T₀ : Set T) : Prop :=
  ∀ (x : Fin k → 𝒳') (t : T) (r : ℝ), 0 < r →
    ∃ t' ∈ T₀, dist t t' < r ∧ dist (pathVec W x t) (pathVec W x t') < r

omit [PseudoMetricSpace T] in
/-- A coordinate increment is bounded by the random semimetric:
`|Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t)| ≤ d(s, t)`. -/
theorem abs_sub_le_dist_pathVec {𝒳' : Type*} {k : ℕ} (W : Fin k → 𝒳' → T → ℝ)
    (x : Fin k → 𝒳') (i : Fin k) (s t : T) :
    |W i (x i) s - W i (x i) t| ≤ dist (pathVec W x s) (pathVec W x t) := by
  rw [EuclideanSpace.dist_eq]
  have hi : dist (pathVec W x s i) (pathVec W x t i) = |W i (x i) s - W i (x i) t| := by
    simp [pathVec, Real.dist_eq]
  calc |W i (x i) s - W i (x i) t| = √(dist (pathVec W x s i) (pathVec W x t i) ^ 2) := by
        rw [Real.sqrt_sq dist_nonneg, hi]
    _ ≤ √(∑ j, dist (pathVec W x s j) (pathVec W x t j) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum
          (f := fun j => dist (pathVec W x s j) (pathVec W x t j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- **A dense set is a path separant of processes with continuous paths.** -/
theorem isPathSeparant_of_continuous {𝒳' : Type*} {k : ℕ} {W : Fin k → 𝒳' → T → ℝ}
    (hc : ∀ i y, Continuous (W i y)) {D : Set T} (hD : univ ⊆ closure D) :
    IsPathSeparant W D := by
  intro x t r hr
  have hcont : Continuous (pathVec W x) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => hc i (x i))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont t r hr
  obtain ⟨t', ht'D, htt'⟩ := Metric.mem_closure_iff.1 (hD (mem_univ t)) (min r δ)
    (lt_min hr hδ)
  refine ⟨t', ht'D, htt'.trans_le (min_le_left _ _), ?_⟩
  rw [dist_comm]
  exact hball t' (by rw [dist_comm]; exact htt'.trans_le (min_le_right _ _))

omit [PseudoMetricSpace T] in
/-- The signed sum of increments `∑ᵢ eᵢ (Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t))` moves by at most
`k (d(s, s') + d(t, t'))` when `(s, t)` is replaced by `(s', t')`. -/
theorem abs_signedIncr_sub_le {𝒳' : Type*} {k : ℕ} (W : Fin k → 𝒳' → T → ℝ)
    (e : Fin k → Bool) (x : Fin k → 𝒳') (s t s' t' : T) :
    |∑ i, boolSign (e i) * (W i (x i) s - W i (x i) t) -
        ∑ i, boolSign (e i) * (W i (x i) s' - W i (x i) t')| ≤
      k * (dist (pathVec W x s) (pathVec W x s') + dist (pathVec W x t) (pathVec W x t')) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin k, |boolSign (e i) * (W i (x i) s - W i (x i) t) -
      boolSign (e i) * (W i (x i) s' - W i (x i) t')| ≤
      dist (pathVec W x s) (pathVec W x s') + dist (pathVec W x t) (pathVec W x t') := by
    intro i
    have hb : |boolSign (e i)| = 1 := by cases e i <;> simp [boolSign]
    rw [← mul_sub, abs_mul, hb, one_mul,
      show W i (x i) s - W i (x i) t - (W i (x i) s' - W i (x i) t') =
        (W i (x i) s - W i (x i) s') - (W i (x i) t - W i (x i) t') by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_sub_le_dist_pathVec W x i s s')
      (abs_sub_le_dist_pathVec W x i t t'))
  calc ∑ i, |boolSign (e i) * (W i (x i) s - W i (x i) t) -
        boolSign (e i) * (W i (x i) s' - W i (x i) t')|
      ≤ ∑ _i : Fin k, (dist (pathVec W x s) (pathVec W x s') +
          dist (pathVec W x t) (pathVec W x t')) := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- With a path separant `T₀`, the supremum of the signed sums of increments over the pairs
`ρ(s, t) < δ` of `T` equals the supremum over the pairs of `T₀`. -/
theorem indepSignedSup_closePairIncr_eq_of_isPathSeparant {𝒳' : Type*} {k : ℕ}
    {W : Fin k → 𝒳' → T → ℝ} {T₀ : Set T} (hsep : IsPathSeparant W T₀) (δ : ℝ)
    (e : Fin k → Bool) (x : Fin k → 𝒳') :
    indepSignedSup (closePairIncr W δ) (x, e) =
      ⨆ s ∈ T₀, ⨆ t ∈ T₀, ⨆ (_ : dist s t < δ),
        ‖∑ i, boolSign (e i) * (W i (x i) s - W i (x i) t)‖ₑ := by
  set g : T → T → ℝ := fun s t => ∑ i, boolSign (e i) * (W i (x i) s - W i (x i) t) with hg
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p => ?_
    obtain ⟨⟨s, t⟩, hst⟩ := p
    refine ENNReal.le_of_forall_pos_le_add fun τ hτ _ => ?_
    have hgap : 0 < δ - dist s t := sub_pos.2 hst
    set r : ℝ := min ((δ - dist s t) / 3) (τ / (2 * ((k : ℝ) + 1))) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    obtain ⟨s', hs'D, hss', hvs⟩ := hsep x s r hr0
    obtain ⟨t', ht'D, htt', hvt⟩ := hsep x t r hr0
    have hs't' : dist s' t' < δ := by
      have := dist_triangle4 s' s t t'
      rw [dist_comm s' s] at this
      have : r ≤ (δ - dist s t) / 3 := min_le_left _ _
      linarith
    have hval : ‖g s' t'‖ₑ ≤ ⨆ s ∈ T₀, ⨆ t ∈ T₀, ⨆ (_ : dist s t < δ), ‖g s t‖ₑ :=
      le_iSup₂_of_le s' hs'D (le_iSup₂_of_le t' ht'D (le_iSup_of_le hs't' le_rfl))
    have hcr : (k : ℝ) * (dist (pathVec W x s) (pathVec W x s') +
        dist (pathVec W x t) (pathVec W x t')) ≤ τ := by
      have h2r : dist (pathVec W x s) (pathVec W x s') +
          dist (pathVec W x t) (pathVec W x t') ≤ 2 * r := by linarith
      have hrτ : r ≤ τ / (2 * ((k : ℝ) + 1)) := min_le_right _ _
      calc (k : ℝ) * (dist (pathVec W x s) (pathVec W x s') +
            dist (pathVec W x t) (pathVec W x t')) ≤ ((k : ℝ) + 1) * (2 * r) := by
            gcongr
            · linarith
        _ ≤ ((k : ℝ) + 1) * (2 * (τ / (2 * ((k : ℝ) + 1)))) := by gcongr
        _ = τ := by field_simp
    show ‖∑ i, boolSign (e i) * closePairIncr W δ i (x i) ⟨(s, t), hst⟩‖ₑ ≤ _ + τ
    have hgst : ∑ i, boolSign (e i) * closePairIncr W δ i (x i) ⟨(s, t), hst⟩ = g s t := rfl
    rw [hgst, ← ofReal_norm, Real.norm_eq_abs]
    calc ENNReal.ofReal |g s t| ≤ ENNReal.ofReal (|g s' t'| + τ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := abs_signedIncr_sub_le W e x s t s' t'
          have := abs_sub_abs_le_abs_sub (g s t) (g s' t')
          simp only [hg] at *
          linarith
      _ = ‖g s' t'‖ₑ + τ := by
          rw [ENNReal.ofReal_add (abs_nonneg _) τ.coe_nonneg, ← Real.norm_eq_abs, ofReal_norm,
            ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := by gcongr
  · refine iSup₂_le fun s _ => iSup₂_le fun t _ => iSup_le fun hst => ?_
    exact le_iSup_of_le (⟨(s, t), hst⟩ : {p : T × T // dist p.1 p.2 < δ}) le_rfl

/-- **The measurability hypothesis of p. 296 for separable processes**: if `Zᵢ(·, t)` is
measurable for every `t` and the processes have a countable path separant, then
`x ↦ sup_{ρ(s,t) < δ} |∑ eᵢ (Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t))|` is measurable for every sign vector `e`. -/
theorem measurable_indepSignedSup_closePairIncr_of_isPathSeparant {𝒳' : Type*}
    [MeasurableSpace 𝒳'] {k : ℕ} {W : Fin k → 𝒳' → T → ℝ}
    (hWm : ∀ i t, Measurable fun y => W i y t) {T₀ : Set T} (hT₀ : T₀.Countable)
    (hsep : IsPathSeparant W T₀) (δ : ℝ) (e : Fin k → Bool) :
    Measurable fun x => indepSignedSup (closePairIncr W δ) (x, e) := by
  simp_rw [indepSignedSup_closePairIncr_eq_of_isPathSeparant hsep δ e]
  refine Measurable.biSup _ hT₀ fun s _ => Measurable.biSup _ hT₀ fun t _ =>
    Measurable.iSup_Prop _ ?_
  refine (Finset.measurable_sum _ fun i _ => ?_).eNorm
  exact (((hWm i s).comp (measurable_pi_apply i)).sub
    ((hWm i t).comp (measurable_pi_apply i))).const_mul _

/-- With a path separant `T₀`, a pair `ρ(s, t) < δ` of `T` with `d(s, t) > η` can be replaced
by a pair of `T₀` with the same properties. -/
theorem exists_mem_separant_of_dist_pathVec {𝒳' : Type*} {k : ℕ} {W : Fin k → 𝒳' → T → ℝ}
    {T₀ : Set T} (hsep : IsPathSeparant W T₀) {x : Fin k → 𝒳'} {δ η : ℝ} {s t : T}
    (hst : dist s t < δ) (hη : η < dist (pathVec W x s) (pathVec W x t)) :
    ∃ s' ∈ T₀, ∃ t' ∈ T₀, dist s' t' < δ ∧ η < dist (pathVec W x s') (pathVec W x t') := by
  set r : ℝ := min ((δ - dist s t) / 3) ((dist (pathVec W x s) (pathVec W x t) - η) / 3)
    with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r ≤ (δ - dist s t) / 3 := min_le_left _ _
  have hr2 : r ≤ (dist (pathVec W x s) (pathVec W x t) - η) / 3 := min_le_right _ _
  obtain ⟨s', hs'D, hss', hvs⟩ := hsep x s r hr0
  obtain ⟨t', ht'D, htt', hvt⟩ := hsep x t r hr0
  refine ⟨s', hs'D, t', ht'D, ?_, ?_⟩
  · have := dist_triangle4 s' s t t'
    rw [dist_comm s' s] at this
    linarith
  · have := dist_triangle4 (pathVec W x s) (pathVec W x s') (pathVec W x t') (pathVec W x t)
    rw [dist_comm (pathVec W x t') (pathVec W x t)] at this
    linarith

end Separant

/-! ### `θₙ → 0` and Theorem 2.11.1 for separable processes -/

section Theorem2111

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **`θₙ → 0` in probability for separable processes** (van der Vaart and Wellner (2023),
Theorem 2.11.1, second half of the proof, p. 298). The hypotheses are those of
`tendsto_measure_dist_pathVec_of_randomEntropy` (the Lindeberg condition through a measurable
envelope `G_{ni} ∈ L₂`, the `L₂` condition and the random entropy condition (2.11.2) in
probability, both for every `δₙ ↓ 0`), with the countability of `T` replaced by a countable path
separant `T₀` common to all `n`. Then `θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in probability for
every `δₙ ↓ 0`.

Proof: the hypotheses pass to the processes restricted to `T₀` (suprema over a subset are
smaller, and the range of `t ↦ (Z_{ni}(xᵢ, t))ᵢ` shrinks), the countable case gives `θₙ → 0`
over `T₀`, and `θₙ` over `T` exceeds `η` only if `θₙ` over `T₀` does
(`exists_mem_separant_of_dist_pathVec`). -/
theorem tendsto_measure_dist_pathVec_of_randomEntropy_of_separant {T₀ : Set T}
    (hT₀ : T₀.Countable) (hsep : ∀ n, IsPathSeparant (Z n) T₀)
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (P n) {x | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (Z n) x s) (pathVec (Z n) x t)}) atTop (𝓝 0) := by
  have : Countable T₀ := hT₀.to_subtype
  set Z₀ : ∀ n, Fin (m n) → 𝒳 n → T₀ → ℝ := fun n i y t => Z n i y t with hZ₀
  have hrange : ∀ n x, range (pathVec (Z₀ n) x) ⊆ range (pathVec (Z n) x) :=
    fun n x => range_subset_iff.2 fun t => ⟨t, rfl⟩
  have hL2₀ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T₀) (t : T₀) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z₀ n i y s - Z₀ n i y t) ^ 2 ∂P n i)) atTop (𝓝 0) := by
    intro δ h1 h2 h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL2 δ h1 h2 h3)
      (fun _ => zero_le) fun n => ?_
    exact iSup_le fun s => iSup_le fun t => iSup_le fun hst =>
      le_iSup_of_le (s : T) (le_iSup_of_le (t : T) (le_iSup_of_le hst le_rfl))
  have hJ₀ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z₀ n) x)) (δ n)}) atTop (𝓝 0) := by
    intro δ h1 h2 h3 η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hJ δ h1 h2 h3 η hη)
      (fun _ => zero_le) fun n => measure_mono fun x hx => ?_
    exact lt_of_lt_of_le hx (coveringIntegral_mono_set (hrange n x) _)
  have h₀ := tendsto_measure_dist_pathVec_of_randomEntropy (P := P) (Z := Z₀)
    (fun n i t => hZm n i t) G hGm hG2 (fun n i y t => hG n i y t) hGL hL2₀ hJ₀ δ hδa hδp hδ0
    η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀ (fun _ => zero_le)
    fun n => measure_mono fun x hx => ?_
  obtain ⟨s, t, hst, hlt⟩ := hx
  obtain ⟨s', hs', t', ht', hst', hlt'⟩ := exists_mem_separant_of_dist_pathVec (hsep n) hst hlt
  exact ⟨⟨s', hs'⟩, ⟨t', ht'⟩, hst', hlt'⟩

/-- **Theorem 2.11.1, asymptotic equicontinuity, for separable processes** (van der Vaart and
Wellner (2023), p. 297). Let `Z_{ni}` be independent processes on `(𝒳ₙ^{m_n}, ⊗ P_{ni})`, indexed
by a semimetric space `(T, ρ)` of any cardinality, with a countable path separant `T₀` common to
all `n` (`IsPathSeparant`), and assume the Lindeberg condition on norms (through a measurable
envelope `G_{ni} ≥ |Z_{ni}(·, t)|`, `G_{ni} ∈ L₂`), the `L₂` condition and the entropy condition
(2.11.2) in outer probability (library form), each for every `δₙ ↓ 0`. Then
`Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` is asymptotically uniformly `ρ`-equicontinuous in probability.

**Deviation.** The path separant strengthens the book's measurability hypotheses (p. 296): it
implies them, not conversely. The measurability of the signed suprema and `θₙ → 0` are derived
(`measurable_indepSignedSup_closePairIncr_of_isPathSeparant`,
`tendsto_measure_dist_pathVec_of_randomEntropy_of_separant`). -/
theorem asymptoticallyEquicontinuous_of_randomEntropy_of_separant {T₀ : Set T}
    (hT₀ : T₀.Countable) (hsep : ∀ n, IsPathSeparant (Z n) T₀)
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0)) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi (P n)) X atTop :=
  asymptoticallyEquicontinuous_of_randomEntropy
    (fun n i => memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i)) hX
    (fun n δ _ e => measurable_indepSignedSup_closePairIncr_of_isPathSeparant (hZm n) hT₀
      (hsep n) δ e) hL2 hJ
    fun δ h1 h2 h3 η hη => tendsto_measure_dist_pathVec_of_randomEntropy_of_separant hT₀ hsep
      hZm G hGm hG2 hG hGL hL2 hJ δ h1 h2 h3 η hη

/-- **Theorem 2.11.1 (random entropy CLT) for separable processes** (van der Vaart and Wellner
(2023), p. 297). For each `n` let `Z_{n1}, …, Z_{n m_n}` be independent processes on
`(𝒳ₙ^{m_n}, ⊗ P_{ni})` indexed by a totally bounded semimetric space `(T, ρ)` of any
cardinality, with a countable path separant `T₀` common to all `n` (`IsPathSeparant`), and
assume
* the Lindeberg condition on norms, through a measurable envelope `G_{ni} ≥ |Z_{ni}(·, t)|` with
  `E G_{ni}² < ∞` and `∑ᵢ E G_{ni}² 1{G_{ni} > η} → 0` for every `η > 0`;
* `sup_{ρ(s,t)<δₙ} ∑ᵢ E(Z_{ni}(s) − Z_{ni}(t))² → 0` for every `δₙ ↓ 0`;
* (2.11.2): `∫₀^{δₙ} ψ₂⁻¹(D(ε, T, dₙ)) dε → 0` in outer probability for every `δₙ ↓ 0`
  (library convention: packing numbers, `ψ₂⁻¹(m) = √(log(1 + m))`);
* the covariance functions converge pointwise to `K`.
Then `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})` converges weakly in `ℓ^∞(T)` to a tight Borel law with
marginals `N(0, (K(tⱼ, tₗ))ⱼₗ)` and almost all paths uniformly `ρ`-continuous.

**Deviations**: the countable path separant strengthens the book's measurability hypotheses
(p. 296; it implies them, not conversely); `θₙ → 0` is derived, not assumed (compare
`exists_weakConv_of_randomEntropy`); the other conventions are those of
`exists_weakConv_of_randomEntropy_countable`. -/
theorem exists_weakConv_of_randomEntropy_of_separant [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {T₀ : Set T} (hT₀ : T₀.Countable)
    (hsep : ∀ n, IsPathSeparant (Z n) T₀)
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε :=
  exists_weakConv_of_randomEntropy hT hZm hX
    (fun n δ _ e => measurable_indepSignedSup_closePairIncr_of_isPathSeparant (hZm n) hT₀
      (hsep n) δ e) G hG2 hG hGL hL2 hJ
    (fun δ h1 h2 h3 η hη => tendsto_measure_dist_pathVec_of_randomEntropy_of_separant hT₀ hsep
      hZm G hGm hG2 hG hGL hL2 hJ δ h1 h2 h3 η hη) hK

/-- **Theorem 2.11.1 (random entropy CLT) for processes with continuous paths** (van der Vaart
and Wellner (2023), p. 297). As `exists_weakConv_of_randomEntropy_of_separant`, with the path
separant replaced by continuity of every path `t ↦ Z_{ni}(y, t)` on the totally bounded
`(T, ρ)`: a countable dense subset of `T` (which exists since `T` is totally bounded) is then a
path separant. No measurability hypothesis on suprema is needed. -/
theorem exists_weakConv_of_randomEntropy_of_continuous [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) (hc : ∀ n i y, Continuous (Z n i y))
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (G : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hGm : ∀ n i, Measurable (G n i))
    (hG2 : ∀ n i, MemLp (G n i) 2 (P n i)) (hG : ∀ n i y t, |Z n i y t| ≤ G n i y)
    (hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  obtain ⟨D, hDc, hD⟩ := hT.isSeparable
  exact exists_weakConv_of_randomEntropy_of_separant hT hDc
    (fun n => isPathSeparant_of_continuous (hc n) hD) hZm hX G hGm hG2 hG hGL hL2 hJ hK

end Theorem2111

/-! ### Non-vacuity on `[0, 1]` -/

section UnitInterval

/-- **Non-vacuity of `exists_weakConv_of_randomEntropy_of_continuous`** (hence of
`exists_weakConv_of_randomEntropy_of_separant`) on the uncountable index set `T = [0, 1]` with
`ρ(s, t) = |s − t|`: for i.i.d. real `x₁, x₂, …` with law `Q`, mean `a`, `σ² = E (x − a)²` and
`E x² < ∞`, the processes `Z_{ni}(x, t) = n^{-1/2} xᵢ t` (`i < n`) have continuous paths and
satisfy the Lindeberg condition (envelopes `G_{ni} = n^{-1/2} |xᵢ|`), the `L₂` condition, (2.11.2)
in probability and convergence of covariances to `s t σ²`. Hence
`Xₙ(t) = t n^{-1/2} ∑ᵢ (xᵢ − a)` converges weakly in `ℓ^∞([0, 1])` to a tight law with marginals
`N(0, (tⱼ tₗ σ²)ⱼₗ)`. Unlike `exists_weakConv_unitInterval_randomEntropy_example`, no hypothesis
`θₙ → 0` is verified by hand. The example is rank one (every `Xₙ` is a random multiple of
`t ↦ t`), so it only shows that the hypotheses are jointly satisfiable, with a limit that is
non-degenerate when `Q` is not a point mass. -/
theorem exists_weakConv_unitInterval_randomEntropy_separant_example (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ2 : MemLp (fun y : ℝ => y) 2 Q) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n x => unitLinearPath ((√(n : ℝ))⁻¹ * ∑ i, (x i - ∫ y, y ∂Q))) atTop ν ∧
      ∀ k (c : Fin k → Icc (0 : ℝ) 1) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun j l => (c j : ℝ) * c l * ∫ y, (y - ∫ y', y' ∂Q) ^ 2 ∂Q)) := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  set a : ℝ := ∫ y, y ∂Q with ha
  set σ2 : ℝ := ∫ y, (y - a) ^ 2 ∂Q with hσ2
  set c : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ with hcdef
  set C : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q with hCdef
  have hQl : C ≠ ⊤ := hQ2.integrable_sq.lintegral_lt_top.ne
  have hMm : ∀ (n : ℕ) (i : Fin n), Measurable fun y : ℝ => |c n * y| :=
    fun n i => continuous_abs.measurable.comp (measurable_id.const_mul _)
  have hZm : ∀ (n : ℕ) (i : Fin n) (t : Icc (0 : ℝ) 1), Measurable fun y : ℝ => c n * y * t :=
    fun n i t => (measurable_id.const_mul _).mul_const _
  have hZint : ∀ (n : ℕ) (t : Icc (0 : ℝ) 1), ∫ y, c n * y * t ∂Q = c n * a * t := by
    intro n t; rw [integral_mul_const, integral_const_mul]
  have hG : ∀ (n : ℕ) (i : Fin n) (y : ℝ) (t : Icc (0 : ℝ) 1), |c n * y * t| ≤ |c n * y| := by
    intro n i y t
    have ht : |(t : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  have hG2 : ∀ (n : ℕ) (i : Fin n), MemLp (fun y : ℝ => |c n * y|) 2 Q :=
    fun n i => (hQ2.const_mul (c n)).abs
  have hZ2 : ∀ (n : ℕ) (i : Fin n) (t : Icc (0 : ℝ) 1), MemLp (fun y : ℝ => c n * y * t) 2 Q :=
    fun n i => memLp_two_of_abs_le_envelope (hZm n i) (hG2 n i) (hG n i)
  have hM : ∀ (n : ℕ) (i : Fin n) (y : ℝ) (s t : Icc (0 : ℝ) 1),
      |c n * y * s - c n * y * t| ≤ |c n * y| * dist s t :=
    fun n i y s t => abs_mul_sub_mul_le_unit _ _ s t
  have hMC : ∀ᶠ n in atTop, ∑ i : Fin n, ∫⁻ y, ENNReal.ofReal (|c n * y| ^ 2) ∂Q ≤ C := by
    refine Eventually.of_forall fun n => ?_
    have hsq : ∀ y : ℝ, ENNReal.ofReal (|c n * y| ^ 2) =
        ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (y ^ 2) := fun y => by
      rw [sq_abs, mul_pow, hcdef, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp_rw [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    calc (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) * C ≤ 1 * C := by
          gcongr
          exact natCast_mul_ofReal_inv_le_one n
      _ = C := one_mul _
  have hC' : C ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hQl
  have hMC' : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => Q)
      (fun x => ENNReal.ofReal (√(∑ i, |c n * x i| ^ 2))) ≤ C ^ (1 / 2 : ℝ) := by
    filter_upwards [hMC] with n hn
    exact (outerLIntegral_sqrt_sum_sq_le (fun _ : Fin n => Q) (hMm n)).trans
      (ENNReal.rpow_le_rpow hn (by norm_num))
  refine Exists.imp (fun ν h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
    (exists_weakConv_of_randomEntropy_of_continuous
    (T := Icc (0 : ℝ) 1) (m := fun n => n) (𝒳 := fun _ => ℝ) (P := fun _ _ => Q)
    (Z := fun n _ y t => c n * y * t)
    (X := fun n x => unitLinearPath (c n * ∑ i, (x i - a)))
    (totallyBounded_of_coveringIntegral_ne_top one_pos (coveringIntegral_Icc_ne_top 1))
    (fun n i y => continuous_const.mul continuous_subtypeVal) hZm ?_
    (fun n _ y => |c n * y|) hMm hG2 hG ?_
    (fun δ _ _ hδ0 => tendsto_iSup_sum_integral_sq_of_lipschitz hZ2 _ hM hQl hMC hδ0)
    (fun δ _ _ hδ0 η hη => tendsto_measure_coveringIntegral_range_of_lipschitz _ hM hC' hMC'
      one_pos (coveringIntegral_Icc_ne_top 1) hδ0 hη)
    (K := fun s t => (s : ℝ) * t * σ2) ?_)
  · intro n x t
    simp only [unitLinearPath_apply, hZint]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro ε hε
    refine (tendsto_natCast_mul_integral_indicator_inv_sqrt_mul hQ2 hε).congr fun n => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hcdef]
    by_cases h : ε < |(√(n : ℝ))⁻¹ * y|
    · rw [indicator_of_mem (show (√(n : ℝ))⁻¹ * y ∈ {y : ℝ | ε < |y|} from h),
        indicator_of_mem (show |(√(n : ℝ))⁻¹ * y| ∈ {x : ℝ | ε < x} from h), sq_abs]
    · rw [indicator_of_notMem (show (√(n : ℝ))⁻¹ * y ∉ {y : ℝ | ε < |y|} from h),
        indicator_of_notMem (show |(√(n : ℝ))⁻¹ * y| ∉ {x : ℝ | ε < x} from h)]
  · intro s t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hZint]
    have hpt : ∀ y : ℝ, (c n * y * s - c n * a * s) * (c n * y * t - c n * a * t) =
        (n : ℝ)⁻¹ * ((s : ℝ) * t) * (y - a) ^ 2 := fun y => by
      have : c n ^ 2 = (n : ℝ)⁻¹ := by rw [hcdef, inv_pow, Real.sq_sqrt hn'.le]
      rw [← this]; ring
    simp_rw [hpt, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    rfl

end UnitInterval

/-! ### Example 2.11.3: the i.i.d. case -/

section IID

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
/-- For a class `{f_t : t ∈ T}` that is pointwise separable through `T₀` (every `f_t` is the
pointwise limit of `f_{t_k}`, `t_k ∈ T₀`, `ρ(t_k, t) → 0`), the set `T₀` is a path separant of the
i.i.d. processes `Z_{ni}(x, t) = c f_t(x)`, `i < n`, for every constant `c`. -/
theorem isPathSeparant_const_mul_of_pointwise {f : T → 𝒳 → ℝ} {T₀ : Set T}
    (hsep : ∀ t, ∃ u : ℕ → T, (∀ k, u k ∈ T₀) ∧ Tendsto (fun k => dist (u k) t) atTop (𝓝 0) ∧
      ∀ y, Tendsto (fun k => f (u k) y) atTop (𝓝 (f t y))) (n : ℕ) (c : ℝ) :
    IsPathSeparant (fun (_ : Fin n) y t => c * f t y) T₀ := by
  intro x t r hr
  obtain ⟨u, huT, hud, huf⟩ := hsep t
  have hv : Tendsto (fun k => pathVec (fun (_ : Fin n) y t => c * f t y) x (u k)) atTop
      (𝓝 (pathVec (fun (_ : Fin n) y t => c * f t y) x t)) :=
    ((PiLp.continuous_toLp 2 _).tendsto _).comp
      (tendsto_pi_nhds.2 fun i => (huf (x i)).const_mul c)
  have h1 : ∀ᶠ k in atTop, dist (u k) t < r := hud (gt_mem_nhds hr)
  have h2 : ∀ᶠ k in atTop, dist (pathVec (fun (_ : Fin n) y t => c * f t y) x (u k))
      (pathVec (fun (_ : Fin n) y t => c * f t y) x t) < r :=
    (tendsto_iff_dist_tendsto_zero.1 hv) (gt_mem_nhds hr)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  exact ⟨u k, huT k, by rwa [dist_comm], by rwa [dist_comm]⟩

/-- **Example 2.11.3 (i.i.d. observations)** (van der Vaart and Wellner (2023), p. 299): the
empirical process of an i.i.d. sample through Theorem 2.11.1. Let `X₁, …, Xₙ` be i.i.d. with law
`P` on `𝒳` (the product space `(𝒳ⁿ, Pⁿ)`), let `{f_t : t ∈ T}` be a class of measurable functions
indexed by a totally bounded semimetric space `(T, ρ)`, and assume
* a measurable envelope `F ≥ |f_t|` with `P F² < ∞`;
* `sup_{ρ(s,t)<δₙ} P(f_s − f_t)² → 0` for every `δₙ ↓ 0` (automatic when `ρ` is the `L₂(P)`
  semimetric, the book's choice);
* pointwise separability through a countable `T₀ ⊆ T`: every `f_t` is the pointwise limit of
  `f_{t_k}` with `t_k ∈ T₀` and `ρ(t_k, t) → 0` (in place of the book's "suitably measurable");
* the random entropy condition: for every `δₙ ↓ 0`,
  `∫₀^{δₙ} ψ₂⁻¹(D(ε, T, L₂(ℙₙ))) dε → 0` in outer probability, written through the vectors
  `(n^{-1/2} f_t(Xᵢ))ᵢ`, whose Euclidean distances are the `L₂(ℙₙ)` distances (library
  convention: packing numbers, `ψ₂⁻¹(m) = √(log(1 + m))`).
Then `𝔾ₙ f_t = n^{-1/2} ∑ᵢ (f_t(Xᵢ) − P f_t)` converges weakly in `ℓ^∞(T)` to a tight Borel law
with centered Gaussian marginals of covariance `P (f_s − P f_s)(f_t − P f_t)` and almost all
paths uniformly `ρ`-continuous: the class is `P`-Donsker.

**Proof**: Theorem 2.11.1 for separable processes
(`exists_weakConv_of_randomEntropy_of_separant`) with `Z_{ni}(x, t) = n^{-1/2} f_t(x)`; the
Lindeberg sum of the envelopes is `P F² 1{F > η√n} → 0`, the `L₂` sums equal `P(f_s − f_t)²`
and the covariances do not depend on `n`.

**Deviations**: a general `ρ` with the `L₂` condition in place of the `L₂(P)` semimetric;
pointwise separability in place of the book's measurability; library entropy convention. The
book's remark that the uniform entropy condition with a square-integrable envelope implies the
random entropy condition (so that the example generalizes Theorem 2.5.2) is not formalized
here. -/
theorem exists_weakConv_iid_of_randomEntropy [Nonempty T] (P : Measure 𝒳)
    [IsProbabilityMeasure P]
    (hT : TotallyBounded (univ : Set T)) {f : T → 𝒳 → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P) (hF : ∀ t y, |f t y| ≤ F y)
    {T₀ : Set T} (hT₀ : T₀.Countable)
    (hsep : ∀ t, ∃ u : ℕ → T, (∀ k, u k ∈ T₀) ∧ Tendsto (fun k => dist (u k) t) atTop (𝓝 0) ∧
      ∀ y, Tendsto (fun k => f (u k) y) atTop (𝓝 (f t y)))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ y, (f s y - f t y) ^ 2 ∂P)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x |
        ENNReal.ofReal η < coveringIntegral (psiExp 2)
          (range (pathVec (fun (_ : Fin n) y t => (√(n : ℝ))⁻¹ * f t y) x)) (δ n)})
        atTop (𝓝 0))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (√(n : ℝ))⁻¹ * ∑ i, (f t (x i) - ∫ y, f t y ∂P)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => ∫ y, (f (c j) y - ∫ y', f (c j) y' ∂P) *
              (f (c l) y - ∫ y', f (c l) y' ∂P) ∂P))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  set c : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ with hcdef
  have hc0 : ∀ n, 0 ≤ c n := fun n => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hcn : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * c n ^ 2 = 1 := fun n hn => by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hcdef, inv_pow, Real.sq_sqrt hn'.le, mul_inv_cancel₀ hn'.ne']
  have hZint : ∀ (n : ℕ) (t : T), ∫ y, c n * f t y ∂P = c n * ∫ y, f t y ∂P :=
    fun n t => integral_const_mul _ _
  refine exists_weakConv_of_randomEntropy_of_separant (T := T) (m := fun n => n)
    (𝒳 := fun _ => 𝒳) (P := fun _ _ => P) (Z := fun n _ y t => c n * f t y) (X := X)
    hT hT₀ (fun n => isPathSeparant_const_mul_of_pointwise hsep n (c n))
    (fun n i t => (hfm t).const_mul _) ?_ (fun n _ y => |c n * F y|)
    (fun n i => continuous_abs.measurable.comp (hFm.const_mul _))
    (fun n i => (hF2.const_mul (c n)).abs) ?_ ?_ ?_ hJ
    (K := fun s t => ∫ y, (f s y - ∫ y', f s y' ∂P) * (f t y - ∫ y', f t y' ∂P) ∂P) ?_
  · intro n x t
    rw [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hZint]
    ring
  · intro n i y t
    rw [abs_mul, abs_mul, abs_of_nonneg (hc0 n)]
    exact mul_le_mul_of_nonneg_left ((hF t y).trans (le_abs_self _)) (hc0 n)
  · intro ε hε
    refine (tendsto_natCast_mul_integral_indicator_inv_sqrt_mul hF2 hε).congr fun n => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hcdef]
    by_cases h : ε < |(√(n : ℝ))⁻¹ * F y|
    · rw [indicator_of_mem (show (√(n : ℝ))⁻¹ * F y ∈ {y : ℝ | ε < |y|} from h),
        indicator_of_mem (show |(√(n : ℝ))⁻¹ * F y| ∈ {x : ℝ | ε < x} from h), sq_abs]
    · rw [indicator_of_notMem (show (√(n : ℝ))⁻¹ * F y ∉ {y : ℝ | ε < |y|} from h),
        indicator_of_notMem (show |(√(n : ℝ))⁻¹ * F y| ∉ {x : ℝ | ε < x} from h)]
  · intro δ h1 h2 h3
    refine (hL2 δ h1 h2 h3).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine iSup_congr fun s => iSup_congr fun t => iSup_congr fun _ => ?_
    congr 1
    have hpt : ∀ y, (c n * f s y - c n * f t y) ^ 2 = c n ^ 2 * (f s y - f t y) ^ 2 :=
      fun y => by ring
    simp_rw [hpt, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, hcn n hn, one_mul]
  · intro s t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [hZint]
    have hpt : ∀ y, (c n * f s y - c n * ∫ y', f s y' ∂P) *
        (c n * f t y - c n * ∫ y', f t y' ∂P) =
        c n ^ 2 * ((f s y - ∫ y', f s y' ∂P) * (f t y - ∫ y', f t y' ∂P)) := fun y => by ring
    simp_rw [hpt, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, hcn n hn, one_mul]

/-- **Non-vacuity of `exists_weakConv_iid_of_randomEntropy`** (Example 2.11.3) on the uncountable
index set `T = [0, 1]` with `ρ(s, t) = |s − t|`: for a law `Q` on `ℝ` with `E y² < ∞`, the class
`f_t(y) = y t` with envelope `|y|` satisfies every hypothesis (the random entropy condition through
the Lipschitz bound `|f_s(y) − f_t(y)| ≤ |y| |s − t|`). Hence the empirical process
`𝔾ₙ f_t = t n^{-1/2} ∑ᵢ (xᵢ − E y)` converges weakly in `ℓ^∞([0, 1])` to a tight law with
centered Gaussian marginals of covariance `P (f_s − P f_s)(f_t − P f_t)`. The class is rank one,
so the example only shows that the hypotheses are jointly satisfiable, with a limit that is
non-degenerate when `Q` is not a point mass. -/
theorem exists_weakConv_iid_unitInterval_example (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ2 : MemLp (fun y : ℝ => y) 2 Q) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n x => unitLinearPath ((√(n : ℝ))⁻¹ * ∑ i, (x i - ∫ y, y ∂Q))) atTop ν ∧
      ∀ k (c : Fin k → Icc (0 : ℝ) 1) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν = ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun j l => ∫ y, (y * c j - ∫ y', y' * c j ∂Q) *
            (y * c l - ∫ y', y' * c l ∂Q) ∂Q)) := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  set a : ℝ := ∫ y, y ∂Q with ha
  set c : ℕ → ℝ := fun n => (√(n : ℝ))⁻¹ with hcdef
  set C : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q with hCdef
  have hQl : C ≠ ⊤ := hQ2.integrable_sq.lintegral_lt_top.ne
  have hT : TotallyBounded (univ : Set (Icc (0 : ℝ) 1)) :=
    totallyBounded_of_coveringIntegral_ne_top one_pos (coveringIntegral_Icc_ne_top 1)
  obtain ⟨D, hDc, hD⟩ := hT.isSeparable
  have hMm : ∀ (n : ℕ) (i : Fin n), Measurable fun y : ℝ => |c n * y| :=
    fun n i => continuous_abs.measurable.comp (measurable_id.const_mul _)
  have hM : ∀ (n : ℕ) (i : Fin n) (y : ℝ) (s t : Icc (0 : ℝ) 1),
      |c n * (y * s) - c n * (y * t)| ≤ |c n * y| * dist s t := fun n i y s t => by
    rw [← mul_assoc, ← mul_assoc]
    exact abs_mul_sub_mul_le_unit _ _ s t
  have hMC : ∀ᶠ n in atTop, ∑ i : Fin n, ∫⁻ y, ENNReal.ofReal (|c n * y| ^ 2) ∂Q ≤ C := by
    refine Eventually.of_forall fun n => ?_
    have hsq : ∀ y : ℝ, ENNReal.ofReal (|c n * y| ^ 2) =
        ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal (y ^ 2) := fun y => by
      rw [sq_abs, mul_pow, hcdef, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp_rw [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    calc (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) * C ≤ 1 * C := by
          gcongr
          exact natCast_mul_ofReal_inv_le_one n
      _ = C := one_mul _
  have hC' : C ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hQl
  have hMC' : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => Q)
      (fun x => ENNReal.ofReal (√(∑ i, |c n * x i| ^ 2))) ≤ C ^ (1 / 2 : ℝ) := by
    filter_upwards [hMC] with n hn
    exact (outerLIntegral_sqrt_sum_sq_le (fun _ : Fin n => Q) (hMm n)).trans
      (ENNReal.rpow_le_rpow hn (by norm_num))
  have hy2 : Integrable (fun y : ℝ => y ^ 2) Q := hQ2.integrable_sq
  refine Exists.imp (fun ν h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
    (exists_weakConv_iid_of_randomEntropy (T := Icc (0 : ℝ) 1) Q hT
    (f := fun t y => y * t) (fun t => measurable_id.mul_const _) (F := fun y => |y|)
    continuous_abs.measurable hQ2.abs ?_ hDc ?_ ?_
    (fun δ _ _ hδ0 η hη => tendsto_measure_coveringIntegral_range_of_lipschitz
      (T := Icc (0 : ℝ) 1) (P := fun (n : ℕ) (_ : Fin n) => Q)
      (Z := fun n _ y (t : Icc (0 : ℝ) 1) => c n * (y * t)) _ hM hC' hMC'
      one_pos (coveringIntegral_Icc_ne_top 1) hδ0 hη) ?_)
  · intro t y
    have ht : |(t : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  · intro t
    obtain ⟨u, huD, hut⟩ := mem_closure_iff_seq_limit.1 (hD (mem_univ t))
    refine ⟨u, huD, tendsto_iff_dist_tendsto_zero.1 hut, fun y => ?_⟩
    exact ((continuous_subtypeVal.tendsto t).comp hut).const_mul y
  · intro δ _ _ hδ0
    have hlim : Tendsto (fun n => C * ENNReal.ofReal ((δ n : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal ((δ n : ℝ) ^ 2)) atTop (𝓝 0) := by
        have := ((NNReal.continuous_coe.tendsto 0).comp hδ0).pow 2
        convert (ENNReal.continuous_ofReal.tendsto _).comp this using 2
        all_goals first | rfl | (rw [NNReal.coe_zero]; norm_num)
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hQl)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => zero_le) fun n => ?_
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
    have hpt : ∀ y : ℝ, (y * s - y * t) ^ 2 = ((s : ℝ) - t) ^ 2 * y ^ 2 := fun y => by ring
    simp_rw [hpt]
    rw [integral_const_mul, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    have hC : ENNReal.ofReal (∫ y, y ^ 2 ∂Q) = C := by
      rw [hCdef, ofReal_integral_eq_lintegral_ofReal hy2 (ae_of_all _ fun y => sq_nonneg y)]
    rw [hC]
    have h1 : |(s : ℝ) - t| ≤ δ n := by
      have := hst.le
      rwa [Subtype.dist_eq, Real.dist_eq] at this
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    calc ((s : ℝ) - t) ^ 2 = |(s : ℝ) - t| ^ 2 := (sq_abs _).symm
      _ ≤ (δ n : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  · intro n x t
    simp only [unitLinearPath_apply]
    rw [integral_mul_const, ← ha, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end IID

end EmpiricalProcess
