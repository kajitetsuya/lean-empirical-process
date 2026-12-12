/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.TailBoundsPowerV
import EmpiricalProcess.Bracketing.L2Defs

/-!
# Theorem 2.14.28 under the bracketing condition (2.14.26)

van der Vaart and Wellner (2023), §2.14.6, **Theorem 2.14.28** (printed p. 346) has two
alternative hypotheses on a pointwise separable class `F` of measurable functions
`f : 𝒳 → [0, 1]`: polynomial uniform covering numbers (2.14.25), or polynomial `L₂(P)`
bracketing numbers

  (2.14.26)  `N_[](ε, F, L₂(P)) ≤ (K/ε)^V` for every `0 < ε < K`,

and asserts, for every `t > 0`, `P(‖𝔾ₙ‖_F > t) ≤ ((D t ∨ √V)/√V)^V e^{−2t²}` with `D` depending on
`K` only. The book proves no form of the theorem under (2.14.26) (p. 350: its proof assumes
(2.14.25)); for the power `V` it refers to Talagrand (1994). This file treats (2.14.26).

## Main results

* `HasPolyBracketing`: condition (2.14.26), with the library's bracketing numbers (measurable,
  square-integrable endpoints, brackets of `L₂(P)` size `< ε`).
* `exists_measure_tail_gt_printed_polyBracketing`, `not_forall_tail_le_printed_polyBracketing`:
  **the printed Theorem 2.14.28 is false under (2.14.26) for small `t`**, by the same example as
  under (2.14.25): the fair coin, one indicator, `n = 1`.
* `TalagrandPolyBracketTailBound`: the power-`V` bound for `t ≥ √V` and `K ≥ 1` under
  (2.14.26), which is Talagrand (1994), Theorem 1.3 under its hypothesis (ii), as an explicit
  hypothesis.
* `exists_measure_lt_iSup_abs_empProc_le_corrected_bracketing`: **Theorem 2.14.28 under
  (2.14.26) in the corrected form, for every `t > 0`**, from `TalagrandPolyBracketTailBound`.
* `hasPolyBracketing_smulClass`: non-vacuity. The class `{c g : 0 ≤ c ≤ 1}` for a measurable
  `g : 𝒳 → [0, 1]` (infinite for `g ≠ 0`) satisfies (2.14.26) with `K = 4`, `V = 1`;
  `infinite_smulClass_indTrue` checks infiniteness for the indicator of `true` on `Bool`.

## Deviations from the book

* The power `V` is not proved: it enters as `TalagrandPolyBracketTailBound`, on `t ≥ √V` only.
  Talagrand's Theorem 1.3 claims (1.8) for all `M > 0`; as under (2.14.25) the claim fails for
  small `M` (the counterexample below satisfies his hypothesis (ii)). For sets his proofs give
  the bound for `M` beyond a multiple of `√v` depending on his `V` (Theorems 6.6 and 6.8) and
  cover smaller `M` by enlarging the constant (remark after Theorem 6.6), which works for
  `M ≥ c√v` with `c > 0` fixed, not as `M → 0` (his `v` is the book's `V`); the proof of
  Theorem 1.3 is sketched at the end of Section 7 as parallel to the case of sets. His
  hypothesis (ii) is stated "given `ε > 0`"; no nonempty class satisfies it for `ε` beyond his
  `V` (the book's `K`), and it is read for `0 < ε < K`, as in (2.14.26).
* The power `3V + δ`, which the book proves under (2.14.25) (in the library as
  `measure_lt_iSup_abs_empProc_le_polyCovering`), is not proved under (2.14.26) here.
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Condition (2.14.26) (p. 346): for every `0 < ε < K`, the `L₂(P)` bracketing number
`N_[](ε, F, L₂(P))` is at most `(K/ε)^V`. Brackets have measurable, square-integrable endpoints
and size `‖u − l‖_{P,2} < ε` (Definition 2.1.6, p. 132). -/
def HasPolyBracketing (P : Measure 𝒳) (F : Set (𝒳 → ℝ)) (K V : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < K →
    (l2BracketingNumber P (ENNReal.ofReal ε) F : ℝ≥0∞) ≤ ENNReal.ofReal ((K / ε) ^ V)

/-- The bracketing number of a class is at most the number of brackets of any cover. -/
private theorem l2BracketingNumber_le_of_cover {P : Measure 𝒳} {ε : ℝ≥0∞} {F : Set (𝒳 → ℝ)}
    {n : ℕ} (b : Fin n → (𝒳 → ℝ) × (𝒳 → ℝ))
    (hb : IsBracketCover (L2Admissible P) (l2BracketSize P) ε F b) :
    l2BracketingNumber P ε F ≤ n :=
  iInf₂_le n ⟨b, hb⟩

/-- A singleton class of a bounded measurable function has `L₂(P)` bracketing number at most `1`
at every `ε > 0`, for a finite measure `P`. -/
private theorem l2BracketingNumber_singleton_le_one_of_bound (P : Measure 𝒳) [IsFiniteMeasure P]
    {f : 𝒳 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {ε : ℝ≥0∞} (hε : 0 < ε) :
    l2BracketingNumber P ε ({f} : Set (𝒳 → ℝ)) ≤ 1 := by
  have hLp : MemLp f 2 P :=
    MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hC x)
  refine (l2BracketingNumber_le_of_cover (n := 1) (fun _ => (f, f)) ⟨fun _ => ?_, ?_⟩).trans
    (by simp)
  · refine ⟨⟨hf, hf, hLp, hLp⟩, le_rfl, ?_⟩
    simp [l2BracketSize, hε]
  · intro g hg
    rw [Set.mem_singleton_iff] at hg
    exact ⟨0, hg ▸ le_rfl, hg ▸ le_rfl⟩

/-- A singleton class of a bounded measurable function satisfies (2.14.26) for every `K` and
`V ≥ 0`, for a finite measure `P`. -/
theorem hasPolyBracketing_singleton (P : Measure 𝒳) [IsFiniteMeasure P] {f : 𝒳 → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {K V : ℝ} (hV : 0 ≤ V) :
    HasPolyBracketing P ({f} : Set (𝒳 → ℝ)) K V := by
  intro ε hε hεK
  have h1 : (1 : ℝ) ≤ (K / ε) ^ V :=
    Real.one_le_rpow (by rw [le_div_iff₀ hε]; linarith) hV
  calc (l2BracketingNumber P (ENNReal.ofReal ε) ({f} : Set (𝒳 → ℝ)) : ℝ≥0∞)
      ≤ ((1 : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.2
          (l2BracketingNumber_singleton_le_one_of_bound P hf hC (by simpa using hε))
    _ = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal ((K / ε) ^ V) := ENNReal.ofReal_le_ofReal h1

/-! ### The printed Theorem 2.14.28 fails under (2.14.26) for small `t` -/

/-- The indicator of `true` on `Bool`. -/
private noncomputable def indTrueB : Bool → ℝ := fun b => if b then 1 else 0

private theorem indTrueB_mem (b : Bool) : indTrueB b = 0 ∨ indTrueB b = 1 := by
  cases b <;> simp [indTrueB]

private theorem integral_indTrueB : ∫ b, indTrueB b ∂KleinRio.fairCoin = 1 / 2 := by
  rw [KleinRio.integral_fairCoin]; simp [indTrueB]

private theorem isPointwiseSeparable_singletonB (P : Measure 𝒳) (f : 𝒳 → ℝ) :
    IsPointwiseSeparable P {f} {f} :=
  isPointwiseSeparable_of_forall subset_rfl (Set.countable_singleton f)
    fun g hg => ⟨fun _ => g, fun _ => hg, by simp, fun _ => tendsto_const_nhds⟩

/-- **The printed Theorem 2.14.28 (p. 346) is false under (2.14.26) for small `t`.** For every
`K`, `V > 0` and every constant `D`, the fair coin on `Bool` and the single indicator `1{true}`
satisfy every hypothesis of the theorem with (2.14.26) (pointwise separable, measurable,
`[0, 1]`-valued, polynomial `L₂(P)` bracketing numbers), but for `n = 1` and some `t > 0`,
`((D t ∨ √V)/√V)^V e^{−2t²} < P(‖𝔾ₙ‖_F > t) = 1`. -/
theorem exists_measure_tail_gt_printed_polyBracketing (K : ℝ) {V : ℝ} (hV : 0 < V) (D : ℝ) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (f : Bool → ℝ) (t : ℝ),
      IsPointwiseSeparable P {f} {f} ∧ Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      HasPolyBracketing P ({f} : Set (Bool → ℝ)) K V ∧ 0 < t ∧
      ENNReal.ofReal ((max (D * t) (√V) / √V) ^ V * exp (-(2 * t ^ 2))) <
        (Measure.pi fun _ : Fin 1 => P)
          {y | t < ⨆ g : ({f} : Set (Bool → ℝ)), |empProc P (g : Bool → ℝ) y|} := by
  have hsV : 0 < √V := Real.sqrt_pos.2 hV
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), D * t < √V ∧ t < 1 / 2 := by
    refine (Filter.Eventually.and ?_ ?_).filter_mono nhdsWithin_le_nhds
    · have : Tendsto (fun t : ℝ => D * t) (𝓝 0) (𝓝 (D * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds hsV)
    · exact gt_mem_nhds (by norm_num)
  obtain ⟨t, ⟨hDt, ht2⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨KleinRio.fairCoin, inferInstance, indTrueB, t, isPointwiseSeparable_singletonB _ _,
    Measurable.of_discrete, fun b => by cases b <;> simp [indTrueB],
    hasPolyBracketing_singleton _ Measurable.of_discrete (C := 1)
      (fun b => by cases b <;> simp [indTrueB]) hV.le, ht0, ?_⟩
  rw [measure_lt_iSup_abs_empProc_singleton_eq_one _ indTrueB_mem integral_indTrueB ht2,
    max_eq_right hDt.le, div_self hsV.ne', Real.one_rpow, one_mul, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.exp_lt_one_iff.2 ?_)
  have : 0 < t ^ 2 := pow_pos (Set.mem_Ioi.1 ht0) 2
  linarith

universe u

/-- The printed statement of **Theorem 2.14.28** (p. 346) under (2.14.26) for a given `K`: some
constant `D` works for every `V ≥ 1`, every pointwise separable class of measurable
`[0, 1]`-valued functions satisfying (2.14.26), every `n ≥ 1` and every `t > 0`. It is false
(`not_forall_tail_le_printed_polyBracketing`). -/
def PrintedPolyBracketTailBound (K : ℝ) : Prop :=
  ∃ D : ℝ, ∀ V : ℝ, 1 ≤ V → ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
    (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    HasPolyBracketing P F K V → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
    (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal ((max (D * t) (√V) / √V) ^ V * exp (-(2 * t ^ 2)))

/-- **The printed Theorem 2.14.28 under (2.14.26) is false** for every `K` (already on `Bool`,
with `V = 1`, `n = 1` and a single indicator). -/
theorem not_forall_tail_le_printed_polyBracketing (K : ℝ) :
    ¬ PrintedPolyBracketTailBound.{0} K := by
  rintro ⟨D, hD⟩
  obtain ⟨P, hP, f, t, hsep, hfm, hf01, hbr, ht, hlt⟩ :=
    exists_measure_tail_gt_printed_polyBracketing K one_pos D
  have := hD 1 le_rfl P {f} {f} hsep (by simpa using hfm) (by simpa using hf01) hbr 1
    one_pos t ht
  exact (lt_irrefl _ (hlt.trans_le this))

/-! ### The corrected form from Talagrand (1994) -/

/-- **Theorem 2.14.28 with the power `V` under (2.14.26)** (p. 346) for `t ≥ √V`: the result
the book attributes to Talagrand (1994), *Sharper bounds for Gaussian and empirical processes*,
Ann. Probab. 22, 28–76, Theorem 1.3 under hypothesis (ii), display (1.8), pp. 31–32: for a
countable class of measurable `f` with `0 ≤ f ≤ 1` and `V, v ≥ 1` such that, given `ε > 0`, the
class is covered by at most `(V/ε)^v` brackets `[f₁, f₂] = {f : f₁ ≤ f ≤ f₂}` with
`E(f₂ − f₁)² ≤ ε²`, `P(‖∑ᵢ (f(Xᵢ) − Pf)‖_F ≥ M√n) ≤ (K(V) M/√v)^v e^{−2M²}` with `K(V)` depending
on `V` only (his `V, v, M` are the book's `K, V, t`). The claim fails for small `M` (module
docstring), so the hypothesis is stated for `t ≥ √V`; it is used only as an explicit
hypothesis. For `K ≥ 1` there is `D > 0` such that for every `V ≥ 1`, every pointwise separable
class `F` of measurable functions `f : 𝒳 → [0, 1]` satisfying (2.14.26), every `n ≥ 1` and every
`t ≥ √V`, `P(‖𝔾ₙ‖_F > t) ≤ (D t/√V)^V e^{−2t²}`. Brackets of size `< ε` with measurable,
square-integrable endpoints satisfy Talagrand's `E(f₂ − f₁)² ≤ ε²`, so the class condition is at
least as strong as his on `0 < ε < K`. Talagrand assumes the class countable; a pointwise
separable `F` has, for almost every sample, the same supremum as its countable subclass `G`,
which inherits (2.14.26). The guard `K ≥ 1` is as in the book (p. 346); for `K ≤ 0` (2.14.26)
is vacuous. -/
def TalagrandPolyBracketTailBound (K : ℝ) : Prop :=
  1 ≤ K → ∃ D : ℝ, 0 < D ∧ ∀ V : ℝ, 1 ≤ V → ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
    (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    HasPolyBracketing P F K V → ∀ n : ℕ, 0 < n → ∀ t : ℝ, √V ≤ t →
    (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
      ENNReal.ofReal ((D * t / √V) ^ V * exp (-(2 * t ^ 2)))

/-- **Theorem 2.14.28 under (2.14.26)** (p. 346) **in the corrected form, for every `t > 0`**:
given the power-`V` bound of Talagrand (1994) on `t ≥ √V` (`TalagrandPolyBracketTailBound K`)
and `K ≥ 1` (as in the book), there is `D > 0`, depending on `K` only (through the constant of
the hypothesis), such that for every `V ≥ 1`, every pointwise separable class `F` of measurable
`f : 𝒳 → [0, 1]` satisfying (2.14.26), every `n ≥ 1` and every `t > 0`,
`P(‖𝔾ₙ‖_F > t) ≤ (D (t ∨ √V)/√V)^V e^{−2t²}`.

Deviation from the book: the printed factor is `(D t ∨ √V)/√V`, which makes the statement false
for small `t` (`not_forall_tail_le_printed_polyBracketing`); the two factors agree for `t ≥ √V`
and `D ≥ 1` (`polyTailBound_corrected_eq_printed`). The power `V` is not proved: it is the
hypothesis. -/
theorem exists_measure_lt_iSup_abs_empProc_le_corrected_bracketing {K : ℝ} (hK : 1 ≤ K)
    (hT : TalagrandPolyBracketTailBound.{u} K) :
    ∃ D : ℝ, 0 < D ∧ ∀ V : ℝ, 1 ≤ V → ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] (P : Measure 𝒳)
      [IsProbabilityMeasure P] (F G : Set (𝒳 → ℝ)), IsPointwiseSeparable P F G →
      (∀ f ∈ F, Measurable f) → (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      HasPolyBracketing P F K V → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P) {y | t < ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|} ≤
        ENNReal.ofReal ((D * max t (√V) / √V) ^ V * exp (-(2 * t ^ 2))) := by
  obtain ⟨D₀, hD₀, hT⟩ := hT hK
  refine ⟨max D₀ (exp 2), lt_max_of_lt_left hD₀, ?_⟩
  intro V hV 𝒳 _ P _ F G hsep hFm hF01 hbr n hn t ht
  have hV0 : 0 < V := one_pos.trans_le hV
  have hsV : 0 < √V := Real.sqrt_pos.2 hV0
  rcases le_or_gt (√V) t with htV | htV
  · refine (hT V hV P F G hsep hFm hF01 hbr n hn t htV).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    all_goals exact le_max_left _ _
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_polyTailBound_corrected (le_max_right _ _) hV0 ?_)
    have := Real.sq_sqrt hV0.le
    nlinarith

/-! ### Non-vacuity: an infinite class with `K = 4`, `V = 1` -/

/-- **Non-vacuity of (2.14.26)**: for a probability measure `P` and a measurable
`g : 𝒳 → [0, 1]`, the class `{c g : 0 ≤ c ≤ 1}` (infinite for `g ≠ 0`) satisfies (2.14.26) with
`K = 4`, `V = 1`. For `ε ≤ 1` the brackets are `[i (ε/2) g, (i + 1)(ε/2) g]`, `i ≤ ⌈2/ε⌉`; for
`ε > 1` the single bracket `[0, g]` suffices. -/
theorem hasPolyBracketing_smulClass (P : Measure 𝒳) [IsProbabilityMeasure P] {g : 𝒳 → ℝ}
    (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    HasPolyBracketing P (smulClass g) 4 1 := by
  intro ε hε hε4
  -- size of a bracket `[a g, b g]` with `0 ≤ b − a`
  have hsize : ∀ a b : ℝ, 0 ≤ b - a → l2BracketSize P (a • g) (b • g) ≤ ENNReal.ofReal (b - a) := by
    intro a b hab
    refine (eLpNorm_le_of_ae_bound (C := b - a)
      ((hgm.const_smul b).sub (hgm.const_smul a)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, ← sub_mul, abs_mul, abs_of_nonneg hab]
      exact mul_le_of_le_one_right hab (by rw [abs_of_nonneg (hg x).1]; exact (hg x).2)
    · simp
  have hadm : ∀ a b : ℝ, L2Admissible P (a • g) (b • g) := by
    intro a b
    have hLp : ∀ c : ℝ, MemLp (c • g) 2 P := fun c =>
      MemLp.of_bound (hgm.const_smul c).aestronglyMeasurable |c| (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg c)
          (by rw [abs_of_nonneg (hg x).1]; exact (hg x).2))
    exact ⟨hgm.const_smul a, hgm.const_smul b, hLp a, hLp b⟩
  have hmono : ∀ a b : ℝ, a ≤ b → a • g ≤ b • g := fun a b hab x => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hab (hg x).1
  -- a cover with `M` brackets gives the bound once `M ≤ 4/ε`
  have hfin : ∀ M : ℕ, (M : ℝ) ≤ 4 / ε → l2BracketingNumber P (ENNReal.ofReal ε) (smulClass g)
      ≤ M → (l2BracketingNumber P (ENNReal.ofReal ε) (smulClass g) : ℝ≥0∞) ≤
        ENNReal.ofReal ((4 / ε) ^ (1 : ℝ)) := by
    intro M hM hle
    calc (l2BracketingNumber P (ENNReal.ofReal ε) (smulClass g) : ℝ≥0∞)
        ≤ ((M : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 hle
      _ = ENNReal.ofReal (M : ℝ) := by rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
      _ ≤ ENNReal.ofReal ((4 / ε) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; exact ENNReal.ofReal_le_ofReal hM
  rcases le_or_gt ε 1 with h1 | h1
  · -- `ε ≤ 1`: brackets of coefficient width `s = ε/2`
    set s := ε / 2 with hs
    have hs0 : 0 < s := by positivity
    set M := ⌈1 / s⌉₊ + 1 with hM
    refine hfin M ?_ (l2BracketingNumber_le_of_cover (n := M)
      (fun i => ((((i : ℕ) : ℝ) * s) • g, ((((i : ℕ) : ℝ) + 1) * s) • g)) ⟨fun i => ?_, ?_⟩)
    · have hc : (⌈1 / s⌉₊ : ℝ) < 1 / s + 1 := Nat.ceil_lt_add_one (by positivity)
      have : 1 / s = 2 / ε := by rw [hs]; field_simp
      rw [hM]; push_cast
      have h2 : 2 / ε + 2 ≤ 4 / ε := by
        rw [div_add' _ _ _ hε.ne', div_le_div_iff_of_pos_right hε]; linarith
      linarith
    · refine ⟨hadm _ _, hmono _ _ (by nlinarith), (hsize _ _ (by nlinarith)).trans_lt ?_⟩
      rw [ENNReal.ofReal_lt_ofReal_iff hε]
      linarith
    · rintro _ ⟨c, hc, rfl⟩
      have hcs : 0 ≤ c / s := div_nonneg hc.1 hs0.le
      have hi : ⌊c / s⌋₊ < M := by
        rw [hM, Nat.lt_succ_iff]
        exact Nat.floor_le_ceil _ |>.trans (Nat.ceil_mono (div_le_div_of_nonneg_right hc.2
          hs0.le))
      refine ⟨⟨⌊c / s⌋₊, hi⟩, hmono _ _ ?_, hmono _ _ ?_⟩
      · have := Nat.floor_le hcs
        simp only
        rwa [le_div_iff₀ hs0] at this
      · have := Nat.lt_floor_add_one (c / s)
        simp only
        rw [div_lt_iff₀ hs0] at this
        linarith
  · -- `ε > 1`: the single bracket `[0, g]`
    refine hfin 1 ?_ (l2BracketingNumber_le_of_cover (n := 1)
      (fun _ => ((0 : ℝ) • g, (1 : ℝ) • g)) ⟨fun _ => ?_, ?_⟩)
    · rw [Nat.cast_one, le_div_iff₀ hε]; linarith
    · refine ⟨hadm _ _, hmono _ _ zero_le_one, (hsize _ _ (by norm_num)).trans_lt ?_⟩
      rw [ENNReal.ofReal_lt_ofReal_iff hε]
      linarith
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨0, hmono _ _ hc.1, hmono _ _ hc.2⟩

/-- **Non-vacuity of `exists_measure_lt_iSup_abs_empProc_le_corrected_bracketing`**: apart from
the cited hypothesis, its hypotheses hold with `K = 4`, `V = 1`: for a probability measure `P` and a
measurable `g : 𝒳 → [0, 1]`, the class `{c g : 0 ≤ c ≤ 1}` is pointwise separable, measurable,
`[0, 1]`-valued and satisfies (2.14.26). The class is infinite for `g ≠ 0`
(`infinite_smulClass_indTrue` for a concrete `g`). Its supremum `‖𝔾ₙ‖ = |𝔾ₙ g|` is
nondegenerate whenever `g` is not `P`-a.s. constant. -/
example (P : Measure 𝒳) [IsProbabilityMeasure P] {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    IsPointwiseSeparable P (smulClass g) (smulClassRat g) ∧
      (∀ f ∈ smulClass g, Measurable f) ∧ (∀ f ∈ smulClass g, ∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      HasPolyBracketing P (smulClass g) 4 1 := by
  refine ⟨isPointwiseSeparable_smulClass P hgm hg, ?_, ?_, hasPolyBracketing_smulClass P hgm hg⟩
  · rintro _ ⟨c, -, rfl⟩
    exact hgm.const_smul c
  · rintro _ ⟨c, hc, rfl⟩ x
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc.1 (hg x).1, by nlinarith [hc.1, hc.2, (hg x).1, (hg x).2]⟩

/-- **A concrete infinite instance.** For the indicator `g = 1{true}` on `Bool` (non-constant
under the fair coin), the class `{c g : 0 ≤ c ≤ 1}` is infinite, and it satisfies every
non-cited hypothesis of `exists_measure_lt_iSup_abs_empProc_le_corrected_bracketing` under the
fair coin, with `K = 4`, `V = 1`. -/
theorem infinite_smulClass_indTrue :
    (smulClass indTrueB).Infinite ∧
      IsPointwiseSeparable KleinRio.fairCoin (smulClass indTrueB) (smulClassRat indTrueB) ∧
      (∀ f ∈ smulClass indTrueB, Measurable f) ∧
      (∀ f ∈ smulClass indTrueB, ∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      HasPolyBracketing KleinRio.fairCoin (smulClass indTrueB) 4 1 := by
  have hg : ∀ x, 0 ≤ indTrueB x ∧ indTrueB x ≤ 1 := fun b => by cases b <;> simp [indTrueB]
  have hgm : Measurable indTrueB := Measurable.of_discrete
  refine ⟨?_, isPointwiseSeparable_smulClass _ hgm hg, ?_, ?_,
    hasPolyBracketing_smulClass _ hgm hg⟩
  · refine (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image fun c _ c' _ h => ?_
    have := congrFun h true
    simpa [indTrueB] using this
  · rintro _ ⟨c, -, rfl⟩
    exact hgm.const_smul c
  · rintro _ ⟨c, hc, rfl⟩ x
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc.1 (hg x).1, by nlinarith [hc.1, hc.2, (hg x).1, (hg x).2]⟩

end EmpiricalProcess.SamplingWithoutReplacement
