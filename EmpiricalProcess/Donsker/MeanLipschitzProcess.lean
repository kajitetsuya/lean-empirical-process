/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Weak.Portmanteau
import Mathlib.NumberTheory.Transcendental.Liouville.Measure
import Mathlib.NumberTheory.Transcendental.Liouville.Residual
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Example 2.11.14 fails without separability

van der Vaart and Wellner (2023), §2.11.2, **Example 2.11.14** (p. 304) states: if
`Z, Z₁, Z₂, …` are i.i.d. stochastic processes indexed by `[0, 1]` with `‖Z‖_∞ ≤ 1` and
`E|Z(f) − Z(g)| ≤ K|f − g|`, then `n^{-1/2} ∑ᵢ (Zᵢ − E Zᵢ)` converges in distribution in
`ℓ^∞[0, 1]` to a tight Gaussian process. The proof asserts that "the process is separable, with
any dense subset of `[0, 1]` as the separant, because it is continuous in probability". This is
not so: continuity in probability gives a separable *version*, not separability of `Z` itself, and
the conclusion fails for a non-separable `Z`.

## Counterexample

Let `L ⊆ ℝ` be the set of Liouville numbers: a dense `G_δ` (residual) set of Lebesgue measure
zero. For an observation `y ∼ P` with `P ≪ λ`, put `Z(f)(y) = 1{f − y ∈ L}` (`liouvilleShift`).
Then
* `|Z| ≤ 1`, and `(f, y) ↦ Z(f)(y)` is jointly Borel (`L` is a `G_δ`;
  `measurable_liouvilleShift_uncurry`), so each `Z(f)` is measurable;
* `Z(f) = 0` almost surely for every `f`, so `E|Z(f) − Z(g)| = 0 ≤ K|f − g|` for every `K ≥ 0`
  (`integral_abs_liouvilleShift_sub`); in particular `E Zᵢ = 0`, and every finite-dimensional
  marginal of `𝔾ₙ` is `0`;
* for every sample `y₁, …, yₙ` the translates `L + yᵢ` have a common point `f ∈ (0, 1)` (a finite
  intersection of residual sets is residual, hence dense: Baire), so
  `sup_f 𝔾ₙ Z(f) = √n`: some `f` attains `√n` (`exists_empProc_liouvilleShift_eq_sqrt`) and
  `𝔾ₙ Z(f) ≤ √n` for all `f` (`empProc_liouvilleShift_le_sqrt`);
* hence `{Z(f) : f ∈ [0, 1]}` is not `P`-Donsker (`not_isDonsker_liouvilleShift`): a weak limit
  `ν` would satisfy `ν{‖z‖ ≥ M} ≥ limsup P*(‖𝔾ₙ‖ ≥ M) = 1` for every `M` (portmanteau).

So the example needs an additional hypothesis, for instance that `Z` be separable with a
countable separant, which is what the book's argument through Theorem 2.11.11 uses. That
repaired form is `isDonsker_of_meanLipschitz_separable`
(`EmpiricalProcess.Donsker.MeanLipschitzSeparable`).

## Modelling

As in the book's i.i.d. specialization of §2.11 (p. 303), the process is a function `Z(f)(y)` of
an observation `y ∼ P`, and the central limit theorem in `ℓ^∞` is `IsDonsker P` for the class
`{y ↦ Z(f)(y) : f ∈ [0, 1]}` (the map `f ↦ Z(f)` does not change the supremum norm).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology

/-- `Z(f)(y) = 1{f − y ∈ L}` with `L` the set of Liouville numbers: a bounded process indexed by
`f ∈ ℝ`, mean-Lipschitz (in fact `Z(f) = 0` a.s. for every `f`) under any law `P ≪ λ`, whose
paths are not separable. -/
noncomputable def liouvilleShift (f y : ℝ) : ℝ :=
  {x : ℝ | Liouville x}.indicator 1 (f - y)

theorem measurableSet_setOf_liouville : MeasurableSet {x : ℝ | Liouville x} :=
  IsGδ.setOfPred_liouville.measurableSet

theorem measurable_liouvilleShift (f : ℝ) : Measurable (liouvilleShift f) :=
  (measurable_one.indicator measurableSet_setOf_liouville).comp (measurable_const.sub measurable_id)

/-- `(f, y) ↦ 1{f − y ∈ L}` is jointly Borel measurable. -/
theorem measurable_liouvilleShift_uncurry :
    Measurable fun p : ℝ × ℝ => liouvilleShift p.1 p.2 :=
  (measurable_one.indicator measurableSet_setOf_liouville).comp (measurable_fst.sub measurable_snd)

theorem abs_liouvilleShift_le (f y : ℝ) : |liouvilleShift f y| ≤ 1 := by
  unfold liouvilleShift
  by_cases h : f - y ∈ {x : ℝ | Liouville x} <;> simp [h]

/-- `Z(f) = 0` almost surely, for every `f`, under any law `P ≪ λ`. -/
theorem liouvilleShift_ae_eq_zero {P : Measure ℝ} (hP : P ≪ volume) (f : ℝ) :
    liouvilleShift f =ᵐ[P] 0 := by
  refine hP.ae_le ?_
  have h0 : volume {y : ℝ | f - y ∈ {x : ℝ | Liouville x}} = 0 := by
    have := (Measure.measurePreserving_sub_left volume f).measure_preimage
      measurableSet_setOf_liouville.nullMeasurableSet
    rw [show (fun y : ℝ => f - y) ⁻¹' {x : ℝ | Liouville x} =
      {y : ℝ | f - y ∈ {x : ℝ | Liouville x}} from rfl] at this
    rw [this, volume_setOfPred_liouville]
  refine measure_mono_null (fun y hy => ?_) h0
  by_contra hmem
  exact hy (Set.indicator_of_notMem (show f - y ∉ {x : ℝ | Liouville x} from hmem) _)

/-- **The mean-Lipschitz condition of Example 2.11.14 holds**: `E|Z(f) − Z(g)| = 0` for all
`f, g`, under any law `P ≪ λ`. -/
theorem integral_abs_liouvilleShift_sub {P : Measure ℝ} (hP : P ≪ volume) (f g : ℝ) :
    ∫ y, |liouvilleShift f y - liouvilleShift g y| ∂P = 0 := by
  have h : (fun y => |liouvilleShift f y - liouvilleShift g y|) =ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [liouvilleShift_ae_eq_zero hP f, liouvilleShift_ae_eq_zero hP g] with y hf hg
    simp [hf, hg]
  rw [integral_congr_ae h]
  simp

/-- **Finitely many translates of the Liouville numbers meet in `(0, 1)`**: for every
`y₁, …, yₙ` there is `f ∈ (0, 1)` with `f − yᵢ` Liouville for all `i` (a finite intersection of
residual sets is residual, hence dense). -/
theorem exists_forall_liouvilleShift_eq_one {n : ℕ} (y : Fin n → ℝ) :
    ∃ f ∈ Ioo (0 : ℝ) 1, ∀ i, liouvilleShift f (y i) = 1 := by
  have hres : ∀ i, (fun f : ℝ => f - y i) ⁻¹' {x : ℝ | Liouville x} ∈ residual ℝ := fun i =>
    tendsto_residual_of_isOpenMap (Homeomorph.subRight (y i)).continuous
      (Homeomorph.subRight (y i)).isOpenMap eventually_residual_liouville
  have hall : (⋂ i, (fun f : ℝ => f - y i) ⁻¹' {x : ℝ | Liouville x}) ∈ residual ℝ :=
    iInter_mem.2 hres
  obtain ⟨f, hfo, hf⟩ := (dense_of_mem_residual hall).inter_open_nonempty (Ioo (0 : ℝ) 1)
    isOpen_Ioo (nonempty_Ioo.2 one_pos)
  refine ⟨f, hfo, fun i => ?_⟩
  have := mem_iInter.1 hf i
  simp only [mem_preimage] at this
  simp [liouvilleShift, Set.indicator_of_mem this]

/-- **The supremum of the empirical process is `√n` at every sample**: under any law `P ≪ λ`,
for every `y₁, …, yₙ` some `f ∈ (0, 1)` has `𝔾ₙ Z(f) = √n`. -/
theorem exists_empProc_liouvilleShift_eq_sqrt {P : Measure ℝ} (hP : P ≪ volume) {n : ℕ}
    (y : Fin n → ℝ) : ∃ f ∈ Ioo (0 : ℝ) 1, empProc P (liouvilleShift f) y = √n := by
  obtain ⟨f, hf, hy⟩ := exists_forall_liouvilleShift_eq_one y
  refine ⟨f, hf, ?_⟩
  have h0 : ∫ z, liouvilleShift f z ∂P = 0 := by
    rw [integral_congr_ae (liouvilleShift_ae_eq_zero hP f)]
    simp
  rw [empProc, h0]
  simp only [hy, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- The trivial upper bound `𝔾ₙ Z(f) ≤ √n`, for every `f` and every sample, under `P ≪ λ`. -/
theorem empProc_liouvilleShift_le_sqrt {P : Measure ℝ} (hP : P ≪ volume) (f : ℝ) {n : ℕ}
    (y : Fin n → ℝ) : empProc P (liouvilleShift f) y ≤ √n := by
  have h0 : ∫ z, liouvilleShift f z ∂P = 0 := by
    rw [integral_congr_ae (liouvilleShift_ae_eq_zero hP f)]
    simp
  rw [empProc, h0]
  simp only [sub_zero]
  have hsum : ∑ i, liouvilleShift f (y i) ≤ n := by
    calc ∑ i, liouvilleShift f (y i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_liouvilleShift_le f (y i))
      _ = n := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  calc (√(n : ℝ))⁻¹ * ∑ i, liouvilleShift f (y i) ≤ (√(n : ℝ))⁻¹ * n :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hs.le)
    _ = √n := by
        rw [inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- **Example 2.11.14 fails without separability**: under any law `P ≪ λ`, the class
`{y ↦ 1{f − y ∈ L} : f ∈ [0, 1]}` (`L` the Liouville numbers) satisfies the hypotheses of
Example 2.11.14 (`abs_liouvilleShift_le`, `integral_abs_liouvilleShift_sub`, with every
`K ≥ 0`) but is not `P`-Donsker: `‖𝔾ₙ‖ = √n` at every sample
(`exists_empProc_liouvilleShift_eq_sqrt`), which contradicts the portmanteau theorem for any
Borel probability limit. -/
theorem not_isDonsker_liouvilleShift (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : P ≪ volume) :
    ¬ IsDonsker P (range fun f : Icc (0 : ℝ) 1 => liouvilleShift f) := by
  rintro ⟨hB, ν, hν, -, hw⟩
  let 𝓕 := range fun f : Icc (0 : ℝ) 1 => liouvilleShift f
  let F : ℕ → Set (LInf 𝓕) := fun M => {z | (M : ℝ) ≤ ‖z‖}
  have hFc : ∀ M, IsClosed (F M) := fun M => isClosed_le continuous_const continuous_norm
  -- every sample lies in `F M` for `n ≥ M²`
  have hev : ∀ M : ℕ, ∀ᶠ n in atTop, canonLaw P
      {ω | empProcLInfOf P hB (fun i : Fin n => canonSample i ω) ∈ F M} = 1 := by
    intro M
    filter_upwards [eventually_ge_atTop (M ^ 2)] with n hn
    have huniv : {ω | empProcLInfOf P hB (fun i : Fin n => canonSample i ω) ∈ F M} = univ := by
      refine eq_univ_of_forall fun ω => ?_
      obtain ⟨f, hf, hfeq⟩ := exists_empProc_liouvilleShift_eq_sqrt hP
        (fun i : Fin n => canonSample i ω)
      let g : 𝓕 := ⟨liouvilleShift f, ⟨f, Ioo_subset_Icc_self hf⟩, rfl⟩
      have h1 : |empProcLInfOf P hB (fun i : Fin n => canonSample i ω) g| ≤
          ‖empProcLInfOf P hB (fun i : Fin n => canonSample i ω)‖ := by
        rw [← Real.norm_eq_abs]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ g
      rw [empProcLInfOf_apply] at h1
      change empProc P (liouvilleShift f) _ = _ at hfeq
      rw [hfeq, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      have h2 : (M : ℝ) ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact_mod_cast hn
      exact h2.trans h1
    rw [huniv, measure_univ]
  have hge : ∀ M : ℕ, 1 ≤ ν (F M) := by
    intro M
    have hlim := hw.limsup_measure_le_of_isClosed (hFc M)
    rwa [limsup_congr (hev M), limsup_const] at hlim
  -- but `ν (F M) → ν (⋂ F M) = 0`
  have hanti : Antitone F := fun M N hMN z hz =>
    show (M : ℝ) ≤ ‖z‖ from le_trans (Nat.cast_le.2 hMN) hz
  have hempty : (⋂ M, F M) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ‖z‖
    exact absurd (mem_iInter.1 hz M) (not_le.2 hM)
  have htend := tendsto_measure_iInter_atTop (μ := ν)
    (fun M => (hFc M).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  rw [hempty, measure_empty] at htend
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  exact absurd (hge M) (not_le.2 hM)

/-- The hypotheses of `not_isDonsker_liouvilleShift` hold for the uniform law on `[0, 1]`. -/
theorem not_isDonsker_liouvilleShift_uniform :
    ∃ (_ : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))),
      ¬ IsDonsker (volume.restrict (Icc (0 : ℝ) 1))
        (range fun f : Icc (0 : ℝ) 1 => liouvilleShift f) := by
  have h : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  exact ⟨h, not_isDonsker_liouvilleShift _ Measure.restrict_le_self.absolutelyContinuous⟩

end EmpiricalProcess
