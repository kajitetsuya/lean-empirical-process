/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.VCHullDonsker
import EmpiricalProcess.Statistics.RandomEmpiricalSurvivalMulti
import EmpiricalProcess.Donsker.Permanence
import EmpiricalProcess.Weak.LpSemimetric
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Bracketing.Mgf
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Multivariate survival functions and the multivariate Donsker theorem

van der Vaart and Wellner (2023), Example 2.10.4 (p. 282) for the survival functions of measures
on `ℝ^ι` (every finite `ι`), and the multivariate Donsker theorem for the empirical
distribution function with continuous limit paths, used in §3.13.4.2 (p. 581).

## Setting

For a finite index set `ι`, `ℝ^ι = ι → ℝ` carries the coordinatewise order. The survival
function of a finite measure `ν` on `ℝ^ι` is `x ↦ ν{y : x ≤ y} = ν[x, ∞)`; `survivalClass ι` is
the class of these for `ν(ℝ^ι) ≤ 1`, and `orthantClass ι ⊆ survivalClass ι` is the class of
the orthant indicators `x ↦ 1{x ≤ z}` (survival functions of point masses). The empirical
process is `𝔾ₙ f = n^{-1/2} ∑ᵢ (f(Xᵢ) − Pf)` on the canonical i.i.d. space.

## Main results

* `exists_tendsto_sconv_of_mem_survivalClass`: every survival function is the pointwise limit of
  finite convex combinations of orthant indicators, by rounding the measure up to the grid
  `(m + 1)⁻¹ ℤ^ι ∩ [−m, m]^ι` (`measureReal_preimage_orthantGrid_mem_sconv`).
* `isPointwiseSeparable_survivalClass`: with the countable subclass of grid measures with
  rational masses, approximating at every point and in `L₂(P)`.
* `isDonskerL2_survivalClass`, `isDonsker_survivalClass`: the survival functions form a
  universal Donsker class (a survival-function variant of Example 2.10.4, every dimension);
  `isDonskerL2_orthantClass`: the multivariate Donsker theorem for the orthant indicators.
* `incMoment_le_integral_sq`: for a Donsker limit `ν` in `ℓ^∞(𝓕)`,
  `∫ |z(s) − z(t)|² dν(z) ≤ P(s − t)²`.
* `exists_weakConv_orthant_continuous`: **the multivariate Donsker theorem with continuous
  limit paths**: if the coordinate marginals of `P` have no atoms, `𝔾ₙ` on the orthants
  converges weakly to a tight `ν` whose paths `y ↦ z(1{· ≤ y})` are almost surely continuous on
  `ℝ^ι`, and `𝔾ₙ` is asymptotically concentrated on compacta of continuous paths.

## Deviations from the book

* Example 2.10.4 is stated for the distribution functions `x ↦ μ(−∞, x]` of signed measures of
  total variation at most one. Proved here: the survival functions `x ↦ ν[x, ∞)` of positive
  measures of mass at most one, the class needed for Kendall's process. The book's class is the
  image under the reflection `x ↦ −x` of differences of two such survival functions; that
  transfer is in `EmpiricalProcess.Statistics.SignedDistributionDonsker`
  (`isDonsker_signedDistributionClass`).
* The book argues through uniform approximation by finitely discrete distribution functions
  (the Glivenko–Cantelli theorem) and the convex-hull theorem; here the pointwise grid
  approximation and the library's VC-hull Donsker theorem (`isDonsker_of_tendsto_sconv_indicator`)
  are used, with pointwise separability proved explicitly as the measurability condition.
* The continuity of the limit paths is not stated in the book (which identifies the limit as
  the `P`-Brownian sheet); it is derived from the library's result that almost all paths of a
  tight law are uniformly continuous for the second moment of the increments
  (`ae_uniformContinuous_incMoment`, compare Lemma 1.5.9, p. 38), under atomless coordinate
  marginals.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

/-! ### Finite sums in the symmetric convex hull -/

section Sconv

variable {α β : Type*}

/-- A finite sum `∑_{k ∈ s} a_k f_k` with `f_k ∈ 𝓕` and `∑ |a_k| ≤ 1` lies in `sconv 𝓕`. -/
theorem finset_sum_smul_mem_sconv {𝓕 : Set (α → ℝ)} (s : Finset β) (a : β → ℝ)
    (f : β → α → ℝ) (hf : ∀ k ∈ s, f k ∈ 𝓕) (ha : ∑ k ∈ s, |a k| ≤ 1) :
    ∑ k ∈ s, a k • f k ∈ sconv 𝓕 := by
  classical
  let e := s.equivFin
  refine ⟨s.card, fun i => a (e.symm i), fun i => f (e.symm i), fun i => hf _ (e.symm i).2,
    ?_, ?_⟩
  · rw [e.symm.sum_comp (fun k : s => |a k|), Finset.sum_coe_sort s (fun k => |a k|)]
    exact ha
  · rw [e.symm.sum_comp (fun k : s => a k • f k), Finset.sum_coe_sort s (fun k => a k • f k)]

end Sconv

/-! ### Rounding up to a finite grid -/

section Grid

variable {ι : Type*} [Fintype ι]

/-- The grid index `⌈c(t)(m + 1)⌉` of `t` at level `m`, where `c(t)` is `t` clamped to
`[−m, m]`. -/
noncomputable def orthantGridIndex (m : ℕ) (t : ℝ) : ℤ :=
  ⌈max (-(m : ℝ)) (min (m : ℝ) t) * ((m : ℝ) + 1)⌉

/-- The grid point `k / (m + 1)` of `ℝ^ι` with integer coordinates `k`. -/
noncomputable def orthantGridPoint (m : ℕ) (k : ι → ℤ) : ι → ℝ :=
  fun j => (k j : ℝ) / ((m : ℝ) + 1)

/-- The coordinatewise grid index of a point of `ℝ^ι` at level `m`. -/
noncomputable def orthantGridIdx (m : ℕ) (y : ι → ℝ) : ι → ℤ :=
  fun j => orthantGridIndex m (y j)

/-- The finite set of grid indices at level `m`: `[−m(m + 1), m(m + 1)]^ι`. -/
def orthantGridBox (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-((m : ℤ) * (m + 1))) ((m : ℤ) * (m + 1))

theorem orthantGridIndex_mem (m : ℕ) (t : ℝ) :
    orthantGridIndex m t ∈ Finset.Icc (-((m : ℤ) * (m + 1))) ((m : ℤ) * (m + 1)) := by
  set c := max (-(m : ℝ)) (min (m : ℝ) t) with hc
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : -(m : ℝ) ≤ c := le_max_left _ _
  have h2 : c ≤ m := max_le (by linarith) (min_le_left _ _)
  have hlo : -((m : ℝ) * (m + 1)) ≤ c * ((m : ℝ) + 1) := by nlinarith
  have hhi : c * ((m : ℝ) + 1) ≤ (m : ℝ) * (m + 1) := by nlinarith
  rw [Finset.mem_Icc, orthantGridIndex, ← hc]
  constructor
  · have h : (((-((m : ℤ) * (m + 1)) : ℤ)) : ℝ) ≤ (⌈c * ((m : ℝ) + 1)⌉ : ℝ) := by
      push_cast
      linarith [Int.le_ceil (c * ((m : ℝ) + 1))]
    exact_mod_cast h
  · exact Int.ceil_le.2 (by push_cast; linarith)

/-- For `m ≥ |t|`, `t ≤ ⌈t(m + 1)⌉/(m + 1) < t + 1/(m + 1)`. -/
theorem eventually_orthantGridIndex (t : ℝ) : ∀ᶠ m : ℕ in atTop,
    t ≤ (orthantGridIndex m t : ℝ) / ((m : ℝ) + 1) ∧
      (orthantGridIndex m t : ℝ) / ((m : ℝ) + 1) < t + 1 / ((m : ℝ) + 1) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|] with m hm
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmin : min (m : ℝ) t = t := min_eq_right ((le_abs_self t).trans hm)
  have hmax : max (-(m : ℝ)) t = t := max_eq_right (by linarith [neg_abs_le t])
  have hidx : orthantGridIndex m t = ⌈t * ((m : ℝ) + 1)⌉ := by
    rw [orthantGridIndex, hmin, hmax]
  rw [hidx]
  constructor
  · rw [le_div_iff₀ hpos]
    exact Int.le_ceil _
  · rw [div_lt_iff₀ hpos, add_mul, one_div, inv_mul_cancel₀ hpos.ne']
    exact Int.ceil_lt_add_one _

/-- Rounding up to the grid preserves the order relation to a fixed point eventually:
`x ≤ round_m(y) ↔ x ≤ y` for all large `m`. -/
theorem eventually_le_orthantGridPoint_iff (x y : ι → ℝ) : ∀ᶠ m : ℕ in atTop,
    (x ≤ orthantGridPoint m (orthantGridIdx m y) ↔ x ≤ y) := by
  have h := eventually_all.2 fun j => eventually_orthantGridIndex (y j)
  by_cases hxy : x ≤ y
  · filter_upwards [h] with m hm
    exact ⟨fun _ => hxy, fun _ j => (hxy j).trans (hm j).1⟩
  · obtain ⟨j, hj⟩ : ∃ j, y j < x j := by
      by_contra hcon
      push Not at hcon
      exact hxy hcon
    filter_upwards [h, tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (sub_pos.2 hj))] with m hm hm'
    refine ⟨fun hle => absurd (hle j) ?_, fun hle => absurd hle hxy⟩
    show ¬ x j ≤ (orthantGridIndex m (y j) : ℝ) / ((m : ℝ) + 1)
    have := (hm j).2
    intro hle
    linarith

omit [Fintype ι] in
theorem measurable_orthantGridIdx (m : ℕ) : Measurable (orthantGridIdx (ι := ι) m) :=
  measurable_pi_iff.2 fun j => Measurable.ceil
    ((measurable_const.max (measurable_const.min (measurable_pi_apply j))).mul_const _)

omit [Fintype ι] in
theorem measurable_orthantGridPoint_comp (m : ℕ) :
    Measurable fun y : ι → ℝ => orthantGridPoint m (orthantGridIdx m y) :=
  measurable_pi_iff.2 fun j =>
    ((measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp
      ((measurable_pi_apply j).comp (measurable_orthantGridIdx m))).div_const _

variable [DecidableEq ι]

theorem orthantGridIdx_mem_box (m : ℕ) (y : ι → ℝ) :
    orthantGridIdx m y ∈ orthantGridBox ι m :=
  Fintype.mem_piFinset.2 fun j => orthantGridIndex_mem m (y j)

/-- **The rounded survival function is a finite combination of orthant indicators**:
`ν{y : x ≤ round_m(y)} = ∑_k ν{round_m = k} 1{x ≤ k/(m + 1)}`. -/
theorem measureReal_preimage_orthantGrid (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν] (m : ℕ)
    (x : ι → ℝ) :
    ν.real ((fun y => orthantGridPoint m (orthantGridIdx m y)) ⁻¹' Ici x) =
      ∑ k ∈ orthantGridBox ι m, ν.real (orthantGridIdx m ⁻¹' {k}) *
        (Iic (orthantGridPoint m k)).indicator 1 x := by
  classical
  set S := (orthantGridBox ι m).filter fun k => x ≤ orthantGridPoint m k with hS
  have hpre : (fun y => orthantGridPoint m (orthantGridIdx m y)) ⁻¹' Ici x =
      orthantGridIdx m ⁻¹' (S : Set (ι → ℤ)) := by
    ext y
    simp only [mem_preimage, mem_Ici, hS, Finset.coe_filter, mem_ofPred_eq,
      orthantGridIdx_mem_box m y, true_and]
  rw [hpre, ← sum_measureReal_preimage_singleton S
    (fun k _ => measurable_orthantGridIdx m (measurableSet_singleton k)), hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : x ≤ orthantGridPoint m k <;> simp [h]

omit [DecidableEq ι] in
/-- The rounded survival functions converge to the survival function at every point. -/
theorem tendsto_measureReal_preimage_orthantGrid (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    (x : ι → ℝ) :
    Tendsto (fun m : ℕ => ν.real ((fun y => orthantGridPoint m (orthantGridIdx m y)) ⁻¹' Ici x))
      atTop (𝓝 (ν.real (Ici x))) := by
  have h := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (L := atTop) ν
    (As := fun m : ℕ => (fun y => orthantGridPoint m (orthantGridIdx m y)) ⁻¹' Ici x)
    (A := Ici x) (fun m => measurable_orthantGridPoint_comp m measurableSet_Ici)
    (fun y => eventually_le_orthantGridPoint_iff x y)
  simp only [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp h

omit [Fintype ι] [DecidableEq ι] in
theorem measureReal_univ_le_one {ν : Measure (ι → ℝ)} (hν1 : ν univ ≤ 1) : ν.real univ ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν1)

/-- The masses of the grid cells sum to at most `ν(ℝ^ι)`. -/
theorem sum_measureReal_preimage_orthantGridIdx_le (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    (m : ℕ) : ∑ k ∈ orthantGridBox ι m, ν.real (orthantGridIdx m ⁻¹' {k}) ≤ ν.real univ := by
  rw [sum_measureReal_preimage_singleton _
    (fun k _ => measurable_orthantGridIdx m (measurableSet_singleton k))]
  exact measureReal_mono (subset_univ _)

/-- The rounded survival function lies in the symmetric convex hull of the orthant
indicators. -/
theorem measureReal_preimage_orthantGrid_mem_sconv {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    (hν1 : ν univ ≤ 1) (m : ℕ) :
    (fun x => ν.real ((fun y => orthantGridPoint m (orthantGridIdx m y)) ⁻¹' Ici x)) ∈
      sconv (indicatorClass (range (Iic : (ι → ℝ) → Set (ι → ℝ)))) := by
  have heq : (fun x => ν.real ((fun y => orthantGridPoint m (orthantGridIdx m y)) ⁻¹' Ici x)) =
      ∑ k ∈ orthantGridBox ι m, ν.real (orthantGridIdx m ⁻¹' {k}) •
        (Iic (orthantGridPoint m k)).indicator (1 : (ι → ℝ) → ℝ) := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact measureReal_preimage_orthantGrid ν m x
  rw [heq]
  refine finset_sum_smul_mem_sconv _ _ _ (fun k _ => ⟨Iic (orthantGridPoint m k), ⟨_, rfl⟩, rfl⟩)
    ?_
  simp only [abs_of_nonneg measureReal_nonneg]
  exact (sum_measureReal_preimage_orthantGridIdx_le ν m).trans (measureReal_univ_le_one hν1)

end Grid

/-! ### The class of survival functions -/

section SurvivalClass

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- **The multivariate survival functions** `x ↦ ν{y : x ≤ y}` of the finite measures `ν` on
`ℝ^ι` of total mass at most one (coordinatewise order). -/
def survivalClass : Set ((ι → ℝ) → ℝ) :=
  {f | ∃ ν : Measure (ι → ℝ), IsFiniteMeasure ν ∧ ν univ ≤ 1 ∧ f = fun x => ν.real (Ici x)}

variable (ι) in
/-- The indicators `x ↦ 1{x ≤ z}` of the lower orthants of `ℝ^ι`. -/
noncomputable def orthantClass : Set ((ι → ℝ) → ℝ) :=
  range fun z : ι → ℝ => (Iic z).indicator (1 : (ι → ℝ) → ℝ)

theorem indicator_Iic_eq_measureReal_dirac (z : ι → ℝ) :
    (Iic z).indicator (1 : (ι → ℝ) → ℝ) = fun x => (Measure.dirac z).real (Ici x) := by
  funext x
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : x ≤ z <;> simp [h]

/-- The orthant indicators are survival functions (of point masses). -/
theorem orthantClass_subset_survivalClass : orthantClass ι ⊆ survivalClass ι := by
  rintro _ ⟨z, rfl⟩
  exact ⟨Measure.dirac z, inferInstance, by simp, indicator_Iic_eq_measureReal_dirac z⟩

omit [Fintype ι] in
theorem survivalClass_bounds {f : (ι → ℝ) → ℝ} (hf : f ∈ survivalClass ι) (x : ι → ℝ) :
    0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨ν, hν, hν1, rfl⟩ := hf
  exact ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans
    (measureReal_univ_le_one hν1)⟩

theorem measurable_of_mem_survivalClass {f : (ι → ℝ) → ℝ} (hf : f ∈ survivalClass ι) :
    Measurable f := by
  obtain ⟨ν, hν, -, rfl⟩ := hf
  exact measurable_measureReal_Ici_pi ν

/-- The lower orthants of `ℝ^ι` form a VC-class (of dimension at most `#ι`). -/
theorem isVCClass_range_Iic_pi : IsVCClass (range (Iic : (ι → ℝ) → Set (ι → ℝ))) :=
  ⟨Fintype.card ι, fun _ hs => card_le_of_shatters_lowerOrthant hs⟩

/-- Every survival function is the pointwise limit of a sequence in the symmetric convex hull
of the orthant indicators. -/
theorem exists_tendsto_sconv_of_mem_survivalClass {f : (ι → ℝ) → ℝ}
    (hf : f ∈ survivalClass ι) : ∃ u : ℕ → (ι → ℝ) → ℝ,
      (∀ m, u m ∈ sconv (indicatorClass (range (Iic : (ι → ℝ) → Set (ι → ℝ))))) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)) := by
  classical
  obtain ⟨ν, hν, hν1, rfl⟩ := hf
  exact ⟨fun m x => ν.real ((fun y => orthantGridPoint m (orthantGridIdx m y)) ⁻¹' Ici x),
    fun m => measureReal_preimage_orthantGrid_mem_sconv hν1 m,
    fun x => tendsto_measureReal_preimage_orthantGrid ν x⟩

variable [DecidableEq ι]

/-- The rational rounding `⌊c N⌋/N` of the mass `c` of a grid cell, `N = (m + 1)(#box + 1)`. -/
noncomputable def survivalGridWeight (ν : Measure (ι → ℝ)) (m : ℕ) (k : ι → ℤ) : ℚ :=
  (⌊ν.real (orthantGridIdx m ⁻¹' {k}) * ((m + 1) * ((orthantGridBox ι m).card + 1) : ℕ)⌋₊ : ℚ) /
    ((m + 1) * ((orthantGridBox ι m).card + 1) : ℕ)

omit [Fintype ι] [DecidableEq ι] in
theorem rat_floor_div_bounds {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 0 < N) :
    (((⌊c * N⌋₊ : ℚ) / N : ℚ) : ℝ) ≤ c ∧ c - (((⌊c * N⌋₊ : ℚ) / N : ℚ) : ℝ) ≤ 1 / N ∧
      0 ≤ (((⌊c * N⌋₊ : ℚ) / N : ℚ) : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcast : (((⌊c * N⌋₊ : ℚ) / N : ℚ) : ℝ) = (⌊c * N⌋₊ : ℝ) / N := by push_cast; rfl
  rw [hcast]
  have h1 := Nat.floor_le (mul_nonneg hc hN'.le)
  have h2 := Nat.lt_floor_add_one (c * N)
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_le_iff₀ hN']; exact h1
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN']; linarith

/-- The countable subclass of `survivalClass`: survival functions of measures with finitely
many atoms at grid points and rational masses. -/
noncomputable def survivalClassDense (ι : Type*) [Fintype ι] [DecidableEq ι] : Set ((ι → ℝ) → ℝ) :=
  survivalClass ι ∩ ⋃ m : ℕ, range fun q : orthantGridBox ι m → ℚ =>
    fun x => ∑ k : orthantGridBox ι m, (q k : ℝ) *
      (Iic (orthantGridPoint m (k : ι → ℤ))).indicator (1 : (ι → ℝ) → ℝ) x

theorem countable_survivalClassDense : (survivalClassDense ι).Countable :=
  (countable_iUnion fun _ => countable_range _).mono inter_subset_right

omit [DecidableEq ι] in
/-- A finite combination of orthant indicators with nonnegative weights of sum at most one is a
survival function. -/
theorem sum_mul_indicator_mem_survivalClass (s : Finset (ι → ℤ)) (m : ℕ) (q : (ι → ℤ) → ℝ)
    (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k ∈ s, q k ≤ 1) :
    (fun x => ∑ k ∈ s, q k * (Iic (orthantGridPoint m k)).indicator (1 : (ι → ℝ) → ℝ) x) ∈
      survivalClass ι := by
  set ν : Measure (ι → ℝ) := ∑ k ∈ s, ENNReal.ofReal (q k) • Measure.dirac (orthantGridPoint m k)
    with hνdef
  have happ : ∀ A, ν A = ∑ k ∈ s, ENNReal.ofReal (q k) * Measure.dirac (orthantGridPoint m k) A :=
    fun A => by
      rw [hνdef, Measure.coe_finsetSum, Finset.sum_apply]
      rfl
  have huniv : ν univ ≤ 1 := by
    rw [happ]
    simp only [measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hq0 k]
    exact ENNReal.ofReal_le_one.2 hq1
  have hfin : IsFiniteMeasure ν := ⟨lt_of_le_of_lt huniv ENNReal.one_lt_top⟩
  refine ⟨ν, hfin, huniv, ?_⟩
  funext x
  rw [measureReal_def, happ, ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.dirac_apply' _ measurableSet_Ici, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hq0 k)]
  by_cases h : x ≤ orthantGridPoint m k <;> simp [h]

/-- Every survival function is the limit, at every point and in `L₂(P)` for every finite `P`,
of a sequence in the countable subclass `survivalClassDense`. -/
theorem exists_seq_survivalClassDense_tendsto (P : Measure (ι → ℝ)) [IsFiniteMeasure P]
    {f : (ι → ℝ) → ℝ} (hf : f ∈ survivalClass ι) :
    ∃ g : ℕ → (ι → ℝ) → ℝ, (∀ m, g m ∈ survivalClassDense ι) ∧
      Tendsto (fun m => eLpNorm (g m - f) 2 P) atTop (𝓝 0) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)) := by
  obtain ⟨ν, hν, hν1, rfl⟩ := hf
  set N : ℕ → ℕ := fun m => (m + 1) * ((orthantGridBox ι m).card + 1) with hN
  have hNpos : ∀ m, 0 < N m := fun m => by positivity
  set c : ℕ → (ι → ℤ) → ℝ := fun m k => ν.real (orthantGridIdx m ⁻¹' {k}) with hc
  have hw : ∀ m k, ((survivalGridWeight ν m k : ℚ) : ℝ) ≤ c m k ∧
      c m k - ((survivalGridWeight ν m k : ℚ) : ℝ) ≤ 1 / N m ∧
        0 ≤ ((survivalGridWeight ν m k : ℚ) : ℝ) := fun m k =>
    rat_floor_div_bounds measureReal_nonneg (hNpos m)
  set g : ℕ → (ι → ℝ) → ℝ := fun m x => ∑ k ∈ orthantGridBox ι m,
    ((survivalGridWeight ν m k : ℚ) : ℝ) * (Iic (orthantGridPoint m k)).indicator 1 x with hg
  set B : ℕ → (ι → ℝ) → ℝ := fun m x =>
    ν.real ((fun y => orthantGridPoint m (orthantGridIdx m y)) ⁻¹' Ici x) with hB
  have hsum1 : ∀ m, ∑ k ∈ orthantGridBox ι m, ((survivalGridWeight ν m k : ℚ) : ℝ) ≤ 1 :=
    fun m => (Finset.sum_le_sum fun k _ => (hw m k).1).trans
      ((sum_measureReal_preimage_orthantGridIdx_le ν m).trans (measureReal_univ_le_one hν1))
  have hgmem : ∀ m, g m ∈ survivalClass ι := fun m =>
    sum_mul_indicator_mem_survivalClass _ m _ (fun k => (hw m k).2.2) (hsum1 m)
  have hgB : ∀ m x, |g m x - B m x| ≤ 1 / ((m : ℝ) + 1) := by
    intro m x
    show |g m x - ν.real ((fun y => orthantGridPoint m (orthantGridIdx m y)) ⁻¹' Ici x)| ≤ _
    rw [measureReal_preimage_orthantGrid ν m x, hg, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ orthantGridBox ι m, |((survivalGridWeight ν m k : ℚ) : ℝ) *
        (Iic (orthantGridPoint m k)).indicator 1 x - c m k *
          (Iic (orthantGridPoint m k)).indicator 1 x| ≤ 1 / N m := by
      intro k _
      rw [← sub_mul, abs_mul]
      have hi : |(Iic (orthantGridPoint m k)).indicator (1 : (ι → ℝ) → ℝ) x| ≤ 1 := by
        by_cases h : x ∈ Iic (orthantGridPoint m k) <;> simp [h]
      have hd : |((survivalGridWeight ν m k : ℚ) : ℝ) - c m k| ≤ 1 / N m := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hw m k).1)]; exact (hw m k).2.1
      calc _ ≤ 1 / (N m : ℝ) * 1 := mul_le_mul hd hi (abs_nonneg _) (by positivity)
        _ = 1 / N m := mul_one _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, hN]
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hm]
    nlinarith [(Nat.cast_nonneg (Finset.card (orthantGridBox ι m)) : (0 : ℝ) ≤ _)]
  have hlim : ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (ν.real (Ici x))) := by
    intro x
    have h0 : Tendsto (fun m => g m x - B m x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.norm_eq_abs]; exact hgB m x
    have := h0.add (tendsto_measureReal_preimage_orthantGrid ν x)
    simpa [hB] using this
  refine ⟨g, fun m => ⟨hgmem m, mem_iUnion.2 ⟨m, fun k => survivalGridWeight ν m k, ?_⟩⟩,
    ?_, hlim⟩
  · funext x
    exact Finset.sum_coe_sort (orthantGridBox ι m) (fun k =>
      ((survivalGridWeight ν m k : ℚ) : ℝ) *
        (Iic (orthantGridPoint m k)).indicator (1 : (ι → ℝ) → ℝ) x)
  · refine tendsto_eLpNorm_two_sub_of_abs_le (H := fun _ => 2) (memLp_const 2)
      (fun m => measurable_of_mem_survivalClass (hgmem m)) (measurable_measureReal_Ici_pi ν)
      (fun m x => ?_) hlim
    have h1 := survivalClass_bounds (hgmem m) x
    have h2 := survivalClass_bounds (f := fun x => ν.real (Ici x)) ⟨ν, hν, hν1, rfl⟩ x
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The survival functions are pointwise separable** under every finite measure, with the
countable subclass `survivalClassDense` and approximating sequences that converge at every
point. -/
theorem isPointwiseSeparable_survivalClass (P : Measure (ι → ℝ)) [IsFiniteMeasure P] :
    IsPointwiseSeparable P (survivalClass ι) (survivalClassDense ι) :=
  isPointwiseSeparable_of_forall inter_subset_left countable_survivalClassDense
    fun _ hf => exists_seq_survivalClassDense_tendsto P hf

/-- **Multivariate survival functions form a universal Donsker class, `L₂(P)` form**: for
every probability measure `P` on `ℝ^ι`, the class of survival functions `x ↦ ν{y : x ≤ y}` of
the measures `ν` of mass at most one is `P`-Donsker in the library's `L₂(P)` form. -/
theorem isDonskerL2_survivalClass (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    IsDonskerL2 P (survivalClass ι) :=
  isDonskerL2_of_tendsto_sconv_indicator isVCClass_range_Iic_pi
    (by rintro _ ⟨t, rfl⟩; exact measurableSet_Iic)
    (fun _ hf => exists_tendsto_sconv_of_mem_survivalClass hf)
    (isPointwiseSeparable_survivalClass P)

omit [DecidableEq ι] in
theorem nonempty_survivalClass : Nonempty (survivalClass ι) :=
  ⟨⟨_, orthantClass_subset_survivalClass ⟨0, rfl⟩⟩⟩

/-- **Multivariate survival functions form a universal Donsker class**: a survival-function
variant of Example 2.10.4 of van der Vaart and Wellner (2023), p. 282, for the measures of mass
at most one on `ℝ^ι`, every finite `ι`. The book's class is the distribution functions
`x ↦ μ(−∞, x]` of signed measures of total variation at most one, the image under `x ↦ −x` of
differences of such survival functions; that transfer is
`isDonsker_signedDistributionClass`. -/
theorem isDonsker_survivalClass (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    IsDonsker P (survivalClass ι) :=
  have := nonempty_survivalClass (ι := ι)
  isDonsker_of_tendsto_sconv_indicator isVCClass_range_Iic_pi
    (by rintro _ ⟨t, rfl⟩; exact measurableSet_Iic)
    (fun _ hf => exists_tendsto_sconv_of_mem_survivalClass hf)
    (isPointwiseSeparable_survivalClass P)

/-- **The lower orthant indicators form a universal Donsker class, `L₂(P)` form** (the
multivariate Donsker theorem for the empirical distribution function on `ℝ^ι`). -/
theorem isDonskerL2_orthantClass (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] :
    IsDonskerL2 P (orthantClass ι) :=
  (isDonskerL2_survivalClass P).mono orthantClass_subset_survivalClass

end SurvivalClass

/-! ### Increments of the limit of a Donsker class -/

section Increments

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The second moment of an increment of the limit** is at most the `L₂(P)` distance: if the
empirical process `𝔾ₙ` indexed by a class `𝓕` with an integrable envelope converges weakly in
`ℓ^∞(𝓕)` to `ν`, then `∫ |z(s) − z(t)|² dν(z) ≤ P(s − t)²` for `s − t ∈ L₂(P)`. The proof
truncates `|z(s) − z(t)|²` at a level `M`, a bounded continuous function, so that its
`ν`-integral is the limit of `E min(|𝔾ₙ(s − t)|², M) ≤ Var(s − t)`, and lets `M → ∞`. -/
theorem incMoment_le_integral_sq {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν)
    (s t : 𝓕) (h2 : MemLp ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P) :
    incMoment ν 2 s t ≤ ENNReal.ofReal (∫ x, ((s : 𝒳 → ℝ) x - (t : 𝒳 → ℝ) x) ^ 2 ∂P) := by
  set h : 𝒳 → ℝ := (s : 𝒳 → ℝ) - (t : 𝒳 → ℝ) with hh
  set V := ∫ x, ((s : 𝒳 → ℝ) x - (t : 𝒳 → ℝ) x) ^ 2 ∂P with hV
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hGi.mono' (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hG f hf z)
  have hhm : Measurable h := (hFm s s.2).sub (hFm t t.2)
  set Y : ℕ → (ℕ → 𝒳) → ℝ := fun n ω => empProc P h (fun i : Fin n => canonSample i ω)
    with hY
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    (measurable_empProc P hhm n).comp (measurable_pi_iff.2 fun i => measurable_canonSample i)
  have hlin : ∀ n ω, (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) s -
      (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) t = Y n ω := by
    intro n ω
    simp only [empProcLInf_apply, hY, hh, empProc, Pi.sub_apply,
      integral_sub (hint s s.2) (hint t t.2)]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- the second moment of `𝔾ₙ(s − t)`
  have hh2' : MemLp (h ∘ canonSample 0) 2 (canonLaw P) :=
    (memLp_map_measure_iff hhm.aestronglyMeasurable (measurable_canonSample 0).aemeasurable).1
      (by rw [map_canonSample]; exact h2)
  have hmom : ∀ n, MemLp (Y n) 2 (canonLaw P) ∧ ∫ ω, Y n ω ^ 2 ∂canonLaw P ≤ V := by
    intro n
    obtain ⟨hL, hmean, hvar⟩ := integral_variance_empProc measurable_canonSample
      (iIndepFun_canonSample P) (identDistrib_canonSample P) hhm hh2' n
    rw [map_canonSample] at hL hmean hvar
    rw [variance_eq_sub hL, hmean] at hvar
    have h3 := variance_le_expectation_sq (μ := canonLaw P) hh2'.aestronglyMeasurable
    have h4 : ∫ ω, ((h ∘ canonSample 0) ^ 2) ω ∂canonLaw P = V := by
      have := integral_map (μ := canonLaw P) (φ := canonSample 0)
        (measurable_canonSample 0).aemeasurable (f := fun x => h x ^ 2)
        (hhm.pow_const 2).aestronglyMeasurable
      rw [map_canonSample] at this
      rw [hV]
      exact this.symm
    refine ⟨hL, ?_⟩
    have h5 : ∫ ω, Y n ω ^ 2 ∂canonLaw P =
        ∫ ω, ((fun ω => empProc P h (fun i : Fin n => canonSample i ω)) ^ 2) ω ∂canonLaw P :=
      rfl
    rw [h5]
    linarith
  -- truncations
  have htrunc : ∀ M : ℕ, ∫ z, min ((z s - z t) ^ 2) (M : ℝ) ∂ν ≤ V := by
    intro M
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hcont : Continuous fun z : LInf 𝓕 => min ((z s - z t) ^ 2) (M : ℝ) :=
      (((continuous_apply_linf s).sub (continuous_apply_linf t)).pow 2).min continuous_const
    have hbd : ∀ a : ℝ, 0 ≤ min (a ^ 2) (M : ℝ) ∧ min (a ^ 2) (M : ℝ) ≤ M := fun a =>
      ⟨le_min (sq_nonneg a) hM0, min_le_right _ _⟩
    let φ : LInf 𝓕 →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨_, hcont⟩ M fun x y => by
      show |min ((x s - x t) ^ 2) (M : ℝ) - min ((y s - y t) ^ 2) (M : ℝ)| ≤ M
      have := hbd (x s - x t)
      have := hbd (y s - y t)
      rw [abs_le]
      constructor <;> linarith
    have hconv := hw φ
    have hφX : ∀ n, (fun ω => φ (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω))) =
        fun ω => min (Y n ω ^ 2) (M : ℝ) := fun n => by
      funext ω
      show min (((empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) s -
        (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) t) ^ 2) (M : ℝ) = _
      rw [hlin]
    have hle : ∀ n, outerExp (canonLaw P)
        (fun ω => φ (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω))) ≤ V := by
      intro n
      rw [hφX n, outerExp_eq_integral ⟨M, fun ω => by
        rw [abs_of_nonneg (hbd _).1]; exact (hbd _).2⟩ (((hYm n).pow_const 2).min
          measurable_const)]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => (hbd _).1)
        (hmom n).1.integrable_sq (Eventually.of_forall fun ω => min_le_left _ _)).trans
        (hmom n).2
    exact le_of_tendsto' hconv hle
  -- monotone convergence
  rw [incMoment]
  have hpt : ∀ z : LInf 𝓕, ‖z s - z t‖ₑ ^ (2 : ℝ) =
      ⨆ M : ℕ, ENNReal.ofReal (min ((z s - z t) ^ 2) (M : ℝ)) := by
    intro z
    rw [enorm_rpow_two_eq_ofReal_sq]
    refine le_antisymm ?_ (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨M, hM⟩ := exists_nat_ge ((z s - z t) ^ 2)
    exact le_iSup_of_le M (le_of_eq (by rw [min_eq_left hM]))
  simp_rw [hpt]
  have hmeas : ∀ M : ℕ, Measurable fun z : LInf 𝓕 =>
      ENNReal.ofReal (min ((z s - z t) ^ 2) (M : ℝ)) := fun M =>
    ENNReal.measurable_ofReal.comp (((((continuous_apply_linf s).sub
      (continuous_apply_linf t)).pow 2).min continuous_const).measurable)
  rw [lintegral_iSup hmeas fun M N hMN z => ENNReal.ofReal_le_ofReal
    (min_le_min_left _ (by exact_mod_cast hMN))]
  refine iSup_le fun M => ?_
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcont : Continuous fun z : LInf 𝓕 => min ((z s - z t) ^ 2) (M : ℝ) :=
    (((continuous_apply_linf s).sub (continuous_apply_linf t)).pow 2).min continuous_const
  have hi : Integrable (fun z : LInf 𝓕 => min ((z s - z t) ^ 2) (M : ℝ)) ν :=
    Integrable.of_bound hcont.measurable.aestronglyMeasurable M (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hM0)]; exact min_le_right _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun z => le_min (sq_nonneg _) hM0)]
  exact ENNReal.ofReal_le_ofReal (htrunc M)

end Increments

/-! ### Orthant indicators: `L₂(P)` continuity and closed sets of continuous paths -/

section OrthantContinuity

variable {ι : Type*} [Fintype ι]

/-- The orthant indicator `x ↦ 1{x ≤ y}` as a member of `orthantClass ι`. -/
noncomputable def orthantIndicator (y : ι → ℝ) : orthantClass ι :=
  ⟨(Iic y).indicator (1 : (ι → ℝ) → ℝ), y, rfl⟩

omit [Fintype ι] in
theorem abs_le_one_of_mem_orthantClass : ∀ f ∈ orthantClass ι, ∀ x : ι → ℝ, |f x| ≤ 1 := by
  rintro _ ⟨y, rfl⟩ x
  by_cases h : x ∈ Iic y <;> simp [h]

theorem measurable_of_mem_orthantClass : ∀ f ∈ orthantClass ι, Measurable f := by
  rintro _ ⟨y, rfl⟩
  exact measurable_one.indicator measurableSet_Iic

omit [Fintype ι] in
/-- If `|y_j − y₀_j| ≤ e` for all `j`, the orthant indicators at `y` and `y₀` differ only on
the coordinate slabs of half-width `e` around `y₀`. -/
theorem abs_indicator_Iic_sub_indicator_Iic_le {y y₀ : ι → ℝ} {e : ℝ}
    (h : ∀ j, |y j - y₀ j| ≤ e) (x : ι → ℝ) :
    |(Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x| ≤
      (coordSlabs y₀ e).indicator 1 x := by
  have h0 : (0 : ℝ) ≤ (coordSlabs y₀ e).indicator 1 x :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hslab : ∀ j, x j ∈ Icc (y₀ j - e) (y₀ j + e) →
      (coordSlabs y₀ e).indicator (1 : (ι → ℝ) → ℝ) x = 1 :=
    fun j hj => indicator_of_mem (mem_iUnion.2 ⟨j, hj⟩) _
  have hex : ∀ v w : ι → ℝ, ¬ v ≤ w → ∃ j, w j < v j := fun v w hv => by
    by_contra hcon
    push Not at hcon
    exact hv hcon
  by_cases ha : x ≤ y <;> by_cases hb : x ≤ y₀
  · rw [indicator_of_mem (show x ∈ Iic y from ha), indicator_of_mem (show x ∈ Iic y₀ from hb)]
    simpa using h0
  · obtain ⟨j, hj⟩ := hex x y₀ hb
    have := abs_le.1 (h j)
    rw [indicator_of_mem (show x ∈ Iic y from ha),
      indicator_of_notMem (show x ∉ Iic y₀ from hb)]
    simp only [Pi.one_apply, sub_zero, abs_one]
    exact (hslab j ⟨by linarith, by linarith [ha j]⟩).ge
  · obtain ⟨j, hj⟩ := hex x y ha
    have := abs_le.1 (h j)
    rw [indicator_of_notMem (show x ∉ Iic y from ha),
      indicator_of_mem (show x ∈ Iic y₀ from hb)]
    simp only [Pi.one_apply, zero_sub, abs_neg, abs_one]
    exact (hslab j ⟨by linarith, by linarith [hb j]⟩).ge
  · rw [indicator_of_notMem (show x ∉ Iic y from ha),
      indicator_of_notMem (show x ∉ Iic y₀ from hb)]
    simpa using h0

/-- **The `L₂(P)` distance of orthant indicators is bounded by the coordinate slabs**:
for `|y_j − y₀_j| ≤ e`, `P(1{· ≤ y} − 1{· ≤ y₀})² ≤ ∑_j P(x_j ∈ [y₀_j − e, y₀_j + e])`. -/
theorem integral_sq_indicator_Iic_sub_le (P : Measure (ι → ℝ)) [IsFiniteMeasure P]
    {y y₀ : ι → ℝ} {e : ℝ} (h : ∀ j, |y j - y₀ j| ≤ e) :
    ∫ x, ((Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x) ^ 2 ∂P ≤
      ∑ j, P.real {x | x j ∈ Icc (y₀ j - e) (y₀ j + e)} := by
  have hpt : ∀ x, ((Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x) ^ 2 ≤
      (coordSlabs y₀ e).indicator 1 x := by
    intro x
    have h1 := abs_indicator_Iic_sub_indicator_Iic_le h x
    have h2 : |(Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x| ≤ 1 := by
      have := abs_le_one_of_mem_orthantClass _ ⟨y, rfl⟩ x
      have := abs_le_one_of_mem_orthantClass _ ⟨y₀, rfl⟩ x
      by_cases ha : x ∈ Iic y <;> by_cases hb : x ∈ Iic y₀ <;> simp [ha, hb]
    rw [← sq_abs]
    nlinarith [abs_nonneg ((Iic y).indicator (1 : (ι → ℝ) → ℝ) x - (Iic y₀).indicator 1 x)]
  have hm : Measurable fun x => ((Iic y).indicator (1 : (ι → ℝ) → ℝ) x -
      (Iic y₀).indicator 1 x) ^ 2 :=
    (((measurable_one.indicator measurableSet_Iic).sub
      (measurable_one.indicator measurableSet_Iic)).pow_const 2)
  have hsl : Integrable ((coordSlabs y₀ e).indicator (1 : (ι → ℝ) → ℝ)) P :=
    (integrable_const 1).indicator (measurableSet_coordSlabs y₀ e)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hsl
    (Eventually.of_forall hpt)).trans ?_
  rw [integral_indicator_one (measurableSet_coordSlabs y₀ e)]
  exact measureReal_iUnion_fintype_le _

/-- **Slabs of small width have small mass** when the coordinate marginals of `P` have no atoms:
for every `y₀` and `η > 0` there is `e > 0` with `∑_j P(x_j ∈ [y₀_j − e, y₀_j + e]) < η`. -/
theorem exists_sum_measureReal_slab_lt (P : Measure (ι → ℝ)) [IsFiniteMeasure P]
    (hatom : ∀ j t, P {x | x j = t} = 0) (y₀ : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∑ j, P.real {x | x j ∈ Icc (y₀ j - e) (y₀ j + e)} < η := by
  set s : ι → ℕ → Set (ι → ℝ) := fun j n =>
    {x | x j ∈ Icc (y₀ j - 1 / ((n : ℝ) + 1)) (y₀ j + 1 / ((n : ℝ) + 1))} with hs
  have hj : ∀ j, Tendsto (fun n => P.real (s j n)) atTop (𝓝 0) := by
    intro j
    have hanti : Antitone (s j) := fun n m hnm x hx => by
      have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_le_one_div hnm
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := tendsto_measure_iInter_atTop (μ := P)
      (fun n => (measurable_pi_apply j measurableSet_Icc).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hint : (⋂ n, s j n) = {x | x j = y₀ j} := by
      ext x
      simp only [hs, mem_iInter, mem_ofPred_eq, mem_Icc]
      constructor
      · intro hx
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
        have := hx n
        rcases lt_or_gt_of_ne hne with h' | h'
        · rw [abs_of_neg (sub_neg.2 h')] at hn; linarith [this.1]
        · rw [abs_of_pos (sub_pos.2 h')] at hn; linarith [this.2]
      · intro hx n
        rw [hx]
        exact ⟨by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)], by
          linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]⟩
    have h' : Tendsto (fun n => P (s j n)) atTop (𝓝 (P (⋂ n, s j n))) := h
    rw [hint, hatom] at h'
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h'
  have hsum : Tendsto (fun n => ∑ j, P.real (s j n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hj j
  obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds hη)).exists
  exact ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, hn⟩

omit [Fintype ι] in
/-- **Paths that are continuous along a map form a closed set**: for `φ : Y → T`,
`{z ∈ ℓ^∞(T) : y ↦ z(φ(y)) continuous}` is closed (uniform limits of continuous functions are
continuous). -/
theorem isClosed_setOf_continuous_comp {T Y : Type*} [TopologicalSpace Y] (φ : Y → T) :
    IsClosed {z : LInf T | Continuous fun y => z (φ y)} := by
  refine isClosed_of_closure_subset fun z hz => ?_
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz ε hε
  refine ⟨fun y => w (φ y), hw, fun y => hεu ?_⟩
  rw [Real.dist_eq]
  exact (abs_apply_sub_le z w (φ y)).trans_lt (by rw [← dist_eq_norm]; exact hzw)

end OrthantContinuity

/-! ### The standardized empirical distribution function: tightness with continuous limits -/

section EDFTightness

variable {ι : Type*} [Fintype ι]

/-- **The multivariate Donsker theorem with continuous limit paths**: for a probability
measure `P` on `ℝ^ι` whose coordinate marginals have no atoms, the empirical process `𝔾ₙ`
indexed by the lower orthant indicators converges weakly in `ℓ^∞` to a tight Borel law `ν`
(`IsDonskerL2.exists_weakConv`), almost every path `y ↦ z(1{· ≤ y})` of `ν` is continuous on
`ℝ^ι`, and `𝔾ₙ` is asymptotically concentrated on compacta of such continuous paths: for every
`ε > 0` there is a compact `K` of continuous paths with `limsup P*(𝔾ₙ ∉ K^δ) ≤ ε` for every
`δ > 0`.

The continuity of the paths combines the library's result that almost all paths of a tight law
are uniformly continuous for the second moment of the increments (the semimetric `ρ₂` of
Lemma 1.5.9 of van der Vaart and Wellner (2023), p. 38), the bound of that moment by
`P(1{· ≤ y} − 1{· ≤ y₀})²` (`incMoment_le_integral_sq`), and the slab bound with atomless
marginals. Atomless coordinate marginals are equivalent to continuity of the distribution
function `y ↦ P(−∞, y]` on `ℝ^ι`; they are used here as a sufficient condition for continuous
limit paths. -/
theorem exists_weakConv_orthant_continuous (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hatom : ∀ j t, P {x | x j = t} = 0) :
    ∃ ν : Measure (LInf (orthantClass ι)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (orthantClass ι)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (integrable_const (1 : ℝ))
        abs_le_one_of_mem_orthantClass (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ᵐ z ∂ν, Continuous fun y => z (orthantIndicator y)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (orthantClass ι)), IsCompact K ∧
        (∀ z ∈ K, Continuous fun y => z (orthantIndicator y)) ∧ ∀ δ : ℝ, 0 < δ →
          limsup (fun n => canonLaw P {ω | empProcLInf P (integrable_const (1 : ℝ))
            abs_le_one_of_mem_orthantClass (fun i : Fin n => canonSample i ω) ∉
              Metric.thickening δ K}) atTop ≤ ENNReal.ofReal ε := by
  classical
  have hne : Nonempty (orthantClass ι) := ⟨orthantIndicator 0⟩
  obtain ⟨ν, hν, htν, hw, -⟩ := (isDonskerL2_orthantClass P).exists_weakConv
    measurable_of_mem_orthantClass (integrable_const (1 : ℝ)) abs_le_one_of_mem_orthantClass
  have hae := ae_uniformContinuous_incMoment htν 2
  set C := {z : LInf (orthantClass ι) | Continuous fun y => z (orthantIndicator y)} with hC
  have hCc : IsClosed C := isClosed_setOf_continuous_comp orthantIndicator
  have haeC : ∀ᵐ z ∂ν, z ∈ C := by
    filter_upwards [hae] with z hz
    show Continuous fun y => z (orthantIndicator y)
    refine Metric.continuous_iff.2 fun y₀ ε hε => ?_
    obtain ⟨δ, hδ, hδz⟩ := hz ε hε
    obtain ⟨r, hr0, hr0', hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    have hr : 0 < r := ENNReal.ofReal_pos.1 hr0'
    obtain ⟨e, he, hes⟩ := exists_sum_measureReal_slab_lt P hatom y₀ hr
    refine ⟨e, he, fun y hy => ?_⟩
    have hcoord : ∀ j, |y j - y₀ j| ≤ e := fun j =>
      (by rw [← Real.dist_eq]; exact (dist_le_pi_dist y y₀ j).trans hy.le)
    rw [Real.dist_eq]
    refine hδz _ _ (lt_of_le_of_lt ?_ hrδ)
    have h2 : MemLp (((orthantIndicator y : orthantClass ι) : (ι → ℝ) → ℝ) -
        ((orthantIndicator y₀ : orthantClass ι) : (ι → ℝ) → ℝ)) 2 P :=
      MemLp.of_bound ((measurable_of_mem_orthantClass _ (orthantIndicator y).2).sub
        (measurable_of_mem_orthantClass _ (orthantIndicator y₀).2)).aestronglyMeasurable 2
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, Pi.sub_apply]
          have := abs_le_one_of_mem_orthantClass _ (orthantIndicator y).2 x
          have := abs_le_one_of_mem_orthantClass _ (orthantIndicator y₀).2 x
          exact (abs_sub _ _).trans (by linarith))
    refine (incMoment_le_integral_sq measurable_of_mem_orthantClass _ _ hw _ _ h2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact (integral_sq_indicator_Iic_sub_le P hcoord).trans hes.le
  refine ⟨ν, hν, htν, hw, haeC, fun ε hε => ?_⟩
  obtain ⟨K, hK, hKν⟩ := htν ε hε
  have hK' : IsCompact (K ∩ C) := hK.inter_right hCc
  have hCnull : ν Cᶜ = 0 := ae_iff.1 haeC
  have hK'ν : ENNReal.ofReal (1 - ε) ≤ ν (K ∩ C) := by rwa [measure_inter_conull hCnull]
  refine ⟨K ∩ C, hK', fun z hz => hz.2, fun δ hδ => ?_⟩
  have hF : IsClosed (Metric.thickening δ (K ∩ C))ᶜ := Metric.isOpen_thickening.isClosed_compl
  refine (hw.limsup_measure_le_of_isClosed hF).trans ?_
  refine (measure_mono (compl_subset_compl.2 (Metric.self_subset_thickening hδ _))).trans ?_
  exact measure_compl_le_of_ofReal_one_sub_le hK'.isClosed.measurableSet hK'ν

end EDFTightness

end EmpiricalProcess
