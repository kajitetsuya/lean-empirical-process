/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sklar's theorem and the law of `(F(X), G(Y))` (Problems 3.10.13 and 3.10.14)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10,
Problems 3.10.13 and 3.10.14 (p. 547).

## Setting and notation

`ν` is a probability measure on `ℝ` with distribution function `F = cdf ν`, left limits
`F(x−) = ν(−∞, x)` and jumps `F{x} = ν{x}`. The left-continuous quantile function is
`F⁻¹(u) = inf {x : F(x) ≥ u}` (`cdfLeftQuantile`) and the right-continuous one is
`F₊⁻¹(u) = inf {x : F(x) > u}` (`cdfRightQuantile`), as on p. 535.

For Problem 3.10.14 a bivariate distribution `H` is a probability measure `μ` on `ℝ²` (the law of
`(X, Y)`), with marginal distribution functions `F = cdf (μ ∘ fst⁻¹)` and `G = cdf (μ ∘ snd⁻¹)`.
The distribution function of `(U, V) = (F(X), G(Y))` at `(u, v)` is
`μ{(x, y) : F(x) ≤ u, G(y) ≤ v}`, and `H(x, y) = μ((−∞, x] × (−∞, y])`, with left limits
`H(x−, y) = μ((−∞, x) × (−∞, y])` and so on.

For Problem 3.10.13, `X`, `Y`, `A`, `B` are random variables on a probability space `(Ω, P)`.
"`A` given `X` is uniformly distributed" is the statement that the conditional law of `A` given
`X` is the uniform law on `[0, 1]`, which is equivalent to: `A` is independent of `X` and
uniform on `[0, 1]`; it is used in this form. `A` and `B` may be dependent, and `A` may depend
on `Y`. The randomized probability integral transform is `U = F(X−) + A F{X}`
(`distribTransform`).

## Main declarations

* Level sets of a distribution function: `cdf_le_iff`, `setOf_cdf_le_eq`
  (`{F ≤ c} = (−∞, F₊⁻¹(c)]` if `F(F₊⁻¹(c)) = c`, and `(−∞, F₊⁻¹(c))` otherwise),
  `cdf_lt_iff_lt_cdfLeftQuantile` (`F(x) < u ↔ x < F⁻¹(u)`), `measureReal_setOf_cdf_le`
  (`ν{F ≤ c} ≤ c`).
* **Problem 3.10.14 (i), corrected**: `measureReal_cdf_le_cdf_le`: for `u, v ∈ (0, 1)`,
  `P(F(X) ≤ u, G(Y) ≤ v) = μ(I_u × J_v)` with `I_u = (−∞, F₊⁻¹(u)]` if `F(F₊⁻¹(u)) = u` and
  `I_u = (−∞, F₊⁻¹(u))` otherwise; the corollaries `measureReal_cdf_le_cdf_le_of_cdf_eq` (the
  first case of the book, under `F(F₊⁻¹(u)) = u`, `G(G₊⁻¹(v)) = v`) and
  `measureReal_cdf_le_cdf_le_of_notMem_range` (the second case of the book, `u ∉ ran F`,
  `v ∉ ran G`, where `F₊⁻¹(u) = F⁻¹(u)`). **Book error**: the first case
  `H(F₊⁻¹(u), G₊⁻¹(v))` for `u ∈ ran F`, `v ∈ ran G` is false when `F` jumps at `F₊⁻¹(u)`:
  `halfDiracDiag_measureReal_cdf_le_ne_cdfRightQuantile` (for `(X, Y) = (Z, Z)`, `Z` uniform on
  `{0, 1}`, `u = v = 1/2`: the left side is `1/2`, the book's right side is `H(1, 1) = 1`). The same
  correction applies to the book's third and fourth cases. The hint (the left-continuous
  distribution function is `H(F⁻¹(u)−, G⁻¹(v)−)`) is correct: `measureReal_cdf_lt_cdf_lt`.
* **Problem 3.10.14 (ii)**: `measureReal_cdf_le_cdf_le_of_continuous`: for continuous `F`, `G`,
  `P(F(X) ≤ u, G(Y) ≤ v) = H(F⁻¹(u), G⁻¹(v))` for `u, v ∈ (0, 1)`.
* **Problem 3.10.13 (i)**: `measureReal_distribTransform_le` (`U` is uniform on `[0, 1]`),
  `ae_le_iff_distribTransform_le` (`X ≤ x ↔ U ≤ F(x)` almost surely) and
  `measureReal_le_le_eq_distribTransform` (`H(x, y) = C(F(x), G(y))` for the distribution function
  `C` of `(U, V)`).
* **Problem 3.10.13 (iii)**: `distribTransform_eq_cdf` (`U = F(X)` for continuous `F`) and
  `eq_of_measureReal_le_le_eq` (for continuous `F`, `G`, every `C'` with `H = C'(F, G)` agrees
  with the distribution function of `(F(X), G(Y))` on `(0, 1)²`), and
  `measureReal_cdf_le_of_continuous` (`F(X)` is uniform: `P(F(X) ≤ u) = u` on `(0, 1)`), so
  this distribution function has uniform marginals.
* **Error in the hint of Problem 3.10.13**: `F⁻¹(F(x−) + a F{x}) = x` fails for some `x` and
  `a ∈ (0, 1]` (`cdfLeftQuantile_distribTransform_ne`: `F` of the uniform law on `{0, 1}`,
  `x = 1/2`, `a = 1`); it holds when `F{x} > 0` (`cdfLeftQuantile_distribTransform_of_pos`),
  and the conclusion `F⁻¹(U) = X` almost surely is not needed for the proofs here.

## Deviations

* The copula of Problem 3.10.13 (i) is identified through its values: the distribution function
  `C(u, v) = P(U ≤ u, V ≤ v)` with uniform marginals (`measureReal_distribTransform_le`) and
  `H = C(F, G)`.
* Problem 3.10.14 is stated for `u, v ∈ (0, 1)`; outside this range the quantiles are infinite.
* Problem 3.10.13 (ii) (every copula of `H` arises from some `A`, `B`) is in
  `Statistics/CopulaSklarConverse.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- The left-continuous quantile function `F⁻¹(u) = inf {x : F(x) ≥ u}` of `F : ℝ → ℝ`. -/
noncomputable def cdfLeftQuantile (F : ℝ → ℝ) (u : ℝ) : ℝ := sInf {x | u ≤ F x}

/-- The right-continuous quantile function `F₊⁻¹(u) = inf {x : F(x) > u}` of `F : ℝ → ℝ`
(p. 535). -/
noncomputable def cdfRightQuantile (F : ℝ → ℝ) (u : ℝ) : ℝ := sInf {x | u < F x}

/-! ### Level sets of a distribution function -/

section LevelSets

variable (ν : Measure ℝ) {c : ℝ}

theorem nonempty_setOf_lt_cdf (hc : c < 1) : {x | c < cdf ν x}.Nonempty :=
  ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hc)).exists

theorem nonempty_setOf_le_cdf (hc : c < 1) : {x | c ≤ cdf ν x}.Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_setOf_lt_cdf ν hc
  exact ⟨x, show c ≤ cdf ν x from le_of_lt (show c < cdf ν x from hx)⟩

theorem exists_forall_cdf_lt (hc : 0 < c) : ∃ x₁, ∀ x ≤ x₁, cdf ν x < c :=
  eventually_atBot.1 ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hc))

theorem bddBelow_setOf_le_cdf (hc : 0 < c) : BddBelow {x | c ≤ cdf ν x} := by
  obtain ⟨x₁, hx₁⟩ := exists_forall_cdf_lt ν hc
  refine ⟨x₁, fun a ha => ?_⟩
  by_contra h
  exact (not_le.2 (hx₁ a (not_le.1 h).le)) ha

theorem bddBelow_setOf_lt_cdf (hc : 0 < c) : BddBelow {x | c < cdf ν x} := by
  obtain ⟨b, hb⟩ := bddBelow_setOf_le_cdf ν hc
  exact ⟨b, fun a ha => hb (show c ≤ cdf ν a from le_of_lt (show c < cdf ν a from ha))⟩

/-- `F(x) ≤ c ↔ x < F₊⁻¹(c) ∨ (x = F₊⁻¹(c) ∧ F(x) ≤ c)` for `c ∈ (0, 1)`. -/
theorem cdf_le_iff (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    cdf ν x ≤ c ↔ x < cdfRightQuantile (cdf ν) c ∨
      (x = cdfRightQuantile (cdf ν) c ∧ cdf ν x ≤ c) := by
  constructor
  · intro h
    rcases lt_trichotomy x (cdfRightQuantile (cdf ν) c) with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨hx, h⟩
    · obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt (nonempty_setOf_lt_cdf ν hc1) hx
      exact absurd (lt_of_lt_of_le ha (monotone_cdf ν hax.le)) (not_lt.2 h)
  · rintro (hx | ⟨-, h⟩)
    · exact not_lt.1 fun h => notMem_of_lt_csInf hx (bddBelow_setOf_lt_cdf ν hc0) h
    · exact h

/-- `c ≤ F(F₊⁻¹(c))` for `c ∈ (0, 1)` (right continuity). -/
theorem le_cdf_cdfRightQuantile (hc1 : c < 1) : c ≤ cdf ν (cdfRightQuantile (cdf ν) c) := by
  have hrc := ((cdf ν).right_continuous (cdfRightQuantile (cdf ν) c)).mono Ioi_subset_Ici_self
  refine ge_of_tendsto hrc.tendsto (eventually_nhdsWithin_of_forall fun x hx => ?_)
  obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt (nonempty_setOf_lt_cdf ν hc1) hx
  exact (lt_of_lt_of_le ha (monotone_cdf ν hax.le)).le

/-- **The level set `{F ≤ c}`**, `c ∈ (0, 1)`: it is `(−∞, F₊⁻¹(c)]` if `F(F₊⁻¹(c)) = c`, and
`(−∞, F₊⁻¹(c))` otherwise. -/
theorem setOf_cdf_le_eq (hc0 : 0 < c) (hc1 : c < 1) :
    {x | cdf ν x ≤ c} = if cdf ν (cdfRightQuantile (cdf ν) c) = c then
      Iic (cdfRightQuantile (cdf ν) c) else Iio (cdfRightQuantile (cdf ν) c) := by
  have hge := le_cdf_cdfRightQuantile ν hc1
  split_ifs with h
  · ext x
    simp only [mem_ofPred_eq, mem_Iic]
    rw [cdf_le_iff ν hc0 hc1]
    constructor
    · rintro (hx | ⟨hx, -⟩)
      · exact hx.le
      · exact hx.le
    · intro hx
      rcases hx.lt_or_eq with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨hx, by rw [hx, h]⟩
  · ext x
    simp only [mem_ofPred_eq, mem_Iio]
    rw [cdf_le_iff ν hc0 hc1]
    constructor
    · rintro (hx | ⟨hx, hle⟩)
      · exact hx
      · rw [hx] at hle
        exact absurd (le_antisymm hle hge) h
    · exact Or.inl

/-- `F(x) < u ↔ x < F⁻¹(u)` for `u ∈ (0, 1)` (the Galois connection of the quantile). -/
theorem cdf_lt_iff_lt_cdfLeftQuantile (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    cdf ν x < c ↔ x < cdfLeftQuantile (cdf ν) c := by
  constructor
  · intro h
    by_contra hx
    have hx' : cdfLeftQuantile (cdf ν) c ≤ x := not_lt.1 hx
    have hge : c ≤ cdf ν (cdfLeftQuantile (cdf ν) c) := by
      have hrc := ((cdf ν).right_continuous (cdfLeftQuantile (cdf ν) c)).mono
        Ioi_subset_Ici_self
      refine ge_of_tendsto hrc.tendsto (eventually_nhdsWithin_of_forall fun y hy => ?_)
      obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt (nonempty_setOf_le_cdf ν hc1) hy
      exact le_trans ha (monotone_cdf ν hay.le)
    exact absurd (lt_of_le_of_lt (hge.trans (monotone_cdf ν hx')) h) (lt_irrefl _)
  · intro hx
    exact not_le.1 fun h => notMem_of_lt_csInf hx (bddBelow_setOf_le_cdf ν hc0) h

/-- `c ≤ F(F⁻¹(c))` for `c ∈ (0, 1)`. -/
theorem le_cdf_cdfLeftQuantile (hc0 : 0 < c) (hc1 : c < 1) :
    c ≤ cdf ν (cdfLeftQuantile (cdf ν) c) :=
  not_lt.1 fun h => lt_irrefl _ ((cdf_lt_iff_lt_cdfLeftQuantile ν hc0 hc1 _).1 h)

/-- `ν(−∞, s) ≤ c` whenever `F(x) ≤ c` for all `x < s`. -/
theorem measureReal_Iio_le_of_forall_lt [IsProbabilityMeasure ν] (hc : 0 ≤ c) {s : ℝ}
    (h : ∀ x < s, cdf ν x ≤ c) :
    ν.real (Iio s) ≤ c := by
  have hU : Iio s = ⋃ n : ℕ, Iic (s - 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ => Iic (s - 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    refine Iic_subset_Iic.2 ?_
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    gcongr
  have hle : ∀ n : ℕ, ν (Iic (s - 1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal c := fun n => by
    rw [← ofReal_cdf]
    refine ENNReal.ofReal_le_ofReal (h _ ?_)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  rw [measureReal_def, hU, hmono.measure_iUnion]
  exact ENNReal.toReal_le_of_le_ofReal hc (iSup_le hle)

/-- **`ν{F ≤ c} ≤ c`** for every `c ≥ 0` (the probability integral transform is stochastically
larger than the uniform law). -/
theorem measureReal_setOf_cdf_le [IsProbabilityMeasure ν] (hc : 0 ≤ c) :
    ν.real {x | cdf ν x ≤ c} ≤ c := by
  have hmain : ∀ c, 0 < c → c < 1 → ν.real {x | cdf ν x ≤ c} ≤ c := by
    intro c hc0 hc1
    rw [setOf_cdf_le_eq ν hc0 hc1]
    split_ifs with h
    · rw [← cdf_eq_real, h]
    · refine measureReal_Iio_le_of_forall_lt ν hc0.le fun x hx => ?_
      exact (cdf_le_iff ν hc0 hc1 x).2 (Or.inl hx)
  rcases hc.eq_or_lt with h0 | h0
  · subst h0
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    set ε' := min (ε / 2) (1 / 2) with hε'
    have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
    have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    calc ν.real {x | cdf ν x ≤ 0} ≤ ν.real {x | cdf ν x ≤ ε'} :=
          measureReal_mono fun x hx => le_trans hx hε'0.le
      _ ≤ ε' := hmain ε' hε'0 hε'1
      _ < 0 + ε := by linarith [min_le_left (ε / 2) (1 / 2)]
  · rcases lt_or_ge c 1 with h1 | h1
    · exact hmain c h0 h1
    · exact measureReal_le_one.trans h1

end LevelSets

/-! ### Problem 3.10.14: the distribution function of `(F(X), G(Y))` -/

section CdfPair

variable (μ : Measure (ℝ × ℝ))

/-- **Problem 3.10.14 (i), corrected** (p. 547): for `(X, Y) ∼ H` with marginals `F`, `G` and
`u, v ∈ (0, 1)`,
`P(F(X) ≤ u, G(Y) ≤ v) = μ(I_u × J_v)`, where `I_u = (−∞, F₊⁻¹(u)]` if `F(F₊⁻¹(u)) = u` and
`I_u = (−∞, F₊⁻¹(u))` otherwise, and `J_v` likewise with `G`. -/
theorem measureReal_cdf_le_cdf_le {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    μ.real {p | cdf (μ.map Prod.fst) p.1 ≤ u ∧ cdf (μ.map Prod.snd) p.2 ≤ v} =
      μ.real ((if cdf (μ.map Prod.fst) (cdfRightQuantile (cdf (μ.map Prod.fst)) u) = u then
          Iic (cdfRightQuantile (cdf (μ.map Prod.fst)) u)
        else Iio (cdfRightQuantile (cdf (μ.map Prod.fst)) u)) ×ˢ
        (if cdf (μ.map Prod.snd) (cdfRightQuantile (cdf (μ.map Prod.snd)) v) = v then
          Iic (cdfRightQuantile (cdf (μ.map Prod.snd)) v)
        else Iio (cdfRightQuantile (cdf (μ.map Prod.snd)) v))) := by
  rw [← setOf_cdf_le_eq _ hu.1 hu.2, ← setOf_cdf_le_eq _ hv.1 hv.2]
  rfl

/-- **Problem 3.10.14 (i), first case** (p. 547), under the corrected condition: if
`F(F₊⁻¹(u)) = u` and `G(G₊⁻¹(v)) = v` (in particular `u ∈ ran F`, `v ∈ ran G`), then
`P(F(X) ≤ u, G(Y) ≤ v) = H(F₊⁻¹(u), G₊⁻¹(v))`. -/
theorem measureReal_cdf_le_cdf_le_of_cdf_eq {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1)
    (hFu : cdf (μ.map Prod.fst) (cdfRightQuantile (cdf (μ.map Prod.fst)) u) = u)
    (hGv : cdf (μ.map Prod.snd) (cdfRightQuantile (cdf (μ.map Prod.snd)) v) = v) :
    μ.real {p | cdf (μ.map Prod.fst) p.1 ≤ u ∧ cdf (μ.map Prod.snd) p.2 ≤ v} =
      μ.real (Iic (cdfRightQuantile (cdf (μ.map Prod.fst)) u) ×ˢ
        Iic (cdfRightQuantile (cdf (μ.map Prod.snd)) v)) := by
  rw [measureReal_cdf_le_cdf_le μ hu hv]
  simp only [hFu, hGv, ↓reduceIte]

/-- If `u ∉ ran F` then `F₊⁻¹(u) = F⁻¹(u)`. -/
theorem cdfRightQuantile_eq_cdfLeftQuantile_of_notMem_range {F : ℝ → ℝ} {u : ℝ}
    (hu : u ∉ range F) : cdfRightQuantile F u = cdfLeftQuantile F u := by
  have : {x | u < F x} = {x | u ≤ F x} := by
    ext x
    simp only [mem_ofPred_eq]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun he => hu ⟨x, he.symm⟩⟩
  rw [cdfRightQuantile, cdfLeftQuantile, this]

/-- **Problem 3.10.14 (i), second case** (p. 547): if `u ∉ ran F` and `v ∉ ran G`, then
`P(F(X) ≤ u, G(Y) ≤ v) = H(F⁻¹(u)−, G⁻¹(v)−)`. -/
theorem measureReal_cdf_le_cdf_le_of_notMem_range {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hFu : u ∉ range (cdf (μ.map Prod.fst)))
    (hGv : v ∉ range (cdf (μ.map Prod.snd))) :
    μ.real {p | cdf (μ.map Prod.fst) p.1 ≤ u ∧ cdf (μ.map Prod.snd) p.2 ≤ v} =
      μ.real (Iio (cdfLeftQuantile (cdf (μ.map Prod.fst)) u) ×ˢ
        Iio (cdfLeftQuantile (cdf (μ.map Prod.snd)) v)) := by
  have h1 : ¬cdf (μ.map Prod.fst) (cdfRightQuantile (cdf (μ.map Prod.fst)) u) = u :=
    fun h => hFu ⟨_, h⟩
  have h2 : ¬cdf (μ.map Prod.snd) (cdfRightQuantile (cdf (μ.map Prod.snd)) v) = v :=
    fun h => hGv ⟨_, h⟩
  rw [measureReal_cdf_le_cdf_le μ hu hv]
  simp only [h1, h2, ↓reduceIte]
  rw [cdfRightQuantile_eq_cdfLeftQuantile_of_notMem_range hFu,
    cdfRightQuantile_eq_cdfLeftQuantile_of_notMem_range hGv]

/-- **The hint of Problem 3.10.14** (p. 547): the left-continuous distribution function of
`(F(X), G(Y))` is `P(F(X) < u, G(Y) < v) = H(F⁻¹(u)−, G⁻¹(v)−)` for `u, v ∈ (0, 1)`. -/
theorem measureReal_cdf_lt_cdf_lt {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    μ.real {p | cdf (μ.map Prod.fst) p.1 < u ∧ cdf (μ.map Prod.snd) p.2 < v} =
      μ.real (Iio (cdfLeftQuantile (cdf (μ.map Prod.fst)) u) ×ˢ
        Iio (cdfLeftQuantile (cdf (μ.map Prod.snd)) v)) := by
  congr 1
  ext p
  simp only [mem_ofPred_eq, mem_prod, mem_Iio]
  rw [cdf_lt_iff_lt_cdfLeftQuantile _ hu.1 hu.2, cdf_lt_iff_lt_cdfLeftQuantile _ hv.1 hv.2]

/-- For continuous `F` and `u ∈ (0, 1)`: `F(F⁻¹(u)) = F(F₊⁻¹(u)) = u`. -/
theorem cdf_quantiles_eq_of_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hF : Continuous (cdf ν)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf ν (cdfLeftQuantile (cdf ν) u) = u ∧ cdf ν (cdfRightQuantile (cdf ν) u) = u := by
  constructor
  · refine le_antisymm ?_ (le_cdf_cdfLeftQuantile ν hu.1 hu.2)
    set a := cdfLeftQuantile (cdf ν) u
    have ht : Tendsto (cdf ν) (𝓝[<] a) (𝓝 (cdf ν a)) :=
      hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun x hx => ?_)
    exact ((cdf_lt_iff_lt_cdfLeftQuantile ν hu.1 hu.2 x).2 hx).le
  · refine le_antisymm ?_ (le_cdf_cdfRightQuantile ν hu.2)
    set a := cdfRightQuantile (cdf ν) u
    have ht : Tendsto (cdf ν) (𝓝[<] a) (𝓝 (cdf ν a)) :=
      hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun x hx => ?_)
    exact (cdf_le_iff ν hu.1 hu.2 x).2 (Or.inl hx)

private theorem measureReal_Iic_prod_eq [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) (B : Set ℝ)
    (h : (μ.map Prod.fst).real (Ioc a b) = 0) :
    μ.real (Iic a ×ˢ B) = μ.real (Iic b ×ˢ B) := by
  have h0 : μ (Ioc a b ×ˢ (univ : Set ℝ)) = 0 := by
    rw [prod_univ, ← Measure.map_apply measurable_fst measurableSet_Ioc]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  refine le_antisymm (measureReal_mono (prod_mono (Iic_subset_Iic.2 hab) subset_rfl)) ?_
  have hsub : Iic b ×ˢ B ⊆ Iic a ×ˢ B ∪ Ioc a b ×ˢ (univ : Set ℝ) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxa : x ≤ a
    · exact Or.inl ⟨hxa, hy⟩
    · exact Or.inr ⟨⟨not_le.1 hxa, hx⟩, trivial⟩
  calc μ.real (Iic b ×ˢ B) ≤ μ.real (Iic a ×ˢ B ∪ Ioc a b ×ˢ (univ : Set ℝ)) :=
        measureReal_mono hsub
    _ ≤ μ.real (Iic a ×ˢ B) + μ.real (Ioc a b ×ˢ (univ : Set ℝ)) := measureReal_union_le _ _
    _ = μ.real (Iic a ×ˢ B) := by rw [measureReal_def μ (Ioc a b ×ˢ (univ : Set ℝ)), h0]; simp

private theorem measureReal_prod_Iic_eq [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) (B : Set ℝ)
    (h : (μ.map Prod.snd).real (Ioc a b) = 0) :
    μ.real (B ×ˢ Iic a) = μ.real (B ×ˢ Iic b) := by
  have h0 : μ ((univ : Set ℝ) ×ˢ Ioc a b) = 0 := by
    rw [univ_prod, ← Measure.map_apply measurable_snd measurableSet_Ioc]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  refine le_antisymm (measureReal_mono (prod_mono subset_rfl (Iic_subset_Iic.2 hab))) ?_
  have hsub : B ×ˢ Iic b ⊆ B ×ˢ Iic a ∪ (univ : Set ℝ) ×ˢ Ioc a b := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hya : y ≤ a
    · exact Or.inl ⟨hx, hya⟩
    · exact Or.inr ⟨trivial, ⟨not_le.1 hya, hy⟩⟩
  calc μ.real (B ×ˢ Iic b) ≤ μ.real (B ×ˢ Iic a ∪ (univ : Set ℝ) ×ˢ Ioc a b) :=
        measureReal_mono hsub
    _ ≤ μ.real (B ×ˢ Iic a) + μ.real ((univ : Set ℝ) ×ˢ Ioc a b) := measureReal_union_le _ _
    _ = μ.real (B ×ˢ Iic a) := by rw [measureReal_def μ ((univ : Set ℝ) ×ˢ Ioc a b), h0]; simp

/-- For continuous `F` and `u ∈ (0, 1)`, `F` puts no mass between `F⁻¹(u)` and `F₊⁻¹(u)`. -/
theorem measureReal_Ioc_quantiles_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hF : Continuous (cdf ν)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdfLeftQuantile (cdf ν) u ≤ cdfRightQuantile (cdf ν) u ∧
      ν.real (Ioc (cdfLeftQuantile (cdf ν) u) (cdfRightQuantile (cdf ν) u)) = 0 := by
  obtain ⟨h1, h2⟩ := cdf_quantiles_eq_of_continuous ν hF hu
  have hle : cdfLeftQuantile (cdf ν) u ≤ cdfRightQuantile (cdf ν) u :=
    csInf_le_csInf (bddBelow_setOf_le_cdf ν hu.1) (nonempty_setOf_lt_cdf ν hu.2)
      fun x h => show u ≤ cdf ν x from le_of_lt (show u < cdf ν x from h)
  refine ⟨hle, ?_⟩
  have hI : Ioc (cdfLeftQuantile (cdf ν) u) (cdfRightQuantile (cdf ν) u) =
      Iic (cdfRightQuantile (cdf ν) u) \ Iic (cdfLeftQuantile (cdf ν) u) := by
    ext x
    simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]
    tauto
  rw [hI, measureReal_sdiff (Iic_subset_Iic.2 hle) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real, h1, h2, sub_self]

/-- **Problem 3.10.14 (ii)** (p. 547): if `F` and `G` are continuous, then for `u, v ∈ (0, 1)`,
`P(F(X) ≤ u, G(Y) ≤ v) = H(F⁻¹(u), G⁻¹(v))`. -/
theorem measureReal_cdf_le_cdf_le_of_continuous [IsProbabilityMeasure μ]
    (hF : Continuous (cdf (μ.map Prod.fst)))
    (hG : Continuous (cdf (μ.map Prod.snd))) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    μ.real {p | cdf (μ.map Prod.fst) p.1 ≤ u ∧ cdf (μ.map Prod.snd) p.2 ≤ v} =
      μ.real (Iic (cdfLeftQuantile (cdf (μ.map Prod.fst)) u) ×ˢ
        Iic (cdfLeftQuantile (cdf (μ.map Prod.snd)) v)) := by
  obtain ⟨-, hFu⟩ := cdf_quantiles_eq_of_continuous _ hF hu
  obtain ⟨-, hGv⟩ := cdf_quantiles_eq_of_continuous _ hG hv
  obtain ⟨hleF, h0F⟩ := measureReal_Ioc_quantiles_eq_zero _ hF hu
  obtain ⟨hleG, h0G⟩ := measureReal_Ioc_quantiles_eq_zero _ hG hv
  rw [measureReal_cdf_le_cdf_le_of_cdf_eq μ hu hv hFu hGv,
    ← measureReal_Iic_prod_eq μ hleF _ h0F, ← measureReal_prod_Iic_eq μ hleG _ h0G]

end CdfPair

/-! ### The counterexample to the first case of Problem 3.10.14 -/

/-- The law of `(Z, Z)` for `Z` uniform on `{0, 1}`: `(δ_{(0,0)} + δ_{(1,1)})/2`. -/
noncomputable def halfDiracDiag : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac ((1 : ℝ), (1 : ℝ)))

open scoped Classical in
theorem halfDiracDiag_real (S : Set (ℝ × ℝ)) :
    halfDiracDiag.real S = ((if ((0 : ℝ), (0 : ℝ)) ∈ S then 1 else 0) +
      (if ((1 : ℝ), (1 : ℝ)) ∈ S then 1 else 0)) / 2 := by
  classical
  simp only [measureReal_def, halfDiracDiag, _root_.smul_apply, _root_.add_apply,
    Measure.dirac_apply, Set.indicator, Pi.one_apply, smul_eq_mul]
  split_ifs <;> norm_num [ENNReal.toReal_mul, ENNReal.toReal_add]

instance : IsProbabilityMeasure halfDiracDiag := by
  refine ⟨?_⟩
  simp only [halfDiracDiag, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem cdf_halfDiracDiag_fst (x : ℝ) :
    cdf (halfDiracDiag.map Prod.fst) x =
      ((if (0 : ℝ) ≤ x then 1 else 0) + (if (1 : ℝ) ≤ x then 1 else 0)) / 2 := by
  rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_fst measurableSet_Iic,
    ← measureReal_def, halfDiracDiag_real]
  simp

theorem cdf_halfDiracDiag_snd (x : ℝ) :
    cdf (halfDiracDiag.map Prod.snd) x =
      ((if (0 : ℝ) ≤ x then 1 else 0) + (if (1 : ℝ) ≤ x then 1 else 0)) / 2 := by
  rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_snd measurableSet_Iic,
    ← measureReal_def, halfDiracDiag_real]
  simp

private theorem setOf_half_lt_twoPointCdf :
    {x : ℝ | (1 / 2 : ℝ) <
      ((if (0 : ℝ) ≤ x then 1 else 0) + (if (1 : ℝ) ≤ x then 1 else 0)) / 2} = Ici 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_Ici]
  by_cases h1 : (1 : ℝ) ≤ x
  · have h0 : (0 : ℝ) ≤ x := by linarith
    simp only [h0, h1, ↓reduceIte]
    norm_num
  · by_cases h0 : (0 : ℝ) ≤ x <;> simp only [h0, h1, ↓reduceIte] <;> norm_num

/-- **Book error in Problem 3.10.14 (i)** (p. 547): for `(X, Y) = (Z, Z)` with `Z` uniform on
`{0, 1}` and `u = v = 1/2 ∈ ran F = ran G`, `P(F(X) ≤ 1/2, G(Y) ≤ 1/2) = 1/2`, while the book's
first case gives `H(F₊⁻¹(1/2), G₊⁻¹(1/2)) = H(1, 1) = 1`. -/
theorem halfDiracDiag_measureReal_cdf_le_ne_cdfRightQuantile :
    (1 / 2 : ℝ) ∈ range (cdf (halfDiracDiag.map Prod.fst)) ∧
    (1 / 2 : ℝ) ∈ range (cdf (halfDiracDiag.map Prod.snd)) ∧
    halfDiracDiag.real {p | cdf (halfDiracDiag.map Prod.fst) p.1 ≤ 1 / 2 ∧
      cdf (halfDiracDiag.map Prod.snd) p.2 ≤ 1 / 2} = 1 / 2 ∧
    halfDiracDiag.real (Iic (cdfRightQuantile (cdf (halfDiracDiag.map Prod.fst)) (1 / 2)) ×ˢ
      Iic (cdfRightQuantile (cdf (halfDiracDiag.map Prod.snd)) (1 / 2))) = 1 := by
  have hq1 : cdfRightQuantile (cdf (halfDiracDiag.map Prod.fst)) (1 / 2) = 1 := by
    rw [cdfRightQuantile]
    simp_rw [cdf_halfDiracDiag_fst]
    rw [setOf_half_lt_twoPointCdf, csInf_Ici]
  have hq2 : cdfRightQuantile (cdf (halfDiracDiag.map Prod.snd)) (1 / 2) = 1 := by
    rw [cdfRightQuantile]
    simp_rw [cdf_halfDiracDiag_snd]
    rw [setOf_half_lt_twoPointCdf, csInf_Ici]
  refine ⟨⟨0, by rw [cdf_halfDiracDiag_fst]; norm_num⟩,
    ⟨0, by rw [cdf_halfDiracDiag_snd]; norm_num⟩, ?_, ?_⟩
  · rw [halfDiracDiag_real]
    simp only [mem_ofPred_eq, cdf_halfDiracDiag_fst, cdf_halfDiracDiag_snd]
    norm_num
  · rw [hq1, hq2, halfDiracDiag_real]
    norm_num

/-! ### Problem 3.10.13: Sklar's theorem through the randomized probability integral transform -/

section Sklar

/-- **The randomized probability integral transform** `F(x−) + a F{x}` of Problem 3.10.13
(p. 547), for the distribution `ν` with distribution function `F`. -/
noncomputable def distribTransform (ν : Measure ℝ) (x a : ℝ) : ℝ :=
  ν.real (Iio x) + a * ν.real {x}

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem measureReal_Iio_add_singleton (x : ℝ) : ν.real (Iio x) + ν.real {x} = cdf ν x := by
  rw [cdf_eq_real, ← measureReal_union (s₁ := Iio x) (s₂ := {x}) (by simp)
    (measurableSet_singleton x), Iio_union_right]

/-- `ν{z > x : F(z) ≤ F(x)} = 0`: a distribution puts no mass on a flat of `F` to the right of a
point. -/
theorem measure_setOf_lt_cdf_le_eq_zero (x : ℝ) :
    ν {z | x < z ∧ cdf ν z ≤ cdf ν x} = 0 := by
  have hsub : {z | x < z ∧ cdf ν z ≤ cdf ν x} ⊆ {z | cdf ν z ≤ cdf ν x} \ Iic x :=
    fun z hz => ⟨hz.2, fun h => lt_irrefl _ (lt_of_lt_of_le hz.1 h)⟩
  have hI : Iic x ⊆ {z | cdf ν z ≤ cdf ν x} := fun z hz => monotone_cdf ν hz
  have h1 := measureReal_setOf_cdf_le ν (cdf_nonneg ν x) (c := cdf ν x)
  have h3 : cdf ν x ≤ ν.real {z | cdf ν z ≤ cdf ν x} :=
    (cdf_eq_real ν x).trans_le (measureReal_mono hI)
  have h2 : ν.real ({z | cdf ν z ≤ cdf ν x} \ Iic x) = 0 := by
    rw [measureReal_sdiff hI measurableSet_Iic, ← cdf_eq_real]
    linarith
  exact measure_mono_null hsub ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X A : Ω → ℝ}

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure P] in
theorem ae_notMem_of_measure_map (hX : Measurable X) {N : Set ℝ} (hN : MeasurableSet N)
    (h : P.map X N = 0) : ∀ᵐ ω ∂P, X ω ∉ N := by
  rw [Measure.map_apply hX hN] at h
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- **The key step of Problem 3.10.13 (i)** (p. 547): if `A ∈ (0, 1]` almost surely and
`U = F(X−) + A F{X}` with `F` the distribution function of `X`, then almost surely
`X ≤ x ↔ U ≤ F(x)`. No independence is needed for this step. -/
theorem ae_le_iff_distribTransform_le (hX : Measurable X) (hA : ∀ᵐ ω ∂P, A ω ∈ Ioc (0 : ℝ) 1)
    (x : ℝ) :
    ∀ᵐ ω ∂P, X ω ≤ x ↔ distribTransform (P.map X) (X ω) (A ω) ≤ cdf (P.map X) x := by
  set ν := P.map X
  have hN : ∀ᵐ ω ∂P, X ω ∉ {z | x < z ∧ cdf ν z ≤ cdf ν x} :=
    ae_notMem_of_measure_map hX
      (measurableSet_Ioi.inter (measurableSet_le (monotone_cdf ν).measurable measurable_const))
      (measure_setOf_lt_cdf_le_eq_zero ν x)
  filter_upwards [hA, hN] with ω hAω hNω
  have hm : 0 ≤ ν.real {X ω} := measureReal_nonneg
  have hsum := measureReal_Iio_add_singleton ν (X ω)
  simp only [distribTransform]
  constructor
  · intro h
    calc ν.real (Iio (X ω)) + A ω * ν.real {X ω} ≤ ν.real (Iio (X ω)) + ν.real {X ω} := by
          nlinarith [hAω.2]
      _ = cdf ν (X ω) := hsum
      _ ≤ cdf ν x := monotone_cdf ν h
  · intro h
    by_contra hx
    have hx' : x < X ω := not_le.1 hx
    have hlo : cdf ν x ≤ ν.real (Iio (X ω)) := by
      rw [cdf_eq_real]; exact measureReal_mono (Iic_subset_Iio.2 hx')
    have hm0 : ν.real {X ω} = 0 := by
      have h0 : A ω * ν.real {X ω} ≤ 0 := by linarith
      exact le_antisymm (by nlinarith [hAω.1]) hm
    rw [hm0] at h hsum
    exact hNω ⟨hx', by linarith⟩

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure P] in
/-- A variable with the uniform law on `[0, 1]` lies in `(0, 1]` almost surely. -/
theorem ae_mem_Ioc_of_map_eq_uniform (hAm : Measurable A)
    (hunif : P.map A = volume.restrict (Icc 0 1)) : ∀ᵐ ω ∂P, A ω ∈ Ioc (0 : ℝ) 1 := by
  have h : ∀ᵐ a ∂(P.map A), a ∈ Ioc (0 : ℝ) 1 := by
    rw [hunif, ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with a ha hmem
    exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm ha), hmem.2⟩
  exact (ae_map_iff hAm.aemeasurable measurableSet_Ioc).1 h

omit [IsProbabilityMeasure ν] in
/-- `U ≤ F(X)` almost surely. -/
theorem ae_distribTransform_le_cdf (_hX : Measurable X) (hA : ∀ᵐ ω ∂P, A ω ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, distribTransform (P.map X) (X ω) (A ω) ≤ cdf (P.map X) (X ω) := by
  filter_upwards [hA] with ω hω
  rw [← measureReal_Iio_add_singleton]
  simp only [distribTransform]
  nlinarith [hω.2, measureReal_nonneg (μ := P.map X) (s := {X ω})]

private theorem volume_restrict_real_Iic {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic r) = r := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Iic r ∩ Icc 0 1 = Icc 0 r by
      ext a; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hr.2⟩,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hr.1]

/-- **Problem 3.10.13 (i), uniform marginals** (p. 547): if `A` is independent of `X` and
uniform on `[0, 1]` (equivalently, `A` given `X` is uniform), then `U = F(X−) + A F{X}` is uniform
on `[0, 1]`: `P(U ≤ u) = u` for every `u ∈ [0, 1]`. -/
theorem measureReal_distribTransform_le (hX : Measurable X) (hAm : Measurable A)
    (hind : IndepFun X A P) (hunif : P.map A = volume.restrict (Icc 0 1)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    P.real {ω | distribTransform (P.map X) (X ω) (A ω) ≤ u} = u := by
  set ν := P.map X with hν
  have hA := ae_mem_Ioc_of_map_eq_uniform hAm hunif
  have hU1 := ae_distribTransform_le_cdf hX hA
  have hmain : ∀ u, 0 < u → u < 1 → P.real {ω | distribTransform ν (X ω) (A ω) ≤ u} = u := by
    intro u hu0 hu1
    set x₀ := cdfLeftQuantile (cdf ν) u
    set m := ν.real {x₀}
    set d := u - ν.real (Iio x₀)
    have hge : u ≤ cdf ν x₀ := le_cdf_cdfLeftQuantile ν hu0 hu1
    have hlt : ∀ x < x₀, cdf ν x < u := fun x hx =>
      (cdf_lt_iff_lt_cdfLeftQuantile ν hu0 hu1 x).2 hx
    have hIio : ν.real (Iio x₀) ≤ u :=
      measureReal_Iio_le_of_forall_lt ν hu0.le fun x hx => (hlt x hx).le
    have hsum := measureReal_Iio_add_singleton ν x₀
    have hN := ae_notMem_of_measure_map hX
      (measurableSet_Ioi.inter (measurableSet_le (monotone_cdf ν).measurable measurable_const))
      (measure_setOf_lt_cdf_le_eq_zero ν x₀)
    have hae : {ω | distribTransform ν (X ω) (A ω) ≤ u} =ᵐ[P]
        (X ⁻¹' Iio x₀ ∪ (X ⁻¹' {x₀} ∩ A ⁻¹' {a | a * m ≤ d})) := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [hA, hN, hU1] with ω hAω hNω hUω
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Iio,
        mem_singleton_iff]
      constructor
      · intro h
        rcases lt_trichotomy (X ω) x₀ with hx | hx | hx
        · exact Or.inl hx
        · refine Or.inr ⟨hx, ?_⟩
          simp only [distribTransform, hx] at h
          simp only [d, m]
          linarith
        · exfalso
          have hlo : cdf ν x₀ ≤ ν.real (Iio (X ω)) :=
            (cdf_eq_real ν x₀).trans_le (measureReal_mono (Iic_subset_Iio.2 hx))
          have hm' : 0 ≤ ν.real {X ω} := measureReal_nonneg
          simp only [distribTransform] at h
          have hm0 : ν.real {X ω} = 0 := by
            have h0 : A ω * ν.real {X ω} ≤ 0 := by linarith
            exact le_antisymm (by nlinarith [hAω.1]) hm'
          have hs := measureReal_Iio_add_singleton ν (X ω)
          rw [hm0] at h hs
          simp only [mul_zero, add_zero] at h hs
          exact hNω ⟨hx, show cdf ν (X ω) ≤ cdf ν x₀ by linarith⟩
      · rintro (hx | ⟨hx, hle⟩)
        · linarith [hlt _ hx]
        · simp only [distribTransform, hx]
          simp only [d, m] at hle
          linarith
    have hT : MeasurableSet {a : ℝ | a * m ≤ d} :=
      measurableSet_le (measurable_id.mul_const m) measurable_const
    have hdisj : Disjoint (X ⁻¹' Iio x₀) (X ⁻¹' {x₀} ∩ A ⁻¹' {a | a * m ≤ d}) :=
      Set.disjoint_left.2 fun ω h1 h2 => by
        simp only [mem_preimage, mem_Iio] at h1
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff] at h2
        rw [h2.1] at h1
        exact lt_irrefl _ h1
    have h1 : P.real (X ⁻¹' Iio x₀) = ν.real (Iio x₀) := by
      rw [measureReal_def, measureReal_def, hν, Measure.map_apply hX measurableSet_Iio]
    have h2 : P.real (X ⁻¹' {x₀} ∩ A ⁻¹' {a | a * m ≤ d}) =
        m * (volume.restrict (Icc (0 : ℝ) 1)).real {a | a * m ≤ d} := by
      rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) hT,
        ENNReal.toReal_mul, ← hunif, measureReal_def, Measure.map_apply hAm hT]
      congr 1
      simp only [m, measureReal_def, hν, Measure.map_apply hX (measurableSet_singleton _)]
    rw [measureReal_congr hae, measureReal_union hdisj
      ((hX (measurableSet_singleton _)).inter (hAm hT)), h1, h2]
    rcases (measureReal_nonneg : 0 ≤ m).eq_or_lt with hm | hm
    · have hm0 : m = 0 := hm.symm
      rw [hm0, zero_mul, add_zero]
      have : ν.real {x₀} = 0 := hm0
      linarith
    · have hTI : {a : ℝ | a * m ≤ d} = Iic (d / m) := by
        ext a; simp only [mem_ofPred_eq, mem_Iic]; rw [le_div_iff₀ hm]
      have hd0 : 0 ≤ d / m := div_nonneg (by simp only [d]; linarith) hm.le
      have hd1 : d / m ≤ 1 := by
        rw [div_le_one hm]; simp only [d]; linarith
      rw [hTI, volume_restrict_real_Iic ⟨hd0, hd1⟩]
      have hmd : m * (d / m) = d := mul_div_cancel₀ d hm.ne'
      rw [hmd]
      simp only [d]
      ring
  rcases hu.1.eq_or_lt with h0 | h0
  · subst h0
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) measureReal_nonneg
    set ε' := min (ε / 2) (1 / 2) with hε'
    have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
    have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    calc P.real {ω | distribTransform ν (X ω) (A ω) ≤ 0}
        ≤ P.real {ω | distribTransform ν (X ω) (A ω) ≤ ε'} :=
          measureReal_mono fun ω hω => le_trans hω hε'0.le
      _ = ε' := hmain ε' hε'0 hε'1
      _ < 0 + ε := by linarith [min_le_left (ε / 2) (1 / 2)]
  rcases hu.2.lt_or_eq with h1 | h1
  · exact hmain u h0 h1
  · subst h1
    have : {ω | distribTransform ν (X ω) (A ω) ≤ 1} =ᵐ[P] (univ : Set Ω) := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [hU1] with ω hω
      simp only [mem_univ, iff_true]
      exact hω.trans (cdf_le_one ν _)
    rw [measureReal_congr this]
    simp

/-- **Problem 3.10.13 (i), `H = C(F, G)`** (p. 547): with `U = F(X−) + A F{X}` and
`V = G(Y−) + B G{Y}`, `A, B ∈ (0, 1]` almost surely,
`P(X ≤ x, Y ≤ y) = P(U ≤ F(x), V ≤ G(y))` for all `x`, `y`: the distribution function `C` of
`(U, V)` satisfies `H = C(F, G)`. With `measureReal_distribTransform_le` (uniform marginals of
`C`), `C` is a copula of `H`. -/
theorem measureReal_le_le_eq_distribTransform {Y B : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hA : ∀ᵐ ω ∂P, A ω ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ᵐ ω ∂P, B ω ∈ Ioc (0 : ℝ) 1) (x y : ℝ) :
    P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
      P.real {ω | distribTransform (P.map X) (X ω) (A ω) ≤ cdf (P.map X) x ∧
        distribTransform (P.map Y) (Y ω) (B ω) ≤ cdf (P.map Y) y} := by
  refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_le_iff_distribTransform_le hX hA x, ae_le_iff_distribTransform_le hY hB y]
    with ω h1 h2
  exact and_congr h1 h2

/-- For continuous `F` there are no atoms, and `F(x−) + a F{x} = F(x)`
(Problem 3.10.13 (iii): `U = F(X)`). -/
theorem distribTransform_eq_cdf (hF : Continuous (cdf ν)) (x a : ℝ) :
    distribTransform ν x a = cdf ν x := by
  have hle : ν.real (Iio x) ≤ cdf ν x :=
    (measureReal_mono Iio_subset_Iic_self).trans_eq (cdf_eq_real ν x).symm
  have hge : cdf ν x ≤ ν.real (Iio x) := by
    have ht : Tendsto (cdf ν) (𝓝[<] x) (𝓝 (cdf ν x)) :=
      hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy => ?_)
    exact (cdf_eq_real ν y).trans_le (measureReal_mono (Iic_subset_Iio.2 hy))
  have hs := measureReal_Iio_add_singleton ν x
  have h0 : ν.real {x} = 0 := by linarith
  simp only [distribTransform, h0, mul_zero, add_zero]
  linarith

omit [IsProbabilityMeasure ν] in
/-- A continuous distribution function takes every value in `(0, 1)`. -/
theorem exists_cdf_eq (hF : Continuous (cdf ν)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ x, cdf ν x = u := by
  obtain ⟨x₁, hx₁⟩ := exists_forall_cdf_lt ν hu.1
  obtain ⟨x₂, hx₂⟩ := nonempty_setOf_lt_cdf ν hu.2
  exact intermediate_value_univ x₁ x₂ hF ⟨(hx₁ x₁ le_rfl).le, le_of_lt hx₂⟩

/-- **Problem 3.10.13 (iii), uniform marginals**: for continuous `F`, `F(X)` is uniform:
`P(F(X) ≤ u) = u` for `u ∈ (0, 1)`. -/
theorem measureReal_cdf_le_of_continuous (hX : Measurable X) (hF : Continuous (cdf (P.map X)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | cdf (P.map X) (X ω) ≤ u} = u := by
  obtain ⟨x, rfl⟩ := exists_cdf_eq _ hF hu
  have h1 : ∀ᵐ ω ∂P, (fun _ : Ω => (1 : ℝ)) ω ∈ Ioc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ => ⟨one_pos, le_rfl⟩
  have hae : {ω | cdf (P.map X) (X ω) ≤ cdf (P.map X) x} =ᵐ[P] X ⁻¹' Iic x := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_le_iff_distribTransform_le hX h1 x] with ω hω
    rw [distribTransform_eq_cdf _ hF] at hω
    exact hω.symm
  rw [measureReal_congr hae, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hX measurableSet_Iic]

/-- **Problem 3.10.13 (iii)** (p. 547): if `F` and `G` are continuous, the distribution function
of `(F(X), G(Y))` is a copula of `H` (`P(X ≤ x, Y ≤ y) = P(F(X) ≤ F(x), G(Y) ≤ G(y))`), and it is
the unique one: every `C'` with `H = C'(F, G)` agrees with it on `(0, 1)²` (on the boundary of
`[0, 1]²` all copulas agree). Its marginals are uniform by `measureReal_cdf_le_of_continuous`. -/
theorem eq_of_measureReal_le_le_eq {Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hF : Continuous (cdf (P.map X))) (hG : Continuous (cdf (P.map Y))) :
    (∀ x y, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
      P.real {ω | cdf (P.map X) (X ω) ≤ cdf (P.map X) x ∧
        cdf (P.map Y) (Y ω) ≤ cdf (P.map Y) y}) ∧
    ∀ C' : ℝ × ℝ → ℝ,
      (∀ x y, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} = C' (cdf (P.map X) x, cdf (P.map Y) y)) →
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
        C' (u, v) = P.real {ω | cdf (P.map X) (X ω) ≤ u ∧ cdf (P.map Y) (Y ω) ≤ v} := by
  have h1 : ∀ᵐ ω ∂P, (fun _ : Ω => (1 : ℝ)) ω ∈ Ioc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ => ⟨one_pos, le_rfl⟩
  have key : ∀ x y, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
      P.real {ω | cdf (P.map X) (X ω) ≤ cdf (P.map X) x ∧
        cdf (P.map Y) (Y ω) ≤ cdf (P.map Y) y} := fun x y => by
    rw [measureReal_le_le_eq_distribTransform hX hY h1 h1 x y]
    simp_rw [distribTransform_eq_cdf _ hF, distribTransform_eq_cdf _ hG]
  refine ⟨key, fun C' hC' u hu v hv => ?_⟩
  obtain ⟨x, rfl⟩ := exists_cdf_eq _ hF hu
  obtain ⟨y, rfl⟩ := exists_cdf_eq _ hG hv
  rw [← hC', key]

/-- **The hint of Problem 3.10.13, when it holds**: `F⁻¹(F(x−) + a F{x}) = x` if `F{x} > 0` and
`a ∈ (0, 1]`. -/
theorem cdfLeftQuantile_distribTransform_of_pos {x a : ℝ} (hx : 0 < ν.real {x})
    (ha : a ∈ Ioc (0 : ℝ) 1) : cdfLeftQuantile (cdf ν) (distribTransform ν x a) = x := by
  have hs := measureReal_Iio_add_singleton ν x
  refine IsLeast.csInf_eq ⟨?_, fun y hy => not_lt.1 fun hyx => ?_⟩
  · simp only [mem_ofPred_eq, distribTransform]
    nlinarith [ha.2]
  · simp only [mem_ofPred_eq, distribTransform] at hy
    have : cdf ν y ≤ ν.real (Iio x) :=
      (cdf_eq_real ν y).trans_le (measureReal_mono (Iic_subset_Iio.2 hyx))
    nlinarith [ha.1]

/-- **Error in the hint of Problem 3.10.13** (p. 547): `F⁻¹(F(x−) + a F{x}) = x` fails for
`F` the distribution function of the uniform law on `{0, 1}`, `x = 1/2` and `a = 1`: there
`F(x−) + a F{x} = 1/2` and `F⁻¹(1/2) = 0`. (It fails exactly at non-atoms `x` with
`F(y) = F(x)` for some `y < x` (points of a flat other than its left end), a set of probability
zero.) -/
theorem cdfLeftQuantile_distribTransform_ne :
    distribTransform (halfDiracDiag.map Prod.fst) (1 / 2) 1 = 1 / 2 ∧
      cdfLeftQuantile (cdf (halfDiracDiag.map Prod.fst)) (1 / 2) = 0 := by
  have hreal : ∀ S : Set ℝ, MeasurableSet S →
      (halfDiracDiag.map Prod.fst).real S = halfDiracDiag.real (S ×ˢ univ) := fun S hS => by
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_fst hS, prod_univ]
  refine ⟨?_, ?_⟩
  · simp only [distribTransform]
    rw [hreal _ measurableSet_Iio, hreal _ (measurableSet_singleton _), halfDiracDiag_real,
      halfDiracDiag_real]
    norm_num
  · have hset : {x : ℝ | (1 / 2 : ℝ) ≤ cdf (halfDiracDiag.map Prod.fst) x} = Ici 0 := by
      ext x
      simp only [mem_ofPred_eq, mem_Ici, cdf_halfDiracDiag_fst]
      by_cases h0 : (0 : ℝ) ≤ x
      · by_cases h1 : (1 : ℝ) ≤ x <;> simp only [h0, h1, ↓reduceIte] <;> norm_num
      · have h1 : ¬(1 : ℝ) ≤ x := fun h => h0 (by linarith)
        simp only [h0, h1, ↓reduceIte]
        norm_num
    rw [cdfLeftQuantile, hset, csInf_Ici]

/-- Non-vacuity of Problem 3.10.13 (i) with an atom: `X` uniform on `{0, 1}` and `A` uniform on
`[0, 1]`, independent (the coordinates of a product measure); then `U = F(X−) + A F{X}` is
uniform although `F(X)` is not. -/
example {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    haveI : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
    ((halfDiracDiag.map Prod.fst).prod (volume.restrict (Icc (0 : ℝ) 1))).real
      {ω | distribTransform
        (((halfDiracDiag.map Prod.fst).prod (volume.restrict (Icc (0 : ℝ) 1))).map Prod.fst)
        ω.1 ω.2 ≤ u} = u := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine measureReal_distribTransform_le measurable_fst measurable_snd
    (indepFun_prod measurable_id measurable_id) ?_ hu
  rw [Measure.map_snd_prod, measure_univ, one_smul]

end Sklar

end EmpiricalProcess
