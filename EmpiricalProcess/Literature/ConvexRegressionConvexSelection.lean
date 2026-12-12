/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.ConvexRegressionLipschitzSelection
import EmpiricalProcess.Literature.ConvexRegressionExistence

/-!
# Measurable least squares selections over the convex class `C(Ω)`

G. Kur, F. Gao, A. Guntuboyina and B. Sen, *Convex regression in multidimensions: suboptimality
of least squares estimators*, Ann. Statist. 52 (2024), 2791–2815. The least squares estimator
over `C(Ω)`, the convex functions on `Ω`, is any minimizer of `∑ᵢ (Yᵢ − f(Xᵢ))²` over
`f ∈ C(Ω)` (display (2), p. 2791). The paper takes the existence of a measurable version for
granted. This file constructs a least squares selection over `C(Ω)` jointly Borel in (design,
responses, point), for a compact convex `Ω` in a second countable real normed space and every
design (repeated points and points off `Ω` allowed).

## Construction

1. *Existence for every design* (`exists_isLSE_convexClass_of_any_design`): the criterion over
   the design points in `Ω` is a least squares problem over `C(Ω)` for the subdesign of those
   points, which has a solution (`exists_isLSE_convexClass`); off `Ω` the estimator is the mean
   of the responses at the repeated design points (`pointMean`).
2. *Every member of `C(Ω)` is matched at the design by a bounded Lipschitz one*
   (`exists_mem_boundedLipschitzConvexClass_eq_on_design`): the values of `g ∈ C(Ω)` at the
   design points in `Ω` are those of a maximum of finitely many affine functions with
   continuous slopes (subgradients at the design, from Farkas' lemma,
   `exists_subgradient_of_isEnvelopeConsistent`), which is bounded and Lipschitz on the compact
   `Ω`; hence `g` agrees on the design with a member of `C^N_N(Ω)` for some `N ∈ ℕ`.
3. *Selection*: with `f̂_N` the measurable selection over `C^N_N(Ω)`
   (`exists_isLSESelection_boundedLipschitzConvexClass`) and `crit_N(x, Y)` its criterion,
   the estimator is `f̂_k` with `k(x, Y)` the least `N` for which `crit_N` is minimal over `ℕ`.
   A minimal `N` exists by 1 and 2, `k` is measurable (`measurable_find`), and `f̂_k` is a least
   squares estimator over `C(Ω)` by 2.

## Main results

* `exists_isLSE_convexClass_of_any_design`: a least squares estimator over `C(Ω)` for a convex
  `Ω` and any finite design, possibly with points off `Ω`.
* `exists_mem_boundedLipschitzConvexClass_eq_on_design`.
* `exists_isLSESelection_convexClass`: **a jointly measurable least squares selection over
  `C(Ω)`** for compact convex `Ω`; `exists_isLSESelection_convexClass_of_isNormalizedBody` for
  the normalized bodies of display (3), p. 2792.

## Scope

The selection is the library's own construction. No statement of the paper is a random-design
risk over `C(Ω)` (the random-design Theorem 3.1 concerns `C^B(Ω)`, `C^B_L(Ω)` and `C_L(Ω)`);
the selection is recorded for completeness and for random-design statements over `C(Ω)`.
-/

namespace EmpiricalProcess.ConvexRegression

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {Ω : Set E}

/-! ### Existence for every design -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
open Classical in
/-- The criterion over the design points in `Ω` equals the least squares criterion of the
subdesign of those points, enumerated by `Fin m`. -/
theorem insideCrit_eq_sumSq_subdesign (Ω : Set E) (x : Fin n → E) (Y : Fin n → ℝ)
    (e : Fin (Fintype.card {i // x i ∈ Ω}) ≃ {i // x i ∈ Ω}) (g : E → ℝ) :
    insideCrit Ω x Y g = sumSq (fun k => x (e k)) (fun k => Y (e k)) g := by
  unfold insideCrit sumSq
  calc ∑ i, (if x i ∈ Ω then (1 : ℝ) else 0) * (Y i - g (x i)) ^ 2
      = ∑ i ∈ Finset.univ.filter fun i => x i ∈ Ω, (Y i - g (x i)) ^ 2 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ s : {i // x i ∈ Ω}, (Y s - g (x s)) ^ 2 :=
        Finset.sum_subtype _ (fun i => by simp) (fun i => (Y i - g (x i)) ^ 2)
    _ = ∑ k, (Y (e k) - g (x (e k))) ^ 2 :=
        (Fintype.sum_equiv e _ _ fun _ => rfl).symm

open Classical in
/-- **Existence of the convex least squares estimator for every design**: for a convex `Ω`,
any design `x` (points off `Ω` and repeated points allowed) and any responses `Y`, there is a
least squares estimator over `C(Ω)`. This extends `exists_isLSE_convexClass`, which requires
the design to lie in `Ω`. -/
theorem exists_isLSE_convexClass_of_any_design (hΩ : Convex ℝ Ω) (x : Fin n → E)
    (Y : Fin n → ℝ) : ∃ f, IsLSE (convexClass Ω) x Y f := by
  set e := (Fintype.equivFin {i // x i ∈ Ω}).symm
  obtain ⟨f, hf, -⟩ := exists_isLSE_convexClass hΩ (x := fun k => x (e k)) (fun k => (e k).2)
    (fun k => Y (e k))
  set est : E → ℝ := fun z => if z ∈ Ω then f z else pointMean x Y z with hest
  have hEq : EqOn est f Ω := fun z hz => by simp [hest, hz]
  refine ⟨est, hf.1.congr hEq.symm, fun g hg => ?_⟩
  set ν : E → ℝ := fun z => if z ∈ Ω then 0 else 1 with hν
  have hsplit : ∀ h : E → ℝ, sumSq x Y h =
      insideCrit Ω x Y h + ∑ i, ν (x i) * (Y i - h (x i)) ^ 2 := by
    intro h
    unfold sumSq insideCrit
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ Ω <;> simp [hν, hi]
  have hin : insideCrit Ω x Y est = insideCrit Ω x Y f := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ Ω <;> simp [hest, hi]
  have hout : ∑ i, ν (x i) * (Y i - est (x i)) ^ 2 =
      ∑ i, ν (x i) * (Y i - pointMean x Y (x i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ Ω <;> simp [hest, hν, hi]
  have h1 : insideCrit Ω x Y est ≤ insideCrit Ω x Y g := by
    rw [hin, insideCrit_eq_sumSq_subdesign Ω x Y e, insideCrit_eq_sumSq_subdesign Ω x Y e]
    exact hf.2 g hg
  have h2 := sum_mul_sub_pointMean_sq_le x Y (ν := ν)
    (fun z => by simp only [hν]; split_ifs <;> norm_num) g
  rw [hsplit est, hsplit g, hout]
  linarith

/-! ### Matching a convex function at the design by a bounded Lipschitz one -/

open Classical in
/-- **Every member of `C(Ω)` agrees at the design with a member of some `C^N_N(Ω)`**: for a
compact convex `Ω`, `g ∈ C(Ω)` and a design `x`, there are `N ∈ ℕ` and `h ∈ C^N_N(Ω)` with
`h(xᵢ) = g(xᵢ)` for every `i`. On `Ω`, `h` is a maximum of affine functions through the values
of `g` at the design points in `Ω` (with subgradients from Farkas' lemma); off `Ω`, `h = g`. -/
theorem exists_mem_boundedLipschitzConvexClass_eq_on_design (hΩc : Convex ℝ Ω)
    (hΩ : IsCompact Ω) {g : E → ℝ} (hg : g ∈ convexClass Ω) (x : Fin n → E) :
    ∃ N : ℕ, ∃ h ∈ boundedLipschitzConvexClass Ω N N, ∀ i, h (x i) = g (x i) := by
  by_cases hin : ∃ i₀, x i₀ ∈ Ω
  swap
  · push Not at hin
    refine ⟨0, fun z => if z ∈ Ω then 0 else g z, ⟨⟨(convexOn_const 0 hΩc).congr
      fun z hz => by simp [hz], fun z hz => by simp [hz]⟩, (convexOn_const 0 hΩc).congr
      fun z hz => by simp [hz], fun y hy z hz => by simp [hy, hz]⟩, fun i => by simp [hin i]⟩
  obtain ⟨i₀, hi₀⟩ := hin
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  set x' : Fin n → E := fun j => if x j ∈ Ω then x j else x i₀ with hx'
  have hx'Ω : ∀ j, x' j ∈ Ω := fun j => by
    by_cases hj : x j ∈ Ω <;> simp [hx', hj, hi₀]
  have hcons := isEnvelopeConsistent_of_convexOn hg hx'Ω
  choose s hs using exists_subgradient_of_isEnvelopeConsistent hcons
  set a : E → ℝ := fun z => Finset.univ.sup' hn fun i => g (x' i) + s i (z - x' i) with ha
  set M : ℝ := ∑ i, ‖s i‖ with hM
  have hsM : ∀ i, ‖s i‖ ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => ‖s i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hconv : ConvexOn ℝ univ a := by
    refine ⟨convex_univ, fun z _ w _ p q hp hq hpq => ?_⟩
    simp only [smul_eq_mul, ha]
    refine Finset.sup'_le _ _ fun i _ => ?_
    have hz := Finset.le_sup' (fun i => g (x' i) + s i (z - x' i)) (Finset.mem_univ i)
    have hw := Finset.le_sup' (fun i => g (x' i) + s i (w - x' i)) (Finset.mem_univ i)
    have e : g (x' i) + s i (p • z + q • w - x' i) =
        p * (g (x' i) + s i (z - x' i)) + q * (g (x' i) + s i (w - x' i)) := by
      have hxi : x' i = p • x' i + q • x' i := by rw [← add_smul, hpq, one_smul]
      have : p • z + q • w - x' i = p • (z - x' i) + q • (w - x' i) := by
        rw [smul_sub, smul_sub]
        conv_lhs => rw [hxi]
        abel
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination (-(g (x' i))) * hpq
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hz hp) (mul_le_mul_of_nonneg_left hw hq)
  have hval : ∀ j, a (x' j) = g (x' j) := by
    intro j
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => hs i j) ?_
    have := Finset.le_sup' (fun i => g (x' i) + s i (x' j - x' i)) (Finset.mem_univ j)
    rw [sub_self, map_zero, add_zero] at this
    exact this
  have hlip : ∀ y z, a y ≤ a z + M * dist y z := by
    intro y z
    refine Finset.sup'_le _ _ fun i _ => ?_
    have h1 := Finset.le_sup' (fun i => g (x' i) + s i (z - x' i)) (Finset.mem_univ i)
    have h2 : s i (y - x' i) = s i (z - x' i) + s i (y - z) := by
      rw [← map_add]; congr 1; abel
    have h3 : s i (y - z) ≤ M * dist y z := by
      calc s i (y - z) ≤ ‖s i (y - z)‖ := Real.le_norm_self _
        _ ≤ ‖s i‖ * ‖y - z‖ := (s i).le_opNorm _
        _ ≤ M * dist y z := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hsM i) (norm_nonneg _)
    have : a z = Finset.univ.sup' hn fun i => g (x' i) + s i (z - x' i) := rfl
    rw [this]
    linarith
  have hcont : Continuous a :=
    (LipschitzWith.of_le_add_mul (Real.toNNReal M) fun y z => by
      rw [Real.coe_toNNReal _ hM0]; exact hlip y z).continuous
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hcont.continuousOn
  set h : E → ℝ := fun z => if z ∈ Ω then a z else g z with hh
  have hEq : EqOn h a Ω := fun z hz => by simp [hh, hz]
  have hconvΩ : ConvexOn ℝ Ω h := (hconv.subset (subset_univ _) hΩc).congr hEq.symm
  refine ⟨⌈max C M⌉₊, h, ⟨⟨hconvΩ, fun z hz => ?_⟩, hconvΩ, fun y hy z hz => ?_⟩, fun i => ?_⟩
  · rw [hEq hz]
    exact ((Real.norm_eq_abs _).symm.le.trans (hC z hz)).trans
      ((le_max_left C M).trans (Nat.le_ceil _))
  · rw [hEq hy, hEq hz]
    have hMN : M ≤ ⌈max C M⌉₊ := (le_max_right C M).trans (Nat.le_ceil _)
    have hd := dist_nonneg (x := y) (y := z)
    refine abs_sub_le_iff.2 ⟨?_, ?_⟩
    · have := hlip y z
      nlinarith
    · have := hlip z y
      rw [dist_comm] at this
      nlinarith
  · by_cases hi : x i ∈ Ω
    · have := hval i
      simp only [hx', hi, ↓reduceIte] at this
      simp [hh, hi, this]
    · simp [hh, hi]

/-! ### The measurable selection -/

open Classical in
/-- **A measurable least squares selection over `C(Ω)`** (display (2), p. 2791): for a compact
convex `Ω` in a second countable real normed space, some estimator `(x, Y, z) ↦ f̂(x, Y)(z)`,
jointly measurable in (design, responses, point), is a least squares estimator over `C(Ω)` for
every design and every response (`IsLSESelection`). Design points outside `Ω` and repeated
design points are allowed. The estimator is the measurable selection over `C^N_N(Ω)` with the
least `N ∈ ℕ` minimizing its criterion. -/
theorem exists_isLSESelection_convexClass [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hΩc : Convex ℝ Ω) (hΩ : IsCompact Ω) :
    ∃ est : (Fin n → E) → (Fin n → ℝ) → E → ℝ, IsLSESelection (convexClass Ω) est := by
  choose est hest using fun N : ℕ =>
    exists_isLSESelection_boundedLipschitzConvexClass (n := n) hΩc hΩ (Nat.cast_nonneg N)
      (Nat.cast_nonneg N)
  set crit : ℕ → (Fin n → E) × (Fin n → ℝ) → ℝ := fun N w => sumSq w.1 w.2 (est N w.1 w.2)
    with hcrit
  have hcritm : ∀ N, Measurable (crit N) := by
    intro N
    refine Finset.measurable_sum _ fun i _ => ?_
    refine (((measurable_pi_apply i).comp measurable_snd).sub ?_).pow_const 2
    exact (hest N).1.comp (measurable_fst.prodMk (measurable_snd.prodMk
      ((measurable_pi_apply i).comp measurable_fst)))
  have hmemC : ∀ N (w : (Fin n → E) × (Fin n → ℝ)), est N w.1 w.2 ∈ convexClass Ω :=
    fun N w => ((hest N).2 w.1 w.2).1.1.1
  have hmatch : ∀ w : (Fin n → E) × (Fin n → ℝ), ∀ g ∈ convexClass Ω,
      ∃ N, crit N w ≤ sumSq w.1 w.2 g := by
    intro w g hg
    obtain ⟨N, h, hh, hhg⟩ := exists_mem_boundedLipschitzConvexClass_eq_on_design hΩc hΩ hg w.1
    refine ⟨N, ((hest N).2 w.1 w.2).2 h hh |>.trans_eq ?_⟩
    unfold sumSq
    exact Finset.sum_congr rfl fun i _ => by rw [hhg i]
  have hex : ∀ w : (Fin n → E) × (Fin n → ℝ), ∃ N, ∀ M, crit N w ≤ crit M w := by
    intro w
    obtain ⟨f, hf⟩ := exists_isLSE_convexClass_of_any_design hΩc w.1 w.2
    obtain ⟨N, hN⟩ := hmatch w f hf.1
    exact ⟨N, fun M => hN.trans (hf.2 _ (hmemC M w))⟩
  have hk : Measurable fun w => Nat.find (hex w) :=
    measurable_find hex fun N => by
      have : {w | ∀ M, crit N w ≤ crit M w} = ⋂ M, {w | crit N w ≤ crit M w} := by
        ext; simp
      rw [this]
      exact MeasurableSet.iInter fun M => measurableSet_le (hcritm N) (hcritm M)
  refine ⟨fun x Y z => est (Nat.find (hex (x, Y))) x Y z,
    IsMeasurableEstimator.comp_nat_index (fun N => (hest N).1) hk, fun x Y => ⟨?_, ?_⟩⟩
  · exact hmemC _ (x, Y)
  · intro g hg
    obtain ⟨N, hN⟩ := hmatch (x, Y) g hg
    exact (Nat.find_spec (hex (x, Y)) N).trans hN

/-- **Measurable least squares selections over `C(Ω)` on normalized bodies**: on a normalized
body `Ω ⊆ ℝᵈ` (display (3), p. 2792), for every sample size, `C(Ω)` has a least squares
selection jointly measurable in (design, responses, point). -/
theorem exists_isLSESelection_convexClass_of_isNormalizedBody {d : ℕ} {r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsNormalizedBody r Ω) (n : ℕ) :
    ∃ est : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsLSESelection (convexClass Ω) est :=
  exists_isLSESelection_convexClass h.1 h.isCompact

/-- A concrete instance: the closed unit disc in `ℝ²` with three design points has a measurable
least squares selection over `C(Ω)`. -/
example :
    ∃ est : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsLSESelection (convexClass (Metric.closedBall 0 1)) est :=
  exists_isLSESelection_convexClass (convex_closedBall 0 1) (isCompact_closedBall 0 1)

end EmpiricalProcess.ConvexRegression
