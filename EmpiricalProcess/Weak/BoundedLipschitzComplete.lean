/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Metrization
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Completeness of the bounded Lipschitz metric (Theorem 1.12.4, completeness, "if")

van der Vaart and Wellner (2023), Theorem 1.12.4 (p. 72; proof p. 72) and Problem 1.12.1
(p. 74), (i) ⇒ (ii).

## Main declarations

* `measureReal_le_thickening_add_dBL`: the inequality of the hint to Problem 1.12.1,
  `L(B) ≤ L'(B^δ) + δ⁻¹ d_BL(L, L')` for measurable `B` and `0 < δ ≤ 1`.
* `exists_isCompact_forall_measure_compl_le_of_cauchy`: **Problem 1.12.1, (i) ⇒ (ii)**, for
  `d_BL`-Cauchy sequences: on a complete metric space a `d_BL`-Cauchy sequence of tight Borel
  probability measures is uniformly tight.
* `exists_tendsto_dBL_of_cauchy`: **Theorem 1.12.4, completeness, "if"**: on a complete metric
  space every `d_BL`-Cauchy sequence of tight Borel probability measures converges in `d_BL` to a
  tight Borel probability measure. The "only if" direction is `completeSpace_of_dBL_complete`
  (`Weak.Metrization`).

## Deviations

* The book states completeness for the set of separable Borel probability measures. The
  statement here is for tight measures, and the limit is tight. On a complete metric space the
  two notions agree (Ulam's theorem, `isTightMeasureSet_singleton_iff_exists_isSeparable` in
  `Weak.UlamTight`); the book's form is `exists_tendsto_dBL_of_cauchy_of_isSeparable` in
  `Weak.BoundedLipschitzSeparableLaws`.
* The book passes from uniform tightness to a convergent subsequence through Prohorov's theorem
  for sequences. Here Mathlib's Prokhorov theorem (`isCompact_closure_of_isTightMeasureSet`,
  for Hausdorff spaces) gives a cluster point `Q` of the sequence in the weak topology; since
  `∫ f dPₙ` is Cauchy uniformly in `f ∈ BL₁`, this cluster point is the `d_BL` limit. No
  separability of `D` is needed.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

section Thickening

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- **The inequality of the hint to Problem 1.12.1** (p. 74): for Borel probability measures
`μ, ν`, a measurable `B` and `0 < δ ≤ 1`, `μ(B) ≤ ν(B^δ) + δ⁻¹ d_BL(μ, ν)`, through the
function `(1 − d(x, B)/δ)₊`, which lies between `1_B` and `1_{B^δ}`. -/
theorem measureReal_le_thickening_add_dBL (μ ν : Measure D) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {B : Set D} (hB : MeasurableSet B) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : μ.real B ≤ ν.real (thickening δ B) + dBL μ ν / δ := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · rw [measureReal_empty]
    have := dBL_nonneg μ ν
    positivity
  set f : D → ℝ := fun x => max 0 (1 - infDist x B / δ) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf1 : ∀ x, f x ≤ 1 := fun x => max_le zero_le_one (by
    have : 0 ≤ infDist x B / δ := div_nonneg infDist_nonneg hδ0.le
    linarith)
  have hfB : ∀ x ∈ B, f x = 1 := fun x hx => by simp [hf, infDist_zero_of_mem hx]
  have hfT : ∀ x, x ∉ thickening δ B → f x = 0 := fun x hx => by
    rw [mem_thickening_iff_infDist_lt hne, not_lt] at hx
    have : 1 ≤ infDist x B / δ := by rw [le_div_iff₀ hδ0]; linarith
    exact max_eq_left (by linarith)
  have hfc : Continuous f :=
    continuous_const.max (continuous_const.sub ((continuous_infDist_pt B).div_const δ))
  have hlip : ∀ x y, |f x - f y| ≤ dist x y / δ := by
    intro x y
    have h1 : |f x - f y| ≤ |(1 - infDist x B / δ) - (1 - infDist y B / δ)| := by
      simp only [hf]
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |infDist x B - infDist y B| ≤ dist x y := by
      have := (lipschitz_infDist_pt (s := B)).dist_le_mul x y
      rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this
    calc |f x - f y| ≤ |(1 - infDist x B / δ) - (1 - infDist y B / δ)| := h1
      _ = |infDist x B - infDist y B| / δ := by
          rw [show (1 - infDist x B / δ) - (1 - infDist y B / δ) =
            -((infDist x B - infDist y B) / δ) by ring, abs_neg, abs_div, abs_of_pos hδ0]
      _ ≤ dist x y / δ := div_le_div_of_nonneg_right h2 hδ0.le
  have hg : (fun x => δ * f x) ∈ BL1 D := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [abs_of_nonneg (mul_nonneg hδ0.le (hf0 x))]
      calc δ * f x ≤ δ * 1 := mul_le_mul_of_nonneg_left (hf1 x) hδ0.le
        _ ≤ 1 := by linarith
    · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hδ0, NNReal.coe_one, one_mul]
      calc δ * |f x - f y| ≤ δ * (dist x y / δ) := mul_le_mul_of_nonneg_left (hlip x y) hδ0.le
        _ = dist x y := by field_simp
  have hfi : ∀ (ρ : Measure D) [IsProbabilityMeasure ρ], Integrable f ρ := fun ρ _ =>
    (integrable_const (1 : ℝ)).mono' hfc.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  have h1 := abs_integral_sub_le_dBL (μ := μ) (ν := ν) hg
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hδ0] at h1
  have h2 : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ dBL μ ν / δ := by
    rw [le_div_iff₀ hδ0, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hδ0.le).trans h1
  have h3 : μ.real B ≤ ∫ x, f x ∂μ := by
    rw [← integral_indicator_one hB]
    refine integral_mono ((integrable_const 1).indicator hB) (hfi μ) fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, hfB x hx]; rfl
    · rw [indicator_of_notMem hx]; exact hf0 x
  have h4 : ∫ x, f x ∂ν ≤ ν.real (thickening δ B) := by
    rw [← integral_indicator_one isOpen_thickening.measurableSet]
    refine integral_mono (hfi ν) ((integrable_const 1).indicator
      isOpen_thickening.measurableSet) fun x => ?_
    by_cases hx : x ∈ thickening δ B
    · rw [indicator_of_mem hx]; exact hf1 x
    · rw [indicator_of_notMem hx, hfT x hx]
  linarith

omit [PseudoMetricSpace D] [OpensMeasurableSpace D] in
/-- For a probability measure, `1 − c ≤ P(A)` gives `P(Aᶜ) ≤ c`. -/
theorem measure_compl_le_ofReal {P : Measure D} [IsProbabilityMeasure P] {A : Set D}
    (hA : MeasurableSet A) {c : ℝ} (h : 1 - c ≤ P.real A) :
    P Aᶜ ≤ ENNReal.ofReal c := by
  rw [← ofReal_measureReal (μ := P) (s := Aᶜ), probReal_compl_eq_one_sub hA]
  exact ENNReal.ofReal_le_ofReal (by linarith)

omit [PseudoMetricSpace D] [OpensMeasurableSpace D] in
/-- For a probability measure, `P(Aᶜ) ≤ c` gives `1 − c ≤ P(A)`. -/
theorem one_sub_le_measureReal {P : Measure D} [IsProbabilityMeasure P] {A : Set D}
    (hA : MeasurableSet A) {c : ℝ} (hc : 0 ≤ c) (h : P Aᶜ ≤ ENNReal.ofReal c) :
    1 - c ≤ P.real A := by
  have h1 : P.real Aᶜ ≤ c := ENNReal.toReal_le_of_le_ofReal hc h
  rw [probReal_compl_eq_one_sub hA] at h1
  linarith

end Thickening

section Completeness

variable {D : Type*} [MetricSpace D] [MeasurableSpace D]

/-- **Problem 1.12.1, (i) ⇒ (ii)** (p. 74), for `d_BL`-Cauchy sequences: on a complete metric
space a `d_BL`-Cauchy sequence of tight Borel probability measures is uniformly tight. The proof
follows the book's hint. -/
theorem exists_isCompact_forall_measure_compl_le_of_cauchy [OpensMeasurableSpace D]
    [CompleteSpace D]
    (P : ℕ → Measure D) [∀ n, IsProbabilityMeasure (P n)] (htight : ∀ n, IsTightMeasureSet {P n})
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, dBL (P m) (P n) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set D, IsCompact K ∧ ∀ n, P n Kᶜ ≤ ENNReal.ofReal ε := by
  classical
  set e : ℕ → ℝ := fun m => min 1 (ε / 2 / 2 ^ m / 2) with hedef
  have he0 : ∀ m, 0 < e m := fun m => lt_min one_pos (by positivity)
  have he1 : ∀ m, e m ≤ 1 := fun m => min_le_left _ _
  have he2 : ∀ m, 2 * e m ≤ ε / 2 / 2 ^ m := fun m => by
    have := min_le_right 1 (ε / 2 / 2 ^ m / 2); simp only [hedef]; linarith
  choose N hN using fun m => hc (e m ^ 2) (by have := he0 m; positivity)
  have hK : ∀ m n, ∃ K : Set D, IsCompact K ∧ P n Kᶜ ≤ ENNReal.ofReal (e m) := fun m n => by
    obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (htight n)
      (ENNReal.ofReal (e m)) (ENNReal.ofReal_pos.2 (he0 m))
    exact ⟨K, hK, hle _ rfl⟩
  choose Kc hKc hKle using hK
  set F : ℕ → Set D := fun m => ⋃ n ∈ Finset.range (N m + 1), Kc m n with hFdef
  have hF : ∀ m, IsCompact (F m) := fun m =>
    (Finset.range (N m + 1)).isCompact_biUnion fun n _ => hKc m n
  choose G hGfin hGcov using fun m => Metric.totallyBounded_iff.1 (hF m).totallyBounded (e m)
    (he0 m)
  set A : ℕ → Set D := fun m => thickening (2 * e m) (G m) with hAdef
  have hFG : ∀ m, F m ⊆ thickening (e m) (G m) := fun m x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hGcov m hx)
    exact mem_thickening_iff.2 ⟨y, hy, hxy⟩
  have hKF : ∀ m n, n ≤ N m → Kc m n ⊆ F m := fun m n hn x hx =>
    mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hn), hx⟩
  have hPF : ∀ m n, n ≤ N m → 1 - e m ≤ (P n).real (thickening (e m) (G m)) := fun m n hn =>
    (one_sub_le_measureReal (hKc m n).isClosed.measurableSet (he0 m).le (hKle m n)).trans
      (measureReal_mono ((hKF m n hn).trans (hFG m)))
  have hPA : ∀ m n, 1 - 2 * e m ≤ (P n).real (A m) := by
    intro m n
    by_cases hn : n ≤ N m
    · refine le_trans (by linarith [he0 m]) ((hPF m n hn).trans (measureReal_mono ?_))
      exact thickening_mono (by linarith [he0 m]) _
    · have hA := measureReal_le_thickening_add_dBL (P (N m)) (P n)
        (isOpen_thickening (δ := e m) (E := G m)).measurableSet (he0 m) (he1 m)
      have hd : dBL (P (N m)) (P n) / e m < e m := by
        rw [div_lt_iff₀ (he0 m)]
        have := hN m (N m) le_rfl n (not_le.1 hn).le
        nlinarith
      have hsub : thickening (e m) (thickening (e m) (G m)) ⊆ A m := by
        refine (thickening_thickening_subset _ _ _).trans ?_
        simp only [hAdef, two_mul]; exact subset_rfl
      have := hPF m (N m) le_rfl
      linarith [measureReal_mono (μ := P n) hsub]
  -- the compact set
  set K : Set D := closure (⋂ m, A m) with hKdef
  have htb : TotallyBounded (⋂ m, A m) := by
    refine Metric.totallyBounded_iff.2 fun r hr => ?_
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (ε / 2 / r) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨G m, hGfin m, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 (mem_iInter.1 hx m)
    refine mem_iUnion₂.2 ⟨y, hy, mem_ball.2 (hxy.trans_le ?_)⟩
    have h1 := he2 m
    have h2 : ε / 2 / 2 ^ m ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hr] at hm
      linarith
    linarith
  have hKc' : IsCompact K := htb.closure.isCompact_of_isClosed isClosed_closure
  refine ⟨K, hKc', fun n => ?_⟩
  calc P n Kᶜ ≤ P n (⋂ m, A m)ᶜ := measure_mono (compl_subset_compl.2 subset_closure)
    _ = P n (⋃ m, (A m)ᶜ) := by rw [compl_iInter]
    _ ≤ ∑' m, P n (A m)ᶜ := measure_iUnion_le _
    _ ≤ ∑' m, ENNReal.ofReal (ε / 2 / 2 ^ m) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        exact (measure_compl_le_ofReal isOpen_thickening.measurableSet (hPA m n)).trans
          (ENNReal.ofReal_le_ofReal (he2 m))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (summable_geometric_two' ε),
          tsum_geometric_two']

/-- **Theorem 1.12.4, completeness, "if"** (p. 72): on a complete metric space, every
`d_BL`-Cauchy sequence of tight Borel probability measures converges in `d_BL` to a tight
Borel probability measure. (For complete `D`, tight is the same as separable.) -/
theorem exists_tendsto_dBL_of_cauchy [BorelSpace D] [CompleteSpace D] (P : ℕ → Measure D)
    [∀ n, IsProbabilityMeasure (P n)]
    (htight : ∀ n, IsTightMeasureSet {P n})
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, dBL (P m) (P n) < ε) :
    ∃ Q : Measure D, IsProbabilityMeasure Q ∧ IsTightMeasureSet {Q} ∧
      Tendsto (fun n => dBL (P n) Q) atTop (𝓝 0) := by
  classical
  let Pp : ℕ → ProbabilityMeasure D := fun n => ⟨P n, inferInstance⟩
  have hS : IsTightMeasureSet {((μ : ProbabilityMeasure D) : Measure D) | μ ∈ range Pp} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅, isCompact_empty, fun _ _ => by rw [htop]; exact le_top⟩
    obtain ⟨K, hK, hle⟩ := exists_isCompact_forall_measure_compl_le_of_cauchy P htight hc
      (ENNReal.toReal_pos hε.ne' htop)
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact (hle n).trans (ENNReal.ofReal_toReal htop).le
  have hcomp := isCompact_closure_of_isTightMeasureSet hS
  have hF : map Pp atTop ≤ 𝓟 (closure (range Pp)) :=
    tendsto_principal.2 (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  obtain ⟨Q, -, hQ⟩ := hcomp hF
  have hQ' : MapClusterPt Q atTop Pp := hQ
  -- `d_BL` convergence
  have hlim : Tendsto (fun n => dBL (P n) (Q : Measure D)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    have : Nonempty (BL1 D) := ⟨⟨fun _ => 0, fun _ => by simp,
      (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩⟩
    refine ciSup_le fun f => ?_
    set g : D →ᵇ ℝ := BL1.toBCF f.2
    have hcl : MapClusterPt (∫ x, g x ∂(Q : Measure D)) atTop
        (fun m => ∫ x, g x ∂(Pp m : Measure D)) :=
      hQ'.continuousAt_comp
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt
    by_contra hgt
    push Not at hgt
    have hev : ∀ᶠ m in atTop,
        (fun m => ∫ x, g x ∂(Pp m : Measure D)) m ∈
          {y | |∫ x, (f : D → ℝ) x ∂P n - y| ≤ ε / 2} := by
      filter_upwards [eventually_ge_atTop N] with m hm
      exact (abs_integral_sub_le_dBL f.2).trans (hN n hn m hm).le
    have hnot : ∀ᶠ y in 𝓝 (∫ x, g x ∂(Q : Measure D)),
        y ∈ {y | |∫ x, (f : D → ℝ) x ∂P n - y| ≤ ε / 2}ᶜ := by
      refine (isClosed_le (continuous_const.sub continuous_id).abs continuous_const).isOpen_compl
        |>.mem_nhds ?_
      exact not_le.2 hgt
    obtain ⟨m, hm1, hm2⟩ := (hcl.frequently hnot).and_eventually hev |>.exists
    exact hm1 hm2
  refine ⟨Q, inferInstance, ?_, hlim⟩
  -- tightness of the limit
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ => by rw [htop]; exact le_top⟩
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨K, hK, hle⟩ := exists_isCompact_forall_measure_compl_le_of_cauchy P htight hc hε'
  refine ⟨K, hK, ?_⟩
  rintro _ rfl
  set T : ℕ → Set D := fun k => thickening (1 / ((k : ℝ) + 1)) K with hT
  have hTQ : ∀ k, (Q : Measure D) (T k)ᶜ ≤ ENNReal.ofReal ε.toReal := by
    intro k
    have hδ0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hδ1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    refine measure_compl_le_ofReal isOpen_thickening.measurableSet ?_
    have hu : Tendsto (fun n => (Q : Measure D).real (T k) + dBL (P n) Q / (1 / ((k : ℝ) + 1)))
        atTop (𝓝 ((Q : Measure D).real (T k))) := by
      simpa using (hlim.div_const (1 / ((k : ℝ) + 1))).const_add ((Q : Measure D).real (T k))
    refine ge_of_tendsto' hu fun n => ?_
    have h1 := measureReal_le_thickening_add_dBL (P n) (Q : Measure D)
      hK.isClosed.measurableSet hδ0 hδ1
    have h2 := one_sub_le_measureReal hK.isClosed.measurableSet hε'.le (hle n)
    linarith
  have hmono : Monotone fun k => (T k)ᶜ := by
    intro a b hab
    refine compl_subset_compl.2 (thickening_mono ?_ K)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hU : (⋃ k, (T k)ᶜ) = Kᶜ := by
    rw [← compl_iInter]
    congr 1
    refine Subset.antisymm (fun x hx => ?_) fun x hx => mem_iInter.2 fun k =>
      self_subset_thickening Nat.one_div_pos_of_nat K hx
    rw [← hK.isClosed.closure_eq, closure_eq_iInter_thickening]
    refine mem_iInter₂.2 fun δ hδ => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact thickening_mono hk.le K (mem_iInter.1 hx k)
  have := tendsto_measure_iUnion_atTop (μ := (Q : Measure D)) hmono
  rw [hU] at this
  exact (le_of_tendsto' this hTQ).trans (ENNReal.ofReal_toReal htop).le

end Completeness

end EmpiricalProcess
