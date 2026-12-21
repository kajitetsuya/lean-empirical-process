/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalCopulaRotation

/-!
# Tail obstruction for the smooth rotation-copula process

The closure of finitely supported sequences in `ℓ^∞(ℕ)` is incompatible with
a uniform positive lower bound for every fixed-coordinate marginal. The
criterion is expressed using bounded continuous tests and outer expectations.
-/

namespace EmpiricalProcess.RandomEmpirical

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

private theorem rotation_infDist_iUnion_tail_eq_zero (z : LInf ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hz : ∀ k : ℕ, |z k| ≤ A / (k + 1)) :
    infDist z (⋃ M : ℕ, {y : LInf ℕ | ∀ k, M ≤ k → y k = 0}) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) infDist_nonneg
  obtain ⟨M, hM⟩ := exists_nat_gt (A / δ)
  set t : LInf ℕ := ∑ k ∈ Finset.range M, lp.single ∞ k (z k) with ht
  have htj : ∀ j, t j = if j ∈ Finset.range M then z j else 0 := fun j => by
    rw [ht, FunLike.coe_sum, Finset.sum_apply]
    simp only [lp.single_apply]
    exact Finset.sum_pi_single j (fun k => z k) _
  have htU : t ∈ ⋃ M : ℕ, {y : LInf ℕ | ∀ k, M ≤ k → y k = 0} :=
    mem_iUnion.2 ⟨M, fun k hk => by
      rw [htj]
      simp only [Finset.mem_range, ite_eq_right_iff]
      intro h
      omega⟩
  refine (infDist_le_dist_of_mem htU).trans ?_
  rw [dist_eq_norm, zero_add]
  refine lp.norm_le_of_forall_le hδ.le fun j => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, htj]
  split_ifs with hj
  · simp [hδ.le]
  · rw [sub_zero, Real.norm_eq_abs]
    refine (hz j).trans ?_
    have hjM : (M : ℝ) ≤ j := by
      simp only [Finset.mem_range, not_lt] at hj
      exact_mod_cast hj
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    rw [div_le_iff₀ hj1]
    rw [div_lt_iff₀ hδ] at hM
    nlinarith

/-- `|zₖ| ≤ d(z, {y : yⱼ = 0 for j ≥ M})` for `k ≥ M`. -/
private theorem rotation_abs_le_infDist_tail (z : LInf ℕ) {M k : ℕ} (hk : M ≤ k) :
    |z k| ≤ infDist z {y : LInf ℕ | ∀ j, M ≤ j → y j = 0} := by
  refine (le_infDist (s := {y : LInf ℕ | ∀ j, M ≤ j → y j = 0})
    ⟨0, fun j _ => rfl⟩).2 fun y hy => ?_
  rw [dist_eq_norm]
  have := lp.norm_apply_le_norm ENNReal.top_ne_zero (z - y) k
  rwa [FunLike.coe_sub, Pi.sub_apply, hy k hk, sub_zero, Real.norm_eq_abs] at this

/-- A process with paths decaying in the coordinate index has no weak `ℓ^∞` limit
if every fixed-coordinate marginal has a common positive-probability deviation.
The events and the eventual lower-bound time may depend on the sample size and
coordinate respectively. The deviation size and probability are fixed. -/
theorem not_weakConv_of_c0_coordinate_events {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → LInf ℕ}
    {A : ℕ → ℝ} (hA : ∀ n, 0 ≤ A n)
    (hZ : ∀ n ω k, |Z n ω k| ≤ A n / (k + 1))
    {E : ℕ → Set Ω} (hEm : ∀ n, MeasurableSet (E n))
    (hP : ∃ η : ℝ≥0∞, 0 < η ∧ ∀ᶠ n in atTop, η < μ (E n))
    {c : ℝ} (hc : 0 < c)
    (hcoord : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ ω ∈ E n, c ≤ |Z n ω M|)
    (ν : Measure (LInf ℕ)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) Z atTop ν := by
  intro hW
  let S : ℕ → Set (LInf ℕ) := fun M => {y | ∀ k, M ≤ k → y k = 0}
  let U : Set (LInf ℕ) := ⋃ M : ℕ, S M
  have hZU : ∀ n ω, infDist (Z n ω) U = 0 := fun n ω =>
    rotation_infDist_iUnion_tail_eq_zero (Z n ω) (hA n) (hZ n ω)
  have hint0 : ∫ z, copulaAtomCutoff U 1 z ∂ν = 0 := by
    have h := hW (copulaAtomCutoff U 1)
    have hz : ∀ n, outerExp μ (fun ω => copulaAtomCutoff U 1 (Z n ω)) = 0 := fun n => by
      have he : (fun ω => copulaAtomCutoff U 1 (Z n ω)) = fun _ => 0 := by
        funext ω
        rw [copulaAtomCutoff_apply, hZU, abs_one, min_eq_left zero_le_one]
      rw [he, outerExp_const]
    simp only [hz] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hae : ∀ᵐ z ∂ν, infDist z U = 0 := by
    have hnn : 0 ≤ fun z => copulaAtomCutoff U 1 z := fun z => by
      show (0 : ℝ) ≤ copulaAtomCutoff U 1 z
      rw [copulaAtomCutoff_apply]
      exact le_min infDist_nonneg (abs_nonneg _)
    have hzero := (integral_eq_zero_iff_of_nonneg hnn
      ((copulaAtomCutoff U 1).integrable ν)).1 hint0
    filter_upwards [hzero] with z hz
    rw [copulaAtomCutoff_apply, abs_one, Pi.zero_apply] at hz
    rcases min_eq_iff.1 hz with h | h
    · exact h.1
    · exact False.elim (one_ne_zero h.1)
  have hlim0 : Tendsto (fun M : ℕ => ∫ z, copulaAtomCutoff (S M) c z ∂ν) atTop (𝓝 0) := by
    have hpt : ∀ᵐ z ∂ν, Tendsto (fun M : ℕ => copulaAtomCutoff (S M) c z) atTop (𝓝 0) := by
      filter_upwards [hae] with z hz
      have hU0 : U.Nonempty := ⟨0, mem_iUnion.2 ⟨0, fun k _ => rfl⟩⟩
      have hd : Tendsto (fun M : ℕ => infDist z (S M)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨y, hyU, hyd⟩ := (infDist_lt_iff hU0).1 (hz.trans_lt hδ)
        obtain ⟨M₀, hM₀⟩ := mem_iUnion.1 hyU
        refine ⟨M₀, fun M hM => ?_⟩
        have hyS : y ∈ S M := fun k hk => hM₀ k (hM.trans hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
        exact (infDist_le_dist_of_mem hyS).trans_lt hyd
      refine squeeze_zero (fun M => ?_) (fun M => ?_) hd
      · rw [copulaAtomCutoff_apply]
        exact le_min infDist_nonneg (abs_nonneg _)
      · rw [copulaAtomCutoff_apply]
        exact min_le_left _ _
    have h := tendsto_integral_of_dominated_convergence (fun _ => |c|)
      (fun M => (copulaAtomCutoff (S M) c).continuous.aestronglyMeasurable)
      (integrable_const _) (fun M => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, copulaAtomCutoff_apply,
          abs_of_nonneg (le_min infDist_nonneg (abs_nonneg _))]
        exact min_le_right _ _) hpt
    simpa using h
  obtain ⟨η, hη, hev⟩ := hP
  have hηtop : η ≠ ⊤ := by
    obtain ⟨n, hn⟩ := hev.exists
    exact (hn.trans_le prob_le_one).ne_top
  have hlow : ∀ M : ℕ, c * η.toReal ≤ ∫ z, copulaAtomCutoff (S M) c z ∂ν := by
    intro M
    refine ge_of_tendsto (hW (copulaAtomCutoff (S M) c)) ?_
    filter_upwards [hev, hcoord M] with n hn hcn
    let T : Ω → ℝ := (E n).indicator fun _ => c
    have hTle : T ≤ fun ω => copulaAtomCutoff (S M) c (Z n ω) := by
      intro ω
      change T ω ≤ copulaAtomCutoff (S M) c (Z n ω)
      by_cases hω : ω ∈ E n
      · rw [show T ω = c from indicator_of_mem hω _, copulaAtomCutoff_apply, abs_of_pos hc]
        exact le_min ((hcn ω hω).trans (rotation_abs_le_infDist_tail (Z n ω) (le_refl M))) le_rfl
      · rw [show T ω = 0 from indicator_of_notMem hω _, copulaAtomCutoff_apply]
        exact le_min infDist_nonneg (abs_nonneg _)
    have hTb : IsBoundedMap T := ⟨c, fun ω => by
      by_cases hω : ω ∈ E n
      · rw [show T ω = c from indicator_of_mem hω _, abs_of_pos hc]
      · rw [show T ω = 0 from indicator_of_notMem hω _, abs_zero]
        exact hc.le⟩
    have hCb : IsBoundedMap fun ω => copulaAtomCutoff (S M) c (Z n ω) := ⟨c, fun ω => by
      change |copulaAtomCutoff (S M) c (Z n ω)| ≤ c
      rw [copulaAtomCutoff_apply, abs_of_nonneg (le_min infDist_nonneg (abs_nonneg _)),
        abs_of_pos hc]
      exact min_le_right _ _⟩
    refine le_trans ?_ (outerExp_mono hTb hCb hTle)
    rw [outerExp_eq_integral hTb (measurable_const.indicator (hEm n)),
      show T = (E n).indicator (fun _ => c) from rfl,
      integral_indicator_const _ (hEm n), smul_eq_mul]
    have hreal := ENNReal.toReal_mono (measure_ne_top μ (E n)) hn.le
    calc c * η.toReal ≤ c * (μ (E n)).toReal := mul_le_mul_of_nonneg_left hreal hc.le
      _ = _ := mul_comm _ _
  have hfin := ge_of_tendsto hlim0 (Eventually.of_forall hlow)
  have hpos : 0 < c * η.toReal := mul_pos hc (ENNReal.toReal_pos hη.ne' hηtop)
  linarith

private theorem rotation_scalar_lower_bound {r m s : ℝ} (hr : 0 < r) (hm : 0 < m)
    (h1 : (1 / 4 : ℝ) < |r * (s - 1 / 2)|) (h2 : |r * (s - 1 / 2)| < 1)
    (hc : m ^ 2 / (12 * r ^ 2) ≤ 1 / 32) :
    (1 / 16 : ℝ) ≤ |-r * Real.sin (m * (s - 1 / 2)) / (2 * m)| := by
  let d := s - 1 / 2
  let h := r * d
  let e := r / (2 * m) * (Real.sin (m * d) - m * d)
  have hdabs : |d| = |h| / r := by dsimp [h]; rw [abs_mul, abs_of_pos hr]; field_simp
  have he : |e| ≤ m ^ 2 / (12 * r ^ 2) := by
    have hs := Real.abs_sub_sin_le (m * d)
    rw [abs_sub_comm] at hs
    calc |e| = r / (2 * m) * |Real.sin (m * d) - m * d| := by
          rw [show e = r / (2 * m) * (Real.sin (m * d) - m * d) from rfl,
            abs_mul, abs_of_pos (by positivity)]
      _ ≤ r / (2 * m) * (|m * d| ^ 3 / 6) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = m ^ 2 * |h| ^ 3 / (12 * r ^ 2) := by
          rw [abs_mul, abs_of_pos hm, hdabs]
          field_simp
          ring
      _ ≤ m ^ 2 / (12 * r ^ 2) := by
          gcongr
          calc m ^ 2 * |h| ^ 3 ≤ m ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg h) h2.le) (sq_nonneg m)
            _ = m ^ 2 := mul_one _
  have heq : h / 2 = r * Real.sin (m * d) / (2 * m) - e := by
    dsimp [h, e]
    field_simp
    ring
  have htri : |h| / 2 ≤ |r * Real.sin (m * d) / (2 * m)| + |e| := by
    calc |h| / 2 = |h / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = |r * Real.sin (m * d) / (2 * m) - e| := by rw [heq]
      _ ≤ _ := abs_sub _ _
  have hneg : |-r * Real.sin (m * d) / (2 * m)| =
      |r * Real.sin (m * d) / (2 * m)| := by
    rw [neg_mul, neg_div, abs_neg]
  rw [hneg]
  change (1 / 4 : ℝ) < |h| at h1
  linarith

private theorem sin_rotation_period (k : ℕ) (s : ℝ) :
    Real.sin (copulaRotationFrequency k * s) =
      Real.sin (copulaRotationFrequency k * (s - 1 / 2)) := by
  have he : copulaRotationFrequency k * s = copulaRotationFrequency k * (s - 1 / 2) +
      ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold copulaRotationFrequency
    push_cast
    ring
  rw [he, Real.sin_add_nat_mul_two_pi]

/-- The smooth empirical-copula process for the rotation law has no weak limit
in `ℓ^∞(ℕ)`, although both coordinate marginals are uniform and the test class
meets the smoothness, derivative and entropy assumptions of Corollary 3.13.21. -/
theorem not_weakConv_copulaRotationProc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2 → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hP : μ.map (X 0) = copulaRotationLaw)
    (ν : Measure (LInf ℕ)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) (copulaRotationProc X) atTop ν := by
  let B : ℕ → Ω → Fin 1 → ℝ := fun i ω => copulaRotationAtom (X i ω)
  have hBm : ∀ i, Measurable (B i) := fun i => measurable_copulaRotationAtom.comp (hX i)
  have hBind : iIndepFun B μ := hind.comp (fun _ => copulaRotationAtom)
    (fun _ => measurable_copulaRotationAtom)
  have hBid : ∀ i, IdentDistrib (B i) (B 0) μ μ :=
    fun i => (hid i).comp measurable_copulaRotationAtom
  have hBP : μ.map (B 0) = copulaAtomLaw := by
    rw [show B 0 = copulaRotationAtom ∘ X 0 from rfl,
      ← Measure.map_map measurable_copulaRotationAtom (hX 0), hP, copulaRotationLaw_map_atom]
  let Ω₀ := {ω | ∀ i, X i ω ∈ copulaRotationSupport}
  have hΩm : MeasurableSet Ω₀ := by
    have he : Ω₀ = ⋂ i, X i ⁻¹' copulaRotationSupport := by ext ω; simp [Ω₀]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_copulaRotationSupport.preimage (hX i)
  have hΩc : μ Ω₀ᶜ = 0 := by
    apply ae_iff.1
    refine ae_all_iff.2 fun i => ?_
    have hz : (μ.map (X i)) copulaRotationSupportᶜ = 0 := by
      rw [(hid i).map_eq, hP, copulaRotationLaw_compl_support]
    rw [Measure.map_apply (hX i) measurableSet_copulaRotationSupport.compl] at hz
    exact ae_iff.2 hz
  let E : ℕ → Set Ω := fun n => {ω | (1 / 4 : ℝ) <
    |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => B i ω) - 1 / 2)| ∧
    |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => B i ω) - 1 / 2)| < 1} ∩ Ω₀
  have hEm : ∀ n, MeasurableSet (E n) := by
    intro n
    have hf : Measurable fun ω =>
        |Real.sqrt n * (copulaAtomFrac (fun i : Fin n => B i ω) - 1 / 2)| :=
      continuous_abs.measurable.comp
        (measurable_const.mul ((measurable_copulaAtomFrac hBm n).sub_const (1 / 2)))
    exact ((measurableSet_lt (measurable_const (a := (1 / 4 : ℝ))) hf).inter
      (measurableSet_lt hf (measurable_const (a := (1 : ℝ))))).inter hΩm
  have hPos : ∃ η : ℝ≥0∞, 0 < η ∧ ∀ᶠ n in atTop, η < μ (E n) := by
    obtain ⟨η, hη, hev⟩ := copulaAtom_eventually_lt_measure hBm hBind hBid hBP
    refine ⟨η, hη, hev.mono fun n hn => ?_⟩
    change η < μ (_ ∩ Ω₀)
    rw [measure_inter_conull hΩc]
    exact hn
  apply not_weakConv_of_c0_coordinate_events (fun n => Real.sqrt_nonneg n)
    (copulaRotationProc_decay X) hEm hPos (c := 1 / 16) (by norm_num) ?_ ν
  intro M
  let m := copulaRotationFrequency M
  have hm : 0 < m := by unfold m copulaRotationFrequency; positivity
  have hrate : Tendsto (fun n : ℕ => m ^ 2 / (12 * Real.sqrt n ^ 2)) atTop (𝓝 0) := by
    have he : (fun n : ℕ => m ^ 2 / (12 * Real.sqrt n ^ 2)) =
        fun n : ℕ => (m ^ 2 / 12) / (n : ℝ) := by
      funext n
      rw [Real.sq_sqrt (Nat.cast_nonneg n), div_div]
    rw [he]
    exact tendsto_const_div_atTop_nhds_zero_nat _
  have hev := (tendsto_order.1 hrate).2 (1 / 32) (by norm_num)
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0 ω hω
  rw [copulaRotationProc_apply, copulaRotation_statistic_eq hn0 (fun i => hω.2 i),
    sin_rotation_period]
  have hfrac : copulaRotationFrac (fun i : Fin n => X i ω) =
      copulaAtomFrac (fun i : Fin n => B i ω) := copulaRotationFrac_eq_atomFrac _
  refine rotation_scalar_lower_bound (Real.sqrt_pos.2 (by exact_mod_cast hn0)) hm ?_ ?_ hn.le
  · simpa only [hfrac] using hω.1.1
  · simpa only [hfrac] using hω.1.2

/-- Canonical i.i.d. model for the continuous-marginal failure, with all sample
hypotheses discharged. -/
theorem not_weakConv_copulaRotationProc_canon (ν : Measure (LInf ℕ)) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => canonLaw copulaRotationLaw)
      (copulaRotationProc canonSample) atTop ν :=
  not_weakConv_copulaRotationProc measurable_canonSample (iIndepFun_canonSample _)
    (identDistrib_canonSample _) (map_canonSample _ 0) ν

/-- The image-class formulation also has no weak limit. Coordinate pullback is
continuous, so this conclusion does not require injectivity of the index family. -/
theorem not_weakConv_copulaRotationClassProc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2 → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hP : μ.map (X 0) = copulaRotationLaw)
    (ν : Measure (LInf (range copulaRotationSin))) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => μ) (copulaRotationClassProc X) atTop ν := by
  intro hW
  let φ : ℕ → range copulaRotationSin := fun k => ⟨copulaRotationSin k, mem_range_self k⟩
  have hcont := continuous_lInfPrecomp φ
  have hm := hW.map hcont
  have he : (fun n ω => lInfPrecomp φ (copulaRotationClassProc X n ω)) =
      copulaRotationProc X := by
    funext n ω
    ext k
    rfl
  rw [he] at hm
  exact not_weakConv_copulaRotationProc hX hind hid hP (ν.map (lInfPrecomp φ)) hm

/-- **Continuous-marginal counterexample to Corollary 3.13.21** (p. 583), with
the canonical i.i.d. sample and the actual countable image class of smooth functions.
The marginal laws are uniform, the derivative bound is one, and the entropy integral
is finite, yet the empirical-copula process has no Borel probability weak limit. -/
theorem not_weakConv_copulaRotationClassProc_canon
    (ν : Measure (LInf (range copulaRotationSin))) [IsProbabilityMeasure ν] :
    ¬ WeakConv (fun _ : ℕ => canonLaw copulaRotationLaw)
      (copulaRotationClassProc canonSample) atTop ν :=
  not_weakConv_copulaRotationClassProc measurable_canonSample (iIndepFun_canonSample _)
    (identDistrib_canonSample _) (map_canonSample _ 0) ν

end EmpiricalProcess.RandomEmpirical
