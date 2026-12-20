/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.MajorizingMeasureGamma

/-!
# Admissible partitions with vanishing chaining tails from a majorizing measure

van der Vaart and Wellner (2023), §2.11.2: the proof of Theorem 2.11.11 (p. 307) passes from a
majorizing measure `μ` satisfying the continuity condition (2.11.22) (p. 310),

`lim_{δ ↓ 0} sup_t ∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε = 0`,

to nested partitions with small chaining sums (Lemma 2.11.21). The chaining used in this library
(`EmpiricalProcess.Donsker.WeakBracketChaining`) needs *admissible* partitions (at most
`e^{2ʲ} − 1` sets at level `j`, as in `γ₂`, p. 160) whose chaining sums
`sup_t ∑_{j ≥ j₀} diam(Tⱼ(t)) 2^{j/2}` tend to zero as `j₀ → ∞`. This file constructs them.

## Main declarations

* `truncEMetric δ`: the pseudo-emetric `min(d, δ)` with the uniformity (hence the topology and
  the Borel sets) of `d`.
* `majorizingIntegral_truncEMetric_le`: for `min(d, δ)` the majorizing integral is at most
  `∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε`.
* `exists_admissible_tail_of_majorizing`: **admissible partitions with vanishing chaining
  tails** from (2.11.22).

## Proof

For `δ > 0` the majorizing integral of `μ` for `min(d, δ)` is at most `ω(δ) = sup_t ∫₀^δ …`, so
Theorem 2.2.20 with Lemma 2.2.17 (`exists_gammaFunctional_le_iInf_majorizingIntegral`) gives
admissible partitions `c⁽ᵏ⁾` for `min(d, δₖ)` with `sup_t ∑ⱼ diam(c⁽ᵏ⁾ⱼ(t)) 2^{j/2} ≤ bₖ`,
`bₖ = (K + 1) 4^{−k}`, once `ω(δₖ) ≤ 4^{−k}`. The partitions are glued: the `j`th partition is
the common refinement of `c⁽ᵏ⁾_{j−1−k}`, `k < j`, which has at most
`∏ₖ (e^{2^{j−1−k}} − 1) ≤ e^{2ʲ} − 1` sets. Its chaining tail from `j₀` is at most
`2^{(k+1)/2} bₖ` for any fixed `k` and large `j₀` (the diameters for `min(d, δₖ)` and `d` agree
once they are below `δₖ`), and `2^{(k+1)/2} bₖ → 0`. This replaces Lemma 2.11.21 of the book,
whose partitions carry nonuniform weights (see `EmpiricalProcess.Donsker.WeakBracketChaining`).

## Remarks

* The integrand is `ψ₂⁻¹(1/μ(B(t, ε))) = √(log(1 + 1/μ(B(t, ε))))` with closed balls, the form in
  which Proposition 2.2.21 (`GaussianContinuityMajorizingCriterion`) produces the measure.
* Non-vacuity: `tendsto_majorizing_dirac_unit` (in
  `EmpiricalProcess.Donsker.GaussianDominatedCLT`) checks the hypothesis for the Dirac measure
  on `Unit`; the standard infinite example (Lebesgue measure on `[0, 1]` with
  `d(s, t) = (2|s − t|)^{1/2}`) is not formalized.
* This theorem replaces Lemma 2.11.21 in the proof of Theorem 2.11.11. Lemma 2.11.21 itself
  (with corrected constants) is `exists_nested_partition_of_majorizing` in
  `EmpiricalProcess.Donsker.MajorizingNestedPartition`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology EMetric Metric
open scoped ENNReal NNReal Uniformity

section Trunc

variable {T : Type*} [PseudoEMetricSpace T]

/-- `min(d, δ)` as a pseudo-emetric, with the uniformity it generates. -/
noncomputable abbrev truncEMetricAux (δ : ℝ≥0∞) : PseudoEMetricSpace T where
  edist s t := min (edist s t) δ
  edist_self s := by simp
  edist_comm s t := by simp only [edist_comm]
  edist_triangle s t u := by
    rcases le_total (edist s t) δ with h1 | h1 <;> rcases le_total (edist t u) δ with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      exact min_le_of_left_le (edist_triangle s t u)
    · rw [min_eq_right h2]
      exact (min_le_right _ _).trans le_add_self
    · rw [min_eq_right h1]
      exact (min_le_right _ _).trans le_self_add
    · rw [min_eq_right h1]
      exact (min_le_right _ _).trans le_self_add

theorem uniformity_eq_truncEMetricAux {δ : ℝ≥0∞} (hδ : 0 < δ) :
    𝓤 T = @uniformity T (truncEMetricAux δ).toUniformSpace := by
  refine (uniformity_basis_edist (α := T)).ext
    (@uniformity_basis_edist T (truncEMetricAux δ)) (fun ε hε => ?_) (fun ε hε => ?_)
  · refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
    simp only [Set.mem_ofPred_eq] at hp ⊢
    change min (edist p.1 p.2) δ < min ε δ at hp
    rcases le_total (edist p.1 p.2) δ with h | h
    · rw [min_eq_left h] at hp
      exact lt_of_lt_of_le hp (min_le_left _ _)
    · rw [min_eq_right h] at hp
      exact absurd hp (not_lt.2 (min_le_right _ _))
  · refine ⟨ε, hε, fun p hp => ?_⟩
    simp only [Set.mem_ofPred_eq] at hp ⊢
    change min (edist p.1 p.2) δ < ε
    exact lt_of_le_of_lt (min_le_left _ _) hp

/-- **The truncated pseudo-emetric** `min(d, δ)`, with the uniformity (and so the topology and
the Borel sets) of `d`. -/
noncomputable abbrev truncEMetric (δ : ℝ≥0∞) (hδ : 0 < δ) : PseudoEMetricSpace T :=
  (truncEMetricAux δ).replaceUniformity (uniformity_eq_truncEMetricAux hδ)

theorem edist_truncEMetric {δ : ℝ≥0∞} (hδ : 0 < δ) (s t : T) :
    @edist T (truncEMetric (T := T) δ hδ).toEDist s t = min (edist s t) δ := rfl

/-- Diameters for `d` are at most those for `min(d, δ)` when the latter are below `δ`. -/
theorem ediam_le_ediam_truncEMetric {δ : ℝ≥0∞} (hδ : 0 < δ) {S : Set T}
    (h : @ediam T (truncEMetric (T := T) δ hδ).toEDist S < δ) :
    ediam S ≤ @ediam T (truncEMetric (T := T) δ hδ).toEDist S := by
  refine ediam_le fun x hx y hy => ?_
  have hxy : @edist T (truncEMetric (T := T) δ hδ).toEDist x y ≤
      @ediam T (truncEMetric (T := T) δ hδ).toEDist S :=
    letI : PseudoEMetricSpace T := truncEMetric (T := T) δ hδ
    edist_le_ediam_of_mem hx hy
  rw [edist_truncEMetric] at hxy
  have hlt : min (edist x y) δ < δ := lt_of_le_of_lt hxy h
  have hle : edist x y ≤ δ := by
    by_contra h'
    rw [min_eq_right (le_of_lt (not_le.1 h'))] at hlt
    exact lt_irrefl δ hlt
  rw [min_eq_left hle] at hxy
  exact hxy

end Trunc

/-! ### The majorizing integral for the truncated pseudo-emetric -/

section Bound

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T]

/-- The integrand `ψ₂⁻¹(1/μ(B(t, ε)))` of the majorizing measure condition (2.11.22), with
`ψ₂⁻¹(1/x) = √(log(1 + 1/x))` and closed balls. -/
noncomputable def mmIntegrand (μ : Measure T) (t : T) (ε : ℝ) : ℝ≥0∞ :=
  youngInv (psiExp 2) (μ (closedEBall t (ENNReal.ofReal ε)))⁻¹

/-- For `min(d, δ)` the majorizing integral of Theorem 2.2.20 is at most
`∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε` (balls for `d`). -/
theorem majorizingIntegral_truncEMetric_le (μ : Measure T) {δ : ℝ} (hδ : 0 < δ) (t : T) :
    @majorizingIntegral T (truncEMetric (T := T) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)) _
      (psiExp 2) μ t ≤ ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε := by
  have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  have hecc : @eccDist T (truncEMetric (T := T) (ENNReal.ofReal δ) h0) t ≤ ENNReal.ofReal δ :=
    iSup_le fun s => min_le_right _ _
  have hsub : {ε : ℝ | 0 < ε ∧
      ENNReal.ofReal ε < @eccDist T (truncEMetric (T := T) (ENNReal.ofReal δ) h0) t} ⊆
      Ioo 0 δ := by
    rintro ε ⟨h0, h1⟩
    exact ⟨h0, (ENNReal.ofReal_lt_ofReal_iff hδ).1 (h1.trans_le hecc)⟩
  have hball : ∀ ε ∈ Ioo (0 : ℝ) δ,
      youngInv (psiExp 2) (μ (@closedEBall T (truncEMetric (T := T) (ENNReal.ofReal δ) h0).toEDist
        t (ENNReal.ofReal ε)))⁻¹ = mmIntegrand μ t ε := by
    intro ε hε
    unfold mmIntegrand
    congr 3
    ext s
    have hmem : s ∈ @closedEBall T (truncEMetric (T := T) (ENNReal.ofReal δ) h0).toEDist t
        (ENNReal.ofReal ε) ↔ min (edist s t) (ENNReal.ofReal δ) ≤ ENNReal.ofReal ε := Iff.rfl
    rw [hmem, Metric.mem_closedEBall]
    have hlt : ENNReal.ofReal ε < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).2 hε.2
    constructor
    · intro h
      rcases le_total (edist s t) (ENNReal.ofReal δ) with h' | h'
      · rwa [min_eq_left h'] at h
      · rw [min_eq_right h'] at h
        exact absurd (h.trans_lt hlt) (lt_irrefl _)
    · exact fun h => (min_le_left _ _).trans h
  have hmeas : MeasurableSet {ε : ℝ | 0 < ε ∧
      ENNReal.ofReal ε < @eccDist T (truncEMetric (T := T) (ENNReal.ofReal δ) h0) t} :=
    (measurableSet_Ioi (a := (0 : ℝ))).inter (measurableSet_lt ENNReal.measurable_ofReal
      (measurable_const (a := @eccDist T (truncEMetric (T := T) (ENNReal.ofReal δ) h0) t)))
  unfold majorizingIntegral
  exact (setLIntegral_mono' hmeas fun ε hε => le_of_eq (hball ε (hsub hε))).trans
    (lintegral_mono_set hsub)

end Bound

/-! ### Gluing admissible partitions -/

section Glue

variable {T : Type*}

/-- The common refinement of the partitions `c i (j − 1 − i)`, `i < j`, encoded as a natural
number. -/
def glueLabel (c : ℕ → ℕ → T → ℕ) (j : ℕ) (t : T) : ℕ :=
  Encodable.encode (List.ofFn fun i : Fin j => c i (j - 1 - i) t)

theorem glueLabel_eq_iff {c : ℕ → ℕ → T → ℕ} {j : ℕ} {s t : T} :
    glueLabel c j s = glueLabel c j t ↔ ∀ i : Fin j, c i (j - 1 - i) s = c i (j - 1 - i) t := by
  unfold glueLabel
  rw [Encodable.encode_inj, List.ofFn_inj, funext_iff]

theorem glueLabel_nested {c : ℕ → ℕ → T → ℕ}
    (hc : ∀ k j s t, c k (j + 1) s = c k (j + 1) t → c k j s = c k j t) (j : ℕ) (s t : T)
    (h : glueLabel c (j + 1) s = glueLabel c (j + 1) t) : glueLabel c j s = glueLabel c j t := by
  rw [glueLabel_eq_iff] at h ⊢
  intro i
  have hi := h (Fin.castSucc i)
  simp only [Fin.val_castSucc] at hi
  have hji : j + 1 - 1 - (i : ℕ) = (j - 1 - i) + 1 := by omega
  rw [hji] at hi
  exact hc i _ s t hi

private theorem prod_exp_sub_one_le (j : ℕ) {a : Fin j → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (ha : ∀ i : Fin j, a i ≤ Real.exp (2 ^ (j - 1 - (i : ℕ))) - 1) :
    ∏ i, a i ≤ Real.exp (2 ^ j) - 1 := by
  have hprod : ∏ i, a i ≤ ∏ i : Fin j, Real.exp (2 ^ (j - 1 - (i : ℕ))) :=
    Finset.prod_le_prod₀ (fun i _ => ha0 i) fun i _ => (ha i).trans (by linarith)
  rw [← Real.exp_sum] at hprod
  have hsum : ∑ i : Fin j, (2 : ℝ) ^ (j - 1 - (i : ℕ)) = 2 ^ j - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ (j - 1 - i)),
      Finset.sum_range_reflect (fun i => (2 : ℝ) ^ i) j]
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  rw [hsum] at hprod
  refine hprod.trans ?_
  have h1 : (0 : ℝ) ≤ 2 ^ j - 1 := by
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hy := Real.one_le_exp h1
  have he := Real.exp_one_gt_d9
  have hexp : Real.exp (2 ^ j) = Real.exp (2 ^ j - 1) * Real.exp 1 := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  nlinarith

theorem glueLabel_card_le {c : ℕ → ℕ → T → ℕ}
    (hcard : ∀ k j, ((range (c k j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (j : ℕ) :
    ((range (glueLabel c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) := by
  classical
  have hfin : ∀ i : Fin j, (range (c i (j - 1 - i))).Finite := fun i => by
    rw [← Set.encard_ne_top_iff]
    intro htop
    have := hcard i (j - 1 - i)
    rw [htop] at this
    simp at this
  set S : ∀ i : Fin j, Finset ℕ := fun i => (hfin i).toFinset
  have hsub : range (glueLabel c j) ⊆
      ((Fintype.piFinset S).image fun f => Encodable.encode (List.ofFn f) : Finset ℕ) := by
    rintro _ ⟨t, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset]
    exact ⟨fun i => c i (j - 1 - i) t, fun i => by simp [S], rfl⟩
  have h1 := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at h1
  have h2 : (((Fintype.piFinset S).image fun f => Encodable.encode (List.ofFn f)).card : ℝ) ≤
      ∏ i, ((S i).card : ℝ) := by
    calc (((Fintype.piFinset S).image fun f => Encodable.encode (List.ofFn f)).card : ℝ)
        ≤ ((Fintype.piFinset S).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = ∏ i, ((S i).card : ℝ) := by rw [Fintype.card_piFinset]; push_cast; rfl
  have h3 : ∏ i, ((S i).card : ℝ) ≤ Real.exp (2 ^ j) - 1 := by
    refine prod_exp_sub_one_le j (fun i => by positivity) fun i => ?_
    have h := hcard i (j - 1 - i)
    rw [(hfin i).encard_eq_coe_toFinset_card] at h
    have h' : ((S i).card : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ (j - 1 - (i : ℕ))) - 1) := by
      exact_mod_cast h
    have hpos : 0 ≤ Real.exp (2 ^ (j - 1 - (i : ℕ))) - 1 := by
      have := Real.add_one_le_exp ((2 : ℝ) ^ (j - 1 - (i : ℕ)))
      have : (0 : ℝ) ≤ 2 ^ (j - 1 - (i : ℕ)) := by positivity
      linarith
    rw [← ENNReal.ofReal_natCast] at h'
    exact (ENNReal.ofReal_le_ofReal_iff hpos).1 h'
  calc ((range (glueLabel c j)).encard : ℝ≥0∞)
      ≤ ((((Fintype.piFinset S).image fun f => Encodable.encode (List.ofFn f)).card : ℕ∞) :
          ℝ≥0∞) := by exact_mod_cast h1
    _ = ENNReal.ofReal
          (((Fintype.piFinset S).image fun f => Encodable.encode (List.ofFn f)).card : ℝ) := by
        simp
    _ ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) := ENNReal.ofReal_le_ofReal (h2.trans h3)

end Glue

/-! ### Admissible partitions with vanishing chaining tails -/

section Main

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T]

/-- Theorem 2.2.20 with Lemma 2.2.17 for the truncated pseudo-emetrics: there is a universal `K`
with `γ₂(T, min(d, δ)) ≤ K sup_t ∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε`. -/
theorem exists_gamma_truncEMetric_le [OpensMeasurableSpace T] :
    ∃ K : ℝ≥0, ∀ (μ : Measure T) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ),
      @gammaFunctional T (truncEMetric (T := T) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)) 2 ≤
        K * ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε := by
  obtain ⟨K, hK⟩ := exists_gammaFunctional_le_iInf_majorizingIntegral (p := 2) (by norm_num)
  refine ⟨K, fun μ _ δ hδ => ?_⟩
  have : Nonempty T := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
    exact zero_ne_one this
  have h := @hK T (truncEMetric (T := T) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)) _
    inferInstance _
  refine h.trans ?_
  gcongr
  exact (iInf₂_le μ ‹_›).trans (iSup_mono fun t => majorizingIntegral_truncEMetric_le μ hδ t)

omit [PseudoEMetricSpace T] [MeasurableSpace T] in
/-- A labeling realizing `γ₂ < b`. -/
theorem exists_labeling_of_gammaFunctional_lt {e : PseudoEMetricSpace T} {b : ℝ≥0∞}
    (h : @gammaFunctional T e 2 < b) :
    ∃ c : ℕ → T → ℕ, (∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t) ∧
      (∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1)) ∧
      ⨆ t, ∑' j : ℕ, @ediam T e.toEDist {s | c j s = c j t} *
        ENNReal.ofReal (2 ^ ((j : ℝ) / 2)) < b := by
  unfold gammaFunctional at h
  simp only [iInf_lt_iff] at h
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, h2, h3⟩

theorem two_rpow_half (i : ℕ) : (2 : ℝ) ^ ((i : ℝ) / 2) = √2 ^ i := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- **Admissible partitions with vanishing chaining tails** (the partitions the proof of
Theorem 2.11.11 needs, p. 307; it replaces Lemma 2.11.21, p. 310, see the module docstring).
If `μ` is a probability measure on the pseudo-emetric space `(T, d)` whose balls satisfy the
continuity condition (2.11.22) in the form
`lim_{δ ↓ 0} sup_t ∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε = 0` (`ψ₂⁻¹(1/x) = √(log(1 + 1/x))`; the book's
integrand `√(log(1/x))` differs from it by at most `√(log 2)`, which does not affect the
condition), then there are nested partitions of `T`, the `j`th with at most `e^{2ʲ} − 1` sets,
with `sup_t ∑_{j ≥ j₀} diam(Tⱼ(t)) 2^{j/2} → 0` as `j₀ → ∞`. -/
theorem exists_admissible_tail_of_majorizing [OpensMeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ]
    (hμ : Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) (𝓝[>] 0) (𝓝 0)) :
    ∃ c : ℕ → T → ℕ, (∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t) ∧
      (∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1)) ∧
      ∀ η : ℝ≥0∞, 0 < η → ∃ j₀ : ℕ, ∀ t, ∑' j : ℕ,
        ediam {s | c (j₀ + j) s = c (j₀ + j) t} *
          ENNReal.ofReal (2 ^ (((j₀ + j : ℕ) : ℝ) / 2)) ≤ η := by
  classical
  obtain ⟨K, hK⟩ := exists_gamma_truncEMetric_le (T := T)
  have hδex : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (⨆ t, ∫⁻ ε in Ioo 0 δ, mmIntegrand μ t ε) ≤ ENNReal.ofReal ((1 / 4) ^ k) := by
    intro k
    have hev := hμ.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (by positivity :
      (0 : ℝ) < (1 / 4) ^ k)))
    obtain ⟨δ, hδ1, hδ2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ2, hδ1⟩
  choose δ hδpos hδω using hδex
  set b : ℕ → ℝ≥0∞ := fun k => ((K : ℝ≥0∞) + 1) * ENNReal.ofReal ((1 / 4) ^ k) with hbdef
  have hbt : ∀ k, b k ≠ ⊤ := fun k => ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hlt : ∀ k, @gammaFunctional T
      (truncEMetric (T := T) (ENNReal.ofReal (δ k)) (ENNReal.ofReal_pos.2 (hδpos k))) 2 < b k := by
    intro k
    refine lt_of_le_of_lt ((hK μ (hδpos k)).trans (mul_le_mul' le_rfl (hδω k))) ?_
    have h0 : ENNReal.ofReal ((1 / 4) ^ k) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < (1 / 4) ^ k)).ne'
    exact (ENNReal.mul_lt_mul_iff_left h0 ENNReal.ofReal_ne_top).2
      (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero)
  choose c hcn hcc hcs using fun k => exists_labeling_of_gammaFunctional_lt (hlt k)
  refine ⟨glueLabel c, glueLabel_nested hcn, glueLabel_card_le hcc, fun η hη => ?_⟩
  -- the level `k` of the partitions used for the tail
  have hlim : Tendsto (fun k : ℕ => ((K : ℝ≥0∞) + 1) * ENNReal.ofReal (2 * (1 / 2) ^ k))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (1 / 2) ^ k)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 2
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (by simp))
  obtain ⟨k, hk⟩ := (hlim.eventually (ge_mem_nhds hη)).exists
  have hkb : ENNReal.ofReal (2 ^ (((k : ℝ) + 1) / 2)) * b k ≤ η := by
    refine le_trans ?_ hk
    rw [hbdef, mul_comm, mul_assoc]
    gcongr
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (2 : ℝ) ^ (((k : ℝ) + 1) / 2) ≤ 2 ^ (k + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have h3 : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    have h4 : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by
      rw [← mul_pow]; norm_num
    calc (1 / 4 : ℝ) ^ k * 2 ^ (((k : ℝ) + 1) / 2) ≤ (1 / 4) ^ k * 2 ^ (k + 1) := by gcongr
      _ = 2 * (1 / 2) ^ k := by
          rw [h4, pow_succ]
          calc (1 / 2 : ℝ) ^ k * (1 / 2) ^ k * (2 ^ k * 2) =
              (1 / 2) ^ k * ((1 / 2) ^ k * 2 ^ k) * 2 := by ring
            _ = 2 * (1 / 2) ^ k := by rw [h3]; ring
  -- the level `i₀` from which the truncated diameters at level `k` are below `δ k`
  obtain ⟨dm, hdm⟩ : ∃ dm : Set T → ℝ≥0∞, dm = fun S => @ediam T (truncEMetric (T := T)
      (ENNReal.ofReal (δ k)) (ENNReal.ofReal_pos.2 (hδpos k))).toEDist S := ⟨_, rfl⟩
  have hcsk : ⨆ t, ∑' i : ℕ, dm {s | c k i s = c k i t} * ENNReal.ofReal (2 ^ ((i : ℝ) / 2)) <
      b k := by
    rw [hdm]
    exact hcs k
  have hsingle : ∀ i t, dm {s | c k i s = c k i t} *
      ENNReal.ofReal (2 ^ ((i : ℝ) / 2)) ≤ b k := fun i t =>
    (ENNReal.le_tsum (f := fun i => dm {s | c k i s = c k i t} *
      ENNReal.ofReal (2 ^ ((i : ℝ) / 2))) i).trans ((le_iSup (fun t => ∑' i : ℕ,
        dm {s | c k i s = c k i t} * ENNReal.ofReal (2 ^ ((i : ℝ) / 2))) t).trans
        hcsk.le)
  obtain ⟨i₀, hi₀⟩ := pow_unbounded_of_one_lt ((b k).toReal / δ k)
    (by rw [Real.lt_sqrt (by norm_num)]; norm_num : (1 : ℝ) < √2)
  have hsmall : ∀ i, i₀ ≤ i → ∀ t, dm {s | c k i s = c k i t} <
      ENNReal.ofReal (δ k) := by
    intro i hi t
    have hpow : (b k).toReal / δ k < √2 ^ i :=
      lt_of_lt_of_le hi₀ (pow_le_pow_right₀ (by rw [Real.one_le_sqrt]; norm_num) hi)
    have h1 := hsingle i t
    rw [two_rpow_half] at h1
    have hσ' : 0 < √2 ^ i := by positivity
    have h2 : dm {s | c k i s = c k i t} ≤ b k / ENNReal.ofReal (√2 ^ i) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hσ').ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      exact h1
    refine h2.trans_lt ?_
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hσ').ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (hδpos k).le, ← ENNReal.ofReal_toReal (hbt k)]
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hδpos k) hσ')).2 ?_
    rw [div_lt_iff₀ (hδpos k)] at hpow
    linarith
  refine ⟨k + 1 + i₀, fun t => ?_⟩
  have hterm : ∀ j : ℕ, ediam {s | glueLabel c (k + 1 + i₀ + j) s =
      glueLabel c (k + 1 + i₀ + j) t} * ENNReal.ofReal (2 ^ (((k + 1 + i₀ + j : ℕ) : ℝ) / 2)) ≤
      ENNReal.ofReal (2 ^ (((k : ℝ) + 1) / 2)) *
        (dm {s | c k (i₀ + j) s = c k (i₀ + j) t} *
          ENNReal.ofReal (2 ^ (((i₀ + j : ℕ) : ℝ) / 2))) := by
    intro j
    have hsub : {s | glueLabel c (k + 1 + i₀ + j) s = glueLabel c (k + 1 + i₀ + j) t} ⊆
        {s | c k (i₀ + j) s = c k (i₀ + j) t} := by
      intro s hs
      have h := (glueLabel_eq_iff.1 hs) ⟨k, by omega⟩
      have hidx : k + 1 + i₀ + j - 1 - k = i₀ + j := by omega
      simpa [hidx] using h
    have hd : ediam {s | glueLabel c (k + 1 + i₀ + j) s = glueLabel c (k + 1 + i₀ + j) t} ≤
        dm {s | c k (i₀ + j) s = c k (i₀ + j) t} :=
      (ediam_mono hsub).trans (by
        have h := hsmall (i₀ + j) (by omega) t
        rw [hdm] at h ⊢
        exact ediam_le_ediam_truncEMetric _ h)
    have hp : ENNReal.ofReal (2 ^ (((k + 1 + i₀ + j : ℕ) : ℝ) / 2)) =
        ENNReal.ofReal (2 ^ (((k : ℝ) + 1) / 2)) *
          ENNReal.ofReal (2 ^ (((i₀ + j : ℕ) : ℝ) / 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
      congr 2
      push_cast
      ring
    rw [hp, mul_left_comm]
    gcongr
  calc ∑' j : ℕ, ediam {s | glueLabel c (k + 1 + i₀ + j) s = glueLabel c (k + 1 + i₀ + j) t} *
        ENNReal.ofReal (2 ^ (((k + 1 + i₀ + j : ℕ) : ℝ) / 2))
      ≤ ∑' j : ℕ, ENNReal.ofReal (2 ^ (((k : ℝ) + 1) / 2)) *
          (dm {s | c k (i₀ + j) s = c k (i₀ + j) t} *
            ENNReal.ofReal (2 ^ (((i₀ + j : ℕ) : ℝ) / 2))) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (2 ^ (((k : ℝ) + 1) / 2)) * ∑' j : ℕ,
          dm {s | c k (i₀ + j) s = c k (i₀ + j) t} *
            ENNReal.ofReal (2 ^ (((i₀ + j : ℕ) : ℝ) / 2)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (2 ^ (((k : ℝ) + 1) / 2)) * ∑' i : ℕ,
          dm {s | c k i s = c k i t} * ENNReal.ofReal (2 ^ ((i : ℝ) / 2)) := by
        exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective i₀)
          (fun i : ℕ => dm {s | c k i s = c k i t} * ENNReal.ofReal (2 ^ ((i : ℝ) / 2))))
    _ ≤ ENNReal.ofReal (2 ^ (((k : ℝ) + 1) / 2)) * b k := by
        gcongr
        exact (le_iSup (fun t => ∑' i : ℕ, dm {s | c k i s = c k i t} *
          ENNReal.ofReal (2 ^ ((i : ℝ) / 2))) t).trans hcsk.le
    _ ≤ η := hkb

end Main

end EmpiricalProcess
