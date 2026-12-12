/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DistortionAsymptoticVariance
import EmpiricalProcess.Literature.WeightedBrownianBridgeBootstrap

/-!
# Positivity of the asymptotic variance of distortion risk measures

E. Beutner and H. Zähle, *Bootstrapping Average Value at Risk of single and collective risks*,
Risks 6 (2018), 96 (BZ18): the variance
`σ_F² = ∫∫ g′(F(x₀)) Γ(x₀, x₁) g′(F(x₁)) dx₀ dx₁`, `Γ(x₀, x₁) = F(x₀ ∧ x₁)(1 − F(x₀ ∨ x₁))`
(before Theorem 1, p. 3; also (3), p. 2, after Stigler (1974)), the variance of the normal
limit `N(0, σ_F²)` in BZ18, Theorem 1, (4)–(5). BZ18 do not discuss when `σ_F² > 0`; the
library has `σ_F² ≥ 0` (`distortionAsymVar_nonneg`) and `σ_F² = 5/48` in one example.
Definitions as in `Literature/DistortionAsymptoticVariance.lean` (`distortionAsymVar`,
`cdfBridgeCov`) and `Literature/WeightedEmpiricalDF.lean` (`iicKernelIntegral`).

## Main results

* `variance_iicKernelIntegral_pos_iff`: for a bounded measurable `c ≥ 0` (a.e.) and a law `P`
  with `∫ y² dP < ∞`, the influence function `ψ_c(y) = ∫ c(x) (1_{y ≤ x} − 1_{0 ≤ x}) dx` has
  `Var_P ψ_c > 0` if and only if `λ{x : 0 < F(x) < 1, c(x) ≠ 0} > 0` (`F` the distribution
  function of `P`, `λ` Lebesgue measure). The direction "`= 0` when the set is null" holds for
  every bounded measurable `c` (`variance_iicKernelIntegral_eq_zero`; for distortions,
  `distortionAsymVar_eq_zero`, any Lipschitz `g`).
* `distortionAsymVar_pos_iff`: for a nondecreasing Lipschitz distortion `g`,
  `σ_F² > 0 ↔ λ{x : 0 < F(x) < 1, g′(F(x)) ≠ 0} > 0` (`g′ = deriv g`, `0` where `g` is not
  differentiable, as in `distortionAsymVar`).
* `distortionAsymVar_avar_pos_iff`: for AVaR at level `p ∈ (0, 1]` (`avarDistortion p`),
  `σ_F² > 0 ↔ ∃ t, 0 < F(t) < p`. In particular for `p = 1` (the mean): `σ_F² > 0` iff `P` is
  not a point mass.
* `deriv_avarDistortion_self`: `avarDistortion p` is not differentiable at the kink, so
  `deriv (avarDistortion p) p = 0`.
* Examples at `P = (δ₀ + δ₁)/2`: `σ_F² > 0` for `AVaR_{3/4}`
  (`distortionAsymVar_avar_twoPoint_pos`) and `σ_F² = 0` for `AVaR_{1/2}`
  (`distortionAsymVar_avar_twoPoint_eq_zero`).

## Proof idea

For `a ≤ b`, `ψ_c(a) − ψ_c(b) = ∫_{[a, b)} c`, so `ψ_c` is nonincreasing when `c ≥ 0`. If the set
`S = {0 < F < 1, c ≠ 0}` is not null, a countable covering by rational intervals (and the fact
that at most one point `x` has `F(x) > 0 = F(x−ε)` for all `ε > 0`) gives `a < b` with
`F(a) > 0`, `F(b) < 1` and `λ(S ∩ (a, b)) > 0`, so `∫_{[a,b)} c > 0`. If `Var_P ψ_c = 0`, then
`ψ_c(X)` is a.s. constant, equal to `m` say; as `P(X ≤ a) > 0` and `P(X ≥ b) > 0`,
`ψ_c(a) ≤ m ≤ ψ_c(b) < ψ_c(a)`, a contradiction. Conversely `Γ(x₀, ·) = 0` when `F(x₀) ∈ {0, 1}`,
so the double integral vanishes when `c = 0` a.e. on `{0 < F < 1}`.

## Remarks

* At `P = (δ₀ + δ₁)/2` and `AVaR_{1/2}`, `F = 1/2` on `[0, 1)` is the kink of the distortion, the
  differentiability hypothesis of the library's normal limits fails there, and `σ_F² = 0`, while
  the actual limit of `√n (AVaR_{1/2}(𝔽ₙ) − AVaR_{1/2}(F))` is non-degenerate and non-normal
  (`avar_empiricalCDF_weightedBridge_twoPoint`). So `σ_F²` is the limit variance only under the
  differentiability hypotheses.
* Dependent data (BZ18's `Γ` with the covariance series, Theorem 3) and collective risks
  (Theorem 2) are not treated here.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

section Positivity

variable (P : Measure ℝ) [IsProbabilityMeasure P] {c : ℝ → ℝ} {C : ℝ}

/-- `ψ_c(a) − ψ_c(b) = ∫_{[a, b)} c` for `a ≤ b`. -/
private theorem iicKernelIntegral_sub_eq_setIntegral (hc : Measurable c) (hC : ∀ x, |c x| ≤ C)
    {a b : ℝ} (hab : a ≤ b) :
    iicKernelIntegral c a - iicKernelIntegral c b = ∫ x in Ico a b, c x := by
  have e : ∀ x, c x * ((Iic x).indicator (fun _ => (1 : ℝ)) a -
      (Ici (0 : ℝ)).indicator (fun _ => 1) x) -
      c x * ((Iic x).indicator (fun _ => (1 : ℝ)) b - (Ici (0 : ℝ)).indicator (fun _ => 1) x) =
      (Ico a b).indicator c x := fun x => by
    by_cases hb : b ≤ x
    · have ha : a ≤ x := hab.trans hb
      rw [indicator_of_mem (show a ∈ Iic x from ha), indicator_of_mem (show b ∈ Iic x from hb),
        indicator_of_notMem (fun h : x ∈ Ico a b => not_lt.2 hb h.2)]
      ring
    · push Not at hb
      rw [indicator_of_notMem (show b ∉ Iic x from not_le.2 hb)]
      by_cases ha : a ≤ x
      · rw [indicator_of_mem (show a ∈ Iic x from ha),
          indicator_of_mem (show x ∈ Ico a b from ⟨ha, hb⟩)]
        ring
      · rw [indicator_of_notMem (show a ∉ Iic x from ha),
          indicator_of_notMem (fun h : x ∈ Ico a b => ha h.1)]
        ring
  rw [iicKernelIntegral, iicKernelIntegral, ← integral_sub (integrable_mul_iicKernel hc hC a)
    (integrable_mul_iicKernel hc hC b), ← integral_indicator measurableSet_Ico]
  exact integral_congr_ae (ae_of_all _ e)

/-- A bounded measurable `c` is integrable on `[a, b)`. -/
private theorem integrableOn_Ico_of_abs_le (hc : Measurable c) (hC : ∀ x, |c x| ≤ C)
    (a b : ℝ) : IntegrableOn c (Ico a b) := by
  rw [← integrable_indicator_iff measurableSet_Ico]
  refine ((integrable_indicator_Ico_one a b).const_mul C).mono'
    (hc.indicator measurableSet_Ico).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ico a b
  · simp [indicator_of_mem hx, Real.norm_eq_abs, hC x]
  · simp [indicator_of_notMem hx]

omit [IsProbabilityMeasure P] in
/-- If a set `S ⊆ {0 < F < 1}` is not Lebesgue-null, then `S ∩ (a, b)` is not null for some
`a, b` with `F(a) > 0` and `F(b) < 1`. -/
theorem exists_cdf_pos_cdf_lt_one_measure_inter_Ioo_ne_zero {S : Set ℝ} (hS : volume S ≠ 0)
    (hSF : ∀ x ∈ S, 0 < cdf P x ∧ cdf P x < 1) :
    ∃ a b : ℝ, 0 < cdf P a ∧ cdf P b < 1 ∧ volume (S ∩ Ioo a b) ≠ 0 := by
  by_contra! h
  apply hS
  set Z : Set ℝ := {x | x ∈ S ∧ ∀ q : ℚ, (q : ℝ) < x → cdf P q ≤ 0} with hZdef
  have hZ : Z.Subsingleton := by
    have key : ∀ x ∈ Z, ∀ y ∈ Z, x < y → False := fun x hx y hy hxy => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
      have h1 := hy.2 q hq2
      have h2 := (hSF x hx.1).1
      linarith [monotone_cdf P hq1.le]
    intro x hx y hy
    by_contra hxy
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact key x hx y hy hlt
    · exact key y hy x hx hlt
  have hsub : S ⊆ Z ∪ ⋃ q : ℚ × ℚ,
      {x | x ∈ S ∧ 0 < cdf P q.1 ∧ cdf P q.2 < 1 ∧ x ∈ Ioo (q.1 : ℝ) q.2} := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · exact Or.inl hxZ
    · right
      have ha : ∃ q : ℚ, (q : ℝ) < x ∧ 0 < cdf P q := by
        by_contra! h'
        exact hxZ ⟨hx, h'⟩
      obtain ⟨a, ha1, ha2⟩ := ha
      have hev : ∀ᶠ y in 𝓝[≥] x, cdf P y < 1 :=
        ((cdf P).right_continuous x).eventually (gt_mem_nhds (hSF x hx).2)
      obtain ⟨u, hu, hsu⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (mem_Ioi.1 hu)
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨(a, b), hx, ha2, hsu (show (b : ℝ) ∈ Ico x u from ⟨hb1.le, hb2⟩), ha1, hb1⟩
  refine measure_mono_null hsub
    (measure_union_null (hZ.measure_zero _) (measure_iUnion_null fun q => ?_))
  by_cases hq : 0 < cdf P q.1 ∧ cdf P q.2 < 1
  · refine measure_mono_null ?_ (h q.1 q.2 hq.1 hq.2)
    intro x hx
    exact ⟨hx.1, hx.2.2.2⟩
  · refine measure_mono_null ?_ measure_empty
    intro x hx
    exact (hq ⟨hx.2.1, hx.2.2.1⟩).elim

/-- **The variance of the influence function vanishes off `{0 < F < 1}`**: for every bounded
measurable `c` (no sign condition) and `∫ y² dP < ∞`, if `c = 0` a.e. on `{0 < F < 1}` then
`Var_P ψ_c = 0`. -/
theorem variance_iicKernelIntegral_eq_zero (hc : Measurable c) (hC : ∀ x, |c x| ≤ C)
    (hX2 : MemLp id 2 P)
    (hS : volume {x | 0 < cdf P x ∧ cdf P x < 1 ∧ c x ≠ 0} = 0) :
    Var[iicKernelIntegral c; P] = 0 := by
  rw [(variance_iicKernelIntegral_eq P hc hC hX2).2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS] with x₀ hx₀
  have h0 : ∀ x₁, c x₀ * cdfBridgeCov (cdf P) x₀ x₁ * c x₁ = 0 := fun x₁ => by
    simp only [not_and_or, not_lt, ne_eq, not_not] at hx₀
    rcases hx₀ with h | h | h
    · have e : cdf P (min x₀ x₁) = 0 :=
        le_antisymm ((monotone_cdf P (min_le_left _ _)).trans h) (cdf_nonneg _ _)
      simp [cdfBridgeCov, e]
    · have e : cdf P (max x₀ x₁) = 1 :=
        le_antisymm (cdf_le_one _ _) (h.trans (monotone_cdf P (le_max_left _ _)))
      simp [cdfBridgeCov, e]
    · simp [h]
  simp only [h0, integral_zero, Pi.zero_apply]

/-- **Positivity of the variance of the influence function**: for a bounded measurable `c ≥ 0`
(a.e.) and `∫ y² dP < ∞`, if `{0 < F < 1, c ≠ 0}` is not Lebesgue-null then `Var_P ψ_c > 0`. -/
theorem variance_iicKernelIntegral_pos (hc : Measurable c) (hC : ∀ x, |c x| ≤ C)
    (hc0 : ∀ᵐ x, 0 ≤ c x) (hX2 : MemLp id 2 P)
    (hS : volume {x | 0 < cdf P x ∧ cdf P x < 1 ∧ c x ≠ 0} ≠ 0) :
    0 < Var[iicKernelIntegral c; P] := by
  obtain ⟨a, b, ha, hb, hab⟩ :=
    exists_cdf_pos_cdf_lt_one_measure_inter_Ioo_ne_zero P hS fun x hx => ⟨hx.1, hx.2.1⟩
  have hlt : a < b := by
    by_contra h
    push Not at h
    apply hab
    rw [Ioo_eq_empty (not_lt.2 h), inter_empty, measure_empty]
  have hpos : 0 < ∫ x in Ico a b, c x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hc0)
      (integrableOn_Ico_of_abs_le hc hC a b)]
    refine pos_iff_ne_zero.2 fun h0 => hab (measure_mono_null ?_ h0)
    intro x hx
    exact ⟨hx.1.2.2, Ioo_subset_Ico_self hx.2⟩
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 => ?_
  have hae := ae_eq_integral_of_variance_eq_zero (memLp_iicKernelIntegral P hc hC hX2) h0.symm
  set m := ∫ y, iicKernelIntegral c y ∂P with hm
  have h1 : ∃ y, y ≤ a ∧ iicKernelIntegral c y = m := by
    by_contra! h
    have hP : P (Iic a) = 0 := measure_mono_null (fun y hy => h y hy) (ae_iff.1 hae)
    have : cdf P a = 0 := by rw [cdf_eq_real, measureReal_def, hP, ENNReal.toReal_zero]
    linarith
  have h2 : ∃ y, b ≤ y ∧ iicKernelIntegral c y = m := by
    by_contra! h
    have hP : P (Ici b) = 0 := measure_mono_null (fun y hy => h y hy) (ae_iff.1 hae)
    have h3 : P (Iic b) = 1 := (prob_compl_eq_zero_iff measurableSet_Iic).1
      (by rw [compl_Iic]; exact measure_mono_null Ioi_subset_Ici_self hP)
    have : cdf P b = 1 := by rw [cdf_eq_real, measureReal_def, h3, ENNReal.toReal_one]
    linarith
  obtain ⟨y₁, hy₁, e₁⟩ := h1
  obtain ⟨y₂, hy₂, e₂⟩ := h2
  have d₁ := iicKernelIntegral_sub_eq_setIntegral hc hC hy₁
  have d₂ := iicKernelIntegral_sub_eq_setIntegral hc hC hlt.le
  have d₃ := iicKernelIntegral_sub_eq_setIntegral hc hC hy₂
  have n₁ : 0 ≤ ∫ x in Ico y₁ a, c x := setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hc0)
  have n₃ : 0 ≤ ∫ x in Ico b y₂, c x := setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hc0)
  linarith

/-- **Characterization of a non-degenerate influence function**: for a bounded measurable
`c ≥ 0` (a.e.) and `∫ y² dP < ∞`, `Var_P ψ_c > 0` if and only if
`λ{x : 0 < F(x) < 1, c(x) ≠ 0} > 0`. -/
theorem variance_iicKernelIntegral_pos_iff (hc : Measurable c) (hC : ∀ x, |c x| ≤ C)
    (hc0 : ∀ᵐ x, 0 ≤ c x) (hX2 : MemLp id 2 P) :
    0 < Var[iicKernelIntegral c; P] ↔
      volume {x | 0 < cdf P x ∧ cdf P x < 1 ∧ c x ≠ 0} ≠ 0 :=
  ⟨fun h h0 => h.ne' (variance_iicKernelIntegral_eq_zero P hc hC hX2 h0),
    variance_iicKernelIntegral_pos P hc hC hc0 hX2⟩

/-- **When is `σ_F² > 0`** (BZ18's variance, p. 3): for a nondecreasing Lipschitz distortion `g`
and `∫ y² dP < ∞`, `σ_F² > 0` if and only if `g′(F(x)) ≠ 0` on a set of positive Lebesgue
measure inside `{0 < F < 1}` (`g′ = deriv g`, which is `0` where `g` is not differentiable). -/
theorem distortionAsymVar_pos_iff {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hgm : Monotone g) (hX2 : MemLp id 2 P) :
    0 < distortionAsymVar g (cdf P) ↔
      volume {x | 0 < cdf P x ∧ cdf P x < 1 ∧ deriv g (cdf P x) ≠ 0} ≠ 0 := by
  rw [← variance_iicKernelIntegral_eq_distortionAsymVar P hg hX2]
  exact variance_iicKernelIntegral_pos_iff P
    ((measurable_deriv g).comp (monotone_cdf P).measurable)
    (fun x => by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hg)
    (ae_of_all _ fun _ => hgm.deriv_nonneg) hX2

/-- **`σ_F² = 0` off `{0 < F < 1}`**: for any Lipschitz distortion `g` (no monotonicity) and
`∫ y² dP < ∞`, if `g′(F(x)) = 0` for a.e. `x` with `0 < F(x) < 1`, then `σ_F² = 0`. -/
theorem distortionAsymVar_eq_zero {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hX2 : MemLp id 2 P)
    (hS : volume {x | 0 < cdf P x ∧ cdf P x < 1 ∧ deriv g (cdf P x) ≠ 0} = 0) :
    distortionAsymVar g (cdf P) = 0 := by
  rw [← variance_iicKernelIntegral_eq_distortionAsymVar P hg hX2]
  exact variance_iicKernelIntegral_eq_zero P
    ((measurable_deriv g).comp (monotone_cdf P).measurable)
    (fun x => by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hg) hX2 hS

end Positivity

section AVaR

/-- `avarDistortion p` is nondecreasing for `p > 0`. -/
theorem monotone_avarDistortion {p : ℝ} (hp : 0 < p) : Monotone (avarDistortion p) :=
  fun _ _ huv => min_le_min_right _ (div_le_div_of_nonneg_right huv hp.le)

/-- `avarDistortion p` is not differentiable at the kink `u = p` (left derivative `1/p`, right
derivative `0`), so `deriv (avarDistortion p) p = 0`. -/
theorem deriv_avarDistortion_self {p : ℝ} (hp : 0 < p) : deriv (avarDistortion p) p = 0 := by
  refine deriv_zero_of_not_differentiableAt fun hd => ?_
  have h := hd.hasDerivAt
  have hl : Tendsto (fun t : ℝ => t⁻¹ • (avarDistortion p (p + t) - avarDistortion p p))
      (𝓝[<] 0) (𝓝 p⁻¹) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have ht0 : t ≠ 0 := ht.ne
    unfold avarDistortion
    rw [div_self hp.ne', min_self, min_eq_left ((div_le_one hp).2 (by linarith)), smul_eq_mul]
    field_simp
    ring
  have hr : Tendsto (fun t : ℝ => t⁻¹ • (avarDistortion p (p + t) - avarDistortion p p))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    unfold avarDistortion
    rw [div_self hp.ne', min_self, min_eq_right ((one_le_div hp).2 (by linarith))]
    simp
  have e₁ := tendsto_nhds_unique h.tendsto_slope_zero_left hl
  have e₂ := tendsto_nhds_unique h.tendsto_slope_zero_right hr
  exact inv_ne_zero hp.ne' (e₁.symm.trans e₂)

/-- `deriv (avarDistortion p) u ≠ 0` exactly below the kink. -/
theorem deriv_avarDistortion_ne_zero_iff {p u : ℝ} (hp : 0 < p) :
    deriv (avarDistortion p) u ≠ 0 ↔ u < p := by
  rcases eq_or_ne u p with rfl | hu
  · simp [deriv_avarDistortion_self hp]
  · rw [(hasDerivAt_avarDistortion hp hu).deriv]
    by_cases h : u < p
    · simp [h, hp.ne']
    · simp [h]

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **When is `σ_F² > 0` for AVaR**: for `p ∈ (0, 1]` and `∫ y² dP < ∞`, the variance `σ_F²` of
`AVaR` at level `p` (library lower-tail form `avarDistortion p`) is positive if and only if `F`
takes a value in `(0, p)`. For `p = 1` this says that `P` is not a point mass. -/
theorem distortionAsymVar_avar_pos_iff {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hX2 : MemLp id 2 P) :
    0 < distortionAsymVar (avarDistortion p) (cdf P) ↔ ∃ t, 0 < cdf P t ∧ cdf P t < p := by
  rw [distortionAsymVar_pos_iff P (lipschitzWith_avarDistortion hp) (monotone_avarDistortion hp)
    hX2]
  simp only [deriv_avarDistortion_ne_zero_iff hp]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h
    exact ⟨x, hx.1, hx.2.2⟩
  · rintro ⟨t, ht0, htp⟩
    have hev : ∀ᶠ y in 𝓝[≥] t, cdf P y < p :=
      ((cdf P).right_continuous t).eventually (gt_mem_nhds htp)
    obtain ⟨u, hu, hsu⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    have hsub : Ico t u ⊆ {x | 0 < cdf P x ∧ cdf P x < 1 ∧ cdf P x < p} := fun y hy =>
      ⟨ht0.trans_le (monotone_cdf P hy.1), (hsu hy).trans_le hp1, hsu hy⟩
    intro h0
    have h1 := measure_mono_null hsub h0
    rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at h1
    linarith [mem_Ioi.1 hu]

end AVaR

section TwoPoint

attribute [local instance] isProbabilityMeasure_twoPointLaw_half_zero_one

private theorem memLp_id_twoPointLaw_half_zero_one : MemLp id 2 (twoPointLaw (1 / 2) 0 1) := by
  refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_eq_or_eq_twoPointLaw (1 / 2) 0 1] with z hz
  rcases hz with rfl | rfl <;> simp

/-- **Non-vacuity, positive case**: at `P = (δ₀ + δ₁)/2` (`F = 1/2` on `[0, 1)`), AVaR at level
`3/4` has `σ_F² > 0`, from `distortionAsymVar_avar_pos_iff` with `t = 0`. -/
theorem distortionAsymVar_avar_twoPoint_pos :
    0 < distortionAsymVar (avarDistortion (3 / 4)) (cdf (twoPointLaw (1 / 2) 0 1)) :=
  (distortionAsymVar_avar_pos_iff _ (by norm_num) (by norm_num)
    memLp_id_twoPointLaw_half_zero_one).2
    ⟨0, by rw [cdf_twoPointLaw_half_zero_one]; norm_num,
      by rw [cdf_twoPointLaw_half_zero_one]; norm_num⟩

/-- **Non-vacuity, degenerate case**: at `P = (δ₀ + δ₁)/2`, AVaR at level `1/2` has `σ_F² = 0`,
since `F` takes no value in `(0, 1/2)`. (Here `F(x) = 1/2` is the kink on `[0, 1)`, so the
library's normal limits do not apply; the actual limit is non-normal,
`avar_empiricalCDF_weightedBridge_twoPoint`.) -/
theorem distortionAsymVar_avar_twoPoint_eq_zero :
    distortionAsymVar (avarDistortion (1 / 2)) (cdf (twoPointLaw (1 / 2) 0 1)) = 0 := by
  refine le_antisymm (not_lt.1 fun h => ?_)
    (distortionAsymVar_nonneg _ (lipschitzWith_avarDistortion (by norm_num))
      memLp_id_twoPointLaw_half_zero_one)
  obtain ⟨t, h0, h1⟩ := (distortionAsymVar_avar_pos_iff _ (by norm_num) (by norm_num)
    memLp_id_twoPointLaw_half_zero_one).1 h
  rw [cdf_twoPointLaw_half_zero_one] at h0 h1
  split_ifs at h0 h1 <;> linarith

end TwoPoint

end EmpiricalProcess
