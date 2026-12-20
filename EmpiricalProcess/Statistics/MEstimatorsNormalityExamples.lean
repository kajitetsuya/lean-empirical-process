/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimatorsNormalityCLT

/-!
# Non-vacuity for Theorems 3.2.20 and 3.2.22 (the Gaussian mean model)

van der Vaart and Wellner (2023), §3.2.4.1 (pp. 410–413). The hypotheses of the asymptotic
normality theorems of `Statistics/MEstimatorsNormality.lean` and
`Statistics/MEstimatorsNormalityLocal.lean` are verified in the model
`m_θ(x) = θx − θ²/2` (`θ ∈ ℝ`, `θ₀ = 0`) with observations from `N(0, 1)`, whose M-estimator is
the sample mean `θ̂ₙ = X̄ₙ`. Here `ṁ(x) = x`, `P m_θ = −θ²/2`, `V = −1`, and
`m_θ − m_θ₀ − θṁ = −θ²/2` is constant in `x`, so the class of Theorem 3.2.20 consists of
constants. The conclusions of Theorems 3.2.20 and 3.2.22 are exact identities in this model
(`√n X̄ₙ = 𝔾ₙ id`); the examples show that the hypotheses can hold simultaneously for a
non-degenerate estimator. The conclusion of Corollary 3.2.24 is the central limit theorem
`√n X̄ₙ ⇝ N(0, 1)`.

## Main results

* `isDonskerL2_of_forall_eq_const`: a class of bounded constant functions satisfies
  `IsDonskerL2` (for any law).
* `gaussMean_tendstoZero_sqrt_mul_sub_add_empProcVec`: the hypotheses of
  `tendstoZero_sqrt_mul_sub_add_of_isDonskerL2` (Theorem 3.2.20) hold in the model.
  `gaussMean_littleO_empProc_linDiff_of_isDonsker` and
  `gaussMean_tendstoZero_sqrt_mul_sub_add_of_isDonsker`: the same for the book's predicate
  `IsDonsker` (`gaussMean_isDonsker`).
* `gaussMean_tendstoZero_sqrt_mul_sub_add_localScore`: the hypotheses of
  `tendstoZero_sqrt_mul_sub_add_localScore` (Theorem 3.2.22, hence of `tendstoZero_localRem`)
  hold; the asymptotic equicontinuity is `asymptoticallyEquicontinuous_gaussMeanLocalProc`.
* No example is given for `tendstoZero_localRem_of_changingClassUniformEntropy`.
* `gaussMean_weakConv_sqrt_mul`: the hypotheses of `weakConv_sqrt_mul_sub` (Corollary 3.2.24)
  hold, including the Lindeberg condition for the envelopes `δ|x| + δ²`
  (`tendsto_gaussMeanEnv_lindeberg`).
-/

namespace EmpiricalProcess.MEstimators

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

section Constants

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `𝔾ₙ` vanishes on constant functions. -/
theorem empProc_const (c : ℝ) {n : ℕ} (y : Fin n → 𝒳) : empProc P (fun _ => c) y = 0 := by
  simp [empProc]

/-- **A class of bounded constants is Donsker** (`IsDonskerL2`): the empirical process vanishes
on it and bounded subsets of `ℝ` are totally bounded. -/
theorem isDonskerL2_of_forall_eq_const {𝓕 : Set (𝒳 → ℝ)} {R : ℝ}
    (h : ∀ f ∈ 𝓕, ∃ c : ℝ, |c| ≤ R ∧ f = fun _ => c) : IsDonskerL2 P 𝓕 := by
  classical
  refine ⟨fun f hf => ?_, fun ε hε => ?_, fun x hx η hη => ⟨1, one_pos, ?_⟩⟩
  · obtain ⟨c, -, rfl⟩ := h f hf
    exact memLp_const c
  · set C : Set ℝ := {c | |c| ≤ R ∧ (fun _ : 𝒳 => c) ∈ 𝓕}
    have hC : C ⊆ Icc (-R) R := fun c hc => abs_le.1 hc.1
    obtain ⟨t, htC, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
      ((isCompact_Icc (a := -R) (b := R)).totallyBounded.subset hC) ε hε
    refine ⟨htf.toFinset.image fun c => fun _ : 𝒳 => c, ?_, fun f hf => ?_⟩
    · intro g hg
      simp only [Finset.coe_image, Set.Finite.coe_toFinset, mem_image] at hg
      obtain ⟨c, hct, rfl⟩ := hg
      exact (htC hct).2
    · obtain ⟨c, hcR, rfl⟩ := h f hf
      obtain ⟨c', hc't, hcc'⟩ := mem_iUnion₂.1 (hcov ⟨hcR, hf⟩)
      refine ⟨fun _ => c', Finset.mem_image_of_mem _ (htf.mem_toFinset.2 hc't), ?_⟩
      have hfun : ((fun _ : 𝒳 => c) - fun _ : 𝒳 => c') = fun _ => c - c' := rfl
      rw [hfun, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by rw [← Real.dist_eq]; exact hcc')
  · refine Eventually.of_forall fun n => le_trans (le_of_eq ?_) bot_le
    refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun ω hω => ?_)
    obtain ⟨f, hf, g, hg, -, hlt⟩ := hω
    obtain ⟨c, -, rfl⟩ := h f hf
    obtain ⟨c', -, rfl⟩ := h g hg
    have hfun : ((fun _ : 𝒳 => c) - fun _ : 𝒳 => c') = fun _ => c - c' := rfl
    rw [hfun, empProc_const, abs_zero] at hlt
    linarith

end Constants

/-! ### The Gaussian mean model -/

section GaussMean

/-- The criterion `m_θ(x) = θx − θ²/2` of the Gaussian mean model; `ℙₙ m_θ` is maximized at the
sample mean. -/
noncomputable def gaussMeanCrit (θ x : ℝ) : ℝ := θ * x - θ ^ 2 / 2

/-- The sample mean `X̄ₙ = n⁻¹ ∑_{i<n} Xᵢ` on the canonical space. -/
noncomputable def canonMean (n : ℕ) (ω : ℕ → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ω i

/-- The second derivative `V = −1` of `θ ↦ P m_θ = −θ²/2`. -/
noncomputable def gaussMeanV : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ

theorem gaussMean_integrable_id :
    Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable (by norm_num)

theorem gaussMean_memLp_two_id : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := by
  have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  rw [ENNReal.coe_ofNat] at h
  exact h

theorem gaussMean_integral_sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_eq_sub (μ := gaussianReal 0 1) gaussMean_memLp_two_id
  rw [variance_fun_id_gaussianReal] at h
  have h0 : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  simp only [Pi.pow_apply, h0, NNReal.coe_one] at h
  linarith

theorem integral_gaussMeanCrit (θ : ℝ) :
    ∫ x, gaussMeanCrit θ x ∂gaussianReal 0 1 = -(θ ^ 2 / 2) := by
  simp only [gaussMeanCrit]
  rw [integral_sub (gaussMean_integrable_id.const_mul θ) (integrable_const _),
    integral_const_mul, integral_id_gaussianReal, integral_const]
  simp

theorem linDiff_gaussMeanCrit (θ : ℝ) :
    linDiff gaussMeanCrit (fun x : ℝ => x) 0 θ = fun _ => -(θ ^ 2 / 2) := by
  funext x
  simp only [linDiff, gaussMeanCrit, sub_zero, RCLike.inner_apply, conj_trivial]
  ring

theorem linQuotClass_gaussMeanCrit_const {f : ℝ → ℝ}
    (hf : f ∈ linQuotClass gaussMeanCrit (fun x : ℝ => x) 0 1) :
    ∃ c : ℝ, |c| ≤ 1 ∧ f = fun _ => c := by
  obtain ⟨θ, ⟨hpos, hlt⟩, rfl⟩ := hf
  refine ⟨-(θ ^ 2 / 2) / ‖θ - 0‖, ?_, ?_⟩
  · rw [sub_zero, Real.norm_eq_abs] at hpos hlt ⊢
    rw [abs_div, abs_neg, abs_abs, abs_of_nonneg (by positivity), div_le_one hpos, ← sq_abs]
    nlinarith
  · funext x
    simp only [linQuot, linDiff_gaussMeanCrit]

theorem gaussMean_small (ε : ℝ) (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ θ : ℝ, ‖θ - 0‖ < ρ →
    ∫ x, linDiff gaussMeanCrit (fun x : ℝ => x) 0 θ x ^ 2 ∂gaussianReal 0 1 ≤
      ε * ‖θ - 0‖ ^ 2 := by
  refine ⟨2 * Real.sqrt ε, by positivity, fun θ hθ => ?_⟩
  rw [linDiff_gaussMeanCrit, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [sub_zero, Real.norm_eq_abs] at hθ ⊢
  have h1 : θ ^ 2 < 4 * ε := by
    have h2 : |θ| ^ 2 < (2 * Real.sqrt ε) ^ 2 := pow_lt_pow_left₀ hθ (abs_nonneg _) two_ne_zero
    rw [sq_abs, mul_pow, Real.sq_sqrt hε.le] at h2
    linarith
  rw [sq_abs]
  nlinarith [sq_nonneg θ]

theorem gaussMeanV_symm (x y : ℝ) : ⟪gaussMeanV x, y⟫ = ⟪x, gaussMeanV y⟫ := by
  simp [gaussMeanV]

theorem gaussMeanV_neg (h : ℝ) : ⟪gaussMeanV h, h⟫ ≤ -1 * ‖h‖ ^ 2 := by
  simp only [gaussMeanV, neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
    real_inner_self_eq_norm_sq]
  linarith

theorem gaussMeanV_neg_neg (z : ℝ) : gaussMeanV (-z) = z := by
  simp [gaussMeanV]

theorem gaussMean_taylor (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ‖h‖ < δ →
    |∫ x, gaussMeanCrit (0 + h) x ∂gaussianReal 0 1 - ∫ x, gaussMeanCrit 0 x ∂gaussianReal 0 1 -
      1 / 2 * ⟪gaussMeanV h, h⟫| ≤ ε * ‖h‖ ^ 2 := by
  refine ⟨1, one_pos, fun h _ => ?_⟩
  rw [zero_add, integral_gaussMeanCrit, integral_gaussMeanCrit]
  simp only [gaussMeanV, neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have : -(h ^ 2 / 2) - -((0 : ℝ) ^ 2 / 2) - 1 / 2 * -h ^ 2 = 0 := by ring
  rw [this, abs_zero]
  positivity

theorem gaussMean_integrable (θ : ℝ) : Integrable (gaussMeanCrit θ) (gaussianReal 0 1) :=
  (gaussMean_integrable_id.const_mul θ).sub (integrable_const _)

theorem gaussMean_measurable (θ : ℝ) : Measurable (gaussMeanCrit θ) :=
  (measurable_id.const_mul θ).sub measurable_const

/-- Consistency of the sample mean on the canonical space, by Chebyshev's inequality. -/
theorem gaussMean_consistent_canon :
    TendstoZeroOuterProb (fun _ => canonLaw (gaussianReal 0 1))
      fun n ω => ‖canonMean n ω - 0‖ := by
  set P := gaussianReal 0 1
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / ε ^ 2) / n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hG : ∀ ω : ℕ → ℝ, empProc P (fun x : ℝ => x) (fun i : Fin n => canonSample i ω) =
      Real.sqrt n * canonMean n ω := fun ω => by
    rw [empProc_eq_sqrt_mul, integral_id_gaussianReal, sub_zero]
    rfl
  refine le_trans (measure_mono fun ω (hω : ε < |‖canonMean n ω - 0‖|) => ?_)
    ((canonLaw_lt_abs_empProc_le gaussMean_memLp_two_id n
      (mul_pos hε hsn)).trans (ENNReal.ofReal_le_ofReal ?_))
  · show ε * Real.sqrt n < |empProc P (fun x : ℝ => x) (fun i : Fin n => canonSample i ω)|
    rw [hG, abs_mul, abs_of_pos hsn, mul_comm]
    rw [abs_norm, sub_zero, Real.norm_eq_abs] at hω
    exact mul_lt_mul_of_pos_left hω hsn
  · rw [gaussMean_integral_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [div_div, one_div]

/-- The sample mean maximizes `ℙₙ m_θ` exactly, on the canonical space. -/
theorem gaussMean_near_canon (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => canonLaw (gaussianReal 0 1) {ω | ∃ θ ∈ (univ : Set ℝ),
      (n : ℝ)⁻¹ * ∑ i : Fin n, gaussMeanCrit (canonMean n ω) (canonSample i ω) + η / n <
        (n : ℝ)⁻¹ * ∑ i : Fin n, gaussMeanCrit θ (canonSample i ω)}) atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
  symm
  refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun ω hω => ?_)
  obtain ⟨θ, -, hlt⟩ := hω
  have hsum : ∀ θ', (n : ℝ)⁻¹ * ∑ i : Fin n, gaussMeanCrit θ' (canonSample i ω) =
      θ' * canonMean n ω - θ' ^ 2 / 2 * ((n : ℝ)⁻¹ * n) := fun θ' => by
    simp only [gaussMeanCrit, canonMean, canonSample, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum, hsum] at hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [canonMean] at hlt
  · have h1 : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ (by positivity)
    rw [h1] at hlt
    have : 0 ≤ η / n := by positivity
    nlinarith [sq_nonneg (θ - canonMean n ω)]

/-- The class of Theorem 3.2.20 in the Gaussian mean model is `P`-Donsker for the book's
predicate (`isDonsker_iff_isDonskerL2`, envelope `1`). -/
theorem gaussMean_isDonsker :
    IsDonsker (gaussianReal 0 1) (linQuotClass gaussMeanCrit (fun x : ℝ => x) 0 1) := by
  have hne : Nonempty (linQuotClass gaussMeanCrit (fun x : ℝ => x) 0 1) :=
    ⟨⟨_, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hc := fun f (hf : f ∈ linQuotClass gaussMeanCrit (fun x : ℝ => x) 0 1) =>
    linQuotClass_gaussMeanCrit_const hf
  refine (isDonsker_iff_isDonskerL2 (G := fun _ => (1 : ℝ)) (fun f hf => ?_) (fun f hf => ?_)
    (integrable_const _) (fun f hf z => ?_)).2
    (isDonskerL2_of_forall_eq_const fun f hf => hc f hf)
  · obtain ⟨c, -, rfl⟩ := hc f hf
    exact measurable_const
  · obtain ⟨c, -, rfl⟩ := hc f hf
    exact memLp_const c
  · obtain ⟨c, hc1, rfl⟩ := hc f hf
    exact hc1

/-- **Non-vacuity of Theorem 3.2.20** (`tendstoZero_sqrt_mul_sub_add_of_isDonskerL2`): in the
Gaussian mean model (`X₁, X₂, … ∼ N(0, 1)` i.i.d., `m_θ(x) = θx − θ²/2`, `θ₀ = 0`, `ṁ(x) = x`,
`V = −1`, `Θ = ℝ`), all hypotheses hold for the sample mean `θ̂ₙ = X̄ₙ`, with the class of
Theorem 3.2.20 a class of constants. The conclusion `√n X̄ₙ − 𝔾ₙ id = o*_P(1)` is an exact
identity here: the quantity `√n X̄ₙ − 𝔾ₙ id` is identically `0`. -/
theorem gaussMean_tendstoZero_sqrt_mul_sub_add_empProcVec :
    TendstoZeroOuterProb (fun _ => canonLaw (gaussianReal 0 1)) fun n ω =>
      ‖Real.sqrt n • (canonMean n ω - 0) +
        -(empProcVec (gaussianReal 0 1) (fun x : ℝ => x)
          (fun i : Fin n => canonSample i ω))‖ :=
  tendstoZero_sqrt_mul_sub_add_of_isDonskerL2 univ 0 univ_mem gaussMeanCrit gaussMean_integrable
    (fun x : ℝ => x) gaussMean_memLp_two_id one_pos
    (isDonskerL2_of_forall_eq_const fun _ hf => linQuotClass_gaussMeanCrit_const hf)
    gaussMean_small gaussMeanV gaussMeanV_symm one_pos gaussMeanV_neg (fun z => -z)
    gaussMeanV_neg_neg gaussMean_taylor canonMean (fun _ _ => mem_univ _)
    gaussMean_consistent_canon gaussMean_near_canon

/-- **Non-vacuity of Theorem 3.2.20, first assertion, for the book's Donsker predicate**
(`littleO_empProc_linDiff_of_isDonsker`), in the Gaussian mean model with `θ̃ₙ = X̄ₙ`. -/
theorem gaussMean_littleO_empProc_linDiff_of_isDonsker :
    LittleOOuterProb (fun _ => canonLaw (gaussianReal 0 1))
      (fun n ω => empProc (gaussianReal 0 1)
        (linDiff gaussMeanCrit (fun x : ℝ => x) 0 (canonMean n ω))
        (fun i : Fin n => canonSample i ω))
      (fun n ω => ‖canonMean n ω - 0‖) :=
  littleO_empProc_linDiff_of_isDonsker gaussMeanCrit (fun x : ℝ => x) 0 one_pos
    (fun θ _ => gaussMean_measurable θ) (gaussMean_measurable 0) measurable_id gaussMean_isDonsker
    gaussMean_small canonMean gaussMean_consistent_canon

/-- **Non-vacuity of Theorem 3.2.20 for the book's Donsker predicate**
(`tendstoZero_sqrt_mul_sub_add_of_isDonsker`), in the Gaussian mean model; as for
`gaussMean_tendstoZero_sqrt_mul_sub_add_empProcVec`, the quantity is identically `0`. -/
theorem gaussMean_tendstoZero_sqrt_mul_sub_add_of_isDonsker :
    TendstoZeroOuterProb (fun _ => canonLaw (gaussianReal 0 1)) fun n ω =>
      ‖Real.sqrt n • (canonMean n ω - 0) +
        -(empProcVec (gaussianReal 0 1) (fun x : ℝ => x)
          (fun i : Fin n => canonSample i ω))‖ :=
  tendstoZero_sqrt_mul_sub_add_of_isDonsker univ 0 univ_mem gaussMeanCrit gaussMean_integrable
    (fun x : ℝ => x) gaussMean_memLp_two_id one_pos (fun θ _ => gaussMean_measurable θ)
    measurable_id gaussMean_isDonsker gaussMean_small gaussMeanV gaussMeanV_symm one_pos
    gaussMeanV_neg (fun z => -z) gaussMeanV_neg_neg gaussMean_taylor canonMean
    (fun _ _ => mem_univ _) gaussMean_consistent_canon gaussMean_near_canon

end GaussMean

/-! ### The Gaussian mean model on `(ℝⁿ, N(0, 1)ⁿ)`: Theorem 3.2.22 and Corollary 3.2.24 -/

section GaussMeanLocal

/-- The sample mean `X̄ₙ = n⁻¹ ∑ᵢ yᵢ` on `ℝⁿ`. -/
noncomputable def piMean (n : ℕ) (y : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i, y i

theorem empProc_gaussianReal_mul_sub (a c : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    empProc (gaussianReal 0 1) (fun x => a * x - c) y =
      a * empProc (gaussianReal 0 1) (fun x => x) y := by
  unfold empProc
  rw [integral_sub (gaussMean_integrable_id.const_mul a) (integrable_const c),
    integral_const_mul, integral_id_gaussianReal, integral_const]
  simp only [probReal_univ, one_smul, mul_zero, zero_sub, sub_zero]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem localDiff_gaussMeanCrit {n : ℕ} (hn : 1 ≤ n) (h : ℝ) :
    localDiff gaussMeanCrit 0 n h = fun x => h * x - h ^ 2 / (2 * Real.sqrt n) := by
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  funext x
  simp only [localDiff, gaussMeanCrit, zero_add, smul_eq_mul, zero_mul]
  field_simp
  ring

theorem empProc_localDiff_gaussMeanCrit {n : ℕ} (h : ℝ) (y : Fin n → ℝ) :
    empProc (gaussianReal 0 1) (localDiff gaussMeanCrit 0 n h) y =
      h * empProc (gaussianReal 0 1) (fun x => x) y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empProc]
  · rw [localDiff_gaussMeanCrit hn, empProc_gaussianReal_mul_sub]

/-- The localized process `h ↦ 𝔾ₙ(√n(m_{h/√n} − m₀)) = h 𝔾ₙ id` on `{|h| ≤ K}`, as an element
of `ℓ^∞`. -/
noncomputable def gaussMeanLocalProc (K : ℝ) (n : ℕ) (y : Fin n → ℝ) :
    LInf (Metric.closedBall (0 : ℝ) K) :=
  ⟨fun h => (h : ℝ) * empProc (gaussianReal 0 1) (fun x => x) y,
    memℓp_infty_iff.2 ⟨K * |empProc (gaussianReal 0 1) (fun x => x) y|, by
      rintro _ ⟨h, rfl⟩
      have hh : |(h : ℝ)| ≤ K := by
        have := mem_closedBall_zero_iff.1 h.2
        rwa [Real.norm_eq_abs] at this
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)⟩⟩

theorem gaussMeanLocalProc_apply (K : ℝ) {n : ℕ} (y : Fin n → ℝ)
    (h : Metric.closedBall (0 : ℝ) K) :
    gaussMeanLocalProc K n y h = empProc (gaussianReal 0 1) (localDiff gaussMeanCrit 0 n h) y := by
  rw [empProc_localDiff_gaussMeanCrit]
  rfl

theorem measure_lt_abs_empProc_id_le {n : ℕ} {x : ℝ} (hx : 0 < x) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      {y | x < |empProc (gaussianReal 0 1) (fun z => z) y|} ≤ ENNReal.ofReal (1 / x ^ 2) := by
  have := measure_lt_abs_empProc_le gaussMean_memLp_two_id n hx
  rwa [gaussMean_integral_sq] at this

theorem asymptoticallyEquicontinuous_gaussMeanLocalProc (K : ℝ) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (gaussMeanLocalProc K) atTop := by
  intro ε η hε hη
  set τ : ℝ := ε * Real.sqrt η / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  refine ⟨τ, hτ0, lt_of_le_of_lt (limsup_le_of_le (h := Eventually.of_forall fun n =>
    (measure_mono ?_).trans (measure_lt_abs_empProc_id_le (n := n) (div_pos hε hτ0))))
    ((ENNReal.ofReal_lt_ofReal_iff hη).2 ?_)⟩
  · rintro y ⟨s, t, hst, hlt⟩
    show ε / τ < |empProc (gaussianReal 0 1) (fun z => z) y|
    simp only [gaussMeanLocalProc] at hlt
    change ε < |(s : ℝ) * _ - (t : ℝ) * _| at hlt
    rw [← sub_mul, abs_mul] at hlt
    have hd : |(s : ℝ) - t| < τ := by
      rw [← Real.dist_eq]
      exact hst
    rw [div_lt_iff₀ hτ0]
    calc ε < |(s : ℝ) - t| * |empProc (gaussianReal 0 1) (fun z => z) y| := hlt
      _ ≤ τ * |empProc (gaussianReal 0 1) (fun z => z) y| :=
          mul_le_mul_of_nonneg_right hd.le (abs_nonneg _)
      _ = _ := mul_comm _ _
  · have h4 : τ ^ 2 = ε ^ 2 * η / 4 := by
      rw [hτ, div_pow, mul_pow, Real.sq_sqrt hη.le]
      ring
    rw [div_pow, div_div_eq_mul_div, one_mul, h4, div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hε]

theorem tendsto_integral_localDiff_gaussMeanCrit_sq (g h : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, (localDiff gaussMeanCrit 0 n g x -
      localDiff gaussMeanCrit 0 n h x) ^ 2 ∂gaussianReal 0 1) atTop
      (𝓝 ⟪ContinuousLinearMap.id ℝ ℝ (g - h), g - h⟫) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => (g - h) ^ 2 + ((g ^ 2 - h ^ 2) / (2 * Real.sqrt n)) ^ 2) atTop
      (𝓝 ((g - h) ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop
      (hs.const_mul_atTop two_pos)).pow 2)
  simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero] at hc
  rw [← sq]
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [localDiff_gaussMeanCrit hn, localDiff_gaussMeanCrit hn]
  set c := (g ^ 2 - h ^ 2) / (2 * Real.sqrt n)
  have hpt : ∀ x : ℝ, (g * x - g ^ 2 / (2 * Real.sqrt n) - (h * x - h ^ 2 / (2 * Real.sqrt n))) ^ 2
      = (g - h) ^ 2 * x ^ 2 - 2 * (g - h) * c * x + c ^ 2 := fun x => by
    simp only [c]
    ring
  simp_rw [hpt]
  have hi2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    gaussMean_memLp_two_id.integrable_sq
  have i1 : Integrable (fun x : ℝ => (g - h) ^ 2 * x ^ 2 - 2 * (g - h) * c * x)
      (gaussianReal 0 1) :=
    (hi2.const_mul _).sub (gaussMean_integrable_id.const_mul _)
  have i2 : Integrable (fun x : ℝ => 2 * (g - h) * c * x) (gaussianReal 0 1) :=
    gaussMean_integrable_id.const_mul _
  rw [integral_add i1 (integrable_const _), integral_sub (hi2.const_mul _) i2,
    integral_const_mul, integral_const_mul,
    gaussMean_integral_sq, integral_id_gaussianReal, integral_const]
  simp

theorem memLp_gaussMeanCrit_sub (θ : ℝ) :
    MemLp (fun x => gaussMeanCrit θ x - gaussMeanCrit 0 x) 2 (gaussianReal 0 1) := by
  have : (fun x => gaussMeanCrit θ x - gaussMeanCrit 0 x) = fun x => θ * x - θ ^ 2 / 2 := by
    funext x; simp [gaussMeanCrit]
  rw [this]
  exact (gaussMean_memLp_two_id.const_mul θ).sub (memLp_const _)

theorem boundedOuterProb_sqrt_mul_piMean :
    BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      fun n y => Real.sqrt n * ‖piMean n y - 0‖ := by
  refine boundedOuterProb_of_le_div_sq (B := 1) (Eventually.of_forall fun n K hK => ?_)
  refine le_trans (measure_mono fun y hy => ?_) (measure_lt_abs_empProc_id_le hK)
  simp only [mem_ofPred_eq] at hy ⊢
  rw [empProc_eq_sqrt_mul, integral_id_gaussianReal, sub_zero]
  rw [sub_zero, Real.norm_eq_abs, ← abs_of_nonneg (Real.sqrt_nonneg n), ← abs_mul,
    abs_abs] at hy
  exact hy

theorem gaussMean_near_pi (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => gaussianReal 0 1) {y | ∃ θ ∈ (univ : Set ℝ),
      (n : ℝ)⁻¹ * ∑ i, gaussMeanCrit (piMean n y) (y i) + η / n <
        (n : ℝ)⁻¹ * ∑ i, gaussMeanCrit θ (y i)}) atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
  symm
  refine measure_eq_zero_iff_ae_notMem.2 (Eventually.of_forall fun y hy => ?_)
  obtain ⟨θ, -, hlt⟩ := hy
  have hsum : ∀ θ', (n : ℝ)⁻¹ * ∑ i, gaussMeanCrit θ' (y i) =
      θ' * piMean n y - θ' ^ 2 / 2 * ((n : ℝ)⁻¹ * n) := fun θ' => by
    simp only [gaussMeanCrit, piMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum, hsum] at hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [piMean] at hlt
  · have h1 : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ (by positivity)
    rw [h1] at hlt
    have : 0 ≤ η / n := by positivity
    nlinarith [sq_nonneg (θ - piMean n y)]

/-- **Non-vacuity of Theorem 3.2.22** (`tendstoZero_sqrt_mul_sub_add_localScore`, which uses
`tendstoZero_localRem`): in the Gaussian mean model on `(ℝⁿ, N(0, 1)ⁿ)` with `θ₀ = 0`, the basis
`b = (1)` and `Σ = 1`, all hypotheses hold for the sample mean; the conclusion is
`√n X̄ₙ − 𝔾ₙ(√n(m_{1/√n} − m₀)) = o*_P(1)`. It is an exact identity here: since
`𝔾ₙ(√n(m_{1/√n} − m₀)) = 𝔾ₙ id = √n X̄ₙ`, the quantity is identically `0`. No example is given
for `tendstoZero_localRem_of_changingClassUniformEntropy`: verifying the uniform entropy,
separability and measurability conditions of `ChangingClassUniformEntropy` for the localized
classes is not done here. -/
theorem gaussMean_tendstoZero_sqrt_mul_sub_add_localScore :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) fun n y =>
      ‖Real.sqrt n • (piMean n y - 0) + -(localScore (gaussianReal 0 1) gaussMeanCrit 0
        (OrthonormalBasis.singleton (Fin 1) ℝ) y)‖ :=
  tendstoZero_sqrt_mul_sub_add_localScore univ 0 univ_mem gaussMeanCrit
    (fun θ => (gaussMean_integrable_id.const_mul θ).sub (integrable_const _))
    (OrthonormalBasis.singleton (Fin 1) ℝ) one_pos (fun θ _ => memLp_gaussMeanCrit_sub θ)
    (ContinuousLinearMap.id ℝ ℝ) tendsto_integral_localDiff_gaussMeanCrit_sq gaussMeanLocalProc
    (fun K _ y h => gaussMeanLocalProc_apply K y h) asymptoticallyEquicontinuous_gaussMeanLocalProc
    gaussMeanV (fun x y => by simp [gaussMeanV]) one_pos
    (fun h => by
      simp only [gaussMeanV, neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
        real_inner_self_eq_norm_sq]
      linarith)
    (fun z => -z) (fun z => by simp [gaussMeanV]) gaussMean_taylor piMean
    (fun _ _ => mem_univ _) boundedOuterProb_sqrt_mul_piMean gaussMean_near_pi

end GaussMeanLocal

/-! ### Corollary 3.2.24 in the Gaussian mean model -/

section GaussMeanCLT

/-- The envelope `M_δ(x) = δ|x| + δ²` of `{m_θ − m₀ : |θ| < δ}` in the Gaussian mean model. -/
noncomputable def gaussMeanEnv (δ x : ℝ) : ℝ := δ * |x| + δ ^ 2

theorem abs_gaussMeanCrit_sub_le (δ θ : ℝ) (hθ : ‖θ - 0‖ < δ) (x : ℝ) :
    |gaussMeanCrit θ x - gaussMeanCrit 0 x| ≤ gaussMeanEnv δ x := by
  rw [sub_zero, Real.norm_eq_abs] at hθ
  have h0 : 0 ≤ δ := (abs_nonneg _).trans hθ.le
  have hsq : θ ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hθ.le 2
  simp only [gaussMeanCrit, gaussMeanEnv, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero]
  calc |θ * x - θ ^ 2 / 2| ≤ |θ * x| + |θ ^ 2 / 2| := abs_sub _ _
    _ = |θ| * |x| + θ ^ 2 / 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ θ ^ 2 / 2)]
    _ ≤ δ * |x| + δ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hθ.le (abs_nonneg x)
        nlinarith

theorem memLp_gaussMeanEnv (δ : ℝ) : MemLp (gaussMeanEnv δ) 2 (gaussianReal 0 1) :=
  (gaussMean_memLp_two_id.norm.const_mul δ).add (memLp_const _)

theorem integrable_abs_add_one_pow_three :
    Integrable (fun x : ℝ => (|x| + 1) ^ 3) (gaussianReal 0 1) := by
  have h3 : MemLp (fun x : ℝ => x) ((3 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 3
    rw [ENNReal.coe_ofNat] at h
    exact_mod_cast h
  have h := (h3.norm.add (memLp_const (1 : ℝ))).integrable_norm_pow (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |x| + 1)]

/-- The Lindeberg condition `P M_δ²{M_δ > η} = o(δ²)` for the envelopes `δ|x| + δ²` under
`N(0, 1)`: the integral is at most `δ³ P(|x| + 1)³/η` for `δ ≤ 1`. -/
theorem tendsto_gaussMeanEnv_lindeberg (η : ℝ) (hη : 0 < η) :
    Tendsto (fun δ => (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (gaussMeanEnv δ x)
      ∂gaussianReal 0 1) / δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  set C := ∫ x, (|x| + 1) ^ 3 ∂gaussianReal 0 1
  have hlim : Tendsto (fun δ : ℝ => δ * C / η) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => δ * C / η) (𝓝 0) (𝓝 (0 * C / η)) :=
      ((continuous_id.mul continuous_const).div_const η).tendsto 0
    rw [zero_mul, zero_div] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun δ => div_nonneg (integral_nonneg fun x =>
      indicator_nonneg (fun u _ => sq_nonneg u) _) (sq_nonneg δ)
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    obtain ⟨hδ0, hδ1⟩ := hδ
    have hpt : ∀ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (gaussMeanEnv δ x) ≤
        δ ^ 3 / η * (|x| + 1) ^ 3 := by
      intro x
      have hM0 : 0 ≤ gaussMeanEnv δ x := by unfold gaussMeanEnv; positivity
      have hMle : gaussMeanEnv δ x ≤ δ * (|x| + 1) := by
        unfold gaussMeanEnv; nlinarith [abs_nonneg x]
      by_cases h : η < gaussMeanEnv δ x
      · rw [indicator_of_mem (show gaussMeanEnv δ x ∈ {u : ℝ | η < u} from h)]
        have h1 : gaussMeanEnv δ x ^ 2 ≤ gaussMeanEnv δ x ^ 3 / η := by
          rw [le_div_iff₀ hη]
          nlinarith [sq_nonneg (gaussMeanEnv δ x)]
        have h2 : gaussMeanEnv δ x ^ 3 ≤ (δ * (|x| + 1)) ^ 3 :=
          pow_le_pow_left₀ hM0 hMle 3
        calc gaussMeanEnv δ x ^ 2 ≤ gaussMeanEnv δ x ^ 3 / η := h1
          _ ≤ (δ * (|x| + 1)) ^ 3 / η := div_le_div_of_nonneg_right h2 hη.le
          _ = δ ^ 3 / η * (|x| + 1) ^ 3 := by ring
      · rw [indicator_of_notMem (show gaussMeanEnv δ x ∉ {u : ℝ | η < u} from h)]
        positivity
    have hint : Integrable (fun x => δ ^ 3 / η * (|x| + 1) ^ 3) (gaussianReal 0 1) :=
      integrable_abs_add_one_pow_three.const_mul _
    have hle : ∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (gaussMeanEnv δ x)
        ∂gaussianReal 0 1 ≤ δ ^ 3 / η * C := by
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (Eventually.of_forall fun x =>
        indicator_nonneg (fun u _ => sq_nonneg u) _) hint (Eventually.of_forall hpt)
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ δ ^ 3 / η * C := hle
      _ = δ * C / η * δ ^ 2 := by field_simp

/-- **Non-vacuity of Corollary 3.2.24** (`weakConv_sqrt_mul_sub`): in the Gaussian mean model on
`(ℝⁿ, N(0, 1)ⁿ)` (`θ₀ = 0`, `b = (1)`, `Σ = 1`, `V = W = −1`, envelopes `δ|x| + δ²`), all
hypotheses hold for the sample mean, and `√n X̄ₙ` converges weakly to the image of
`N(0, 1)` (as `multivariateGaussian` on `ℝ¹`) under `v ↦ v₀`. -/
theorem gaussMean_weakConv_sqrt_mul :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => Real.sqrt n • (piMean n y - 0)) atTop
      ((multivariateGaussian 0 (Matrix.of fun j l =>
        (⟪ContinuousLinearMap.id ℝ ℝ (OrthonormalBasis.singleton (Fin 1) ℝ j),
            OrthonormalBasis.singleton (Fin 1) ℝ l⟫ +
          ⟪ContinuousLinearMap.id ℝ ℝ (OrthonormalBasis.singleton (Fin 1) ℝ l),
            OrthonormalBasis.singleton (Fin 1) ℝ j⟫) / 2)).map
        fun v => -gaussMeanV ((OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm v)) :=
  weakConv_sqrt_mul_sub univ 0 univ_mem gaussMeanCrit
    (fun θ => (gaussMean_integrable_id.const_mul θ).sub (integrable_const _))
    (fun θ => (measurable_id.const_mul θ).sub measurable_const)
    (OrthonormalBasis.singleton (Fin 1) ℝ) gaussMeanEnv (fun δ _ _ => memLp_gaussMeanEnv δ)
    (fun δ _ θ hθ x => abs_gaussMeanCrit_sub_le δ θ hθ x) tendsto_gaussMeanEnv_lindeberg
    (ContinuousLinearMap.id ℝ ℝ)
    tendsto_integral_localDiff_gaussMeanCrit_sq gaussMeanLocalProc
    (fun K _ y h => gaussMeanLocalProc_apply K y h) asymptoticallyEquicontinuous_gaussMeanLocalProc
    gaussMeanV (fun x y => by simp [gaussMeanV]) one_pos
    (fun h => by
      simp only [gaussMeanV, neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
        real_inner_self_eq_norm_sq]
      linarith)
    gaussMeanV (fun z => by simp [gaussMeanV]) gaussMean_taylor piMean
    (fun _ _ => mem_univ _) boundedOuterProb_sqrt_mul_piMean gaussMean_near_pi

end GaussMeanCLT

end EmpiricalProcess.MEstimators
