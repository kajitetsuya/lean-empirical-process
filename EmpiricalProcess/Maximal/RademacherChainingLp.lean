/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.UniformEntropy
import EmpiricalProcess.Maximal.SubWeibull

/-!
# `ψ₂` and `L_p` chaining for sub-Gaussian and Rademacher processes

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.2:
Corollary 2.2.9 (p. 152), via Theorem 2.2.4 (p. 147), with a base point, in `ψ₂`-Orlicz norm and
in `L_p`; and the conditional step in the proof of Theorem 2.14.1 (pp. 330–331) in `L_p` form.

## Main results

* `lintegral_rpow_le_of_orliczNormENN_psiExp_le`: moments from an exponential Orlicz norm for
  `[0, ∞]`-valued variables, `E Y^p ≤ 2 (p/(α e))^{p/α} ‖Y‖_{ψ_α}^p` for `α, p > 0` (the
  inequality `‖Y‖_p ≲ ‖Y‖_{ψ_α}` of p. 145 with an explicit constant).
* `exists_orliczNormENN_iSup_enorm_le_of_isSubGaussianProcess`: for a separable sub-Gaussian
  process with a base point `t₀` within distance `θ` of every `t`,
  `‖sup_t |X_t|‖_{ψ₂} ≤ ‖X_{t₀}‖_{ψ₂} + K ∫₀^θ ψ₂⁻¹(D(ε, d)) dε` (Corollary 2.2.9 in `ψ₂` norm
  with a base point); `exists_lintegral_iSup_enorm_rpow_le_of_isSubGaussianProcess` is its `L_p`
  consequence, with `K` independent of `p`.
* `exists_lintegral_rademacher_sup_rpow_le`: the Rademacher process over `A ⊆ ℝⁿ` with
  `diam A ≤ θ` and `a₀ ∈ A`,
  `E sup_{a ∈ A} |∑ εᵢ aᵢ|^p ≤ 2 (p/(2e))^{p/2} (√6 ‖a₀‖ + K ∫₀^θ ψ₂⁻¹(D(ε, A)) dε)^p`.
* `lintegral_symmetrizedSup_rpow_le_sampleEntropy`: the conditional `L_p` step of
  Theorem 2.14.1 at a fixed sample `y`,
  `n^{p/2} E_ε ‖ℙₙ°‖_𝓕^p ≤ 2 (p/(2e))^{p/2} (√6 σₙ + K ‖F‖ₙ J_y(2θₙ))^p`.

`K = rademacherPsiConst` is a single universal constant (it does not depend on `n`, `A`, the class,
the sample or `p`); its value is not computed.

## Deviations

* The index set is arbitrary with a countable separant (the book: a separable process); the
  base-point condition `d(t, t₀) ≤ θ` for all `t` replaces the book's `θ = diam T`.
* The book (p. 145) states `‖X‖_p ≤ C_α p^{1/α} ‖X‖_{ψ_α}` with `C_α` unspecified; here
  `C_α^p = 2 (α e)^{-p/α}`, for all `α, p > 0`.
* As in `EmpiricalProcess.Maximal.UniformEntropy`, entropy integrals use packing numbers and
  `ψ₂⁻¹(m) = √(log(1 + m))`, and the upper limit is the diameter bound `2θₙ`; the base-point
  term `√6 σₙ` is kept separate.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Moments from an exponential Orlicz norm -/

/-- Pointwise: `y^p ≤ (p/(α e))^{p/α} C^p (ψ_α(y / C) + 1)` on `[0, ∞]`, for `α, p, C > 0`. -/
theorem rpow_le_mul_youngExt_psiExp_add_one {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 0 < p)
    {C : ℝ≥0} (hC : 0 < C) (y : ℝ≥0∞) :
    y ^ p ≤ ENNReal.ofReal ((p / α / Real.exp 1) ^ (p / α)) * (C : ℝ≥0∞) ^ p *
      (youngExt (psiExp α) (y / C) + 1) := by
  have hpα : 0 < p / α := div_pos hp hα
  have hk : 0 < (p / α / Real.exp 1) ^ (p / α) := by positivity
  by_cases hy : y = ⊤
  · subst hy
    rw [ENNReal.top_div_of_ne_top ENNReal.coe_ne_top, youngExt_top, top_add,
      ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (ENNReal.ofReal_pos.2 hk).ne'
        (ENNReal.rpow_pos (by exact_mod_cast hC) ENNReal.coe_ne_top).ne'
  set u := y.toReal with hu
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hyu : y = ENNReal.ofReal u := (ENNReal.ofReal_toReal hy).symm
  have hdiv : y / C = ENNReal.ofReal (u / C) := by
    rw [hyu, ENNReal.ofReal_div_of_pos hC0, ENNReal.ofReal_coe_nnreal]
  have hv : 0 ≤ u / C := div_nonneg hu0 hC0.le
  rw [hdiv, youngExt_of_ne_top _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hv, hyu,
    ENNReal.ofReal_rpow_of_nonneg hu0 hp.le, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hp.le, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (psiExp_nonneg hv) zero_le_one,
    ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hαp : α * (p / α) = p := by field_simp
  have hkey := rpow_le_mul_exp (Real.rpow_nonneg hv α) hpα
  rw [← Real.rpow_mul hv, hαp] at hkey
  have hX' : u ^ p = (C : ℝ) ^ p * (u / C) ^ p := by
    rw [Real.div_rpow hu0 hC0.le]
    field_simp
  rw [hX', psiExp, sub_add_cancel]
  calc (C : ℝ) ^ p * (u / C) ^ p
      ≤ (C : ℝ) ^ p * ((p / α / Real.exp 1) ^ (p / α) * Real.exp ((u / C) ^ α)) := by gcongr
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Moments from an admissible constant: if `‖Y‖_{ψ_α} < C` then
`E Y^p ≤ 2 (p/(α e))^{p/α} C^p`, for `[0, ∞]`-valued `Y` (no measurability needed; the left
side is a lower integral) and `α, p > 0`. -/
theorem lintegral_rpow_le_of_orliczNormENN_psiExp_lt [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) {Y : Ω → ℝ≥0∞} {C : ℝ≥0} (hC : orliczNormENN (psiExp α) Y μ < C) {p : ℝ}
    (hp : 0 < p) :
    ∫⁻ ω, Y ω ^ p ∂μ ≤ 2 * ENNReal.ofReal ((p / α / Real.exp 1) ^ (p / α)) * (C : ℝ≥0∞) ^ p := by
  have hC0 : 0 < C := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hC)
  have hadm : ∫⁻ ω, youngExt (psiExp α) (Y ω / C) ∂μ ≤ 1 := by
    simp only [orliczNormENN, iInf_lt_iff] at hC
    obtain ⟨C', _, hC'1, hlt⟩ := hC
    refine le_trans (lintegral_mono fun ω => ?_) hC'1
    exact monotone_youngExt_psiExp hα (ENNReal.div_le_div_left (by exact_mod_cast hlt.le) _)
  set k := ENNReal.ofReal ((p / α / Real.exp 1) ^ (p / α)) * (C : ℝ≥0∞) ^ p with hk
  have hkt : k ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top)
  calc ∫⁻ ω, Y ω ^ p ∂μ ≤ ∫⁻ ω, k * (youngExt (psiExp α) (Y ω / C) + 1) ∂μ :=
        lintegral_mono fun ω => rpow_le_mul_youngExt_psiExp_add_one hα hp hC0 (Y ω)
    _ = k * (∫⁻ ω, youngExt (psiExp α) (Y ω / C) ∂μ + 1) := by
        rw [lintegral_const_mul' _ _ hkt, lintegral_add_right _ measurable_const, lintegral_const,
          measure_univ, mul_one]
    _ ≤ k * (1 + 1) := by gcongr
    _ = _ := by rw [hk, one_add_one_eq_two]; ring

/-- **Moments from an exponential Orlicz norm** (van der Vaart and Wellner 2023, p. 145:
`‖Y‖_p ≤ C_α p^{1/α} ‖Y‖_{ψ_α}` with `C_α` unspecified; here `C_α^p = 2 (α e)^{-p/α}`): for every
`[0, ∞]`-valued `Y` and every bound `B ≥ ‖Y‖_{ψ_α}`, `E Y^p ≤ 2 (p/(α e))^{p/α} B^p`, for all
`α, p > 0`. No measurability is needed (the left side is a lower integral). -/
theorem lintegral_rpow_le_of_orliczNormENN_psiExp_le [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) {Y : Ω → ℝ≥0∞} {B : ℝ≥0∞} (hB : orliczNormENN (psiExp α) Y μ ≤ B) {p : ℝ}
    (hp : 0 < p) :
    ∫⁻ ω, Y ω ^ p ∂μ ≤ 2 * ENNReal.ofReal ((p / α / Real.exp 1) ^ (p / α)) * B ^ p := by
  set k := 2 * ENNReal.ofReal ((p / α / Real.exp 1) ^ (p / α)) with hk
  have hpα : 0 < p / α := div_pos hp hα
  have hk0 : k ≠ 0 :=
    mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hkt : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  by_cases hBt : B = ⊤
  · rw [hBt, ENNReal.top_rpow_of_pos hp, ENNReal.mul_top hk0]
    exact le_top
  have h0 : Tendsto (fun m : ℕ => ((B.toNNReal + 1 / (m + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 B) := by
    conv => enter [3, 1]; rw [← ENNReal.coe_toNNReal hBt]
    refine ENNReal.tendsto_coe.2 ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add B.toNNReal
  have hlim : Tendsto (fun m : ℕ => k * ((B.toNNReal + 1 / (m + 1) : ℝ≥0) : ℝ≥0∞) ^ p) atTop
      (𝓝 (k * B ^ p)) :=
    ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto B).comp h0) (Or.inr hkt)
  refine ge_of_tendsto' hlim fun m => lintegral_rpow_le_of_orliczNormENN_psiExp_lt hα
    (lt_of_le_of_lt hB ?_) hp
  conv_lhs => rw [← ENNReal.coe_toNNReal hBt]
  exact_mod_cast lt_add_of_pos_right _ (by positivity)

/-! ### Sub-Gaussian processes with a base point -/

/-- **Corollary 2.2.9 in `ψ₂` norm, with a base point** (van der Vaart and Wellner 2023, p. 152,
the `ψ₂`-norm bound of its proof combined with `|X_t| ≤ |X_{t₀}| + |X_t − X_{t₀}|`): there is a
universal constant `K` such that for every separable sub-Gaussian process `{X_t : t ∈ T}`, every
`θ > 0` and every `t₀` with `d(t, t₀) ≤ θ` for all `t`,
`‖sup_t |X_t|‖_{ψ₂} ≤ ‖X_{t₀}‖_{ψ₂} + K ∫₀^θ ψ₂⁻¹(D(ε, d)) dε`, `ψ₂⁻¹(m) = √(log(1 + m))`.
The book states the expectation form `E sup_t |X_t| ≤ E|X_{t₀}| + K ∫₀^∞ √(log D(ε, d)) dε`;
the Orlicz form is the one used in the proof of Theorem 2.14.1 (p. 331). Separability
is assumed in the form used by Theorem 2.2.4, for every radius. -/
theorem exists_orliczNormENN_iSup_enorm_le_of_isSubGaussianProcess :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      IsSubGaussianProcess X μ → ∀ D : Set T, D.Countable →
      (∀ δ : ℝ≥0∞, (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      ∀ (t₀ : T) (θ : ℝ≥0), 0 < θ → (∀ t, edist t t₀ ≤ θ) →
      orliczNormENN (psiExp 2) (fun ω => ⨆ t, ‖X t ω‖ₑ) μ ≤
        orliczNorm (psiExp 2) (X t₀) μ + K * coveringIntegral (psiExp 2) (univ : Set T) θ := by
  obtain ⟨K, hK⟩ := exists_orliczNormENN_iSup_le_of_isSubGaussianProcess
  refine ⟨K, fun {Ω} _ μ _ {T} _ X hX hsg D hD hsep t₀ θ hθ hdist => ?_⟩
  have hψ := isYoung_psiExp (one_le_two : (1 : ℝ) ≤ 2)
  set M : Ω → ℝ≥0∞ := fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t ≤ (θ : ℝ≥0∞)), ‖X s ω - X t ω‖ₑ
    with hM
  have hpt : ∀ ω, (⨆ t, ‖X t ω‖ₑ) ≤ ‖X t₀ ω‖ₑ + M ω := fun ω => iSup_le fun t => by
    calc ‖X t ω‖ₑ = ‖X t₀ ω + (X t ω - X t₀ ω)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖X t₀ ω‖ₑ + ‖X t ω - X t₀ ω‖ₑ := eNorm_add_le _ _
      _ ≤ ‖X t₀ ω‖ₑ + M ω := by
          gcongr
          exact le_iSup_of_le t (le_iSup_of_le t₀ (le_iSup_of_le (hdist t) le_rfl))
  calc orliczNormENN (psiExp 2) (fun ω => ⨆ t, ‖X t ω‖ₑ) μ
      ≤ orliczNormENN (psiExp 2) (fun ω => ‖X t₀ ω‖ₑ + M ω) μ := hψ.orliczNormENN_mono hpt
    _ ≤ orliczNormENN (psiExp 2) (fun ω => ‖X t₀ ω‖ₑ) μ + orliczNormENN (psiExp 2) M μ :=
        hψ.orliczNormENN_add_le (hX t₀).eNorm
    _ ≤ _ := add_le_add le_rfl (hK μ X hX hsg D hD hsep θ hθ)

/-- **`L_p` chaining for sub-Gaussian processes with a base point** (van der Vaart and Wellner
2023, Corollary 2.2.9, p. 152, combined with `‖·‖_p ≲ ‖·‖_{ψ₂}`, p. 145): there is a universal
constant `K` (not depending on `p`) such that for every separable sub-Gaussian process, every
`θ > 0`, every `t₀` with `d(t, t₀) ≤ θ` for all `t` and every `p > 0`,
`E sup_t |X_t|^p ≤ 2 (p/(2e))^{p/2} (‖X_{t₀}‖_{ψ₂} + K ∫₀^θ ψ₂⁻¹(D(ε, d)) dε)^p`.
The left side is a lower integral. -/
theorem exists_lintegral_iSup_enorm_rpow_le_of_isSubGaussianProcess :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      IsSubGaussianProcess X μ → ∀ D : Set T, D.Countable →
      (∀ δ : ℝ≥0∞, (fun ω => ⨆ s, ⨆ t, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ⨆ (_ : edist s t < δ), ‖X s ω - X t ω‖ₑ) →
      ∀ (t₀ : T) (θ : ℝ≥0), 0 < θ → (∀ t, edist t t₀ ≤ θ) → ∀ {p : ℝ}, 0 < p →
      ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ p ∂μ ≤ 2 * ENNReal.ofReal ((p / 2 / Real.exp 1) ^ (p / 2)) *
        (orliczNorm (psiExp 2) (X t₀) μ +
          K * coveringIntegral (psiExp 2) (univ : Set T) θ) ^ p := by
  obtain ⟨K, hK⟩ := exists_orliczNormENN_iSup_enorm_le_of_isSubGaussianProcess
  exact ⟨K, fun {Ω} _ μ _ {T} _ X hX hsg D hD hsep t₀ θ hθ hdist p hp =>
    lintegral_rpow_le_of_orliczNormENN_psiExp_le two_pos
      (hK μ X hX hsg D hD hsep t₀ θ hθ hdist) hp⟩

/-! ### The Rademacher process -/

/-- Hoeffding's inequality for the coordinate signs: `‖∑ εᵢ aᵢ‖_{ψ₂} ≤ √6 ‖a‖`
(Lemma 2.2.8, p. 151). -/
theorem orliczNorm_sum_boolSign_le {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    orliczNorm (psiExp 2) (fun e : Fin n → Bool => ∑ i, boolSign (e i) * a i)
        (rademacherMeasure n) ≤ ENNReal.ofReal (Real.sqrt 6) * ‖a‖ₑ := by
  have h := orliczNorm_psiExp_two_sum_rademacher_le (iIndepFun_boolSign n)
    (fun i => (measurable_boolSign_apply i).aemeasurable)
    (fun i => Eventually.of_forall fun e => boolSign_eq_one_or_neg_one (e i))
    (fun i => integral_boolSign i) (fun i => a i) Finset.univ
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- **`L_p` chaining for the Rademacher process** (van der Vaart and Wellner 2023, Lemma 2.2.8,
p. 151, and Corollary 2.2.9, p. 152, in `ψ₂` form, combined with `‖·‖_p ≲ ‖·‖_{ψ₂}`, p. 145; the
step used in the proof of Theorem 2.14.1, p. 331): there is a universal constant `K`
such that for every `n`, every `A ⊆ ℝⁿ`, every `θ > 0` with `diam A ≤ θ`, every `a₀ ∈ A` and every
`p > 0`,
`E sup_{a ∈ A} |∑ εᵢ aᵢ|^p ≤ 2 (p/(2e))^{p/2} (√6 ‖a₀‖ + K ∫₀^θ √(log(1 + D(ε, A))) dε)^p`,
with packing numbers of `A` for the Euclidean distance. `K` does not depend on `p`. -/
theorem exists_lintegral_rademacher_sup_rpow_le :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ≥0), 0 < θ →
      Metric.ediam A ≤ θ → ∀ a₀ ∈ A, ∀ {p : ℝ}, 0 < p →
      ∫⁻ e, (⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ) ^ p ∂(rademacherMeasure n) ≤
        2 * ENNReal.ofReal ((p / 2 / Real.exp 1) ^ (p / 2)) *
          (ENNReal.ofReal (Real.sqrt 6) * ‖a₀‖ₑ + K * coveringIntegral (psiExp 2) A θ) ^ p := by
  obtain ⟨K, hK⟩ := exists_lintegral_iSup_enorm_rpow_le_of_isSubGaussianProcess
  refine ⟨K, fun n A θ hθ hdiam a₀ ha₀ p hp => ?_⟩
  obtain ⟨D, hD, hsep⟩ := rademacher_separable A
  have h := hK (rademacherMeasure n)
    (fun (a : A) (e : Fin n → Bool) => ∑ i, boolSign (e i) * a.1 i)
    (fun _ => (measurable_of_countable _).aemeasurable) (isSubGaussianProcess_rademacher A) D hD
    (fun δ => Eventually.of_forall (hsep δ)) ⟨a₀, ha₀⟩ θ hθ
    (fun t => (edist_le_ediam_of_mem t.2 ha₀).trans hdiam) hp
  rw [coveringIntegral_univ_subtype] at h
  have hsup : ∀ e : Fin n → Bool, (⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ) =
      ⨆ t : A, ‖∑ i, boolSign (e i) * t.1 i‖ₑ := fun e => iSup_subtype'
  simp_rw [hsup]
  refine h.trans ?_
  gcongr
  exact orliczNorm_sum_boolSign_le a₀

/-- The universal constant of `exists_lintegral_rademacher_sup_rpow_le`. It does not depend on
anything (not on `n`, the set `A`, the sample space, the class or `p`); its value is not
computed. -/
noncomputable def rademacherPsiConst : ℝ≥0 :=
  Classical.choose exists_lintegral_rademacher_sup_rpow_le

theorem rademacherPsiConst_spec :
    ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ≥0), 0 < θ →
      Metric.ediam A ≤ θ → ∀ a₀ ∈ A, ∀ {p : ℝ}, 0 < p →
      ∫⁻ e, (⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ) ^ p ∂(rademacherMeasure n) ≤
        2 * ENNReal.ofReal ((p / 2 / Real.exp 1) ^ (p / 2)) *
          (ENNReal.ofReal (Real.sqrt 6) * ‖a₀‖ₑ +
            rademacherPsiConst * coveringIntegral (psiExp 2) A θ) ^ p :=
  Classical.choose_spec exists_lintegral_rademacher_sup_rpow_le

/-! ### The conditional `L_p` step of Theorem 2.14.1 -/

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The change of variables `ε = u ‖F‖ₙ` in the covering integral of the sample vectors
`A = {(f(yᵢ)/√n)ᵢ : f ∈ 𝓕}` up to `2σₙ`: it is at most `‖F‖ₙ J_y(2θₙ)`, `θₙ = σₙ / ‖F‖ₙ`. -/
theorem coveringIntegral_image_evalVec_two_mul_le {n : ℕ} (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ}
    (y : Fin n → 𝒳) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {σ : ℝ≥0∞}
    (hc0 : eLpNorm F 2 (empiricalMeasure y) ≠ 0) (hct : eLpNorm F 2 (empiricalMeasure y) ≠ ⊤) :
    coveringIntegral (psiExp 2) (evalVec y '' 𝓕) (2 * σ.toReal).toNNReal ≤
      eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
        (2 * (σ / eLpNorm F 2 (empiricalMeasure y)).toReal) := by
  set c := eLpNorm F 2 (empiricalMeasure y)
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  have hθreal : (((2 * σ.toReal).toNNReal : ℝ≥0) : ℝ) = c.toReal * (2 * (σ / c).toReal) := by
    rw [Real.coe_toNNReal _ (by positivity), ENNReal.toReal_div]
    field_simp
  unfold coveringIntegral
  rw [hθreal, setLIntegral_Ioc_mul_left hcpos, ENNReal.ofReal_toReal hct]
  unfold sampleEntropyIntegral
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun u => youngInv_mono _
    (ENat.toENNReal_le.2 ?_)) bot_le
  rw [mul_comm u]
  exact packingNumber_image_evalVec_le y h𝓕m _

/-- **The conditional step of Theorem 2.14.1 in `L_p`** (van der Vaart and Wellner 2023,
pp. 330–331, where the book bounds the conditional `ψ₂` norm of the symmetrized process),
with the universal constant `K = rademacherPsiConst`: at every sample `y` of size `n ≥ 1`, for
every class `𝓕` of measurable functions with measurable envelope `F` (`|f| ≤ F`) and every
`p > 0`,
`(√n)^p E_ε ‖ℙₙ°‖_𝓕^p ≤ 2 (p/(2e))^{p/2} (√6 σₙ + K ‖F‖ₙ J_y(2θₙ))^p`,
where `‖·‖ₙ` is the `L₂(ℙₙ)` seminorm, `σₙ = sup_{f ∈ 𝓕} ‖f‖ₙ`, `θₙ = σₙ / ‖F‖ₙ` and `J_y` is
`sampleEntropyIntegral`. As in the `L₁` form `lintegral_symmetrizedSup_le_sampleEntropy`, the
book's upper limit `θₙ` is replaced by the diameter bound `2θₙ` and the base-point term
`√6 σₙ` is kept separate. No countability of `𝓕` is needed (the left side is a finite average
over sign vectors). -/
theorem lintegral_symmetrizedSup_rpow_le_sampleEntropy :
    ∀ {n : ℕ}, 0 < n → ∀ (𝓕 : Set (𝒳 → ℝ)) {F : 𝒳 → ℝ} (y : Fin n → 𝒳),
      Measurable F → (∀ f ∈ 𝓕, Measurable f) → (∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) →
      ∀ {p : ℝ}, 0 < p →
      ENNReal.ofReal (Real.sqrt n) ^ p *
          ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ^ p ∂(rademacherMeasure n) ≤
        2 * ENNReal.ofReal ((p / 2 / Real.exp 1) ^ (p / 2)) *
          (ENNReal.ofReal (Real.sqrt 6) * (⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) +
            rademacherPsiConst * (eLpNorm F 2 (empiricalMeasure y) * sampleEntropyIntegral 𝓕 F y
              (2 * ((⨆ f ∈ 𝓕, eLpNorm f 2 (empiricalMeasure y)) /
                eLpNorm F 2 (empiricalMeasure y)).toReal))) ^ p := by
  intro n hn 𝓕 F y hFm h𝓕m h𝓕F p hp
  have hK := rademacherPsiConst_spec
  set K : ℝ≥0 := rademacherPsiConst
  set Q := empiricalMeasure y
  set σ := ⨆ f ∈ 𝓕, eLpNorm f 2 Q
  set c := eLpNorm F 2 Q
  set A := evalVec y '' 𝓕
  have hfc : ∀ f ∈ 𝓕, eLpNorm f 2 Q ≤ c := fun f hf =>
    eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact h𝓕F f hf z
  have hσc : σ ≤ c := iSup₂_le hfc
  have hct : c ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  have hσt : σ ≠ ⊤ := ne_top_of_le_ne_top hct hσc
  have hnorm : ∀ a ∈ A, ‖a‖ₑ ≤ σ := by
    rintro _ ⟨f, hf, rfl⟩
    rw [enorm_evalVec y (h𝓕m f hf)]
    exact le_iSup₂ (f := fun f (_ : f ∈ 𝓕) => eLpNorm f 2 Q) f hf
  have hstep : ENNReal.ofReal (Real.sqrt n) ^ p *
      ∫⁻ e, symmetrizedSup 𝓕 n (y, e) ^ p ∂(rademacherMeasure n) ≤
      ∫⁻ e, (⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ) ^ p ∂(rademacherMeasure n) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun e => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow (ofReal_sqrt_mul_symmetrizedSup_le_image hn 𝓕 y e) hp.le
  refine hstep.trans ?_
  by_cases hσ0 : σ = 0
  · have h0 : ∀ e : Fin n → Bool, (⨆ a ∈ A, ‖∑ i, boolSign (e i) * a i‖ₑ) = 0 := fun e => by
      refine le_antisymm (iSup₂_le fun a ha => ?_) bot_le
      have : a = 0 := eNorm_eq_zero.1 (le_antisymm ((hnorm a ha).trans hσ0.le) bot_le)
      simp [this]
    simp [h0, ENNReal.zero_rpow_of_pos hp]
  have hσpos : 0 < σ.toReal := ENNReal.toReal_pos hσ0 hσt
  have hc0 : c ≠ 0 := fun h => hσ0 (le_antisymm (h ▸ hσc) bot_le)
  obtain ⟨f₀, hf₀⟩ : 𝓕.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hσ0 (by simp [σ, h])
  set θ : ℝ≥0 := (2 * σ.toReal).toNNReal
  have hθ : 0 < θ := Real.toNNReal_pos.2 (by positivity)
  have hθσ : (θ : ℝ≥0∞) = 2 * σ := by
    change ENNReal.ofReal (2 * σ.toReal) = 2 * σ
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hσt]
    simp
  have hdiam : ediam A ≤ θ := by
    refine ediam_le fun a ha b hb => ?_
    calc edist a b ≤ edist a 0 + edist 0 b := edist_triangle _ _ _
      _ = ‖a‖ₑ + ‖b‖ₑ := by rw [edist_zero_right, edist_zero_left]; rfl
      _ ≤ σ + σ := add_le_add (hnorm a ha) (hnorm b hb)
      _ = θ := by rw [hθσ, two_mul]
  have h := hK n A θ hθ hdiam (evalVec y f₀) (mem_image_of_mem _ hf₀) hp
  refine h.trans ?_
  gcongr
  · exact hnorm _ (mem_image_of_mem _ hf₀)
  · exact coveringIntegral_image_evalVec_two_mul_le 𝓕 y h𝓕m hc0 hct

end EmpiricalProcess
