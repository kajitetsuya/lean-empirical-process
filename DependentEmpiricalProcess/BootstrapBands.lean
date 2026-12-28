/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BlockBootstrapCases
import DependentEmpiricalProcess.ChangePoint
import EmpiricalProcess.Statistics.GaussianUpperQuantile

/-!
# Uniform confidence bands from the block bootstrap

The upper quantile of the supremum of a bootstrap process, given the data, is a critical value for the supremum of the empirical
process. The first results hold for any bootstrap, and any process, with a common tight normal limit in `ℓ^∞`.

* `tendstoOuterProb_upperQuantile_norm`: the critical values converge in probability to the quantile of the limit.
* `tendsto_measure_upperQuantile_norm_lt`: the supremum of the process exceeds the critical value with probability tending
  to `α`.
* `tendsto_measure_not_forall_abs_average_sub_le`: the uniform confidence band for the means of a class of functions fails to
  cover with probability tending to `α`.
* `IsBlockBootstrapConsistent.tendsto_measure_not_forall_moving`: this band with moving blocks.
* `tendsto_measure_not_forall_moving_orthant`, `…_Iic_pi`, `…_Iic`: the band for the probabilities of orthants, and for
  distribution functions in any dimension, for strongly mixing sequences.

The events need not be measurable, and their probabilities are outer probabilities. So the inner probability that the band
covers tends to `1 - α`. The limit must not be degenerate (`ne_dirac_zero_of_map_coordVec`): otherwise the critical value tends
to zero, and nothing is claimed about the band.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

section General

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ν : Measure (LInf T)} [IsProbabilityMeasure ν] {α : ℝ}
  {κ : ℕ → Ω → Measure (LInf T)} [∀ n ω, IsProbabilityMeasure (κ n ω)]

/-- **Bootstrap critical values.** If the laws of the bootstrap processes given the data converge to a tight normal law, then
the upper quantiles of their norms converge to the upper quantile of the norm of the limit. -/
theorem tendstoOuterProb_upperQuantile_norm (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → T), ∃ S : Matrix (Fin d) (Fin d) ℝ, ν.map (coordVec φ) = multivariateGaussian 0 S)
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : CondWeakConvOuterProb μ κ atTop ν) :
    TendstoOuterProb μ (fun n ω => upperQuantile ((κ n ω).map (‖·‖)) α) atTop fun _ => upperQuantile (ν.map (‖·‖)) α := by
  have := isProbabilityMeasure_map_norm ν
  have : ∀ n ω, IsProbabilityMeasure ((κ n ω).map (‖·‖)) := fun n ω => isProbabilityMeasure_map_norm _
  exact (hκ.map lipschitzWith_one_norm continuous_norm.measurable).tendstoOuterProb_upperQuantile
    (isStrictUpperQuantile_upperQuantile_map_norm_of_isTight hν hνm hα0 hα1)

/-- **The level of a test with bootstrap critical values.** If a process and its bootstrap version have the same tight normal
limit, not degenerate at zero, then the norm of the process exceeds the bootstrap critical value with outer probability tending
to `α`. -/
theorem tendsto_measure_upperQuantile_norm_lt [IsProbabilityMeasure μ]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → T), ∃ S : Matrix (Fin d) (Fin d) ℝ, ν.map (coordVec φ) = multivariateGaussian 0 S)
    (hne : ν ≠ Measure.dirac 0) (hα0 : 0 < α) (hα1 : α < 1) (hκ : CondWeakConvOuterProb μ κ atTop ν) {Z : ℕ → Ω → LInf T}
    (hZ : WeakConv (fun _ : ℕ => μ) Z atTop ν) :
    Tendsto (fun n => μ {ω | upperQuantile ((κ n ω).map (‖·‖)) α < ‖Z n ω‖}) atTop (𝓝 (ENNReal.ofReal α)) := by
  have := isProbabilityMeasure_map_norm ν
  have hatom := measure_singleton_map_norm_eq_zero_of_isTight hν hνm hne (upperQuantile (ν.map (‖·‖)) α)
  rw [← (isStrictUpperQuantile_upperQuantile_map_norm_of_isTight hν hνm hα0 hα1).measure_Ioi_eq hatom]
  exact tendsto_measure_lt_of_weakConv hZ.norm (tendstoOuterProb_upperQuantile_norm hν hνm hα0 hα1 hκ) hatom

/-- A law in `ℓ^∞` with normal marginals is not degenerate at zero if one of the variances is positive. -/
theorem ne_dirac_zero_of_map_coordVec {t : T} {S : Matrix (Fin 1) (Fin 1) ℝ} (h0 : 0 < S 0 0)
    (h : ν.map (coordVec fun _ : Fin 1 => t) = multivariateGaussian 0 S) : ν ≠ Measure.dirac 0 := by
  have hS : S.PosSemidef := by
    have h1 : S = Matrix.diagonal fun _ => S 0 0 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.diagonal_apply_eq]
    rw [h1]
    exact Matrix.PosSemidef.diagonal fun _ => h0.le
  rintro rfl
  apply h0.ne'
  rw [← integral_eval_mul_eval_multivariateGaussian hS 0 0, ← h, Measure.map_dirac' (continuous_coordVec _).measurable,
    integral_dirac]
  simp [coordVec]

/-- The band of half-width `q / √n` fails to cover exactly if the norm of the empirical process exceeds `q`. -/
theorem lt_norm_empProcLInfOf_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hB : IsPointwiseCenteredBounded P 𝓕) {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳) (q : ℝ) :
    q < ‖empProcLInfOf P hB x‖ ↔ ¬ ∀ f ∈ 𝓕, |(n : ℝ)⁻¹ * ∑ i, f (x i) - ∫ y, f y ∂P| ≤ q / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have key : ∀ f : 𝓕, |empProcLInfOf P hB x f| = √n * |(n : ℝ)⁻¹ * ∑ i, f.1 (x i) - ∫ y, f.1 y ∂P| := fun f => by
    rw [show √(n : ℝ) * _ = |√(n : ℝ)| * _ by rw [abs_of_pos hs], ← abs_mul, empProcLInfOf_apply, empProc, Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
    field_simp
    rw [sq, this]
  rw [← not_le, not_iff_not, lp.norm_eq_ciSup, ciSup_le_iff (lp.memℓp _).bddAbove]
  simp only [Subtype.forall, Real.norm_eq_abs]
  refine forall₂_congr fun f hf => ?_
  rw [key ⟨f, hf⟩, le_div_iff₀ hs, mul_comm]

end General

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {F : 𝒳 → ℝ} {𝓕 : Set (𝒳 → ℝ)} {a : ℕ → ℝ} {c α : ℝ}
  {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]

/-- **Uniform confidence bands for the means of a class of functions.** The empirical process and its bootstrap version have
the same tight normal limit, not degenerate at zero. The band has the half-width `q / √n`, where `q` is the upper `α`-quantile
of the supremum of the bootstrap process given the data. The outer probability that it fails to cover the means of all
functions of the class tends to `α`. -/
theorem tendsto_measure_not_forall_abs_average_sub_le [Nonempty 𝓕] {P : Measure 𝒳} {hB : IsPointwiseCenteredBounded P 𝓕}
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → 𝓕), ∃ S : Matrix (Fin d) (Fin d) ℝ, ν.map (coordVec φ) = multivariateGaussian 0 S)
    (hne : ν ≠ Measure.dirac 0) (hα0 : 0 < α) (hα1 : α < 1) {κ : ℕ → Ω → Measure (LInf 𝓕)}
    [∀ n ω, IsProbabilityMeasure (κ n ω)] (hκ : CondWeakConvOuterProb μ κ atTop ν)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf P hB fun i : Fin n => X i ω) atTop ν) :
    Tendsto (fun n : ℕ => μ {ω | ¬ ∀ f ∈ 𝓕, |(n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω) - ∫ y, f y ∂P| ≤
      upperQuantile ((κ n ω).map (‖·‖)) α / √n}) atTop (𝓝 (ENNReal.ofReal α)) := by
  refine (tendsto_measure_upperQuantile_norm_lt hν hνm hne hα0 hα1 hκ hw).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [lt_norm_empProcLInfOf_iff hB hn]

/-- **Uniform confidence bands from the moving block bootstrap**, for a class of functions with a consistent block bootstrap.
The length `ℓ n` of the blocks tends to infinity and is of smaller order than `n`. -/
theorem IsBlockBootstrapConsistent.tendsto_measure_not_forall_moving [Nonempty 𝓕] {hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x}
    (h : IsBlockBootstrapConsistent μ X hfF ν) {P : Measure 𝒳} {hB : IsPointwiseCenteredBounded P 𝓕}
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → 𝓕), ∃ S : Matrix (Fin d) (Fin d) ℝ, ν.map (coordVec φ) = multivariateGaussian 0 S)
    (hne : ν ≠ Measure.dirac 0) (hα0 : 0 < α) (hα1 : α < 1)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf P hB fun i : Fin n => X i ω) atTop ν) {ℓ : ℕ → ℕ}
    (hℓ : Tendsto ℓ atTop atTop) (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ¬ ∀ f ∈ 𝓕, |(n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω) - ∫ y, f y ∂P| ≤
      upperQuantile ((blockBootLawLInf hfF (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n) fun i => X i ω).map (‖·‖)) α
        / √n}) atTop (𝓝 (ENNReal.ofReal α)) :=
  tendsto_measure_not_forall_abs_average_sub_le hν hνm hne hα0 hα1 (h.moving hℓ hℓn) hw

omit [IsProbabilityMeasure ν] in
/-- **Uniform confidence bands for the probabilities of orthants**, from the moving block bootstrap. The sequence is strictly
stationary and strongly mixing with coefficients of order `k ^ (-α)`, `α > 1`, and the sets are
`{y | φ j y ≤ u j for all j}` for finitely many measurable functions `φ j`. The long-run variance is positive for one of the
sets. The outer probability that the band fails to cover the probability of some of the sets tends to the level `p`. -/
theorem tendsto_measure_not_forall_moving_orthant {ι : Type*} [Fintype ι] {φ : ι → 𝒳 → ℝ} (hφ : ∀ j, Measurable (φ j))
    (hX : IsStronglyMixing μ 𝒢 ℱ X a) (hst : IsStationary μ X) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕 = range fun u : ι → ℝ => (orthant φ u).indicator (1 : 𝒳 → ℝ)) (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) f f)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ¬ ∀ u : ι → ℝ, |(n : ℝ)⁻¹ * ∑ i : Fin n, (orthant φ u).indicator (1 : 𝒳 → ℝ) (X i ω) -
      (μ.map (X 0)).real (orthant φ u)| ≤ upperQuantile ((blockBootLawLInf (F := fun _ => 1) hf1
        (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n) fun i => X i ω).map (‖·‖)) p / √n}) atTop
      (𝓝 (ENNReal.ofReal p)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have : Nonempty 𝓕 := ⟨h0.choose⟩
  have hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕 := isPointwiseCenteredBounded_of_envelope (integrable_const 1) hf1
  obtain ⟨ν, hνp, hν, hνm, hw, hboot⟩ :=
    exists_weakConv_and_isBlockBootstrapConsistent_orthant hφ hX hst hα ha h𝓕 hf1 hB
  obtain ⟨f, hf⟩ := h0
  refine (hboot.tendsto_measure_not_forall_moving hν (fun d φ => ⟨_, hνm d φ⟩)
    (ne_dirac_zero_of_map_coordVec hf (hνm 1 fun _ => f)) hp0 hp1 hw hℓ hℓn).congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, not_iff_not]
  generalize upperQuantile _ p / √n = q
  have hm : ∀ u, MeasurableSet (orthant φ u) := fun u => by
    simp only [orthant, ofPred_forall]
    exact .iInter fun j => measurableSet_le (hφ j) measurable_const
  subst h𝓕
  simp only [forall_mem_range, integral_indicator_one (hm _)]

omit [IsProbabilityMeasure ν] in
/-- **Uniform confidence bands for a multivariate distribution function**, from the moving block bootstrap: the case of
coordinates in `tendsto_measure_not_forall_moving_orthant`. The distribution may have atoms. -/
theorem tendsto_measure_not_forall_moving_Iic_pi {ι : Type*} [Fintype ι] {X : ℕ → Ω → ι → ℝ}
    (hX : IsStronglyMixing μ 𝒢 ℱ X a) (hst : IsStationary μ X) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) {𝓕 : Set ((ι → ℝ) → ℝ)}
    (h𝓕 : 𝓕 = range fun u : ι → ℝ => (Iic u).indicator (1 : (ι → ℝ) → ℝ)) (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : (ι → ℝ) → ℝ)) f f)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ¬ ∀ u : ι → ℝ, |(n : ℝ)⁻¹ * ∑ i : Fin n, (Iic u).indicator (1 : (ι → ℝ) → ℝ) (X i ω) -
      (μ.map (X 0)).real (Iic u)| ≤ upperQuantile ((blockBootLawLInf (F := fun _ => 1) hf1
        (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n) fun i => X i ω).map (‖·‖)) p / √n}) atTop
      (𝓝 (ENNReal.ofReal p)) := by
  have h : ∀ u : ι → ℝ, orthant (fun (j : ι) (y : ι → ℝ) => y j) u = Iic u := fun u => rfl
  have h1 := tendsto_measure_not_forall_moving_orthant (φ := fun j y => y j) (fun j => measurable_pi_apply j) hX hst hα ha
    (by simp only [h, h𝓕]) hf1 h0 hp0 hp1 hℓ hℓn
  simp only [h] at h1
  exact h1

omit [IsProbabilityMeasure ν] in
/-- **Uniform confidence bands for a distribution function on the line**, from the moving block bootstrap. -/
theorem tendsto_measure_not_forall_moving_Iic {X : ℕ → Ω → ℝ}
    (hX : IsStronglyMixing μ 𝒢 ℱ X a) (hst : IsStationary μ X) (hα : 1 < α)
    (ha : ∀ k : ℕ, a k ≤ c * ((k : ℝ) + 1) ^ (-α)) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ)) (hf1 : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ 1)
    (h0 : ∃ f : 𝓕, 0 < longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : ℝ → ℝ)) f f)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ¬ ∀ u : ℝ, |(n : ℝ)⁻¹ * ∑ i : Fin n, (Iic u).indicator (1 : ℝ → ℝ) (X i ω) -
      (μ.map (X 0)).real (Iic u)| ≤ upperQuantile ((blockBootLawLInf (F := fun _ => 1) hf1
        (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n) fun i => X i ω).map (‖·‖)) p / √n}) atTop
      (𝓝 (ENNReal.ofReal p)) := by
  have h : ∀ u : Unit → ℝ, orthant (fun (_ : Unit) (y : ℝ) => y) u = Iic (u ()) := fun u => by
    ext y; exact ⟨fun h => h (), fun h _ => h⟩
  have h𝓕' : 𝓕 = range fun u : Unit → ℝ => (orthant (fun (_ : Unit) (y : ℝ) => y) u).indicator (1 : ℝ → ℝ) := by
    simp only [h, h𝓕]
    ext f
    exact ⟨fun ⟨u, hu⟩ => ⟨fun _ => u, hu⟩, fun ⟨u, hu⟩ => ⟨u (), hu⟩⟩
  refine (tendsto_measure_not_forall_moving_orthant (φ := fun (_ : Unit) (y : ℝ) => y) (fun _ => measurable_id) hX hst hα ha h𝓕' hf1 h0 hp0
    hp1 hℓ hℓn).congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, not_iff_not, h]
  exact ⟨fun H u => H fun _ => u, fun H u => H (u ())⟩

end DependentEmpiricalProcess
