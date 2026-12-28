/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ProductSpaces
import EmpiricalProcess.Weak.SkorokhodMetric
import EmpiricalProcess.Weak.StableConvergence
import FunctionalLimit
import StrongMixing

/-!
# Partial sum processes: from `FunctionalLimit` to the weak convergence of `EmpiricalProcess`

The conclusions of `FunctionalLimit` give those of `EmpiricalProcess`:

* `weakConv_of_tendstoInDistribution`: convergence in distribution in `C([0, 1], E)` gives `WeakConv`.
* `weakConv_lInf_of_tendstoInDistribution`: for real processes, also in `ℓ^∞([0, 1])`.
* `weakConv_lInf_of_close`: in `ℓ^∞([0, 1])` for every map that is uniformly close in outer probability, such as
  the partial sums without interpolation (`stepPath`).
* `weakConv_skorokhod_of_tendstoInDistribution`: also in the Skorokhod space, for every cadlag process that
  is uniformly close in outer probability, such as the partial sums without interpolation.
* `stableConv_of_stableTendsto`: stable convergence to a kernel gives `StableConv`.
* `StrongMixing.weakConv_stepPath_of_strongMixing`: the functional central limit theorem for strongly mixing
  sequences, in `ℓ^∞([0, 1])`, for the partial sums without interpolation.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set EmpiricalProcess
open scoped BoundedContinuousFunction ENNReal NNReal

namespace FunctionalLimit

section Weak

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
  [IsProbabilityMeasure P]

theorem weakConv_of_tendstoInDistribution {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {Z : ∀ n, Ω n → D} {G : Ω' → D} (hZ : ∀ n, Measurable (Z n))
    (hG : Measurable G) (h : TendstoInDistribution Z l G μ P) : WeakConv μ Z l (P.map G) :=
  (weakConv_iff_tendstoInDistribution hZ hG).2 h

/-- A continuous path as an element of `ℓ^∞([0, 1])`. In `EmpiricalProcess` this is
`continuousMapToLInf`. -/
noncomputable def pathToLInf (f : C(unitInterval, ℝ)) : LInf unitInterval :=
  ⟨fun t => f t, memℓp_infty ⟨‖f‖, by rintro _ ⟨t, rfl⟩; exact f.norm_coe_le_norm t⟩⟩

theorem continuous_pathToLInf : Continuous pathToLInf :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_
    exact (f - g).norm_coe_le_norm t).continuous

theorem weakConv_lInf_of_tendstoInDistribution {Z : ∀ n, Ω n → C(unitInterval, ℝ)}
    {G : Ω' → C(unitInterval, ℝ)} (hZ : ∀ n, Measurable (Z n)) (hG : Measurable G)
    (h : TendstoInDistribution Z l G μ P) :
    WeakConv μ (fun n ω => pathToLInf (Z n ω)) l ((P.map G).map pathToLInf) :=
  (weakConv_of_tendstoInDistribution hZ hG h).map continuous_pathToLInf

/-- Convergence in `ℓ^∞([0, 1])` for all maps `V n`, measurable or not, that are uniformly close to `Z n` in outer
probability, such as the partial sums without interpolation. -/
theorem weakConv_lInf_of_close {Z : ∀ n, Ω n → C(unitInterval, ℝ)} {G : Ω' → C(unitInterval, ℝ)}
    (hZ : ∀ n, Measurable (Z n)) (hG : Measurable G) (h : TendstoInDistribution Z l G μ P)
    {V : ∀ n, Ω n → LInf unitInterval}
    (hV : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤ dist (Z n ω t) (V n ω t)}) l (𝓝 0)) :
    WeakConv μ V l ((P.map G).map pathToLInf) := by
  have : IsProbabilityMeasure (P.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((P.map G).map pathToLInf) :=
    (Measure.isProbabilityMeasure_map_iff continuous_pathToLInf.measurable.aemeasurable).2 inferInstance
  refine (weakConv_lInf_of_tendstoInDistribution hZ hG h).of_distTendstoOuterProb fun ε hε => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hV ε hε) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  by_contra hc
  simp only [mem_ofPred_eq, not_exists, not_le] at hc hω
  refine absurd hω (not_lt.2 ?_)
  rw [dist_eq_norm]
  exact lp.norm_le_of_forall_le hε.le fun t => by
    have := (hc t).le
    rwa [dist_eq_norm] at this

/-- The partial sums without interpolation, as elements of `ℓ^∞([0, 1])`. -/
noncomputable def stepPath (K : ℕ) (x : ℤ → ℝ) (u : C(unitInterval, ℝ)) : LInf unitInterval :=
  ⟨fun t => prefixSum (Finset.Ico 0 (K : ℤ)) x ⌊u t⌋₊, memℓp_infty ⟨∑ s ∈ Finset.Ico 0 (K : ℤ), |x s|, by
    rintro _ ⟨t, rfl⟩
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)⟩⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous path as an element of the Skorokhod space. -/
noncomputable def pathToSkorokhod (f : C(unitInterval, E)) : SkorokhodSpace unitInterval E :=
  SkorokhodSpace.mk f ⟨fun _ => f.continuous.continuousAt.continuousWithinAt,
    fun _ => ⟨f _, f.continuous.continuousAt.continuousWithinAt⟩⟩

theorem continuous_pathToSkorokhod : Continuous (pathToSkorokhod (E := E)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
    rw [NNReal.coe_one, one_mul]
    exact SkorokhodSpace.dist_le_of_forall_dist_le dist_nonneg fun t =>
      ContinuousMap.dist_apply_le_dist t).continuous

theorem weakConv_skorokhod_of_tendstoInDistribution [MeasurableSpace (SkorokhodSpace unitInterval E)]
    [BorelSpace (SkorokhodSpace unitInterval E)] {Z : ∀ n, Ω n → C(unitInterval, E)}
    {G : Ω' → C(unitInterval, E)} (hZ : ∀ n, Measurable (Z n)) (hG : Measurable G)
    (h : TendstoInDistribution Z l G μ P) {V : ∀ n, Ω n → SkorokhodSpace unitInterval E}
    (hV : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤ dist (Z n ω t) (V n ω t)}) l (𝓝 0)) :
    WeakConv μ V l ((P.map G).map pathToSkorokhod) := by
  have hP : IsProbabilityMeasure (P.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  refine weakConv_of_dist_le (weakConv_of_tendstoInDistribution hZ hG h) continuous_pathToSkorokhod
    continuous_pathToSkorokhod.measurable (R := fun n ω => dist (V n ω) (pathToSkorokhod (Z n ω)))
    ((weakConv_dirac_iff 0).2 fun ε hε => ?_) fun n ω => le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hV ε hε) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  by_contra hc
  simp only [mem_ofPred_eq, not_exists, not_le] at hc hω
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm] at hω
  exact absurd hω (not_lt.2 (SkorokhodSpace.dist_le_of_forall_dist_le hε.le fun t => (hc t).le))

end Weak

section Stable

variable {ι Ω D : Type*} {l : Filter ι} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  {m₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The joint law of a kernel and the σ-field it is defined on. -/
noncomputable def kernelJoint (hm : m₀ ≤ mΩ) (μ : Measure[mΩ] Ω) (κ : Kernel[m₀, _] Ω D) :
    Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω) :=
  @Measure.map (Ω × D) (D × Ω) (@Prod.instMeasurableSpace Ω D m₀ _) (@Prod.instMeasurableSpace D Ω _ m₀)
    Prod.swap (@Measure.compProd Ω D m₀ _ (μ.trim hm) κ)

private theorem integral_kernelJoint_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω}
    [IsProbabilityMeasure ν] {κ : Kernel Ω D} [IsMarkovKernel κ] (f : D →ᵇ ℝ) {Y : Ω → ℝ}
    (hY : Measurable Y) {C : ℝ} (hC : ∀ ω, |Y ω| ≤ C) :
    ∫ p, f p.1 * Y p.2 ∂((ν ⊗ₘ κ).map Prod.swap) = ∫ ω, Y ω * ∫ x, f x ∂(κ ω) ∂ν := by
  have hm : Measurable fun p : D × Ω => f p.1 * Y p.2 :=
    (f.continuous.measurable.comp measurable_fst).mul (hY.comp measurable_snd)
  rw [integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable]
  simp only [Prod.fst_swap, Prod.snd_swap]
  have hi : Integrable (fun p : Ω × D => f p.2 * Y p.1) (ν ⊗ₘ κ) :=
    .of_bound (hm.comp measurable_swap).aestronglyMeasurable (‖f‖ * C) (.of_forall fun p => by
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (hC _) (norm_nonneg _) (norm_nonneg f))
  rw [Measure.integral_compProd hi]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change ∫ x, f x * Y ω ∂(κ ω) = _
  rw [integral_mul_const, mul_comm]

theorem stableConv_of_stableTendsto (hm : m₀ ≤ mΩ) {κ : Kernel[m₀, _] Ω D} [IsMarkovKernel κ]
    {Z : ι → Ω → D} (hZ : ∀ n, Measurable (Z n)) (h : MartingaleLimit.StableTendsto μ Z l κ) :
    StableConv μ m₀ Z l (kernelJoint hm μ κ) := by
  intro f Y hY hYb
  obtain ⟨C, hC⟩ := hYb
  have hYm : Measurable Y := hY.mono hm le_rfl
  have hYi : Integrable Y μ := .of_bound hYm.aestronglyMeasurable C (.of_forall hC)
  have h1 := h f Y hYi hY.stronglyMeasurable
  have e1 : ∀ n, outerExp μ (fun ω => f (Z n ω) * Y ω) = ∫ ω, Y ω * f (Z n ω) ∂μ := fun n => by
    have hm : Measurable fun ω => f (Z n ω) * Y ω := (f.continuous.measurable.comp (hZ n)).mul hYm
    rw [outerExp_eq_integral ⟨‖f‖ * C, fun ω => ?_⟩ hm]
    · simp_rw [mul_comm]
    · rw [abs_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (hC ω) (abs_nonneg _) (norm_nonneg f)
  simp_rw [e1]
  convert h1 using 2
  have hsm : StronglyMeasurable[m₀] fun ω => Y ω * ∫ x, f x ∂(κ ω) :=
    hY.stronglyMeasurable.mul f.continuous.stronglyMeasurable.integral_kernel
  have hp : @IsProbabilityMeasure Ω m₀ (μ.trim hm) :=
    @IsProbabilityMeasure.mk _ m₀ _ (by rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ m₀), measure_univ])
  exact (integral_kernelJoint_aux (mΩ := m₀) f hY hC).trans (integral_trim hm hsm).symm

end Stable

end FunctionalLimit

namespace StrongMixing

open LongRunVariance FunctionalLimit MartingaleLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒜 : ℤ → MeasurableSpace Ω} {a : ℕ → ℝ} {X : ℤ → Ω → ℝ}

/-- **Functional central limit theorem for strongly mixing sequences in `ℓ^∞([0, 1])`**, for the partial sums without
interpolation. -/
theorem weakConv_stepPath_of_strongMixing (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ : ∀ (s : ℤ) (k : ℕ), ∫ ω, X s ω * X (s + k) ω ∂μ = γ k)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    WeakConv (fun _ => μ) (fun (n : ℕ) ω => stepPath n (fun t => normalizedRow X n t ω) (linearClock n)) atTop
      ((P.map fun ω' => (⟨fun t : unitInterval => W ((γ 0 + 2 * ∑' k, γ (k + 1)).toNNReal * ⟨t, t.2.1⟩) ω',
        (hWc ω').comp (by fun_prop)⟩ : C(unitInterval, ℝ))).map pathToLInf) := by
  have hXm' : ∀ t, Measurable (X t) := fun t => ((hXm t).mono (h𝒜 t)).measurable
  have harr := isStrongMixingArray_normalizedRow h𝒜 hmix ha (fun t _ => hXm t) hid hX hmean
  refine weakConv_lInf_of_close (Z := fun (n : ℕ) ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n (linearClock n))
    (fun n => measurable_interpolatedProcess (X := fun j : ℕ => normalizedRow X n j)
      (fun j => by
        change Measurable fun ω => normalizedRow X n j ω
        simpa only [normalizedRow, smul_eq_mul] using (hXm' j).const_mul (√(n : ℝ))⁻¹) n (linearClock n)) ?_
    (tendstoInDistribution_of_covarianceStationary h𝒜 hmix ha hXm hid hX hmean hγ hW hWm hWc) fun ε hε => ?_
  · exact ContinuousMap.measurable_iff_eval.2 fun t => hWm _
  · exact harr.isProjectiveArray.tendsto_measure_interpolatedProcess
      (fun n s t hst => mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hst) n.cast_nonneg)
      (fun n => by simp [linearClock]) (fun n => by simp [linearClock]) hε

end StrongMixing
