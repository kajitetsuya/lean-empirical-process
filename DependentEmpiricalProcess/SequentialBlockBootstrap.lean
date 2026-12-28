/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BlockBootstrap
import DependentEmpiricalProcess.ResampledMaximal
import EmpiricalProcess.Weak.Portmanteau

/-!
# The block bootstrap for the sequential empirical process

From the data `x 0, x 1, …`, `k` blocks of `ℓ` consecutive observations are drawn with replacement from the `M` blocks that
start at the times `s 0, …, s (M - 1)`, and joined. The sequential bootstrap process has the value of the centered and
normalized sum over the first `⌊k t⌋` drawn blocks at the time `t`. So it jumps at the ends of the blocks.

* `seqBlockBootProcLInf`, `seqBlockBootLawLInf`: the process in `ℓ^∞([0, 1] × 𝓕)`, and its law given the data.
* `tendsto_measure_dBL_seqResampledMeanLaw_blockVec`: the case of finitely many functions.
* `exists_cells_of_weakConv_seqEmpProcLInfOf`: the limit of the sequential empirical process has small oscillation in the
  class, at all times together.
* `tendsto_measure_dBL_seqBlockBootLawLInf`, `IsSequentialBlockBootstrapConsistent`: the law of the bootstrap process is close
  in the bounded Lipschitz distance to the limit of the sequential empirical process, with probability tending to one.
* `exists_weakConv_and_isSequentialBlockBootstrapConsistent`: the sequential empirical process converges weakly to a tight
  normal limit, and the bootstrap is consistent for that limit.

The conditions are those for the block bootstrap of the empirical process (`BlockBootstrap`), and pointwise measurability of
the class, which the limit theorem for the sequential empirical process needs. The bootstrap needs no additional condition,
because given the data the draws are independent and centered. So a maximal inequality for martingales bounds the oscillation at
all times by the oscillation at the end (`ResampledMaximal`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

section Fidi

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {F : 𝒳 → ℝ} {d : ℕ} {h : Fin d → 𝒳 → ℝ}

/-- The matrix of the long-run covariances is positive semidefinite. -/
theorem posSemidef_longRunCovariance_lagCovariance (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hst : IsStationary μ X)
    (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F) (hh : ∀ j, Measurable (h j))
    (hhF : ∀ j x, |h j x| ≤ F x) : (longRunCovariance (lagCovariance μ X h)).PosSemidef := by
  have hΓ := posSemidef_min_mul_longRunCovariance (l := atTop) (N := fun n : ℕ => n) (μ := fun _ => μ) (X := fun _ => X)
    (𝒢 := fun _ => 𝒢) (ℱ := fun _ => ℱ) (Γ := lagCovariance μ X h) tendsto_id (fun _ => hX)
    (fun _ => hst.isPairwiseStationary hX.measurable) hb hF hh hhF (fun k i j => tendsto_const_nhds)
    (s := fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
  have e1 : (Matrix.of fun i j : Fin d => min (1 : ℝ) 1 * longRunCovariance (lagCovariance μ X h) i j) =
      longRunCovariance (lagCovariance μ X h) := by ext i j; simp
  rwa [e1] at hΓ

/-- **Partial sums of resampled blocks, for finitely many functions.** Given the data, the law of the process of the partial
sums of the resampled blocks is close to the limit of the sequential empirical process, with probability tending to one. -/
theorem tendsto_measure_dBL_seqResampledMeanLaw_blockVec [NeZero d] (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F)
    (hh : ∀ j, Measurable (h j)) (hhF : ∀ j x, |h j x| ≤ F x) {ν : Measure (LInf (Icc (0 : ℝ) 1 × Fin d))}
    [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × Fin d)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ r (φ : Fin r → Icc (0 : ℝ) 1 × Fin d), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
      min ((φ i).1 : ℝ) (φ j).1 * longRunCovariance (lagCovariance μ X h) (φ i).2 (φ j).2))
    {M k ℓ : ℕ → ℕ} [∀ n, NeZero (M n)] (hk : Tendsto k atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ n a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL (seqResampledMeanLaw (fun m => realStep id (blockVec μ X h (ℓ n) (s n m) ω)) (k n)) ν})
      atTop (𝓝 0) := by
  classical
  set Γ := longRunCovariance (lagCovariance μ X h) with hΓd
  have hΓ : Γ.PosSemidef := posSemidef_longRunCovariance_lagCovariance hX hst hb hF hh hhF
  -- the truncation levels
  have htail : ∀ r : ℕ, ∃ T : ℝ, 0 ≤ T ∧ ∫ x, max (‖x‖ ^ 2 - T) 0 ∂(multivariateGaussian 0 Γ) ≤ 1 / (2 * ((r : ℝ) + 1)) :=
    fun r => by
      let G : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨multivariateGaussian 0 Γ, inferInstance⟩
      obtain ⟨T, h0, h1, -⟩ := exists_integral_sq_tail_le (l := (atTop : Filter ℕ)) (P := fun _ => G) (ν := G)
        tendsto_const_nhds (fun _ => integrable_sq_norm_multivariateGaussian) integrable_sq_norm_multivariateGaussian
        tendsto_const_nhds (show (0 : ℝ) < 1 / (2 * ((r : ℝ) + 1)) by positivity)
      exact ⟨T, h0, h1⟩
  choose τ hτ0 hτ using htail
  obtain ⟨N, hN⟩ := exists_forall_dBL_seqResampledMeanLaw_le τ hν hνm hε
  have hsq : ∀ (x : EuclideanSpace ℝ (Fin d)) i, |x i| ≤ ‖x‖ := fun x i => by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  -- the three laws of large numbers
  have hlln := fun (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Continuous φ) (hφC : ∀ x, |φ x| ≤ 1 * (1 + ‖x‖ ^ 2)) (δ : ℝ)
    (hδ : 0 < δ) => tendsto_measure_lt_average_blockVec_sub hX hst hb hF hh hhF hk hℓ hs hφ zero_le_one hφC hδ
  have hN1 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  have h1 := fun i : Fin d => hlln (fun x => x i) (by fun_prop)
    (fun x => by nlinarith [hsq x i, sq_nonneg (‖x‖ - 1), norm_nonneg x]) _ hN1
  have h2 := fun p : Fin d × Fin d => hlln (fun x => x p.1 * x p.2) (by fun_prop)
    (fun x => by
      rw [abs_mul]
      nlinarith [mul_le_mul (hsq x p.1) (hsq x p.2) (abs_nonneg _) (norm_nonneg x)]) _ hN1
  have h3 := fun r : ℕ => hlln (fun x => max (‖x‖ ^ 2 - τ r) 0) (by fun_prop)
    (fun x => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hτ0 r]) (by positivity)) _ (show (0 : ℝ) < 1 / (2 * ((r : ℝ) + 1)) by positivity)
  have hsum := ((tendsto_finsetSum Finset.univ fun i _ => h1 i).add (tendsto_finsetSum Finset.univ fun p _ => h2 p)).add
    (tendsto_finsetSum (Finset.range (N + 1)) fun r _ => h3 r)
  simp only [Finset.sum_const_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (.of_forall fun _ => zero_le) ?_
  filter_upwards [hk.eventually_ge_atTop N] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
    (measure_biUnion_finset_le Finset.univ _) (measure_biUnion_finset_le Finset.univ _)))
    (measure_biUnion_finset_le (Finset.range (N + 1)) _)))
  by_contra hcon
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, Finset.mem_univ, forall_true_left,
    Finset.mem_range] at hcon
  obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
  refine absurd (hN (M n) (k n) (fun m => blockVec μ X h (ℓ n) (s n m) ω) hn (fun i => ?_) (fun i j => ?_) fun r hr => ?_)
    (not_le.2 hω)
  · have := c1 i
    rwa [integral_eval_multivariateGaussian, sub_zero] at this
  · have := c2 (i, j)
    rwa [integral_eval_mul_eval_multivariateGaussian hΓ] at this
  · have h4 := (abs_le.1 (c3 r (Nat.lt_succ_of_le hr))).2
    have h5 : (1 : ℝ) / ((r : ℝ) + 1) = 1 / (2 * ((r : ℝ) + 1)) + 1 / (2 * ((r : ℝ) + 1)) := by field_simp; norm_num
    linarith [hτ r]

end Fidi

section Limit

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {F : 𝒳 → ℝ} {𝓕 : Set (𝒳 → ℝ)}

/-- **The oscillation of the limit, uniformly in time.** If the partial sums vary little within the cells of a partition, so
does the limit of the sequential empirical process, at all times together. -/
theorem measure_oscillation_le_of_weakConv_seqEmpProcLInfOf (hXm : ∀ i, Measurable (X i)) (hPi : ∀ i, μ.map (X i) = μ.map (X 0))
    (hfm : ∀ f ∈ 𝓕, Measurable f) (hfi : ∀ f ∈ 𝓕, Integrable f (μ.map (X 0)))
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) {ν : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInfOf (μ.map (X 0)) hB n fun i => X i ω) atTop ν)
    {κ : Type*} {cell : 𝓕 → κ} {x η : ℝ}
    (hcell : ∀ᶠ n : ℕ in atTop, μ {ω | ∃ k ≤ n, ∃ f g : 𝓕, cell f = cell g ∧
      x * √n < |centeredSum μ X k (fun y => f.1 y - g.1 y) ω|} ≤ ENNReal.ofReal η) :
    ν {z | ∃ (t : Icc (0 : ℝ) 1) (f g : 𝓕), cell f = cell g ∧ x < |z (t, f) - z (t, g)|} ≤ ENNReal.ofReal η := by
  have hfX : ∀ (f : 𝓕) i, Integrable (fun ω => f.1 (X i ω)) μ := fun f i => by
    have h1 : Integrable f.1 (μ.map (X i)) := by rw [hPi i]; exact hfi _ f.2
    exact h1.comp_measurable (hXm i)
  have hopen : IsOpen {z : LInf (Icc (0 : ℝ) 1 × 𝓕) | ∃ (t : Icc (0 : ℝ) 1) (f g : 𝓕), cell f = cell g ∧
      x < |z (t, f) - z (t, g)|} := by
    have e : {z : LInf (Icc (0 : ℝ) 1 × 𝓕) | ∃ (t : Icc (0 : ℝ) 1) (f g : 𝓕), cell f = cell g ∧ x < |z (t, f) - z (t, g)|} =
        ⋃ (t : Icc (0 : ℝ) 1) (f : 𝓕) (g : 𝓕) (_ : cell f = cell g), {z | x < |z (t, f) - z (t, g)|} := by
      ext z; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [e]
    refine isOpen_iUnion fun t => isOpen_iUnion fun f => isOpen_iUnion fun g => isOpen_iUnion fun _ => ?_
    exact isOpen_lt continuous_const ((continuous_apply_linf _).sub (continuous_apply_linf _)).abs
  refine (hw.le_liminf_one_sub_measure_of_isOpen hopen).trans ?_
  rw [← liminf_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal η)]
  refine liminf_le_liminf ?_
  filter_upwards [hcell, eventually_ge_atTop 1] with n hn h1n
  have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h1n)
  refine le_trans (tsub_le_iff_right.2 ?_) hn
  rw [← measure_univ (μ := μ)]
  refine (measure_mono fun ω _ => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨hc1, t, f, g, hfg, hlt⟩ := hcon
  refine hc1 ⟨⌊(n : ℝ) * t⌋₊, natFloor_mul_le_self t.2.2, f, g, hfg, ?_⟩
  have e : ∀ f : 𝓕, seqEmpProcLInfOf (μ.map (X 0)) hB n (fun i => X i ω) (t, f) =
      (√(n : ℝ))⁻¹ * centeredSum μ X ⌊(n : ℝ) * t⌋₊ f.1 ω := fun f => by
    rw [seqEmpProcLInfOf_apply, seqEmpProc, centeredSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hPi i, integral_map (hXm i).aemeasurable (hfm _ f.2).aestronglyMeasurable]
  rw [e, e, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hn0), lt_inv_mul_iff₀ hn0, ← centeredSum_sub (hfX f) (hfX g),
    mul_comm] at hlt
  exact hlt

/-- The limit of the sequential empirical process has small oscillation, at all times together, within the cells of a finite
partition of the class. -/
theorem exists_cells_of_weakConv_seqEmpProcLInfOf [Nonempty 𝓕] (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F)
    (h𝓕 : IsPointwiseMeasurable 𝓕) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν)
    {ν' : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν']
    (hw' : WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInfOf (μ.map (X 0)) hB n fun i => X i ω) atTop ν')
    {x η : ℝ} (hx : 0 < x) (hη : 0 < η) : ∃ (m : ℕ) (cell : 𝓕 → Fin m),
      ν' {z | ∃ (t : Icc (0 : ℝ) 1) (f g : 𝓕), cell f = cell g ∧ x < |z (t, f) - z (t, g)|} ≤ ENNReal.ofReal η := by
  have hXm := hX.measurable
  have hPi := (hst.isPairwiseStationary hXm).map_eq
  obtain ⟨hfm, 𝓖, h𝓖, h𝓖c, happrox⟩ := h𝓕
  have hfi : ∀ f ∈ 𝓕, Integrable f (μ.map (X 0)) := fun f hf =>
    ((hF.memLp_two 0).integrable one_le_two).mono' (hfm f hf).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hfF f hf x)
  obtain ⟨m, cell, h⟩ := exists_cells_max (l := atTop) (N := fun n : ℕ => n) (μ := fun _ => μ) (𝒢 := fun _ => 𝒢)
    (ℱ := fun _ => ℱ) (X := fun _ => X) tendsto_id (fun _ => hX) (fun _ => hst) hb hF hfm hfF h𝓖 h𝓖c happrox
    (fun x hx η hη => exists_cells_of_weakConv_empProcLInfOf hXm hPi hF hfm hfF hB hν hw hx hη) hx hη
  exact ⟨m, cell, measure_oscillation_le_of_weakConv_seqEmpProcLInfOf hXm hPi hfm hfi hB hw' h⟩

end Limit

section Process

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {M k : ℕ}

/-- **The sequential block bootstrap process.** The blocks that start at the times `s (I j)`, for `j < k`, are joined. At the
time `t` the process is the sum over the first `⌊k * t⌋` blocks, centered at its mean over the draws and divided by the square
root of the number `k * ℓ` of all terms. -/
noncomputable def seqBlockBootProcLInf (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ : ℕ) (x : ℕ → 𝒳)
    (I : Fin k → Fin M) : LInf (Icc (0 : ℝ) 1 × 𝓕) := seqResampledMean (fun m => blockLInf hfF ℓ x (s m)) I

theorem seqBlockBootProcLInf_apply (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ : ℕ) (x : ℕ → 𝒳)
    (I : Fin k → Fin M) (p : Icc (0 : ℝ) 1 × 𝓕) : seqBlockBootProcLInf hfF s ℓ x I p =
      (√((k : ℝ) * ℓ))⁻¹ * ∑ j ∈ Finset.univ.filter fun j : Fin k => (j : ℕ) < ⌊(k : ℝ) * p.1⌋₊,
        (∑ i ∈ Finset.Ico (s (I j)) (s (I j) + ℓ), p.2.1 (x i) -
          (M : ℝ)⁻¹ * ∑ m, ∑ i ∈ Finset.Ico (s m) (s m + ℓ), p.2.1 (x i)) := by
  rw [seqBlockBootProcLInf, seqResampledMean_apply, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_assoc,
    Finset.mul_sum _ _ (√(ℓ : ℝ))⁻¹]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  simp only [blockLInf_apply, ← Finset.mul_sum]
  ring

/-- **The law of the sequential block bootstrap process given the data** `x`, with `k` independent uniform draws. -/
noncomputable def seqBlockBootLawLInf (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ k : ℕ) (x : ℕ → 𝒳) :
    Measure (LInf (Icc (0 : ℝ) 1 × 𝓕)) := unifLaw (seqBlockBootProcLInf hfF s ℓ x : (Fin k → Fin M) → LInf (Icc (0 : ℝ) 1 × 𝓕))

instance (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ k : ℕ) (x : ℕ → 𝒳) [NeZero M] :
    IsProbabilityMeasure (seqBlockBootLawLInf hfF s ℓ k x) :=
  inferInstanceAs (IsProbabilityMeasure (seqResampledMeanLaw (fun m => blockLInf hfF ℓ x (s m)) k))

end Process

section Consistency

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {F : 𝒳 → ℝ} {𝓕 : Set (𝒳 → ℝ)}

omit [IsProbabilityMeasure μ] in
/-- For finitely many functions, the bootstrap process is a process of partial sums of resampled blocks. -/
theorem map_pullbackLInf_seqBlockBootLawLInf (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {P : Measure 𝒳}
    (hXm : ∀ i, Measurable (X i)) (hP : ∀ i, μ.map (X i) = P) (hfm : ∀ f ∈ 𝓕, Measurable f) {M : ℕ} [NeZero M]
    (s : Fin M → ℕ) (ℓ k : ℕ) {d : ℕ} (φ : Fin d → 𝓕) (ω : Ω) :
    (seqBlockBootLawLInf hfF s ℓ k fun i => X i ω).map (pullbackLInf (Prod.map id φ)) =
      seqResampledMeanLaw (fun m => realStep id (blockVec μ X (fun j => (φ j).1) ℓ (s m) ω)) k := by
  have hint : ∀ i j, ∫ ω, (φ j).1 (X i ω) ∂μ = ∫ x, (φ j).1 x ∂P := fun i j => by
    rw [← hP i, integral_map (hXm i).aemeasurable (hfm _ (φ j).2).aestronglyMeasurable]
  rw [seqBlockBootLawLInf, map_unifLaw _ (lipschitzWith_pullbackLInf _).continuous.measurable, seqResampledMeanLaw]
  congr 1
  funext I
  rw [Function.comp_apply, seqBlockBootProcLInf, pullbackLInf_seqResampledMean]
  refine seqResampledMean_eq_of_sub_eq (c := fun j => (√(ℓ : ℝ))⁻¹ * (ℓ * ∫ x, (φ j).1 x ∂P)) (fun m j => ?_) I
  rw [pullbackLInf_apply, blockLInf_apply, realStep_apply]
  simp only [blockVec, id, hint, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  ring

private theorem tendsto_measure_dBL_seqBlockBootLawLInf_aux [Nonempty 𝓕] (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F)
    (hfm : ∀ f ∈ 𝓕, Measurable f) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕)
    {ν : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → Icc (0 : ℝ) 1 × 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
      min ((φ i).1 : ℝ) (φ j).1 * longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i).2 (φ j).2))
    (hνo : ∀ x > 0, ∀ η > 0, ∃ (m : ℕ) (cell : 𝓕 → Fin m),
      ν {z | ∃ (t : Icc (0 : ℝ) 1) (f g : 𝓕), cell f = cell g ∧ x < |z (t, f) - z (t, g)|} ≤ ENNReal.ofReal η)
    {M k ℓ : ℕ → ℕ} [∀ n, NeZero (M n)]
    (hk : Tendsto k atTop atTop) (hℓ : Tendsto ℓ atTop atTop) {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ n a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL (seqBlockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν}) atTop (𝓝 0) := by
  classical
  have hXm := hX.measurable
  have hP := (hst.isPairwiseStationary hXm).map_eq
  have hc : 0 ≤ c := by
    have h1 : (0 : ℝ) < M 0 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (M 0))
    exact nonneg_of_mul_nonneg_left ((mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hs 0 0)) h1
  refine ENNReal.tendsto_nhds_zero.2 fun η' hη' => ?_
  obtain ⟨η, hη0, hηη'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη'
  have hη : (0 : ℝ) < η := by exact_mod_cast hη0
  set C := √(2 * Real.exp c) with hC
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  set a : ℝ := ε ^ 2 / 128 with ha
  have ha0 : 0 < a := by positivity
  -- the partition
  obtain ⟨m₁, cell₁, n₀, h₁⟩ := hosc (a * η / (32 * (C + 1))) (by positivity)
  obtain ⟨m₂, cell₂, h₂⟩ := hνo (ε / 12) (by positivity) (ε / 12) (by positivity)
  let cell : 𝓕 → Fin m₁ × Fin m₂ := fun f => (cell₁ f, cell₂ f)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (range cell)
  let jf : 𝓕 → Fin m := fun f => e ⟨cell f, mem_range_self f⟩
  let φ : Fin m → 𝓕 := fun j => (e.symm j).2.choose
  have hφ : ∀ j, cell (φ j) = (e.symm j).1 := fun j => (e.symm j).2.choose_spec
  have hjf : ∀ f, cell f = cell (φ (jf f)) := fun f => by rw [hφ, Equiv.symm_apply_apply]
  have : NeZero m := ⟨fun h => by subst h; exact (jf (Classical.arbitrary 𝓕)).elim0⟩
  let ρ : 𝓕 → 𝓕 → ℝ := fun f g => if cell f = cell g then 0 else 1
  have hρ : ∀ f g, ρ f g < 1 ↔ cell f = cell g := fun f g => by
    dsimp only [ρ]; split_ifs with h <;> simp [h]
  have hνφ : ∫ z, min 2 ‖z - pullbackLInf (Prod.map id fun f => φ (jf f)) z‖ ∂ν ≤ 3 * (ε / 12) := by
    refine integral_min_norm_sub_pullback_le (by positivity) (le_trans (measure_mono ?_) h₂)
    rintro z ⟨⟨t, f⟩, h⟩
    exact ⟨t, f, φ (jf f), congrArg Prod.snd (hjf f), h⟩
  -- finitely many functions
  let π : LInf (Icc (0 : ℝ) 1 × 𝓕) → LInf (Icc (0 : ℝ) 1 × Fin m) := pullbackLInf (Prod.map id φ)
  have hπ : Continuous π := (lipschitzWith_pullbackLInf _).continuous
  have : IsProbabilityMeasure (ν.map π) := (Measure.isProbabilityMeasure_map_iff hπ.measurable.aemeasurable).2 inferInstance
  have hfd := tendsto_measure_dBL_seqResampledMeanLaw_blockVec (h := fun j => (φ j).1) (ν := ν.map π) hX hst hb hF
    (fun j => hfm _ (φ j).2) (fun j => hfF _ (φ j).2) (fun ε hε => by
      obtain ⟨K, hK, h⟩ := hν ε hε
      refine ⟨π '' K, hK.image hπ, h.trans ?_⟩
      rw [Measure.map_apply hπ.measurable (hK.image hπ).isClosed.measurableSet]
      exact measure_mono (subset_preimage_image _ _))
    (fun r ψ => by
      rw [Measure.map_map (continuous_coordVec ψ).measurable hπ.measurable]
      exact hνm r fun i => ((ψ i).1, φ (ψ i).2)) hk hℓ hs (show 0 < ε / 4 by positivity)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hfd (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.2 (by positivity)),
    hk.eventually_ge_atTop 1, hℓ.eventually_ge_atTop (max n₀ 1)] with n hn hkn hℓn
  obtain ⟨Θ, hΘm, hΘ, hΘi⟩ := exists_majorant_oscSup_blockBootLawLInf hXm hP hfm hfF (by positivity) h₁
    (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hℓn)) ((le_max_left _ _).trans hℓn) hkn hc (hs n)
    (ρ := ρ) (δ := 1) fun f g h => congrArg Prod.fst ((hρ f g).1 h)
  have hsub : {ω | ε < dBL (seqBlockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν} ⊆
      {ω | ENNReal.ofReal a ≤ Θ ω} ∪ {ω | ε / 4 < dBL (seqResampledMeanLaw (fun m => realStep id (blockVec μ X
        (fun j => (φ j).1) (ℓ n) (s n m) ω)) (k n)) (ν.map π)} := fun ω hω => by
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hcon
    have h3 := dBL_le_add_dBL_map_pullbackLInf_add (seqBlockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν
      (Prod.map id φ : Icc (0 : ℝ) 1 × Fin m → Icc (0 : ℝ) 1 × 𝓕) (Prod.map id jf)
    rw [map_pullbackLInf_seqBlockBootLawLInf hfF hXm hP hfm] at h3
    have h4 : ∫ z, oscSup ρ 1 z ∂(resampledMeanLaw (fun m => blockLInf hfF (ℓ n) (fun i => X i ω) (s n m)) (k n)) ≤ a := by
      have h10 := (hΘ ω).trans hcon.1.le
      have hcard : (0 : ℝ) < Fintype.card (Fin (k n) → Fin (M n)) := by
        have : Nonempty (Fin (k n) → Fin (M n)) := ⟨fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne (M n))⟩⟩
        exact_mod_cast Fintype.card_pos
      rw [blockBootLawLInf, lintegral_unifLaw, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hcard,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => oscSup_nonneg _ _ _, ← ENNReal.ofReal_mul (inv_nonneg.2 hcard.le),
        ENNReal.ofReal_le_ofReal_iff ha0.le] at h10
      rw [resampledMeanLaw, integral_unifLaw]
      exact h10
    have h6 := integral_min_norm_sub_pullback_seqResampledMeanLaw_le
      (fun m => blockLInf hfF (ℓ n) (fun i => X i ω) (s n m)) hkn (ρ := ρ) (δ := 1) (g := fun f => φ (jf f))
      (fun f => (hρ _ _).2 (hjf f)) (show 0 < ε / 8 by positivity)
    have h7 : 2 / (ε / 8) * a = ε / 8 := by rw [ha]; field_simp; norm_num
    have h8 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / (ε / 8) by positivity)
    have h5 : ε < dBL (seqBlockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν := hω
    have h9 : dBL (seqBlockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν ≤ (ε / 8 + 2 / (ε / 8) *
        ∫ z, oscSup ρ 1 z ∂(resampledMeanLaw (fun m => blockLInf hfF (ℓ n) (fun i => X i ω) (s n m)) (k n))) + ε / 4 +
        3 * (ε / 12) := h3.trans (add_le_add (add_le_add h6 hcon.2) hνφ)
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (?_ : _ ≤ ENNReal.ofReal (η / 2)) hn).trans
    (le_trans ?_ hηη'.le)))
  · have h7 := (meas_ge_le_lintegral_div hΘm.aemeasurable (ε := ENNReal.ofReal a)
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top (μ := μ)).trans (ENNReal.div_le_div_right hΘi _)
    refine h7.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]
    have h8 : a * η / (32 * (C + 1)) * C ≤ a * η / 32 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos ha0 hη]
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal]

/-- **Consistency of the sequential block bootstrap.** Let `X` be strictly stationary and strongly mixing, and let the class
have an envelope that satisfies the condition for the central limit theorem, and small oscillation over finite sets of times.
Let `ν` be a tight law on `ℓ^∞([0, 1] × 𝓕)` with the finite-dimensional distributions of the limit of the sequential
empirical process, and with small oscillation in the class at all times together. Then the law of the sequential block
bootstrap process given the data is close to `ν` in the bounded Lipschitz distance, with probability tending to one. -/
theorem tendsto_measure_dBL_seqBlockBootLawLInf [Nonempty 𝓕] (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F)
    (hfm : ∀ f ∈ 𝓕, Measurable f) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕)
    {ν : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → Icc (0 : ℝ) 1 × 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
      min ((φ i).1 : ℝ) (φ j).1 * longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i).2 (φ j).2))
    (hνo : ∀ x > 0, ∀ η > 0, ∃ (m : ℕ) (cell : 𝓕 → Fin m),
      ν {z | ∃ (t : Icc (0 : ℝ) 1) (f g : 𝓕), cell f = cell g ∧ x < |z (t, f) - z (t, g)|} ≤ ENNReal.ofReal η)
    {M k ℓ : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 0 < M n) (hk : Tendsto k atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ᶠ n in atTop, ∀ a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL (seqBlockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν}) atTop (𝓝 0) := by
  classical
  have hc : 0 ≤ c := by
    obtain ⟨n, h1, h2⟩ := (hM.and hs).exists
    exact nonneg_of_mul_nonneg_left ((mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (h2 0)) (Nat.cast_pos.2 h1)
  -- replace the blocks in the finitely many rows that violate the conditions
  let good : ℕ → Prop := fun n => 0 < M n ∧ ∀ a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n
  let t : ℕ → (N : ℕ) × (Fin N → ℕ) × ℕ := fun n => if good n then ⟨M n, s n, k n⟩ else ⟨1, fun _ => 0, 0⟩
  have hgood : ∀ᶠ n in atTop, good n := hM.and hs
  have ht : ∀ᶠ n in atTop, t n = ⟨M n, s n, k n⟩ := hgood.mono fun n hn => ite_eq_left hn
  have hpos : ∀ n, NeZero (t n).1 := fun n => ⟨by
    by_cases h : good n
    · simp only [t, ite_eq_left h]; exact h.1.ne'
    · simp only [t, ite_eq_right h]; exact one_ne_zero⟩
  have hs' : ∀ n a, (t n).2.2 * ((Finset.univ.filter fun i => (t n).2.1 i / ℓ n = a).card : ℝ) ≤ c * (t n).1 := fun n => by
    by_cases h : good n
    · have e : t n = ⟨M n, s n, k n⟩ := ite_eq_left h
      rw [e]; exact h.2
    · have e : t n = ⟨1, fun _ => 0, 0⟩ := ite_eq_right h
      rw [e]; intro a; simpa using hc
  have key := tendsto_measure_dBL_seqBlockBootLawLInf_aux hX hst hb hF hfm hfF hosc hν hνm hνo (M := fun n => (t n).1)
    (k := fun n => (t n).2.2) (s := fun n => (t n).2.1) (hk.congr' (ht.mono fun n hn => (congrArg (fun q => q.2.2) hn).symm)) hℓ hs' hε
  exact key.congr' (ht.mono fun n hn => by rw [hn])

/-- **The sequential block bootstrap is consistent for `ν`**: the law of the sequential bootstrap process given the data
converges to `ν` in the bounded Lipschitz distance, in probability, for every choice of the blocks that
`IsBlockBootstrapConsistent` allows. -/
def IsSequentialBlockBootstrapConsistent (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (ν : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕))) : Prop :=
  ∀ (M k ℓ : ℕ → ℕ) (s : ∀ n, Fin (M n) → ℕ) (c : ℝ), (∀ᶠ n in atTop, 0 < M n) → Tendsto k atTop atTop →
    Tendsto ℓ atTop atTop →
    (∀ᶠ n in atTop, ∀ a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) →
    CondWeakConvOuterProb μ (fun n ω => seqBlockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) atTop ν

/-- **A functional Donsker theorem with a consistent block bootstrap.** For a pointwise measurable class with small
oscillation over finite sets of times, the sequential empirical process converges weakly to a tight normal limit with the
covariances `min s t` times the long-run covariances, and the sequential block bootstrap is consistent for that limit. -/
theorem exists_weakConv_and_isSequentialBlockBootstrapConsistent [Nonempty 𝓕]
    (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hst : IsStationary μ X) (hb : Summable b)
    (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F) (h𝓕 : IsPointwiseMeasurable 𝓕)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕)
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × 𝓕)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → Icc (0 : ℝ) 1 × 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        min ((φ i).1 : ℝ) (φ j).1 * longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i).2 (φ j).2)) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => seqEmpProcLInfOf (μ.map (X 0)) hB n fun i => X i ω) atTop ν ∧
      IsSequentialBlockBootstrapConsistent μ X hfF ν := by
  have hfm : ∀ f ∈ 𝓕, Measurable f := h𝓕.1
  obtain ⟨ν₀, h1, hν₀, -, hw₀, -⟩ := exists_weakConv_and_isBlockBootstrapConsistent hX hst hb hF hfm hfF hosc hB
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  obtain ⟨ν, hν1, hν, hw, hνm⟩ := exists_weakConv_seqEmpProcLInfOf hX hst hb h𝓕 hF.measurable hfF (hF.betaNormSq_ne_top 0) hB hν₀ hw₀
  exact ⟨ν, hν1, hν, hνm, hw, fun M k ℓ s c hM hk hℓ hs => condWeakConvOuterProb_iff.2 fun ε hε =>
    tendsto_measure_dBL_seqBlockBootLawLInf hX hst hb hF hfm hfF hosc hν hνm
      (fun x hx η hη => exists_cells_of_weakConv_seqEmpProcLInfOf hX hst hb hF h𝓕 hfF hB hν₀ hw₀ hw hx hη) hM hk hℓ hs hε⟩

end Consistency

end DependentEmpiricalProcess
